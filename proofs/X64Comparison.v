(* Architectural fragment with zero-extended word inputs in ECX and EDX.
   Result stays protected in EAX. This decoder admits no memory references,
   conditional jumps, calls, spills, prefixes or partial-register clearing.
   Execution assumes successful fetch and no interruption. No latency or
   speculative-execution property follows from this model. *)
From Coq Require Import Bool NArith List Lia Arith.PeanoNat.
Import ListNotations.
Inductive cond := carry | above_eq | equal | unequal | below_eq | above.
Definition decode_cond (b:nat) :=
  match b with 146 => Some carry | 147 => Some above_eq | 148 => Some equal
  | 149 => Some unequal | 150 => Some below_eq | 151 => Some above | _ => None end.

Definition decode (bs:list nat) :=
  match bs with
  | [57;209; 15;cc;192; 15;182;192; 185;0;0;0;0; 186;0;0;0;0; 57;201] =>
      decode_cond cc
  | _ => None
  end.

(* The operands are zero-extended u16s. CMP performs subtraction at
   width 32. PF is even parity of the low byte, AF is the nibble borrow,
   and OF detects signed subtraction overflow. Other RFLAGS bits are
   preserved by this fragment and start equal in paired executions. *)
Record cmp_flags := flags {
  cf : bool; zf : bool; pf : bool; af : bool; sf : bool; oflag : bool
}.
Definition even_low_byte n :=
  negb (fold_left xorb (map (N.testbit n) [0;1;2;3;4;5;6;7]%N) false).
Definition compare_flags a b :=
  let difference := N.modulo (a + 2^32 - b) (2^32) in
  let sign := fun n => N.testbit n 31 in
  flags (N.ltb a b) (N.eqb a b) (even_low_byte difference)
        (N.ltb (N.modulo a 16) (N.modulo b 16)) (sign difference)
        (andb (xorb (sign a) (sign b)) (xorb (sign a) (sign difference))).
Definition setcc op f :=
  match op with carry => cf f | above_eq => negb (cf f) | equal => zf f
  | unequal => negb (zf f) | below_eq => orb (cf f) (zf f)
  | above => negb (orb (cf f) (zf f)) end.
Definition result op a b :=
  match op with carry => N.ltb a b | above_eq => N.leb b a | equal => N.eqb a b
  | unequal => negb (N.eqb a b) | below_eq => N.leb a b | above => N.ltb b a end.
Definition bit (v:bool) : N := if v then 1%N else 0%N.
Record final := regs { protected_eax:N; ecx:N; edx:N; status:cmp_flags }.

(* CMP ECX,EDX; SETcc AL; MOVZX EAX,AL; MOV ECX,0; MOV EDX,0;
   CMP ECX,ECX. The final compare overwrites the arithmetic flags. SETcc
   reads only CF/ZF. The final state includes all six arithmetic flags. *)
Definition execute op a b :=
  regs (bit (setcc op (compare_flags a b))) 0%N 0%N (compare_flags 0 0).
Definition public_projection (s:final) := (ecx s,edx s,status s).

Lemma condition_agrees op a b : setcc op (compare_flags a b) = result op a b.
Proof.
  destruct op; simpl; try reflexivity;
  destruct (N.compare_spec a b) as [E|L|G]; subst;
  repeat match goal with
    | |- context [ N.ltb ?x ?y ] =>
        destruct (N.ltb_spec x y)
    | |- context [ N.leb ?x ?y ] =>
        destruct (N.leb_spec x y)
    | |- context [ N.eqb ?x ?y ] =>
        destruct (N.eqb_spec x y)
    end; simpl; auto; exfalso; lia.
Qed.

(* A context saved at an instruction boundary is a separate copy. Model the
   low-byte write by SETcc explicitly: it preserves bits 8..63 of RAX. *)
Definition comparison_boundaries op a b initial_rax initial_flags :=
  let f := compare_flags a b in
  let r := bit (setcc op f) in
  [regs initial_rax a b initial_flags;
   regs initial_rax a b f;
   regs (256 * (initial_rax / 256) + r)%N a b f;
   regs r a b f;
   regs r 0%N b f;
   regs r 0%N 0%N f;
   regs r 0%N 0%N (compare_flags 0 0);
   regs 0%N 0%N 0%N (compare_flags 0 0)].

(* For each condition, choose public fixtures which produce opposite bits.
   At each boundary before destruction a complete context can distinguish
   these two executions, even after both operand registers have been erased. *)
Definition alternate_operands op : N * N :=
  match op with below_eq | above => (1,0) | _ => (0,1) end%N.

Theorem saved_context_distinguishes_before_destruction op i :
  i < 7 ->
  let '(a,b) := alternate_operands op in
  let trace := fun x y => comparison_boundaries op x y 0%N (compare_flags 0 0) in
  nth_error (trace 0%N 0%N) i <> nth_error (trace a b) i.
Proof.
  intro H. do 7 (destruct i as [|i]; [destruct op; vm_compute; discriminate|]).
  lia.
Qed.

Definition execute_bytes bytes a b := option_map (fun op => execute op a b) (decode bytes).

Theorem checked_comparison bytes op a b :
  decode bytes = Some op ->
  option_map protected_eax (execute_bytes bytes a b) = Some (bit (result op a b)).
Proof. intro H. unfold execute_bytes. rewrite H. simpl. rewrite condition_agrees. reflexivity. Qed.

Theorem comparison_public_independence op a b a' b' :
  public_projection (execute op a b) = public_projection (execute op a' b').
Proof. reflexivity. Qed.
(* B8 00 00 00 00 destroys the protected result without changing flags.
   Reject partial clears and every other suffix, including extra bytes. *)
Definition destroy_result (bytes:list nat) (s:final) : option final :=
  if list_eq_dec Nat.eq_dec bytes [184;0;0;0;0]
  then Some (regs 0%N (ecx s) (edx s) (status s)) else None.

Theorem checked_destruction bytes op suffix a b post :
  decode bytes = Some op ->
  (match execute_bytes bytes a b with Some s => destroy_result suffix s | None => None end) = Some post ->
  post = regs 0%N 0%N 0%N (flags false true true false false false).
Proof.
  intro H. unfold execute_bytes. rewrite H. cbn [option_map].
  unfold destroy_result. destruct (list_eq_dec _ _ _); [|discriminate].
  intro E. inversion E. reflexivity.
Qed.
