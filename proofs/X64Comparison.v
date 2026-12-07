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

(* A trusted handler can overwrite one delivered copy of RAX. The other
   fields in that same frame are untouched. This models neither OS copies
   elsewhere nor permission to discard a result needed by a continuation. *)
Definition clear_saved_rax s := regs 0%N (ecx s) (edx s) (status s).

Theorem saved_rax_clear_before_flag_cleanup_insufficient op i :
  i < 6 ->
  let saved x y := option_map clear_saved_rax
    (nth_error (comparison_boundaries op x y 0%N (compare_flags 0 0)) i) in
  saved 0%N 1%N <> saved 1%N 0%N.
Proof.
  intro H. do 6 (destruct i as [|i]; [destruct op; vm_compute; discriminate|]).
  lia.
Qed.

Theorem saved_rax_clear_at_destruction op a b initial flags_in :
  option_map clear_saved_rax
    (nth_error (comparison_boundaries op a b initial flags_in) 6) =
  Some (regs 0%N 0%N 0%N (flags false true true false false false)).
Proof. reflexivity. Qed.

Theorem resumed_destruction_agrees suffix s post :
  destroy_result suffix s = Some post ->
  destroy_result suffix (clear_saved_rax s) = Some post.
Proof.
  unfold destroy_result. destruct (list_eq_dec _ _ _); [|discriminate].
  exact (fun H => H).
Qed.

(* A continuation with one exclusively owned 32-bit slot at a fixed public
   address in R8. States pair EAX with that slot. MOV preserves flags. The
   store/clear and load/clear pairs are separate interruptible instructions. *)
Inductive transfer_op := store_eax | zero_eax | load_eax | zero_slot.
Definition transfer_step op (s:N*N) : N*N :=
  let '(a,m) := s in
  match op with store_eax => (a,a) | zero_eax => (0%N,m)
  | load_eax => (m,m) | zero_slot => (a,0%N) end.
Definition transfer_ops := [store_eax; zero_eax; load_eax; zero_slot; zero_eax].
Definition transfer_prefix count (s:N*N) :=
  fold_left (fun st op => transfer_step op st) (firstn count transfer_ops) s.

Theorem live_transfer_boundaries v initial :
  let s := (bit v, initial) in
  map (fun n => transfer_prefix n s) [1;2;3;4;5] =
    [(bit v,bit v); (0%N,bit v); (bit v,bit v); (bit v,0%N); (0%N,0%N)].
Proof. reflexivity. Qed.

(* If the saved RAX is the only copy on entry, prematurely clearing it
   changes a true result into false at the later use, for any old slot. *)
Theorem premature_clear_changes_live_use initial :
  fst (transfer_prefix 4 (0%N,initial)) <> fst (transfer_prefix 4 (bit true,initial)).
Proof. discriminate. Qed.

(* Once the store completed, clearing the saved RAX early no longer
   affects the value at that use, even if a trap preceded the EAX clear. *)
Theorem after_store_slot_suffices v initial :
  let '(a,m) := transfer_prefix 1 (bit v,initial) in
  fold_left (fun st op => transfer_step op st) [zero_eax;load_eax;zero_slot] (0%N,m)
    = (bit v,0%N).
Proof. reflexivity. Qed.

Definition transfer_encoding op : list nat :=
  match op with
  | store_eax => [65;137;0] | zero_eax => [184;0;0;0;0]
  | load_eax => [65;139;0] | zero_slot => [65;199;0;0;0;0;0]
  end.

(* Derive the mask by running both possible Boolean values with equal public
   slot contents. Only the two tracked data locations vary in this model. *)
Definition transfer_boundary n initial :=
  let '(a,m) := transfer_prefix n (bit false,initial) in
  let '(b,k) := transfer_prefix n (bit true,initial) in
  (length (flat_map transfer_encoding (firstn n transfer_ops)),
   (if N.eqb a b then 0 else 1) + (if N.eqb m k then 0 else 2)).

Theorem canonical_transfer_certificate initial :
  flat_map transfer_encoding transfer_ops =
    [65;137;0;184;0;0;0;0;65;139;0;65;199;0;0;0;0;0;184;0;0;0;0] /\
  map (fun n => transfer_boundary n initial) [0;1;2;3;4;5] =
    [(0,1);(3,3);(8,2);(11,3);(18,1);(23,0)].
Proof.
  split; [reflexivity|]. unfold transfer_boundary.
  cbn [map transfer_prefix transfer_ops firstn fold_left transfer_step bit fst snd].
  rewrite N.eqb_refl. reflexivity.
Qed.

(* Cooperative abandonment after operand and flag cleanup. Each element
   denotes the saved RAX in one distinct, writable, still-owned frame. The
   list must account for every relevant copy. No continuation may resume.
   The first store clears the shared slot; each later store clears one frame.
   Stores are indexed from the original base so a retry may restart at zero. *)
Definition abandon_prefix (stores:nat) (slot:N) (frames:list N) : N * list N :=
  match stores with
  | 0 => (slot,frames)
  | S k => (0%N, repeat 0%N (min k (length frames)) ++ skipn k frames)
  end.

Lemma abandon_preserves_extent stores slot frames :
  length (snd (abandon_prefix stores slot frames)) = length frames.
Proof.
  destruct stores as [|k]; [reflexivity|]. simpl.
  rewrite app_length, repeat_length, skipn_length. lia.
Qed.

Theorem abandon_finishes_after_restart stores slot frames :
  let '(m,fs) := abandon_prefix stores slot frames in
  abandon_prefix (S (length frames)) m fs =
    (0%N, repeat 0%N (length frames)).
Proof.
  pose proof (abandon_preserves_extent stores slot frames) as H.
  destruct (abandon_prefix stores slot frames) as [m fs]. simpl in H.
  unfold abandon_prefix. rewrite H, Nat.min_id.
  rewrite skipn_all2 by lia. rewrite app_nil_r. reflexivity.
Qed.

Example nested_frame_survives_partial_cleanup :
  abandon_prefix 2 1%N [1%N;1%N] = (0%N,[0%N;1%N]).
Proof. reflexivity. Qed.

(* A nested interruption adds one independently owned frame while the older
   frames remain live. Clearing just its saved RAX leaves the outer state. *)
Definition clear_innermost (frames:list N) :=
  match frames with [] => [] | _::outer => 0%N::outer end.

Theorem clearing_inner_preserves_outer inner outer :
  tl (clear_innermost (inner::outer)) = outer.
Proof. reflexivity. Qed.

(* Restart the abandonment pass after registering a newly delivered frame.
   The former count is now short by one, irrespective of how much cleanup
   was already done. Termination assumes no further interruption in this pass. *)
Theorem restart_with_new_frame stores slot frames inner :
  let '(m,fs) := abandon_prefix stores slot frames in
  abandon_prefix (S (S (length frames))) m (inner::fs) =
    (0%N, repeat 0%N (S (length frames))).
Proof.
  pose proof (abandon_preserves_extent stores slot frames) as H.
  destruct (abandon_prefix stores slot frames) as [m fs]. simpl in H.
  assert (L : length (inner::fs) = S (length frames)) by (simpl; lia).
  unfold abandon_prefix. rewrite L, Nat.min_id.
  rewrite skipn_all2 by lia. rewrite app_nil_r. reflexivity.
Qed.

(* Each interruption stops a cleanup pass after an arbitrary number of
   stores and registers the newly delivered frame. The required number of stores depends on the frame count
   alone, for a given interruption history. *)
Fixpoint interrupted_passes (events:list (nat*N)) (slot:N) (frames:list N)
    : N * list N :=
  match events with
  | [] => (slot,frames)
  | (stores,inner)::rest =>
      let '(m,fs) := abandon_prefix stores slot frames in
      interrupted_passes rest m (inner::fs)
  end.

Lemma interrupted_passes_extent events slot frames :
  length (snd (interrupted_passes events slot frames)) =
  length events + length frames.
Proof.
  revert slot frames. induction events as [|[stores inner] rest IH]; intros slot frames.
  - reflexivity.
  - cbn [interrupted_passes].
    pose proof (abandon_preserves_extent stores slot frames) as H.
    destruct (abandon_prefix stores slot frames) as [m fs].
    rewrite IH. simpl in *. lia.
Qed.

Theorem finish_after_finite_interruptions events slot frames :
  let '(m,fs) := interrupted_passes events slot frames in
  let count := length events + length frames in
  abandon_prefix (S count) m fs = (0%N, repeat 0%N count).
Proof.
  pose proof (interrupted_passes_extent events slot frames) as H.
  destruct (interrupted_passes events slot frames) as [m fs]. simpl in H.
  rewrite <- H. unfold abandon_prefix. rewrite Nat.min_id, skipn_all, app_nil_r.
  reflexivity.
Qed.

(* One fewer frame store can leave a true Boolean in the oldest frame,
   regardless of the number or contents of newer frames. *)
Theorem short_pass_preserves_oldest slot newer :
  abandon_prefix (S (length newer)) slot (newer ++ [1%N]) =
  (0%N, repeat 0%N (length newer) ++ [1%N]).
Proof.
  unfold abandon_prefix. rewrite app_length, Nat.min_l by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
