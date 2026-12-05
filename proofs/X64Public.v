(* One instruction in 64-bit user mode. Assume executable bytes at RIP,
   uninterrupted instruction fetch and a canonical next instruction address.
   The fragment has no prefixes, branches, data accesses or secret operands. *)
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Open Scope N_scope.

Record state := machine {
  rax : N;
  rip : N;
  flags : N;
  other_registers : list N;
  memory : N -> N
}.

Definition mov_eax (imm : N) (s : state) :=
  machine imm (rip s + 5) (flags s) (other_registers s) (memory s).

(* B8 id, with an unsigned little-endian immediate restricted to u16. *)
Definition decode_word (bytes : list N) : option N :=
  match bytes with
  | [184; lo; hi; 0; 0] =>
      if (lo <? 256) && (hi <? 256) then Some (lo + 256 * hi) else None
  | _ => None
  end.

Definition encode_word (v : N) := [184; v mod 256; v / 256; 0; 0].

Theorem decode_encode v : v < 65536 -> decode_word (encode_word v) = Some v.
Proof.
  intro H. unfold encode_word, decode_word.
  assert (L : v mod 256 < 256) by (apply N.mod_lt; lia).
  assert (U : v / 256 < 256) by (apply N.div_lt_upper_bound; lia).
  apply N.ltb_lt in L. apply N.ltb_lt in U. rewrite L,U.
  change (Some (v mod 256 + 256 * (v / 256)) = Some v).
  f_equal. rewrite N.add_comm. symmetry. apply N.div_mod. discriminate.
Qed.

Theorem public_result v s : v < 65536 ->
  option_map (fun n => mov_eax n s) (decode_word (encode_word v)) =
  Some (machine v (rip s + 5) (flags s) (other_registers s) (memory s)).
Proof. intro H. rewrite decode_encode by assumption. reflexivity. Qed.

(* For any accepted immediate bytes the reconstructed value fits the semantic
   operand. This direction also covers bytes supplied by a separate producer. *)
Theorem decoded_bounds lo hi v :
  decode_word [184; lo; hi; 0; 0] = Some v -> v < 65536.
Proof.
  change ((if (lo <? 256) && (hi <? 256)
           then Some (lo + 256 * hi) else None) = Some v -> v < 65536).
  destruct ((lo <? 256) && (hi <? 256)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [L H].
  apply N.ltb_lt in L. apply N.ltb_lt in H.
  intro E. assert (v = lo + 256 * hi) by congruence.
  subst v. lia.
Qed.

Example rejects_partial_register_prefix :
  decode_word [102;184;1;0] = None.
Proof. reflexivity. Qed.
Example rejects_nonzero_high_bits :
  decode_word [184;0;0;1;0] = None.
Proof. reflexivity. Qed.

(* Council's pre-link obligation takes the verified source result as input.
   The fragment is checked as a complete instruction, with no trailing bytes. *)
Definition check_result (expected : N) (bytes : list N) : bool :=
  match decode_word bytes with
  | Some actual => actual =? expected
  | None => false
  end.

Theorem checked_result_effect expected bytes s :
  check_result expected bytes = true ->
  option_map (fun n => mov_eax n s) (decode_word bytes) =
  Some (machine expected (rip s + 5) (flags s) (other_registers s) (memory s)).
Proof.
  unfold check_result. destruct (decode_word bytes) as [actual|]; [|discriminate].
  intro H. apply N.eqb_eq in H. subst actual. reflexivity.
Qed.

Theorem emitted_result_accepted v :
  v < 65536 -> check_result v (encode_word v) = true.
Proof. intro H. unfold check_result. rewrite decode_encode by assumption. apply N.eqb_refl. Qed.
