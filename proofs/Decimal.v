(* Numeric invariant of the public startup's backwards decimal loop. The
   cursor starts at byte 63 (LF); each step stores the least significant digit
   immediately before the previous one. Digits here are in generation order. *)
From Coq Require Import List NArith ZArith Lia.
Import ListNotations.
Open Scope N_scope.

Fixpoint capacity (fuel : nat) : N :=
  match fuel with O => 1 | S k => 10 * capacity k end.
Fixpoint digits (fuel : nat) (v : N) : list N :=
  match fuel with
  | O => []
  | S k => v mod 10 :: (if v / 10 =? 0 then [] else digits k (v / 10))
  end.
Fixpoint decode (ds : list N) : N :=
  match ds with [] => 0 | d :: rest => d + 10 * decode rest end.

Lemma roundtrip fuel : forall v, v < capacity fuel ->
  decode (digits fuel v) = v.
Proof.
  induction fuel as [|k IH]; intros v H.
  - cbn [capacity] in H. cbn. lia.
  - cbn [capacity] in H. cbn [digits decode].
    assert (Q : v / 10 < capacity k) by (apply N.div_lt_upper_bound; lia).
    pose proof (N.div_mod v 10 ltac:(discriminate)) as D.
    destruct (v / 10 =? 0) eqn:E.
    + apply N.eqb_eq in E. rewrite E in D. cbn [decode]. lia.
    + rewrite (IH _ Q). lia.
Qed.

Lemma decimal_bytes fuel : forall v, Forall (fun digit => digit < 10) (digits fuel v).
Proof.
  induction fuel as [|k IH]; intro v; cbn [digits]; constructor.
  - apply N.mod_lt. discriminate.
  - destruct (v / 10 =? 0); [constructor|apply IH].
Qed.

Lemma bounded fuel : forall v, (length (digits fuel v) <= fuel)%nat.
Proof.
  induction fuel as [|k IH]; intro v; cbn [digits length]; [lia|].
  destruct (v / 10 =? 0); cbn [length]; [lia|]. specialize (IH (v / 10)). lia.
Qed.

Theorem word_output v : v < 65536 ->
  decode (digits 5 v) = v /\
  Forall (fun d => d < 10) (digits 5 v) /\
  (1 <= length (digits 5 v) <= 5)%nat.
Proof.
  intro H. split.
  - apply roundtrip. change (v < 100000). lia.
  - split; [apply decimal_bytes|]. split; [cbn [digits length]; lia|apply bounded].
Qed.

Theorem u64_output v : v < 18446744073709551616 ->
  decode (digits 20 v) = v /\
  Forall (fun d => d < 10) (digits 20 v) /\
  (1 <= length (digits 20 v) <= 20)%nat.
Proof.
  intro H. split.
  - apply roundtrip. change (v < 100000000000000000000). lia.
  - split; [apply decimal_bytes|]. split; [cbn [digits length]; lia|apply bounded].
Qed.

Definition format_signed (v : Z) : bool * list N :=
  ((v <? 0)%Z, digits 19 (Z.to_N (Z.abs v))).

Definition decode_signed_decimal (p : bool * list N) : Z :=
  let mag := Z.of_N (decode (snd p)) in
  if fst p then (- mag)%Z else mag.

Theorem i64_output (v : Z) :
  (-9223372036854775808 <= v <= 9223372036854775807)%Z ->
  decode_signed_decimal (format_signed v) = v /\
  Forall (fun d => d < 10) (snd (format_signed v)) /\
  (1 <= length (snd (format_signed v)) <= 19)%nat.
Proof.
  intro H. unfold format_signed, decode_signed_decimal.
  (* Keep digit generation symbolic for the roundtrip and length lemmas. *)
  cbn [fst snd].
  assert (Hmag : (Z.to_N (Z.abs v) < capacity 19)%N).
  { change (Z.to_N (Z.abs v) < 10000000000000000000)%N. lia. }
  split.
  - rewrite (roundtrip 19 (Z.to_N (Z.abs v)) Hmag).
    rewrite Z2N.id by lia.
    destruct (v <? 0)%Z eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - split; [apply decimal_bytes|].
    split; [cbn [digits length]; lia | apply bounded].
Qed.
