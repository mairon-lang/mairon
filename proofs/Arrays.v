(* Pure, ordered initializer results. A is the semantic element domain.
   Evaluation of source expressions and correspondence to Rust are separate. *)
From Coq Require Import List Arith.
Import ListNotations.

Section Arrays.
Variable A : Type.
Variable P : A -> Prop.

Inductive builds : list A -> nat -> list A -> Prop :=
| empty : builds [] 0 []
| prepend : forall x xs n ys,
    P x -> builds xs n ys -> builds (x :: xs) (S n) (x :: ys).

Lemma construction_exact : forall xs n ys, builds xs n ys ->
  ys = xs /\ length ys = n /\ Forall P ys.
Proof.
  intros xs n ys H. induction H as [|x xs n ys Px B IH].
  - split; [reflexivity|]. split; [reflexivity|]. constructor.
  - destruct IH as [E [L F]]. subst. split; [reflexivity|].
    split; [reflexivity|]. constructor; assumption.
Qed.

Lemma complete : forall xs, Forall P xs -> builds xs (length xs) xs.
Proof. intros xs H. induction H; simpl; constructor; assumption. Qed.

Lemma sizes_unique : forall xs n m ys zs,
  builds xs n ys -> builds xs m zs -> n = m.
Proof.
  intros xs n m ys zs B C.
  destruct (construction_exact _ _ _ B) as [E [L _]].
  destruct (construction_exact _ _ _ C) as [F [K _]]. congruence.
Qed.

Lemma valid_index : forall xs n ys i, builds xs n ys ->
  (i < n <-> exists x, nth_error ys i = Some x).
Proof.
  intros xs n ys i B. destruct (construction_exact _ _ _ B) as [_ [L _]].
  rewrite <- L, <- nth_error_Some.
  destruct (nth_error ys i) as [x|].
  - split; [intros; exists x; reflexivity | intros _ H; discriminate H].
  - split; [intros H; exfalso; apply H; reflexivity | intros [x H]; discriminate].
Qed.

Lemma empty_read : forall xs ys i, builds xs 0 ys -> nth_error ys i = None.
Proof.
  intros xs ys i B. apply nth_error_None.
  destruct (construction_exact _ _ _ B) as [_ [L _]]. rewrite L. apply Nat.le_0_l.
Qed.

Lemma selection : forall xs n ys i x,
  builds xs n ys -> nth_error ys i = Some x ->
  nth_error xs i = Some x /\ P x.
Proof.
  intros xs n ys i x B H. destruct (construction_exact _ _ _ B) as [E [_ F]].
  subst ys. split; [assumption|].
  rewrite Forall_forall in F. apply F. eapply nth_error_In. exact H.
Qed.
End Arrays.

(* A nominal identity is independent of the stored values. *)
Definition array_type (element count : nat) := (element, count).
Lemma same_type : forall a b n m,
  array_type a n = array_type b m <-> a = b /\ n = m.
Proof.
  unfold array_type. intros. split.
  - intros H. inversion H. auto.
  - intros [H K]. subst. reflexivity.
Qed.

(* Interval extraction and source/path correspondence remain checker duties. *)
From Coq Require Import ZArith Lia Bool.
Open Scope Z_scope.
Section Symbolic.
Variable A : Type.
Variable P : A -> Prop.

Definition read_at (ys : list A) (i : Z) :=
  if i <? 0 then None else nth_error ys (Z.to_nat i).

Lemma position : forall i n, 0 <= i < Z.of_nat n ->
  Z.of_nat (Z.to_nat i) = i /\ (Z.to_nat i < n)%nat.
Proof. intros. lia. Qed.

Lemma symbolic : forall xs n ys i, builds A P xs n ys ->
  (0 <= i < Z.of_nat n <-> exists x, read_at ys i = Some x /\ P x).
Proof.
  intros xs n ys i B. unfold read_at.
  destruct (i <? 0) eqn:E.
  - apply Z.ltb_lt in E. split; [lia|intros [x [H _]]; discriminate].
  - apply Z.ltb_ge in E. split.
    + intro H. destruct (position i n H) as [_ K].
      destruct (proj1 (valid_index A P xs n ys _ B) K) as [x R].
      exists x. split; [exact R|exact (proj2 (selection A P xs n ys _ _ B R))].
    + intros [x [R _]].
      assert (K : (Z.to_nat i < n)%nat).
      { apply (proj2 (valid_index A P xs n ys _ B)). now exists x. }
      lia.
Qed.

Lemma no_position : forall xs ys i, builds A P xs 0 ys -> read_at ys i = None.
Proof.
  intros xs ys i B. unfold read_at. destruct (i <? 0); auto.
  exact (empty_read A P xs ys _ B).
Qed.

Lemma transport : forall xs n ys zs i j,
  builds A P xs n ys -> ys = zs -> i = j -> 0 <= i < Z.of_nat n ->
  exists x, read_at ys i = Some x /\ read_at zs j = Some x /\ P x.
Proof.
  intros xs n ys zs i j B E F H. subst zs j.
  destruct (proj1 (symbolic xs n ys i B) H) as [x [R K]]. exists x. auto.
Qed.

Definition admits (n : nat) (lo hi : Z) :=
  (0 <=? lo) && (hi <? Z.of_nat n).

Lemma under_guard : forall (State : Type) (path : State -> Prop)
  (index : State -> Z) xs n ys lo hi,
  builds A P xs n ys -> admits n lo hi = true ->
  (forall s, path s -> lo <= index s <= hi) ->
  forall s, path s -> exists x, read_at ys (index s) = Some x /\ P x.
Proof.
  intros State path index xs n ys lo hi B H range s G.
  unfold admits in H. apply Bool.andb_true_iff in H as [L U].
  apply Z.leb_le in L. apply Z.ltb_lt in U.
  apply (proj1 (symbolic xs n ys _ B)). specialize (range s G). lia.
Qed.

Lemma insufficient : forall n lo hi,
  (exists i, lo <= i <= hi /\ (i < 0 \/ Z.of_nat n <= i)) ->
  admits n lo hi = false.
Proof.
  intros n lo hi [i [H K]]. unfold admits. apply Bool.andb_false_iff.
  rewrite Z.leb_gt, Z.ltb_ge. lia.
Qed.
End Symbolic.
