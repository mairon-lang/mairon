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
