(* A row describes a Cartesian product. A call may select any one row.
   The premises are about all inputs and all executions, including calls
   from loop bodies. No proof of the Rust range analysis is assumed here. *)
From Coq Require Import List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

Definition interval := (Z * Z)%type.
Definition inside (v : Z) (r : interval) := fst r <= v <= snd r.
Definition row := list interval.
Definition accepts (rows : list row) (xs : list Z) :=
  exists r, In r rows /\ Forall2 inside xs r.

Lemma row_bounded : forall xs r, Forall2 inside xs r ->
  forall i x, nth_error xs i = Some x ->
    exists b, nth_error r i = Some b /\ inside x b.
Proof.
  intros xs r H. induction H; intros [|i] v E; simpl in *; try discriminate.
  - inversion E; subst. eauto.
  - eauto.
Qed.

Theorem union_safe : forall (rows : list row) (P : list Z -> Prop),
  (forall r, In r rows -> forall xs, Forall2 inside xs r -> P xs) ->
  forall xs, accepts rows xs -> P xs.
Proof. intros rows P H xs [r [A B]]. eapply H; eauto. Qed.

Definition contains (outer inner : interval) :=
  fst outer <= fst inner /\ snd inner <= snd outer.

Lemma row_containment : forall xs inner outer,
  Forall2 inside xs inner -> Forall2 contains outer inner ->
  Forall2 inside xs outer.
Proof.
  intros xs inner outer H. revert outer.
  induction H; intros outer E; inversion E; subst; constructor.
  - unfold contains, inside in *. lia.
  - eauto.
Qed.

Theorem call_containment : forall rows actual xs,
  Forall2 inside xs actual ->
  (exists allowed, In allowed rows /\ Forall2 contains allowed actual) ->
  accepts rows xs.
Proof.
  intros rows actual xs H [r [R C]]. exists r. split; auto.
  eapply row_containment; eauto.
Qed.

Definition covers (A B : list row) (edge : list Z -> list Z -> Prop) :=
  forall x y, accepts A x -> edge x y -> accepts B y.

Theorem compose_calls : forall A B C f g, covers A B f -> covers B C g ->
  covers A C (fun x z => exists y, f x y /\ g y z).
Proof.
  intros A B C f g H K x z X [y [F G]]. eapply K; eauto.
Qed.

Theorem verified_chain : forall A B edge (contract : list Z -> Prop)
  (safe : list Z -> Prop),
  covers A B edge ->
  (forall x y, accepts A x -> edge x y -> contract y) ->
  (forall r, In r B -> forall y, Forall2 inside y r -> contract y -> safe y) ->
  forall x y, accepts A x -> edge x y -> safe y.
Proof.
  intros A B edge contract safe H K U x y X E.
  destruct (H x y X E) as [r [R Y]]. eapply U; eauto.
Qed.

(* Admission needs one row. Every matching row constrains a returned
   value, even when the admitted products overlap. The storage interval
   only has to contain the individual summaries. *)
Theorem contextual_returns : forall rows (summary : row -> interval)
    (returns : list Z -> Z -> Prop) storage,
  (forall r, In r rows -> forall xs v,
    Forall2 inside xs r -> returns xs v -> inside v (summary r)) ->
  (forall r, In r rows -> contains storage (summary r)) ->
  forall xs v, accepts rows xs -> returns xs v ->
    inside v storage /\
    (forall r, In r rows -> Forall2 inside xs r -> inside v (summary r)).
Proof.
  intros rows summary returns storage sound fits xs v [r [member inputs]] run.
  split.
  - specialize (sound r member xs v inputs run).
    specialize (fits r member). unfold contains, inside in *. lia.
  - intros other present matches. eapply sound; eauto.
Qed.

Example paired_calls : forall a b,
  accepts [[(10,10);(5,5)];[(100,100);(90,90)]] [a;b] ->
  0 <= a - b <= 10.
Proof.
  intros a b [r [[<-|[<-|[]]] H]];
  inversion H; subst; match goal with
    | K : Forall2 _ [_] [_] |- _ => inversion K; subst
  end; unfold inside in *; simpl in *; lia.
Qed.
