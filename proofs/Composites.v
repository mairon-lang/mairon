(* Abstract finite nominal values. Neither the Rust elaborator nor the
   correspondence of decoded instructions with these steps is assumed proved. *)
From Coq Require Import Bool List Arith.
Import ListNotations.

Section Finite.
Variable A : Type.
(* A can itself be another finite value type. None designates a product. *)
Record value := make {
  nominal : nat;
  active : option nat;
  payload : list A
}.
Variable schema : nat -> option nat -> option (list (A -> Prop)).
Variable contract : value -> Prop.

Definition valid (d : nat) (v : value) :=
  nominal v = d /\ contract v /\
  exists fields, schema d (active v) = Some fields /\
                 Forall2 (fun p a => p a) fields (payload v).

Lemma constructed : forall d tag fields args,
  schema d tag = Some fields ->
  Forall2 (fun (p : A -> Prop) a => p a) fields args ->
  contract (make d tag args) -> valid d (make d tag args).
Proof. intros. split; [reflexivity|]. split; eauto. Qed.

Lemma nominal_unique : forall a b v, valid a v -> valid b v -> a = b.
Proof. unfold valid. intros. intuition congruence. Qed.

Definition test (v : value) (k : nat) :=
  match active v with Some i => Nat.eqb i k | None => false end.

Lemma positive : forall v k, test v k = true <-> active v = Some k.
Proof.
  intros. unfold test. destruct (active v).
  - rewrite Nat.eqb_eq. split; congruence.
  - split; discriminate.
Qed.

Lemma exclusion : forall v a b, active v = Some a \/ active v = Some b ->
  test v a = false -> active v = Some b.
Proof.
  intros v a b [H|H] E; auto. apply positive in H. congruence.
Qed.

Lemma projection : forall (fs : list (A -> Prop)) xs i p,
  Forall2 (fun f a => f a) fs xs -> nth_error fs i = Some p ->
  exists a, nth_error xs i = Some a /\ p a.
Proof.
  intros fs xs i p H. revert i. induction H; intros [|i] E; simpl in *;
    try discriminate; eauto. inversion E; subst. eauto.
Qed.

Lemma active_payload : forall v d k fs i p,
  valid d v -> test v k = true -> schema d (Some k) = Some fs ->
  nth_error fs i = Some p -> exists a, nth_error (payload v) i = Some a /\ p a.
Proof.
  intros v d k fs i p [_ [_ [fields [S F]]]] E D N.
  apply positive in E. rewrite E, D in S. inversion S; subst.
  eapply projection; eauto.
Qed.

Definition equal (v w : value) :=
  nominal v = nominal w /\ active v = active w /\ payload v = payload w.

Lemma extensional : forall v w, equal v w <-> v = w.
Proof. intros [d k xs] [e l ys]. unfold equal. simpl. split; intuition congruence. Qed.

Definition replace d (old new : value) := valid d old /\ valid d new.
Definition mutate d (old new : value) i :=
  replace d old new /\ active old = active new /\
  forall j, i <> j -> nth_error (payload old) j = nth_error (payload new) j.

Lemma replacement_preserves : forall d old new, replace d old new ->
  nominal old = nominal new /\ contract new.
Proof. unfold replace, valid. intros. intuition congruence. Qed.

Lemma unchanged_projection : forall d old new i j,
  mutate d old new i -> i <> j ->
  contract new /\ nth_error (payload old) j = nth_error (payload new) j.
Proof. unfold mutate, replace, valid. firstorder. Qed.

Lemma inductive_safety : forall d (run : nat -> value),
  valid d (run 0) ->
  (forall n, valid d (run n) -> replace d (run n) (run (S n))) ->
  forall n, valid d (run n).
Proof. intros d run init step n. induction n; auto. exact (proj2 (step n IHn)). Qed.

(* An observer may see a tag only if the tag itself is public. Obligations
   include those carried by the discriminator and all active fields. *)
Variable obligations : A -> list nat.
Variable tag_obligations : option nat -> list nat.
Definition outstanding v :=
  tag_obligations (active v) ++ flat_map obligations (payload v).

Lemma field_obligations : forall v a o, In a (payload v) ->
  In o (obligations a) -> In o (outstanding v).
Proof. intros. apply in_or_app. right. apply in_flat_map. eauto. Qed.

Lemma discriminator_obligations : forall v o, In o (tag_obligations (active v)) ->
  In o (outstanding v).
Proof. intros. apply in_or_app. auto. Qed.

Definition copyable v := outstanding v = [].
Lemma cannot_duplicate : forall v a o, In a (payload v) ->
  In o (obligations a) -> ~ copyable v.
Proof.
  intros v a o H E C. pose proof (field_obligations v a o H E) as F.
  unfold copyable in C. rewrite C in F. contradiction.
Qed.

Variable word : Type.
Variable encode : A -> word.
Variable decode : word -> option A.
Hypothesis round_trip : forall a, decode (encode a) = Some a.
Definition represents (v : value) (d : nat) (tag : option nat) (cells : list word) :=
  d = nominal v /\ tag = active v /\ map decode cells = map (@Some A) (payload v).

Lemma layout_sound : forall v,
  represents v (nominal v) (active v) (map encode (payload v)).
Proof.
  intros. unfold represents. repeat split. rewrite map_map. apply map_ext.
  exact round_trip.
Qed.
End Finite.

