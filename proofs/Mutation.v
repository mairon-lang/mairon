(* CL-02 public scalar mutation. This model assumes established expression,
   path and availability premises. It does not verify the Rust implementation,
   the x86-64 decoder or the correspondence of either to these definitions. *)
From Coq Require Import Bool List ZArith Lia.
Require Import BoundedIntegers NativeValidation.
Import ListNotations.

Inductive scalar := number_value (n : Z) | bool_value (b : bool).
Inductive scalar_kind := numeric (family : num_family) | boolean.

Record binding_contract := {
  writable : bool;
  kind : scalar_kind;
  refinement : scalar -> Prop
}.

Definition satisfies (c : binding_contract) (v : scalar) : Prop :=
  (match kind c, v with
   | numeric family, number_value n => in_family family n
   | boolean, bool_value _ => True
   | _, _ => False
   end) /\ refinement c v.

Definition finite (v : scalar) : Prop :=
  match v with
  | number_value n => exists b r, select_rep b = Some r /\ in_bounds b n
  | bool_value _ => True
  end.

Definition update {A} (m : nat -> option A) key value :=
  fun i => if Nat.eqb i key then Some value else m i.

Lemma update_at : forall A (m : nat -> option A) key value,
  update m key value key = Some value.
Proof. intros. unfold update. now rewrite Nat.eqb_refl. Qed.

Lemma update_elsewhere : forall A (m : nat -> option A) key value other,
  other <> key -> update m key value other = m other.
Proof. intros. unfold update. now apply Nat.eqb_neq in H as ->. Qed.

Record state := {
  current : nat -> option nat;
  history : nat -> option scalar
}.

Definition read_value (s : state) binding :=
  match current s binding with
  | Some version => history s version
  | None => None
  end.

Definition advance (s : state) binding fresh value :=
  {| current := update (current s) binding fresh;
     history := update (history s) fresh value |}.

Definition valid_state contracts (s : state) : Prop :=
  forall binding version, current s binding = Some version ->
  exists c v, contracts binding = Some c /\ history s version = Some v
    /\ satisfies c v /\ finite v.

Inductive assignment contracts (available : nat -> Prop) (binding : nat)
  (rhs : state -> option scalar) : state -> state -> Prop :=
| assign_current s c previous next v :
    contracts binding = Some c ->
    writable c = true ->
    available binding ->
    current s binding = Some previous ->
    history s next = None ->
    rhs s = Some v ->
    satisfies c v ->
    finite v ->
    assignment contracts available binding rhs s (advance s binding next v).

Theorem assignment_preserves_all_binding_contracts :
  forall contracts available binding rhs before after,
    valid_state contracts before ->
    assignment contracts available binding rhs before after ->
    valid_state contracts after.
Proof.
  intros contracts available binding rhs before after valid step.
  revert valid. destruct step as
    [s c previous next v contract mutability access declared fresh eval good bounded].
  intros valid.
  intros local version active. simpl in active |- *.
  destruct (Nat.eq_dec local binding) as [-> | different].
  - rewrite update_at in active. inversion active; subst.
    exists c, v. rewrite update_at. auto.
  - rewrite update_elsewhere in active by exact different.
    destruct (valid local version active) as [other [old [bound [stored [ok fin]]]]].
    assert (version <> next) as older by congruence.
    exists other, old. rewrite update_elsewhere by exact older. auto.
Qed.

Theorem immutable_cannot_be_assigned :
  forall contracts available binding rhs before after c,
  contracts binding = Some c -> writable c = false ->
  ~ assignment contracts available binding rhs before after.
Proof. intros until c. intros contract immutable step. inversion step. congruence. Qed.

Theorem assignment_reads_old_state_and_defines_new_version :
  forall contracts available binding rhs before after,
  assignment contracts available binding rhs before after ->
  read_value after binding = rhs before.
Proof.
  intros contracts available binding rhs before after step.
  inversion step; subst. unfold read_value. simpl.
  now rewrite !update_at.
Qed.

Theorem immutable_snapshot_retains_the_sampled_value :
  forall before destination snapshot next previous value old,
  snapshot <> destination ->
  current before snapshot = Some previous ->
  history before previous = Some old ->
  history before next = None ->
  read_value (advance before destination next value) snapshot = Some old.
Proof.
  intros before destination snapshot next previous value old disjoint alias stored fresh.
  unfold read_value. simpl. rewrite update_elsewhere by exact disjoint.
  rewrite alias. rewrite update_elsewhere; congruence.
Qed.

Theorem guard_fact_remains_bound_to_its_old_version :
  forall (fact : scalar -> Prop) before destination next previous value old,
  history before previous = Some old -> history before next = None ->
  fact old ->
  exists retained,
    history (advance before destination next value) previous = Some retained /\
    fact retained /\
    current (advance before destination next value) destination = Some next /\
    previous <> next.
Proof.
  intros fact before destination next previous value old stored fresh holds.
  assert (previous <> next) by congruence. exists old. simpl.
  rewrite update_at, update_elsewhere by assumption. auto.
Qed.

Theorem assignment_in_one_arm_leaves_the_other_arm_input_intact :
  forall before binding next value,
  history before next = None ->
  history (advance before binding next value) next = Some value /\
  history before next = None.
Proof. intros. simpl. rewrite update_at. auto. Qed.

Definition joined (a b : bounds) :=
  mk_bounds (Z.min (lo a) (lo b)) (Z.max (hi a) (hi b)).

Theorem branch_returns_fit_joined_bounds :
  forall a b x y (taken : bool),
  in_bounds a x -> in_bounds b y ->
  in_bounds (joined a b) (if taken then x else y).
Proof.
  unfold joined, in_bounds. intros a b x y taken [ax xb] [ay yb]. simpl.
  destruct taken; split; lia.
Qed.

Theorem selected_version_representation_preserves_value :
  forall b r x, select_rep b = Some r -> in_bounds b x ->
  decode_rep r (mask (rep_bits r) x) = x.
Proof.
  intros b r x selected in_range.
  apply select_rep_sound in selected as [_ contains].
  apply narrowing_preserves_value.
  now apply (rep_contains_member r b x).
Qed.

Lemma find_after_filter : forall A (test keep : A -> bool) xs x,
  find test xs = Some x -> keep x = true ->
  find test (filter keep xs) = Some x.
Proof.
  intros A test keep xs. induction xs as [|head tail IH]; intros x found retained.
  - discriminate.
  - simpl in found |- *. destruct (test head) eqn:matches.
    + inversion found; subst. now rewrite retained; simpl; rewrite matches.
    + destruct (keep head); simpl; try rewrite matches; now apply IH.
Qed.

Theorem disjoint_snapshot_load_survives_storage_reuse :
  forall memory saved saved_width snapshot live live_width next,
  load saved saved_width memory = Some snapshot ->
  (live + bytes live_width <= saved \/ saved + bytes saved_width <= live)%nat ->
  load saved saved_width (write live live_width next memory) = Some snapshot.
Proof.
  intros memory saved saved_width snapshot live live_width next found disjoint.
  pose proof (load_requires_exact_cell _ _ _ _ found) as [_ [place width_eq]].
  assert (saved <> live) as separate.
  { intros same. subst live. destruct live_width, saved_width; simpl in disjoint; lia. }
  unfold load, write. simpl. apply Nat.eqb_neq in separate. rewrite separate. simpl.
  apply find_after_filter; [exact found |].
  unfold outside. rewrite place, width_eq. apply orb_true_iff.
  destruct disjoint as [before | after]; [left | right]; now apply Nat.leb_le.
Qed.

Theorem public_mutating_function_composes_modularly :
  forall (pre : scalar -> Prop) (post : scalar -> Prop)
    (run : scalar -> state -> scalar -> Prop) argument initial,
  pre argument ->
  (forall v, pre v -> exists result, run v initial result /\ post result /\ finite result) ->
  exists result, run argument initial result /\ post result /\ finite result.
Proof. intros pre post run argument initial permitted verified. now apply verified. Qed.
