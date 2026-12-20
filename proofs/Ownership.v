(* A single resolved ownership slot. Scoped calls release only the loans
   they created. Parameter transfer and branch frames are outside this model. *)
From Coq Require Import Bool Arith.

Inductive slot :=
| dead
| available
| shared (others : nat)
| exclusive.

Definition move (s : slot) : option slot :=
  match s with available => Some dead | _ => None end.

Definition borrow_shared (s : slot) : option slot :=
  match s with
  | available => Some (shared 0)
  | shared n => Some (shared (S n))
  | _ => None
  end.

Definition borrow_exclusive (writable : bool) (s : slot) : option slot :=
  match s with available => if writable then Some exclusive else None | _ => None end.

Definition end_shared (s : slot) : option slot :=
  match s with
  | shared 0 => Some available
  | shared (S n) => Some (shared n)
  | _ => None
  end.

Definition end_exclusive (s : slot) : option slot :=
  match s with exclusive => Some available | _ => None end.

Theorem successful_move_consumes_available : forall s next,
  move s = Some next -> s = available /\ next = dead.
Proof. destruct s; simpl; intros next accepted; inversion accepted; auto. Qed.

Theorem last_shared_loan_restores_exact_slot : forall s loaned,
  borrow_shared s = Some loaned -> end_shared loaned = Some s.
Proof. destruct s; simpl; intros loaned accepted; inversion accepted; reflexivity. Qed.

Theorem exclusive_loan_requires_writable_available : forall writable s loaned,
  borrow_exclusive writable s = Some loaned ->
  writable = true /\ s = available /\ end_exclusive loaned = Some s.
Proof.
  destruct writable, s; simpl; intros loaned accepted; inversion accepted; auto.
Qed.

Theorem active_loans_prevent_consumption :
  (forall n, move (shared n) = None) /\ move exclusive = None.
Proof. split; reflexivity. Qed.

Inductive authority := file_read | other.

Definition may_open (disk : bool) (permit : authority) : bool :=
  disk && match permit with file_read => true | other => false end.

Theorem opening_requires_effect_and_authority : forall disk permit,
  may_open disk permit = true -> disk = true /\ permit = file_read.
Proof. destruct disk, permit; simpl; intros accepted; try discriminate; auto. Qed.

(* At internal outcome boundaries each identity is counted across all
   active paths. Renaming storage may only permute this inventory. *)
From Coq Require Import List Sorting.Permutation.
Theorem outcome_transfer : forall (before after : list nat),
  NoDup before -> Permutation before after ->
  NoDup after /\ (forall id, In id before <-> In id after).
Proof.
  intros a b unique transfer. split.
  - eapply Permutation_NoDup; eauto.
  - intro id. split; intro H.
    + eapply Permutation_in; eauto.
    + apply Permutation_sym in transfer. eapply Permutation_in; eauto.
Qed.

Theorem joined_outcome_transfer : forall (before yes no : list nat) (test : bool),
  NoDup before -> Permutation before yes -> Permutation before no ->
  let after := if test then yes else no in
  NoDup after /\ (forall id, In id before <-> In id after).
Proof.
  intros before yes no test unique y n. destruct test; simpl;
    apply (outcome_transfer before); assumption.
Qed.

(* An exclusive reborrow is scoped. A nested move cannot consume the
   original slot, and only its release restores a movable owner. *)
Theorem scoped_exclusive_transfer : forall writable s held,
  borrow_exclusive writable s = Some held ->
  move held = None /\
  exists restored, end_exclusive held = Some restored /\ move restored = Some dead.
Proof.
  destruct writable, s; simpl; intros held H; inversion H; subst.
  split; [reflexivity | exists available; split; reflexivity].
Qed.

(* A frame consists of live bindings followed by unfinished operands.
   The evaluator supplies their exact inventories in source order. *)
Section Expressions.
Definition frame (live temporaries : list nat) := live ++ temporaries.

Inductive expression_step : list nat -> list nat -> Prop :=
| observe_place : forall live temps,
    expression_step (frame live temps) (frame live temps)
| take_owner : forall owner live temps,
    expression_step (frame (owner ++ live) temps) (frame live (owner ++ temps))
| complete_call : forall live args result temps,
    Permutation args result ->
    expression_step (frame live (args ++ temps)) (frame live (result ++ temps))
| project_temporary : forall live selected discarded temps,
    discarded = nil ->
    expression_step (frame live ((selected ++ discarded) ++ temps))
                    (frame live (selected ++ temps)).

Lemma expression_inventory : forall before after,
  expression_step before after -> Permutation before after.
Proof.
  intros before after step. destruct step; unfold frame.
  - reflexivity.
  - rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - apply Permutation_app_head. apply Permutation_app_tail. assumption.
  - subst. rewrite app_nil_r. reflexivity.
Qed.

Theorem ordered_expression_transfer : forall before middle after,
  NoDup before -> expression_step before middle -> expression_step middle after ->
  NoDup middle /\ NoDup after /\ (forall id, In id before <-> In id after).
Proof.
  intros before middle after unique first second.
  apply expression_inventory in first. apply expression_inventory in second.
  split.
  - eapply Permutation_NoDup; eauto.
  - apply outcome_transfer; auto. eapply Permutation_trans; eauto.
Qed.

(* The converse for projection also covers observing a temporary when
   the selected inventory is empty. *)
Theorem projection_cannot_discard : forall live selected discarded temps,
  Permutation (frame live ((selected ++ discarded) ++ temps))
              (frame live (selected ++ temps)) -> discarded = nil.
Proof.
  intros live selected discarded temps H.
  unfold frame in H.
  apply Permutation_app_inv_l in H.
  apply Permutation_app_inv_r in H.
  assert (P : Permutation (selected ++ discarded) (selected ++ nil)).
  { rewrite app_nil_r. exact H. }
  apply Permutation_app_inv_l in P.
  apply Permutation_nil. symmetry. exact P.
Qed.
End Expressions.
