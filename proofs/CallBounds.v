(* Abstract call scheduling for one entry invocation. Each step consumes
   one pending invocation and schedules its immediate children. *)
From Coq Require Import List Arith Lia.
Import ListNotations.

Section Calls.
Variable function_id : Type.
Variable bound rank : function_id -> nat.
Variable children : function_id -> list function_id -> Prop.

Definition pending_cost (queue : list function_id) :=
  fold_right (fun f n => bound f + n) 0 queue.

(* Interface to the source checker. Both arms are included in its budget;
   the scheduled children of a concrete invocation are a subset of sites. *)
Hypothesis charged : forall f cs, children f cs ->
  S (pending_cost cs) <= bound f.
Hypothesis deeper : forall f cs g, children f cs -> In g cs -> rank f < rank g.
Hypothesis ranks : forall f, 1 <= rank f <= 64.

Lemma pending_append : forall xs ys,
  pending_cost (xs ++ ys) = pending_cost xs + pending_cost ys.
Proof. induction xs; intros; simpl; [reflexivity | rewrite IHxs; lia]. Qed.

Inductive steps : list function_id -> nat -> list function_id -> Prop :=
| stop q : steps q 0 q
| invoke f cs q n rest : children f cs -> steps (cs ++ q) n rest ->
    steps (f :: q) (S n) rest.

Theorem bounded_prefix : forall q n rest, steps q n rest ->
  n + pending_cost rest <= pending_cost q.
Proof.
  intros q n rest run. induction run as [q | f cs q n rest allowed run IH].
  - lia.
  - pose proof (charged f cs allowed). rewrite pending_append in IH. simpl. lia.
Qed.

Corollary bounded_entry : forall f n rest, steps [f] n rest -> n <= bound f.
Proof. intros f n rest run. pose proof (bounded_prefix _ _ _ run). simpl in *. lia. Qed.

Inductive frames : function_id -> nat -> Prop :=
| frame f : frames f 1
| nested f cs g n : children f cs -> In g cs -> frames g n -> frames f (S n).

Lemma rank_bounds_frames : forall f n, frames f n -> rank f + n <= 65.
Proof.
  intros f n stack. induction stack as [f | f cs g n allowed member stack IH].
  - pose proof (ranks f). lia.
  - pose proof (deeper f cs g allowed member). lia.
Qed.

Theorem at_most_64_frames : forall f n, frames f n -> n <= 64.
Proof. intros f n stack. pose proof (rank_bounds_frames _ _ stack). pose proof (ranks f). lia. Qed.
End Calls.

(* A local call stays in its module. An imported call must name an exported
   target reached by a direct import of the calling module. *)
Section Visibility.
Variable imports : nat -> list nat.

Definition visible_call (caller target : nat) (qualified exported : bool) : bool :=
  if qualified then exported && existsb (Nat.eqb target) (imports caller)
  else Nat.eqb caller target.

Theorem qualified_call_requires_export_and_import :
  forall caller target exported,
  visible_call caller target true exported = true <->
  exported = true /\ In target (imports caller).
Proof.
  intros caller target exported.
  unfold visible_call.
  rewrite Bool.andb_true_iff, existsb_exists.
  split.
  - intros [is_exported [m [present equal]]].
    apply Nat.eqb_eq in equal. subst m. auto.
  - intros [is_exported present].
    split; [exact is_exported|].
    exists target. split; [exact present|apply Nat.eqb_refl].
Qed.

Theorem local_call_stays_in_module : forall caller target exported,
  visible_call caller target false exported = true <-> caller = target.
Proof. intros. apply Nat.eqb_eq. Qed.
End Visibility.

(* The layout law is required only for valid returning values. Absence
   of a result introduces no termination or initialized-word premise. *)
Section ReturnInterface.
Variables Argument Value Word : Type.
Variable requires : Argument -> Prop.
Variable ensures : Argument -> Value -> Prop.
Variable pack : Value -> Word.
Variable unpack : Word -> Value.
Hypothesis codec : forall a v, requires a -> ensures a v -> unpack (pack v) = v.
Variable result : Argument -> option Value.
Hypothesis exits : forall a v, requires a -> result a = Some v -> ensures a v.
Theorem checked_interface : forall a, requires a ->
  option_map unpack (option_map pack (result a)) = result a.
Proof.
  intros a H. destruct (result a) as [v|] eqn:E; simpl; auto.
  f_equal. eapply codec; eauto.
Qed.
End ReturnInterface.

(* A pure deterministic body, on one captured argument. None denotes
   an execution without a returning edge. Each coordinate implementation
   must simulate the same body, including its non-returning paths. *)
Section ProjectedCalls.
Variables Input Product Field Path : Type.
Variable evaluate : Input -> option Product.
Variable project : Path -> Product -> Field.
Variable native : Input -> Path -> option Field.
Hypothesis projection_correct : forall a p,
  native a p = option_map (project p) (evaluate a).
Fixpoint collect_fields (a : Input) (ps : list Path) : option (list Field) :=
  match ps with
  | [] => Some []
  | p :: tail =>
    match native a p with
    | None => None
    | Some v => option_map (cons v) (collect_fields a tail)
    end
  end.
Lemma returning_product : forall a ps v, evaluate a = Some v ->
  collect_fields a ps = Some (map (fun p => project p v) ps).
Proof.
  intros a ps v E. induction ps as [|p tail IH]; simpl; auto.
  rewrite projection_correct, E, IH. reflexivity.
Qed.
Lemma no_fabricated_product : forall a p tail, evaluate a = None ->
  collect_fields a (p :: tail) = None.
Proof. intros a p tail E. simpl. rewrite projection_correct, E. reflexivity. Qed.
End ProjectedCalls.
