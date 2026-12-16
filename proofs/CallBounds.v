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

(* A single event is supplied by the execution relation. No assumption
   relates different executions. Slots are abstract aligned words. The
   byte-level ABI, field codecs and simulation of the body are premises. *)
Section SingleReturn.
Variables Value Word : Type.
Variable fields : Value -> list Word.
Variable capacity base : nat.
Hypothesis fits : forall v, length (fields v) <= capacity.
Definition memory := nat -> option Word.
Definition publish (before : memory) (v : Value) : memory :=
  fun i => if ((base <=? i) && (i <? base + capacity))%bool
           then nth_error (fields v) (i - base) else before i.
Definition complete (before : memory) (event : option Value) :=
  option_map (publish before) event.

Lemma initialized_together : forall before v j w,
  nth_error (fields v) j = Some w ->
  publish before v (base+j) = Some w.
Proof.
  intros before v j w H. specialize (fits v) as F.
  assert (j < length (fields v)).
  { apply nth_error_Some. rewrite H. discriminate. }
  unfold publish.
  assert (A : (base <=? base+j) = true) by (apply Nat.leb_le; lia).
  assert (B : (base+j <? base+capacity) = true) by (apply Nat.ltb_lt; lia).
  rewrite A, B. simpl. replace (base+j-base) with j by lia. exact H.
Qed.
Lemma confined : forall before v i,
  i < base \/ base + capacity <= i -> publish before v i = before i.
Proof.
  intros before v i H. unfold publish.
  destruct ((base <=? i) && (i <? base + capacity))%bool eqn:E; auto.
  apply Bool.andb_true_iff in E. destruct E as [A B].
  apply Nat.leb_le in A. apply Nat.ltb_lt in B. lia.
Qed.

(* A caller snapshots into a disjoint live cell. Reusing the transient
   window destroys its old contents but cannot change that snapshot. *)
Lemma survives_reuse : forall before first later j dst w,
  nth_error (fields first) j = Some w ->
  base + capacity <= dst ->
  let saved := fun i => if Nat.eqb i dst then publish before first (base+j)
                        else before i in
  publish saved later dst = Some w.
Proof.
  intros before first later j dst w H D saved.
  rewrite confined by lia. unfold saved. rewrite Nat.eqb_refl.
  now apply initialized_together.
Qed.
Lemma zero_completion : forall before v,
  capacity = 0 -> complete before (Some v) = Some (publish before v) /\
  (forall i, publish before v i = before i) /\ complete before None = None.
Proof. intros. split; [reflexivity|]. split; [intro; apply confined; lia|reflexivity]. Qed.
Lemma completion_requires_return : forall before event after,
  complete before event = Some after ->
  exists v, event = Some v /\ after = publish before v.
Proof.
  intros before [v|] after H; simpl in H; try discriminate.
  inversion H. exists v. auto.
Qed.
(* Logical invocation indices describe lifetime in the trace. There is
   no runtime generation counter. A read is allowed only in the segment
   following its own completion, before another call or control transfer. *)
Definition observe (before : memory) (event : option Value)
    (issued current j : nat) : option Word :=
  if ((issued =? current) && (j <? capacity))%bool
  then match complete before event with
       | Some cells => cells (base + j)
       | None => None
       end
  else None.
Lemma read_requires_live_completion : forall before event issued current j w,
  observe before event issued current j = Some w ->
  issued = current /\ j < capacity /\
  exists v, event = Some v /\ nth_error (fields v) j = Some w.
Proof.
  intros before event issued current j w H. unfold observe in H.
  destruct ((issued =? current) && (j <? capacity))%bool eqn:E; try discriminate.
  apply Bool.andb_true_iff in E. destruct E as [I J].
  apply Nat.eqb_eq in I. apply Nat.ltb_lt in J.
  split; [exact I|]. split; [exact J|].
  destruct event as [v|]; try discriminate.
  exists v. split; [reflexivity|]. simpl in H. unfold publish in H.
  assert (A : (base <=? base+j) = true) by (apply Nat.leb_le; lia).
  assert (B : (base+j <? base+capacity) = true) by (apply Nat.ltb_lt; lia).
  rewrite A, B in H. simpl in H. replace (base+j-base) with j in H by lia. exact H.
Qed.
End SingleReturn.
