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

(* Mathematical versions share immutable values. No storage layout or
   extraction of assignments from source is assumed here. *)
Section Updates.
Variable A : Type.
Variable P : A -> Prop.

Fixpoint replace_at (xs : list A) (p : nat) (v : A) :=
  match xs, p with
  | [], _ => []
  | _ :: tail, O => v :: tail
  | x :: tail, S k => x :: replace_at tail k v
  end.

Definition update (xs : list A) (i : Z) (v : A) :=
  if admits (length xs) i i then Some (replace_at xs (Z.to_nat i) v) else None.

Lemma update_domain : forall xs i v,
  (exists ys, update xs i v = Some ys) <-> 0 <= i < Z.of_nat (length xs).
Proof.
  intros. unfold update, admits.
  destruct (0 <=? i) eqn:L, (i <? Z.of_nat (length xs)) eqn:H;
    simpl; try apply Z.leb_le in L; try apply Z.leb_gt in L;
    try apply Z.ltb_lt in H; try apply Z.ltb_ge in H.
  - split; [intros; lia|intros; eexists; reflexivity].
  - split; [intros [ys E]; discriminate|lia].
  - split; [intros [ys E]; discriminate|lia].
  - split; [intros [ys E]; discriminate|lia].
Qed.

Lemma invalid_update : forall xs i v,
  i < 0 \/ Z.of_nat (length xs) <= i -> update xs i v = None.
Proof.
  intros xs i v H. destruct (update xs i v) as [ys|] eqn:E; auto.
  assert (K : 0 <= i < Z.of_nat (length xs)).
  { apply (proj1 (update_domain xs i v)). now exists ys. } lia.
Qed.

Lemma empty_update : forall i v, update [] i v = None.
Proof. intros. apply invalid_update. simpl. lia. Qed.

Lemma replace_length : forall xs p v, length (replace_at xs p v) = length xs.
Proof.
  induction xs; intros [|p] v; simpl; auto.
Qed.

Lemma replace_predicate : forall xs p v, Forall P xs -> P v ->
  Forall P (replace_at xs p v).
Proof.
  intros xs p v F H. revert p. induction F; intros [|p]; simpl; constructor; auto.
Qed.

Lemma update_preserves : forall xs i v ys,
  Forall P xs -> P v -> update xs i v = Some ys ->
  length ys = length xs /\ Forall P ys.
Proof.
  intros xs i v ys F H E. unfold update in E.
  destruct (admits (length xs) i i); inversion E; subst.
  split; [apply replace_length|now apply replace_predicate].
Qed.

Lemma at_position : forall xs p v, (p < length xs)%nat ->
  nth_error (replace_at xs p v) p = Some v.
Proof.
  induction xs; intros [|p] v H; simpl in *; try lia; try reflexivity.
  apply IHxs. lia.
Qed.

Lemma off_position : forall xs p q v, p <> q ->
  nth_error (replace_at xs p v) q = nth_error xs q.
Proof.
  induction xs; intros [|p] [|q] v H; simpl; try reflexivity; try congruence.
  apply IHxs. congruence.
Qed.

Lemma read_update : forall xs i v ys j, update xs i v = Some ys ->
  read_at A ys j = if Z.eq_dec j i then Some v else read_at A xs j.
Proof.
  intros xs i v ys j E.
  assert (B : 0 <= i < Z.of_nat (length xs)).
  { apply (proj1 (update_domain xs i v)). now exists ys. }
  unfold update in E. destruct (admits (length xs) i i); inversion E; subst.
  unfold read_at. destruct (Z.eq_dec j i) as [->|N].
  - destruct (i <? 0) eqn:L; [apply Z.ltb_lt in L; lia|].
    apply at_position. lia.
  - destruct (j <? 0) eqn:L; auto. apply Z.ltb_ge in L.
    apply off_position. lia.
Qed.

Lemma latest : forall xs i v ys j w zs k,
  update xs i v = Some ys -> update ys j w = Some zs -> i = j -> k = i ->
  read_at A zs k = Some w /\ read_at A ys k = Some v.
Proof.
  intros xs i v ys j w zs k E F H K. subst j k.
  rewrite (read_update _ _ _ _ i F), (read_update _ _ _ _ i E).
  destruct (Z.eq_dec i i); [auto|contradiction].
Qed.

Lemma independent_updates : forall xs i v ys j w zs k,
  update xs i v = Some ys -> update ys j w = Some zs -> i <> j -> k = i ->
  read_at A zs k = Some v /\ read_at A zs j = Some w.
Proof.
  intros xs i v ys j w zs k E F N K. subst k.
  rewrite (read_update _ _ _ _ i F), (read_update _ _ _ _ j F).
  destruct (Z.eq_dec i j); [contradiction|].
  rewrite (read_update _ _ _ _ i E).
  destruct (Z.eq_dec i i), (Z.eq_dec j j); auto; congruence.
Qed.

Definition commit (xs : list A) (i : Z) (v : A) :=
  option_map (fun ys => (xs, ys)) (update xs i v).

Lemma captured_value : forall xs i v old current,
  commit xs i v = Some (old, current) ->
  old = xs /\ read_at A current i = Some v.
Proof.
  intros xs i v old current H. unfold commit in H.
  destruct (update xs i v) as [ys|] eqn:E; inversion H; subst.
  split; auto. rewrite (read_update _ _ _ _ i E).
  destruct (Z.eq_dec i i); auto; congruence.
Qed.

(* Select a whole frame, including the index, on one continuing edge. *)
Definition observe (frame : option (list A * Z)) :=
  match frame with Some (xs,i) => read_at A xs i | None => None end.

Lemma joined_read : forall (flag : bool) xs i v ys zs j w ts,
  update xs i v = Some ys -> update zs j w = Some ts ->
  observe (if flag then Some (ys,i) else Some (ts,j)) =
  Some (if flag then v else w).
Proof.
  intros flag xs i v ys zs j w ts E F. destruct flag; unfold observe.
  - rewrite (read_update _ _ _ _ i E). destruct (Z.eq_dec i i); congruence.
  - rewrite (read_update _ _ _ _ j F). destruct (Z.eq_dec j j); congruence.
Qed.
End Updates.

Section Traversal.
Variable A : Type.
Variables P Q : A -> Prop.
Variable snapshot : list A.

(* [l,h) is processed; all other positions still observe the entry value. *)
Definition swept (l h : Z) (xs : list A) :=
  length xs = length snapshot /\ Forall P xs /\
  (forall j, l <= j < h -> exists x, read_at A xs j = Some x /\ Q x) /\
  (forall j, j < l \/ h <= j -> read_at A xs j = read_at A snapshot j).

Lemma sweep_entry : forall k, Forall P snapshot -> swept k k snapshot.
Proof. unfold swept. intros. repeat split; auto. intros. lia. Qed.

Lemma sweep_step : forall l h i xs v,
  swept l h xs -> l <= h -> (i = h \/ i = l - 1) ->
  0 <= i < Z.of_nat (length snapshot) -> P v -> Q v ->
  exists old ys, commit A xs i v = Some (old,ys) /\ old = xs /\
    swept (Z.min l i) (Z.max h (i+1)) ys.
Proof.
  intros l h i xs v [L [F [inside outside]]] B side valid pv qv.
  rewrite <- L in valid.
  destruct (proj2 (update_domain A xs i v) valid) as [ys E].
  destruct (update_preserves A P xs i v ys F pv E) as [len pred].
  exists xs, ys. unfold commit. rewrite E. split; [reflexivity|].
  split; [reflexivity|]. unfold swept. split; [congruence|].
  split; [exact pred|]. split; intros j H;
    rewrite (read_update A xs i v ys j E); destruct (Z.eq_dec j i).
  - exists v. auto.
  - apply inside. lia.
  - lia.
  - apply outside. lia.
Qed.

Inductive visits : nat -> Z -> Z -> list A -> Prop :=
| begin_at : forall k, Forall P snapshot -> visits 0 k k snapshot
| extend : forall n l h xs i v ys,
    visits n l h xs -> (i = h \/ i = l - 1) ->
    P v -> Q v -> update A xs i v = Some ys ->
    visits (S n) (Z.min l i) (Z.max h (i+1)) ys.

Theorem every_prefix : forall n l h xs, visits n l h xs ->
  l <= h /\ swept l h xs.
Proof.
  intros n l h xs run. induction run as [k F|n l h xs i v ys run IH side pv qv E].
  - split; [lia|now apply sweep_entry].
  - destruct IH as [B S]. assert (V : 0 <= i < Z.of_nat (length snapshot)).
    { rewrite <- (proj1 S). apply (proj1 (update_domain A xs i v)). now exists ys. }
    destruct (sweep_step l h i xs v S B side V pv qv) as [old [zs [C [_ K]]]].
    unfold commit in C. rewrite E in C. inversion C; subst. split; [lia|assumption].
Qed.

Theorem read_after_visits : forall n l h xs j, visits n l h xs ->
  0 <= j < Z.of_nat (length snapshot) ->
  exists v, read_at A xs j = Some v /\ P v.
Proof.
  intros n l h xs j run bound.
  destruct (every_prefix _ _ _ _ run) as [_ [L [F _]]].
  apply (proj1 (symbolic A P xs _ xs j (complete A P xs F))). now rewrite L.
Qed.
(* At normal exhaustion the unit-step frontier is the validated count.
   A break only gives the prefix up to the current frontier. *)
Theorem bounded_prefix : forall n count i xs,
  visits n 0 i xs -> i <= count <= Z.of_nat (length snapshot) ->
  swept 0 i xs /\
  (i < count -> 0 <= i < Z.of_nat (length snapshot) /\ i + 1 <= count) /\
  (~ i < count -> swept 0 count xs).
Proof.
  intros n count i xs run cap.
  destruct (every_prefix _ _ _ _ run) as [B S].
  split; [exact S|]. split; [lia|].
  intros done. replace count with i by lia. exact S.
Qed.
End Traversal.

(* Visit bounds include the empty run. Negating the coordinates gives
   the descending rule. The crossing can overshoot by at most step - 1. *)
Lemma bounded_crossing : forall start low limit high step visits : Z,
  low <= limit <= high -> 0 < step -> 0 <= visits ->
  limit <= start + visits * step ->
  (visits = 0 \/ start + (visits - 1) * step < limit) ->
  Z.max low start <= start + visits * step <= Z.max start (high + step - 1) /\
  (visits = 0 <-> limit <= start) /\
  (step = 1 -> start <= limit -> start + visits * step = limit).
Proof.
  intros. pose proof (Z.le_max_l start (high + step - 1)).
  pose proof (Z.le_max_r start (high + step - 1)).
  destruct H3; repeat split; intros; try apply Z.max_lub; nia.
Qed.

Lemma joined_change : forall before after a b c d : Z,
  (a <= after - before <= b \/ c <= after - before <= d) ->
  before + Z.min a c <= after <= before + Z.max b d.
Proof. intros. lia. Qed.

Section Nested.
Variable A : Type.
Variable P : A -> Prop.
Definition shaped (n : nat) (row : list A) :=
  length row = n /\ Forall P row.

Lemma nested_read : forall n rows i j,
  Forall (shaped n) rows -> (i < length rows)%nat -> (j < n)%nat ->
  exists row x, nth_error rows i = Some row /\ nth_error row j = Some x /\ P x.
Proof.
  intros n rows i j H Hi Hj.
  apply nth_error_Some in Hi. destruct (nth_error rows i) as [r|] eqn:E; try contradiction.
  apply Forall_forall with (x:=r) in H; [|eapply nth_error_In; eauto].
  destruct H as [L H]. rewrite <- L in Hj. apply nth_error_Some in Hj.
  destruct (nth_error r j) as [x|] eqn:F; try contradiction.
  exists r,x. split; auto. split; auto.
  eapply Forall_forall; [exact H|eapply nth_error_In; eauto].
Qed.

Lemma nested_store : forall n rows i row j v,
  Forall (shaped n) rows -> nth_error rows i = Some row -> (j < n)%nat -> P v ->
  let next := replace_at (list A) rows i (replace_at A row j v) in
  Forall (shaped n) next /\ length next = length rows /\
  nth_error next i = Some (replace_at A row j v) /\
  nth_error (replace_at A row j v) j = Some v /\
  (forall k, i <> k -> nth_error next k = nth_error rows k) /\
  (forall k, j <> k -> nth_error (replace_at A row j v) k = nth_error row k) /\
  nth_error rows i = Some row.
Proof.
  intros n rows i row j v H E J V next.
  assert (S : shaped n row) by (eapply Forall_forall; [exact H|eapply nth_error_In; eauto]).
  destruct S as [L S]. unfold next.
  split.
  - apply replace_predicate; auto. split; [rewrite replace_length; auto|apply replace_predicate; auto].
  - split; [apply replace_length|]. split.
    + apply at_position. apply nth_error_Some. rewrite E. discriminate.
    + split; [apply at_position; rewrite L; auto|].
      split; [intros; apply off_position; auto|].
      split; [intros; apply off_position; auto|auto].
Qed.

Lemma combined_contract : forall (Q : A -> Prop) xs,
  Forall P xs -> Forall Q xs -> Forall (fun x => P x /\ Q x) xs.
Proof. intros Q xs H G. rewrite Forall_forall in *. auto. Qed.
End Nested.

(* Shape is independent of stored cardinality. Each descent needs its
   own coordinate; an empty dimension has no successful descent. *)
Section RecursiveShape.
Variable A : Type.
Variable P : A -> Prop.
Inductive tree := leaf (x : A) | level (children : list tree).

Fixpoint conforms (ns : list nat) (t : tree) : Prop :=
  match ns, t with
  | [], leaf x => P x
  | n :: rest, level xs => length xs = n /\ Forall (conforms rest) xs
  | _, _ => False
  end.

Fixpoint descend (indices : list nat) (t : tree) : option A :=
  match indices, t with
  | [], leaf x => Some x
  | i :: rest, level xs =>
      match nth_error xs i with
      | Some y => descend rest y
      | None => None
      end
  | _, _ => None
  end.

Theorem coordinate_safety : forall ns indices t,
  conforms ns t -> Forall2 Nat.lt indices ns ->
  exists x, descend indices t = Some x /\ P x.
Proof.
  intros ns indices t H B. revert t H.
  induction B as [|i n is ns Hi B IH]; intros [x|xs] H; simpl in *; try contradiction.
  - exists x. auto.
  - destruct H as [L All]. rewrite <- L in Hi. apply nth_error_Some in Hi.
    destruct (nth_error xs i) as [child|] eqn:E; try contradiction.
    apply IH. eapply Forall_forall; [exact All|eapply nth_error_In; eauto].
Qed.
End RecursiveShape.
