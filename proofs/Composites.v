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

Theorem selected_contract : forall d xs i v,
  Forall (valid d) xs -> nth_error xs i = Some v ->
  nominal v = d /\ contract v.
Proof.
  intros d xs i v All E.
  apply Forall_forall with (x:=v) in All; [|eapply nth_error_In; eauto].
  destruct All as [N [C _]]. auto.
Qed.

Theorem replacement_boundary : forall d old tag fields args,
  valid d old -> schema d tag = Some fields ->
  Forall2 (fun (p : A -> Prop) a => p a) fields args ->
  (replace d old (make d tag args) <-> contract (make d tag args)).
Proof.
  intros. split.
  - intros [_ [_ [C _]]]. exact C.
  - intro C. split; [assumption|eapply constructed; eauto].
Qed.

Theorem complete_exclusion : forall d v (domain : list nat) remaining,
  valid d v ->
  (forall tag fs, schema d tag = Some fs ->
     exists k, tag = Some k /\ In k domain) ->
  (forall k, In k domain -> k <> remaining -> test v k = false) ->
  active v = Some remaining.
Proof.
  intros d v domain remaining [_ [_ [fields [E _]]]] H excluded.
  destruct (H _ _ E) as [k [K I]].
  destruct (Nat.eq_dec k remaining) as [->|N]; auto.
  specialize (excluded k I N). apply positive in K. congruence.
Qed.

Theorem boundary_join : forall d a b (flag : bool),
  valid d a -> valid d b -> contract (if flag then a else b).
Proof. intros d a b [] [_ [A1 _]] [_ [B1 _]]; assumption. Qed.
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

(* A trace ends at the actual transfer point. The empty trace includes a
   false initial guard; a final write may precede a break or return. *)
Section BundleTrace.
Variable d : nat.
Variable kept : nat -> Prop.
Variable invoke : value -> value -> Prop.
Hypothesis result_contract : forall input output,
  valid d input -> invoke input output -> valid d output.

Inductive transfer : value -> value -> Prop :=
| rebuild : forall old fields args,
    schema d None = Some fields ->
    Forall2 (fun (p : A -> Prop) a => p a) fields args ->
    contract (make d None args) ->
    transfer old (make d None args)
| call_result : forall old result, invoke old result -> transfer old result.

Inductive trace : value -> value -> Prop :=
| stop : forall v, trace v v
| advance : forall old next final,
    transfer old next ->
    (forall i, kept i -> nth_error (payload old) i = nth_error (payload next) i) ->
    trace next final -> trace old final.

Theorem bundle_exit : forall initial final, trace initial final ->
  valid d initial -> valid d final /\
  forall i, kept i -> nth_error (payload initial) i = nth_error (payload final) i.
Proof.
  intros initial final H. induction H as [v|old next final T K R IH]; intro V.
  - split; auto.
  - assert (N : valid d next).
    { destruct T; [eapply constructed | eapply result_contract]; eauto. }
    destruct (IH N) as [F E]. split; auto.
    intros i P. rewrite (K i P). apply E; assumption.
Qed.
End BundleTrace.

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

(* A mixed-radix pair. Iterating this lemma with the quotient as
   the next word recovers all digits. Bounds and signed offsets must
   be proved separately before a mathematical word fits a register. *)
From Coq Require Import Lia.
Definition pack_digit (radix digit rest : nat) := digit + rest * radix.
Theorem checked_projection : forall radix digit rest,
  digit < radix ->
  pack_digit radix digit rest mod radix = digit /\
  pack_digit radix digit rest / radix = rest.
Proof.
  intros r d q H. unfold pack_digit.
  rewrite Nat.mod_add by lia. rewrite Nat.mod_small by lia.
  rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. auto.
Qed.

(* Paths here are already resolved declaration identities. The premise
   on the witness must hold for EACH path, including discriminators. *)
Section Correspondence.
Variables Path Cell Scalar : Type.
Variable layout : Path -> Cell.
Definition corresponds (source : Path -> Scalar) (target : Cell -> Scalar) :=
  forall p, target (layout p) = source p.
Lemma checked_copy : forall source target (snapshot : Cell -> Scalar),
  corresponds source target ->
  (forall p, snapshot (layout p) = target (layout p)) ->
  corresponds source snapshot.
Proof. unfold corresponds. intros s t u H E p. rewrite E. apply H. Qed.
Lemma incorrect_mapping_rejected : forall source target p q,
  source p <> source q -> target (layout p) = source q ->
  ~ corresponds source target.
Proof. unfold corresponds. intros s t p q H E F. apply H. rewrite <- (F p). exact E. Qed.

Variables source_step : (Path -> Scalar) -> (Path -> Scalar).
Variables target_step : (Cell -> Scalar) -> (Cell -> Scalar).
Hypothesis checked_edge : forall s t, corresponds s t ->
  corresponds (source_step s) (target_step t).
Theorem every_finite_prefix : forall n s t, corresponds s t ->
  corresponds (Nat.iter n source_step s) (Nat.iter n target_step t).
Proof. induction n; simpl; auto. Qed.
End Correspondence.

(* A caller owns bounded, non-overlapping intervals. A checked store at
   an aligned slot initializes its first byte's abstract field value.
   The implementation must separately check encoding and all bytes. *)
Section CallerSlots.
Variable Field : Type.
Variables capacity : nat.
Variables offset width : nat -> nat.
Hypothesis bounded : forall i, offset i + width i <= capacity.
Hypothesis positive : forall i, 0 < width i.
Variable count : nat.
Hypothesis separate : forall i j, i < j -> j < count ->
  offset i + width i <= offset j \/ offset j + width j <= offset i.
Definition slot_write (frame : nat -> option Field) i (v : Field) :=
  fun k => if Nat.eq_dec k (offset i) then Some v else frame k.
Lemma initializes : forall frame i v, i < count ->
  offset i < capacity /\ slot_write frame i v (offset i) = Some v.
Proof.
  intros. split.
  - specialize (bounded i). specialize (positive i). lia.
  - unfold slot_write. destruct (Nat.eq_dec _ _); congruence.
Qed.
Lemma earlier_value_survives : forall frame i j v, i < j -> j < count ->
  slot_write frame j v (offset i) = frame (offset i).
Proof.
  intros frame i j v A B. pose proof (separate i j A B).
  pose proof (positive i). pose proof (positive j).
  unfold slot_write. destruct (Nat.eq_dec _ _); [lia|reflexivity].
Qed.
Variable callee : (nat -> option Field) -> nat -> option Field.
Hypothesis confined : forall frame k, k < capacity -> callee frame k = frame k.
Theorem live_across_call : forall frame i v, i < count ->
  callee (slot_write frame i v) (offset i) = Some v.
Proof.
  intros frame i v H. destruct (initializes frame i v H) as [A B].
  rewrite confined by assumption. exact B.
Qed.
End CallerSlots.

(* A checked instance fixes the owner, path and logical version before
   publication. The cell assignment need only be injective on live keys. *)
Section StructuralWitness.
Record coordinate := coord {
  owner : nat;
  fields : list nat;
  version : nat
}.
Variable live : coordinate -> Prop.
Variable cell : coordinate -> nat.
Hypothesis distinct : forall p q, live p -> live q -> cell p = cell q -> p = q.
Variable V : Type.
Variable source : coordinate -> V.
Variable snapshot : nat -> V.
Hypothesis captured : forall p, live p -> snapshot (cell p) = source p.

Definition publishes (paths : list coordinate) (slots : list nat) :=
  Forall2 (fun p i => live p /\ cell p = i) paths slots.

Theorem publication_in_order : forall paths slots,
  publishes paths slots -> map snapshot slots = map source paths.
Proof.
  intros paths slots H. induction H as [|p i ps is [L E] H IH].
  - reflexivity.
  - simpl. rewrite <- E, captured by assumption. rewrite IH. reflexivity.
Qed.

Theorem publication_identity : forall paths slots,
  publishes paths slots -> forall other, publishes other slots -> paths = other.
Proof.
  intros paths slots H. induction H as [|p i ps is [L E] H IH].
  - intros other K. inversion K. reflexivity.
  - intros other K. inversion K as [|q j qs js F R]; subst.
    destruct F as [M A]. f_equal.
    + eapply distinct; eauto.
    + apply IH. exact R.
Qed.

(* Each consumed structural operation must simulate one source transition.
   The checker must independently establish this premise for its rules. *)
Variables Op S T : Type.
Variable relates : S -> T -> Prop.
Variable step : S -> Op -> S.
Variable replay : T -> Op -> T.
Variable admissible : Op -> Prop.
Hypothesis checked : forall op s t, admissible op -> relates s t ->
  relates (step s op) (replay t op).
Theorem ordered_operations : forall ops, Forall admissible ops ->
  forall s t, relates s t -> relates (fold_left step ops s) (fold_left replay ops t).
Proof.
  intros ops H. induction H; intros; simpl; auto.
Qed.
End StructuralWitness.

(* A key denotes a sum of signed coefficients times immutable monomial
   values. Origin resolution and checked machine arithmetic remain separate. *)
From Coq Require Import ZArith.
Section GuardBounds.
Local Open Scope Z_scope.
Definition evaluate_key (rho : nat -> Z) (terms : list (nat * Z)) :=
  fold_right (fun t z => snd t * rho (fst t) + z) 0 terms.

Lemma key_substitution : forall terms rho sigma,
  (forall i k, In (i,k) terms -> rho i = sigma i) ->
  evaluate_key rho terms = evaluate_key sigma terms.
Proof.
  induction terms as [|[i k] rest IH]; intros rho sigma H; simpl; auto.
  rewrite (H i k (or_introl eq_refl)), (IH rho sigma); auto.
  intros j c Hj. apply (H j c). right. exact Hj.
Qed.

Lemma key_subtraction : forall rho a b,
  evaluate_key rho (a ++ map (fun t => (fst t, - snd t)) b) =
  evaluate_key rho a - evaluate_key rho b.
Proof.
  intros rho a b. induction a as [|[i k] a IH].
  - induction b as [|[j c] b IH]; simpl in *; lia.
  - simpl in *. lia.
Qed.

Lemma combine_coefficients : forall (x a b z : Z),
  a*x + (b*x + z) = (a+b)*x + z.
Proof. intros. ring. Qed.

Lemma normalized_comparison : forall (lhs rhs key constant : Z) (strict : bool),
  lhs - rhs = key + constant ->
  ((if strict then lhs < rhs else lhs <= rhs) <->
   key <= -constant - (if strict then 1 else 0)).
Proof. intros lhs rhs key constant [] H; simpl; lia. Qed.

Lemma continuing_bound : forall (a b x y limit : Z) (arm : bool),
  x <= a -> y <= b -> Z.max a b <= limit ->
  (if arm then x else y) <= limit.
Proof. intros a b x y limit [] Hx Hy H; lia. Qed.

Lemma checked_extent : forall offset size capacity : nat,
  (offset <= capacity)%nat ->
  ((size <= capacity - offset)%nat <-> (offset + size <= capacity)%nat).
Proof. intros. lia. Qed.
End GuardBounds.

