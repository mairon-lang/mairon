(* Abstract first-order type trees. A parameter is indexed by the
   declaration which binds it and its position, independent of spelling. *)
From Coq Require Import List Arith.
Import ListNotations.

Definition parameter := (nat * nat)%type.
Inductive ty : Type :=
| param (p : parameter)
| nominal (declaration : nat)
| apply_arg (constructor argument : ty).

Fixpoint subst (s : parameter -> ty) (t : ty) : ty :=
  match t with
  | param p => s p
  | nominal d => nominal d
  | apply_arg c a => apply_arg (subst s c) (subst s a)
  end.

Theorem substitution_composes : forall s r t,
  subst s (subst r t) = subst (fun p => subst s (r p)) t.
Proof. intros s r t. induction t; simpl; congruence. Qed.

Theorem identity_substitution : forall t, subst param t = t.
Proof. induction t; simpl; congruence. Qed.

Definition instantiate owner (args : nat -> ty) (p : parameter) :=
  if Nat.eqb (fst p) owner then args (snd p) else param p.

Lemma local_parameter : forall d args i,
  subst (instantiate d args) (param (d,i)) = args i.
Proof. intros. cbn [subst]. unfold instantiate. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma outer_parameter : forall d args e i, e <> d ->
  subst (instantiate d args) (param (e,i)) = param (e,i).
Proof. intros. cbn [subst]. unfold instantiate. simpl. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma preserves_nominal_identity : forall s r d e a b,
  subst s (apply_arg (nominal d) a) = subst r (apply_arg (nominal e) b) ->
  d = e /\ subst s a = subst r b.
Proof. intros. simpl in H. inversion H. auto. Qed.

Definition instance_key (s : parameter -> ty) (d : nat) (args : list ty)
    (dimensions : list nat) := (d, map (subst s) args, dimensions).

Lemma ordered_instance : forall s r d e xs ys ns ms,
  instance_key s d xs ns = instance_key r e ys ms ->
  d = e /\ ns = ms /\ forall i,
    option_map (subst s) (nth_error xs i) = option_map (subst r) (nth_error ys i).
Proof.
  unfold instance_key. intros s r d e xs ys ns ms H.
  injection H as D T N. split; auto. split; auto.
  intro i. rewrite <- !nth_error_map. rewrite T. reflexivity.
Qed.

(* Requirements may relate several arguments and additional operation
   state. The proof assumes they have been collected for every call. *)
Section Contracts.
Variable state : Type.
Definition requirement := list ty -> state -> Prop.
Definition satisfies (obligations : list requirement) (args : list ty) (st : state) :=
  Forall (fun req => req args st) obligations.

Theorem inherited : forall local called args st,
  satisfies (local ++ called) args st <->
  satisfies local args st /\ satisfies called args st.
Proof. intros. apply Forall_app. Qed.

Theorem transitive_substitution : forall reqs s r args st,
  satisfies reqs (map (subst s) (map (subst r) args)) st <->
  satisfies reqs (map (subst (fun p => subst s (r p))) args) st.
Proof.
  intros. rewrite map_map.
  assert (E : map (fun t => subst s (subst r t)) args =
              map (subst (fun p => subst s (r p))) args).
  { apply map_ext. intro t. apply substitution_composes. }
  rewrite E. reflexivity.
Qed.
End Contracts.

(* The original owner and site determine the constraints. A concrete
   signature cannot supply the expected type of the call that chose it. *)
Section Correspondence.
Record constraint := anchors {
  operand : option ty;
  expected : option ty;
  default_type : option ty
}.
Definition choose (c : constraint) :=
  match operand c with
  | Some t => Some t
  | None => match expected c with
            | Some t => Some t | None => default_type c end
  end.
Variable source : nat -> nat -> nat * list constraint.
Variable instances : nat -> nat * list ty.
Hypothesis deduplicated : forall i j, instances i = instances j -> i = j.
Definition corresponds owner site target :=
  fst (source owner site) = fst (instances target) /\
  Forall2 (fun c t => choose c = Some t)
    (snd (source owner site)) (snd (instances target)).

Lemma ordered_choices : forall cs xs ys,
  Forall2 (fun c t => choose c = Some t) cs xs ->
  Forall2 (fun c t => choose c = Some t) cs ys -> xs = ys.
Proof.
  intros cs xs ys H. revert ys. induction H; intros ys K; inversion K; subst; auto.
  f_equal; [congruence|auto].
Qed.
Theorem unique_original_target : forall owner site i j,
  corresponds owner site i -> corresponds owner site j -> i = j.
Proof.
  intros o s i j [D A] [E B]. apply deduplicated.
  rewrite (surjective_pairing (instances i)), (surjective_pairing (instances j)).
  f_equal; [congruence|eapply ordered_choices; eauto].
Qed.
End Correspondence.

(* Without a declared element type, a nonempty initializer supplies its
   own identity. Each remaining element must agree after substitution. *)
Definition inferred_elements (s : parameter -> ty) (items : list ty) (element : ty) :=
  exists first rest, items = first :: rest /\ subst s first = element /\
    Forall (fun item => subst s item = element) rest.

Lemma inferred_nonempty : forall s items element,
  inferred_elements s items element -> items <> [].
Proof. intros s items element [x [xs [-> _]]]. discriminate. Qed.

Lemma inferred_coordinate : forall s items element i item,
  inferred_elements s items element -> nth_error items i = Some item ->
  subst s item = element.
Proof.
  intros s items element [|i] item [x [xs [-> [H All]]]] E; simpl in E.
  - inversion E; subst. reflexivity.
  - apply Forall_forall with (x:=item) in All; [exact All|eapply nth_error_In; eauto].
Qed.

Lemma inferred_nominal_agreement : forall s items element i j d e a b,
  inferred_elements s items element ->
  nth_error items i = Some (apply_arg (nominal d) a) ->
  nth_error items j = Some (apply_arg (nominal e) b) ->
  d = e /\ subst s a = subst s b.
Proof.
  intros s items element i j d e a b H I J.
  apply preserves_nominal_identity.
  rewrite (inferred_coordinate _ _ _ _ _ H I), (inferred_coordinate _ _ _ _ _ H J).
  reflexivity.
Qed.

Theorem aggregate_requirements : forall S local called s r args (st : S),
  satisfies S (local ++ called) (map (subst s) (map (subst r) args)) st <->
  let concrete := map (subst (fun p => subst s (r p))) args in
  satisfies S local concrete st /\ satisfies S called concrete st.
Proof. intros. rewrite transitive_substitution. apply inherited. Qed.

(* A call edge supplies an ordered argument substitution and a state
   transition. A guard may restrict when a callee obligation is needed.
   The graph, substitutions and transitions are premises of the model. *)
Section Edges.
Variable S : Type.
Definition context := (list ty * S)%type.
Definition obligation := context -> Prop.
Definition edge := context -> context.
Definition lift (enabled : context -> Prop) (next : edge)
                (r : obligation) : obligation :=
  fun c => enabled c -> r (next c).

Theorem nested_edge : forall g h f k r c,
  lift g f (lift h k r) c <->
  lift (fun x => g x /\ h (f x)) (fun x => k (f x)) r c.
Proof. unfold lift. firstorder. Qed.

Theorem inherited_coverage : forall g f local called c,
  Forall (fun r : obligation => r c) (local ++ map (lift g f) called) <->
  Forall (fun r => r c) local /\
  (g c -> Forall (fun r => r (f c)) called).
Proof.
  intros. rewrite Forall_app. apply and_iff_compat_l.
  rewrite Forall_map. repeat rewrite Forall_forall. unfold lift. firstorder.
Qed.
End Edges.

(* A key carries a module, a declaration and the complete ordered argument
   list. No property of Rust interning, parser sites or ABI layout is assumed. *)
Definition key (m d : nat) (xs : list ty) := (m, d, xs).
Theorem concrete_key_exact : forall m d xs n e ys s r,
  key m d (map (subst s) xs) = key n e (map (subst r) ys) <->
  m = n /\ d = e /\ Forall2 (fun x y => subst s x = subst r y) xs ys.
Proof.
  intros. assert (E : map (subst s) xs = map (subst r) ys <->
    Forall2 (fun x y => subst s x = subst r y) xs ys).
  { split.
    - revert ys. induction xs; intros ys H; destruct ys; simpl in H;
        try discriminate; constructor; inversion H; auto.
    - intro H. induction H; simpl; congruence. }
  rewrite <- E. unfold key. split.
  - intro H. inversion H. auto.
  - intros [-> [-> ->]]. reflexivity.
Qed.

(* Roots are requests from ordinary declarations. Edges include both
   typed calls and concrete nominal dependencies. Extracting these from
   the original program and checking the keys are implementation duties. *)
Section FiniteSpecialization.
Definition specialization := (nat * nat * list ty)%type.
Variable root : specialization -> Prop.
Variable requires : specialization -> specialization -> Prop.

Inductive requested : specialization -> Prop :=
| initial_request : forall k, root k -> requested k
| nested_request : forall k j, requested k -> requires k j -> requested j.

Variable rows : list specialization.
Hypothesis roots_present : forall k, root k -> In k rows.
Hypothesis closed_rows : forall k j, In k rows -> requires k j -> In j rows.
Hypothesis justified : forall k, In k rows -> requested k.

Theorem exact_inventory : forall k, requested k <-> In k rows.
Proof.
  intro k. split.
  - intro H. induction H.
    + apply roots_present. assumption.
    + eapply closed_rows; eassumption.
  - apply justified.
Qed.

Theorem distinct_requests_bounded : forall limit xs,
  length rows <= limit -> NoDup xs -> Forall requested xs -> length xs <= limit.
Proof.
  intros limit xs capacity unique requests.
  apply Nat.le_trans with (m := length rows); [|exact capacity].
  apply NoDup_incl_length; [exact unique|].
  intros k present. apply (proj1 (exact_inventory k)).
  rewrite Forall_forall in requests. apply requests. exact present.
Qed.

Theorem inventory_size_unique : forall other,
  NoDup rows -> NoDup other ->
  (forall k, requested k <-> In k other) -> length rows = length other.
Proof.
  intros other unique distinct exact_other.
  apply Nat.le_antisymm.
  - apply NoDup_incl_length; [exact unique|]. intros k present.
    apply (proj1 (exact_other k)). apply justified. exact present.
  - apply NoDup_incl_length; [exact distinct|]. intros k present.
    apply (proj1 (exact_inventory k)). apply (proj2 (exact_other k)). exact present.
Qed.

(* A source call fixes a semantic key. Layout equality and equal results
   play no role in selecting its row. Decoding the source and native edge
   into these indices remains an implementation obligation. *)
Theorem call_target_unique : forall k i j,
  NoDup rows ->
  nth_error rows i = Some k -> nth_error rows j = Some k -> i = j.
Proof.
  intros k i j unique first second.
  apply (proj1 (NoDup_nth_error rows) unique i j).
  - apply nth_error_Some. rewrite first. discriminate.
  - rewrite first, second. reflexivity.
Qed.
End FiniteSpecialization.

(* Each module consumes its own measured work from the previous balance. *)
Fixpoint replay_balance (available : nat) (costs : list nat) : option nat :=
  match costs with
  | [] => Some available
  | cost :: rest =>
      if cost <=? available then replay_balance (available - cost) rest else None
  end.

Theorem replay_conservation : forall costs available remaining,
  replay_balance available costs = Some remaining ->
  fold_right Nat.add 0 costs + remaining = available.
Proof.
  induction costs as [|cost rest IH]; intros available remaining checked.
  - simpl in checked. inversion checked. reflexivity.
  - simpl in checked. destruct (cost <=? available) eqn:fits; [|discriminate].
    apply Nat.leb_le in fits.
    simpl. rewrite <- Nat.add_assoc, (IH _ _ checked), Nat.add_comm.
    apply Nat.sub_add. exact fits.
Qed.

(* A storage tree contains the fields actually stored, including the
   active payload of a sum. The map from declarations to storage trees
   and the assignment of fresh obligation identities are premises. *)
Section StoredOwnership.
Variable owned : nat -> list nat.
Fixpoint inventory (inputs : parameter -> list nat) (t : ty) : list nat :=
  match t with
  | param p => inputs p
  | nominal d => owned d
  | apply_arg left_t right_t => inventory inputs left_t ++ inventory inputs right_t
  end.

Theorem inventory_under_substitution : forall inputs s t,
  inventory inputs (subst s t) =
  inventory (fun p => inventory inputs (s p)) t.
Proof. intros inputs s t. induction t; simpl; congruence. Qed.

Theorem duplicate_requires_empty_inventory : forall inputs s t,
  NoDup (inventory inputs (subst s (apply_arg t t))) ->
  inventory (fun p => inventory inputs (s p)) t = [].
Proof.
  intros inputs s t. rewrite inventory_under_substitution. simpl.
  destruct (inventory (fun p => inventory inputs (s p)) t) as [|id rest].
  - reflexivity.
  - simpl. intro H. inversion H as [|? ? absent unique]; subst.
    exfalso. apply absent. apply in_or_app. right. simpl. auto.
Qed.

Theorem nested_owner_survives : forall inputs s l r id,
  In id (inventory inputs (subst s l)) \/ In id (inventory inputs (subst s r)) ->
  In id (inventory inputs (subst s (apply_arg l r))).
Proof. intros. simpl. apply in_or_app. assumption. Qed.
End StoredOwnership.
