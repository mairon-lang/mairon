(* Abstract control-flow rules. The relations below describe individual steps,
   including steps inside a loop body. They do not model encoded instructions,
   the Rust checker, or invariant discovery. *)
From Coq Require Import Bool List ZArith Lia.
Require Import BoundedIntegers Mutation NativeValidation Ownership.

Theorem unit_has_one_value : forall a b : unit, a = b.
Proof. intros [] []; reflexivity. Qed.

Theorem joined_version_fits_storage : forall a b x y (taken : bool) rep,
  in_bounds a x -> in_bounds b y ->
  select_rep (joined a b) = Some rep ->
  let value := if taken then x else y in
  decode_rep rep (mask (rep_bits rep) value) = value.
Proof.
  intros a b x y taken rep left right representation.
  apply selected_version_representation_preserves_value with (b := joined a b).
  - exact representation.
  - now apply branch_returns_fit_joined_bounds.
Qed.

Theorem compatible_join_preserves_ownership : forall (left right : Ownership.slot) (taken : bool),
  left = right -> (if taken then left else right) = left.
Proof. intros left right [] equal; congruence. Qed.

Section Paths.
  Context {Configuration : Type}.
  Variable step : Configuration -> Configuration -> Prop.

  Inductive prefix : Configuration -> Configuration -> Prop :=
  | prefix_empty start : prefix start start
  | prefix_step start middle finish :
      step start middle -> prefix middle finish -> prefix start finish.

  Theorem safe_finite_prefix : forall (safe : Configuration -> Prop),
    (forall from to, safe from -> step from to -> safe to) ->
    forall start finish, safe start -> prefix start finish -> safe finish.
  Proof.
    intros safe preservation start finish initial execution.
    revert initial.
    induction execution as [start | start middle finish edge rest IH]; intros initial.
    - exact initial.
    - apply IH. eapply preservation; eauto.
  Qed.

  CoInductive runs_forever : Configuration -> Prop :=
  | infinite_step start next : step start next -> runs_forever next -> runs_forever start.
End Paths.

Section StructuredLoop.
  Context {State Result : Type}.

  Inductive body_step_result :=
  | inside_body (s : State)
  | body_fallthrough (s : State)
  | body_continue (s : State)
  | body_break (s : State)
  | body_return (value : Result).

  Inductive location :=
  | header (s : State)
  | body (s : State)
  | after_loop (s : State)
  | function_return (value : Result).

  Variable test : State -> bool.
  Variable body_step : State -> body_step_result -> Prop.

  Inductive loop_step : location -> location -> Prop :=
  | enter_body s : test s = true -> loop_step (header s) (body s)
  | normal_exit s : test s = false -> loop_step (header s) (after_loop s)
  | body_progress s next :
      body_step s (inside_body next) -> loop_step (body s) (body next)
  | next_iteration s next :
      body_step s (body_fallthrough next) -> loop_step (body s) (header next)
  | skip_iteration s next :
      body_step s (body_continue next) -> loop_step (body s) (header next)
  | early_loop_exit s next :
      body_step s (body_break next) -> loop_step (body s) (after_loop next)
  | early_function_exit s value :
      body_step s (body_return value) -> loop_step (body s) (function_return value).

  Variables invariant iteration_safe exit_safe : State -> Prop.
  Variable return_contract : Result -> Prop.

  Definition admissible (point : location) : Prop :=
    match point with
    | header s => invariant s
    | body s => iteration_safe s
    | after_loop s => exit_safe s
    | function_return v => return_contract v
    end.

  Hypothesis guard_true : forall s, invariant s -> test s = true -> iteration_safe s.
  Hypothesis guard_false : forall s, invariant s -> test s = false -> exit_safe s.
  Hypothesis intermediate : forall s next, iteration_safe s ->
    body_step s (inside_body next) -> iteration_safe next.
  Hypothesis fallthrough_preserves : forall s next, iteration_safe s ->
    body_step s (body_fallthrough next) -> invariant next.
  Hypothesis continue_preserves : forall s next, iteration_safe s ->
    body_step s (body_continue next) -> invariant next.
  Hypothesis break_obligation : forall s next, iteration_safe s ->
    body_step s (body_break next) -> exit_safe next.
  Hypothesis return_obligation : forall s value, iteration_safe s ->
    body_step s (body_return value) -> return_contract value.

  Lemma loop_step_preserves_obligations : forall from to,
    admissible from -> loop_step from to -> admissible to.
  Proof. intros from to valid edge. destruct edge; simpl in *; eauto. Qed.

  Theorem loop_prefix_is_safe : forall start finish,
    invariant start -> prefix loop_step (header start) finish -> admissible finish.
  Proof.
    intros start finish initial execution.
    eapply (safe_finite_prefix loop_step admissible) with (start := header start).
    - exact loop_step_preserves_obligations.
    - exact initial.
    - exact execution.
  Qed.

  Corollary loop_return_is_partially_correct : forall start value,
    invariant start -> prefix loop_step (header start) (function_return value) ->
    return_contract value.
  Proof.
    intros start value initial execution.
    exact (loop_prefix_is_safe start (function_return value) initial execution).
  Qed.
End StructuredLoop.

(* A guard step includes its evaluation and resulting state. The same
   restriction must hold for every admitted entry, including loop iterations.
   An unknown guard permits both outcomes. *)
Section ConditionalEdges.
  Context {State Result : Type}.
  Variable admitted : State -> Prop.
  Variable evaluate : State -> bool -> State -> Prop.
  Variable arm : bool -> State -> @body_step_result State Result -> Prop.
  Variable possible : bool -> Prop.

  Definition conditional (edge : bool -> State -> @body_step_result State Result -> Prop)
      (s : State) (out : @body_step_result State Result) : Prop :=
    exists taken next, evaluate s taken next /\ edge taken next out.

  Definition retained_arm taken next out :=
    possible taken /\ arm taken next out.

  Hypothesis guard_coverage : forall s taken next,
    admitted s -> evaluate s taken next -> possible taken.

  Theorem impossible_arm_omission : forall s out, admitted s ->
    (conditional arm s out <-> conditional retained_arm s out).
  Proof.
    intros s out valid. split.
    - intros (taken & next & guard & step).
      exists taken, next. split; [exact guard |].
      split; [eapply guard_coverage; eassumption | exact step].
    - intros (taken & next & guard & _ & step).
      exists taken, next. now split.
  Qed.

  Theorem no_resuming_predecessor :
    (forall taken next finish, possible taken ->
      ~ arm taken next (@body_fallthrough State Result finish)) ->
    forall s finish, admitted s ->
      ~ conditional arm s (@body_fallthrough State Result finish).
  Proof.
    intros terminal s finish valid run.
    apply (proj1 (impossible_arm_omission s _ valid)) in run.
    destruct run as (taken & next & _ & allowed & step).
    exact (terminal taken next finish allowed step).
  Qed.
End ConditionalEdges.

(* A shared mathematical index relates every coordinate of a translation.
   The machine does not have to store this index. *)
Definition coordinate (initial stride k : Z) := (initial + k * stride)%Z.

Lemma coordinate_initial : forall x d, coordinate x d 0 = x.
Proof. unfold coordinate. intros. ring. Qed.

Lemma coordinate_preserved : forall x d k,
  (coordinate x d k + d)%Z = coordinate x d (k + 1).
Proof. unfold coordinate. intros. ring. Qed.

Theorem coordinates_preserve_linear_relation : forall x y dx dy a b k : Z,
  (a * dx + b * dy = 0)%Z ->
  (a * coordinate x dx k + b * coordinate y dy k = a * x + b * y)%Z.
Proof.
  unfold coordinate. intros x y dx dy a b k H.
  replace (a * (x + k * dx) + b * (y + k * dy))%Z
    with (a * x + b * y + k * (a * dx + b * dy))%Z by ring.
  rewrite H. ring.
Qed.

Lemma coordinate_between_endpoints : forall x d k n : Z,
  (0 <= k <= n)%Z ->
  ((x <= coordinate x d k <= coordinate x d n) \/
   (coordinate x d n <= coordinate x d k <= x))%Z.
Proof.
  unfold coordinate. intros x d k n H.
  destruct (Z_le_gt_dec 0 d); [left | right]; split; nia.
Qed.

(* A crossing witness consists of two endpoint inequalities. For a strict
   monotone test they justify the entire range without enumerating it. *)
Lemma increasing_first_crossing : forall x d limit n k : Z,
  (0 < d)%Z -> (0 <= n)%Z ->
  (limit <= coordinate x d n)%Z ->
  (n = 0 \/ coordinate x d (n - 1) < limit)%Z ->
  (0 <= k)%Z ->
  ((coordinate x d k < limit)%Z <-> (k < n)%Z).
Proof.
  unfold coordinate. intros x d limit n k Hd Hn Hend Hprev Hk.
  destruct Hprev; split; intros; nia.
Qed.

Lemma decreasing_first_crossing : forall x d limit n k : Z,
  (d < 0)%Z -> (0 <= n)%Z ->
  (coordinate x d n <= limit)%Z ->
  (n = 0 \/ limit < coordinate x d (n - 1))%Z ->
  (0 <= k)%Z ->
  ((limit < coordinate x d k)%Z <-> (k < n)%Z).
Proof.
  unfold coordinate. intros x d limit n k Hd Hn Hend Hprev Hk.
  destruct Hprev; split; intros; nia.
Qed.

(* Double the sum to avoid division. The skipped contribution is carried
   separately from the visible accumulator. *)
Definition sum_relation (x d k added skipped : Z) :=
  (2 * (added + skipped) = 2 * k * x + k * (k + 1) * d)%Z.

Lemma sum_relation_initial : forall x d, sum_relation x d 0 0 0.
Proof. unfold sum_relation. intros. ring. Qed.

Lemma sum_relation_step : forall x d k added skipped term omitted : Z,
  sum_relation x d k added skipped ->
  (term + omitted = coordinate x d (k + 1))%Z ->
  sum_relation x d (k + 1) (added + term) (skipped + omitted).
Proof.
  unfold sum_relation, coordinate.
  intros x d k added skipped term omitted Hsum Hterm.
  replace (2 * (added + term + (skipped + omitted)))%Z with
    (2 * (added + skipped) + 2 * (term + omitted))%Z by ring.
  rewrite Hsum, Hterm. ring.
Qed.

Lemma skipped_or_added_term_preserves_bound : forall k x step sum initial term : Z,
  (0 <= k)%Z -> (0 <= x)%Z -> (0 < step)%Z ->
  (initial <= sum <= initial + k * x)%Z ->
  (term = 0 \/ term = x + step)%Z ->
  (initial <= sum + term <= initial + (k + 1) * (x + step))%Z.
Proof. intros k x step sum initial term Hk Hx Hstep Hsum [skip | add]; subst term; split; nia. Qed.

Theorem linear_transfer_preserves_total : forall before_left before_right amount left right total : Z,
  (before_left + before_right = total)%Z ->
  (left = before_left - amount)%Z ->
  (right = before_right + amount)%Z ->
  (left + right = total)%Z.
Proof. intros. lia. Qed.

Theorem conserved_nonnegative_values_are_bounded : forall left right total cap : Z,
  (0 <= left)%Z -> (0 <= right)%Z -> (left + right = total)%Z ->
  (total <= cap)%Z -> in_bounds (mk_bounds 0 cap) left /\ in_bounds (mk_bounds 0 cap) right.
Proof. unfold in_bounds. simpl. intros. split; split; lia. Qed.

Definition inside_frame (capacity : nat) (memory : list cell) : Prop :=
  forall c, In c memory -> (offset c + bytes (cell_width c) <= capacity)%nat.

Theorem reused_slot_preserves_frame_bound : forall capacity location width value memory,
  inside_frame capacity memory -> (location + bytes width <= capacity)%nat ->
  inside_frame capacity (write location width value memory).
Proof.
  unfold inside_frame, write, invalidate.
  intros capacity location width value memory bounded fits c member.
  simpl in member. destruct member as [same | carried].
  - subst. exact fits.
  - apply filter_In in carried as [old _]. now apply bounded.
Qed.

Inductive frame_step (capacity : nat) : list cell -> list cell -> Prop :=
| store_within_frame memory location width value :
    (location + bytes width <= capacity)%nat ->
    frame_step capacity memory (write location width value memory).

Corollary repeated_stores_stay_within_frame : forall capacity initial final,
  inside_frame capacity initial ->
  prefix (frame_step capacity) initial final ->
  inside_frame capacity final.
Proof.
  intros capacity initial final bounded execution.
  eapply (safe_finite_prefix (frame_step capacity) (inside_frame capacity)).
  - intros from to valid edge. destruct edge.
    eapply reused_slot_preserves_frame_bound; eauto.
  - exact bounded.
  - exact execution.
Qed.

Section IndefiniteSafety.
  Context {State : Type}.
  Variable step : State -> State -> Prop.
  Variable invariant : State -> Prop.
  Hypothesis progress : forall s, invariant s -> exists next, step s next.
  Hypothesis preservation : forall s next, invariant s -> step s next -> invariant next.

  Theorem safe_cycle_can_repeat : forall start,
    invariant start -> runs_forever step start.
  Proof.
    cofix run. intros start valid.
    destruct (progress start valid) as [next edge].
    econstructor.
    - exact edge.
    - apply run. eapply preservation; eauto.
  Qed.
End IndefiniteSafety.

Section CyclicCorrespondence.
  Context {Semantic Machine : Type}.
  Variable semantic_step : Semantic -> Semantic -> Prop.
  Variable machine_step : Machine -> Machine -> Prop.
  Variable agrees : Semantic -> Machine -> Prop.

  (* This is a local correspondence premise. A concrete decoder must
     independently establish it for the machine regions it admits. *)
  Hypothesis segment_corresponds : forall s m next,
    agrees s m -> semantic_step s next ->
    exists native_next, machine_step m native_next /\ agrees next native_next.

  Hypothesis native_segment_reflects : forall s m next,
    agrees s m -> machine_step m next ->
    exists semantic_next, semantic_step s semantic_next /\ agrees semantic_next next.

  Theorem correspondence_preserves_indefinite_execution : forall s m,
    agrees s m -> runs_forever semantic_step s -> runs_forever machine_step m.
  Proof.
    cofix simulation. intros s m related execution.
    destruct execution as [source next transition rest].
    destruct (segment_corresponds source m next related transition)
      as [native_next [machine_transition still_related]].
    econstructor.
    - exact machine_transition.
    - eapply simulation; eauto.
  Qed.

  Theorem correspondence_reflects_indefinite_execution : forall s m,
    agrees s m -> runs_forever machine_step m -> runs_forever semantic_step s.
  Proof.
    cofix simulation. intros s m related execution.
    destruct execution as [source next transition rest].
    destruct (native_segment_reflects s source next related transition)
      as [semantic_next [semantic_transition still_related]].
    econstructor.
    - exact semantic_transition.
    - eapply simulation; eauto.
  Qed.
End CyclicCorrespondence.

(* An algebraic summary never discharges the intermediate safety condition. *)
Section ComposedEdges.
  Context {S : Type}.
  Variables first second : S -> S -> Prop.
  Variables before intermediate after : S -> Prop.
  Hypothesis check_first : forall x y, before x -> first x y -> intermediate y.
  Hypothesis check_second : forall y z, intermediate y -> second y z -> after z.

  Theorem safe_composition : forall x y z,
    before x -> first x y -> second y z -> intermediate y /\ after z.
  Proof.
    intros x y z pre left right.
    pose proof (check_first x y pre left) as mid.
    split; [exact mid | exact (check_second y z mid right)].
  Qed.
End ComposedEdges.

Local Open Scope Z_scope.

(* The method used to propose [lo,hi] plays no part in this rule. *)
Theorem postfixed_interval : forall (edge : Z -> Z -> Prop) lo hi,
  (forall x y, lo <= x <= hi -> edge x y -> lo <= y <= hi) ->
  forall start finish, lo <= start <= hi -> prefix edge start finish ->
  lo <= finish <= hi.
Proof.
  intros edge lo hi closed.
  exact (safe_finite_prefix edge (fun x => lo <= x <= hi) closed).
Qed.

Theorem affine_endpoints : forall a b l h lo hi x : Z,
  l <= x <= h ->
  lo <= a*l + b <= hi -> lo <= a*h + b <= hi ->
  lo <= a*x + b <= hi.
Proof.
  intros. destruct (Z_le_gt_dec 0 a); nia.
Qed.

Definition envelope (initial lo hi k x : Z) :=
  initial + k*lo <= x <= initial + k*hi.

Theorem envelope_entry : forall initial lo hi,
  envelope initial lo hi 0 initial.
Proof. unfold envelope; intros; lia. Qed.

(* Each backedge may supply different affine coefficients and guard limits. *)
Theorem envelope_backedge : forall initial lo hi k x a b l h driver,
  envelope initial lo hi k x ->
  l <= driver <= h ->
  lo <= a*l + b <= hi -> lo <= a*h + b <= hi ->
  envelope initial lo hi (k+1) (x + (a*driver + b)).
Proof.
  unfold envelope. intros initial lo hi k x a b l h driver old active left right.
  pose proof (affine_endpoints a b l h lo hi driver active left right).
  nia.
Qed.

Theorem shared_index_conservation : forall x0 y0 x y k dx dy p q,
  envelope x0 dx dx k x -> envelope y0 dy dy k y ->
  p*dx + q*dy = 0 -> p*x + q*y = p*x0 + q*y0.
Proof.
  unfold envelope. intros x0 y0 x y k dx dy p q hx hy cancel.
  assert (x = x0 + k*dx) by lia.
  assert (y = y0 + k*dy) by lia.
  subst x y.
  replace (p*(x0+k*dx)+q*(y0+k*dy)) with
    (p*x0 + q*y0 + k*(p*dx + q*dy)) by ring.
  rewrite cancel. ring.
Qed.

(* Both progress-sensitive and progress-independent rules supply predicates
   on the same state and obligations on the same family of edges. *)
Section JointInduction.
  Context {S : Type}.
  Variable edge : S -> S -> Prop.
  Variables domain relation : S -> Prop.

  Hypothesis check_image : forall x y, domain x -> relation x ->
    edge x y -> domain y.
  Hypothesis check_relation : forall x y, domain x -> relation x ->
    edge x y -> relation y.

  Lemma joint_preservation : forall x y,
    domain x /\ relation x -> edge x y -> domain y /\ relation y.
  Proof. intros x y [d r] step. split; eauto. Qed.

  Theorem joint_prefix : forall start finish,
    domain start /\ relation start -> prefix edge start finish ->
    domain finish /\ relation finish.
  Proof.
    exact (safe_finite_prefix edge (fun x => domain x /\ relation x)
      joint_preservation).
  Qed.

  Variable guard : S -> bool.
  (* Existence of a continuing edge and guard stability are additional
     obligations. They are unnecessary for joint_prefix. *)
  Hypothesis total_body : forall x, domain x -> relation x ->
    guard x = true -> exists y, edge x y.
  Hypothesis stable_guard : forall x y, domain x -> relation x ->
    guard x = true -> edge x y -> guard y = true.

  Theorem stable_entry_runs : forall start, domain start -> relation start ->
    guard start = true -> runs_forever
      (fun x y => guard x = true /\ edge x y) start.
  Proof.
    cofix run. intros x d r g. destruct (total_body x d r g) as [y step].
    econstructor 1 with (next := y).
    - split; assumption.
    - apply run; eauto.
  Qed.
End JointInduction.

Theorem sum_refines_partner : forall x y c l h : Z,
  x + y = c -> l <= x <= h -> c-h <= y <= c-l.
Proof. intros; lia. Qed.

(* Checked substitution admits both a translated pair and a constant
   reset, as well as other affine maps preserving the same equation. *)
Theorem affine_pair_image : forall x y x' y' c p q b : Z,
  x+y=c -> x'+y'=p*x+q*y+b -> p=q -> p*c+b=c -> x'+y'=c.
Proof.
  intros x y x' y' c p q b original image equal preserved.
  subst q. rewrite image.
  replace (p*x + p*y + b) with (p*(x+y)+b) by ring.
  now rewrite original.
Qed.

Theorem reset_or_move : forall (reset : bool) (x y a b c d : Z),
  x+y=c -> a+b=c ->
  let next := if reset then (a,b) else (x+d,y-d) in
  fst next + snd next = c.
Proof. intros []; simpl; intros; lia. Qed.

(* Partial correctness of an entry can be transported without a witness
   of termination. None represents divergence, distinct from Some tt when
   the result type is unit. The correspondence premise is abstract. *)
Section EntryProperties.
  Context {Value : Type}.
  Variables semantic native : option Value -> Prop.
  Variable contract : Value -> Prop.

  Inductive prediction :=
  | no_prediction
  | exact_behavior (outcome : option Value).

  Definition substantiated (runs : option Value -> Prop) (p : prediction) :=
    match p with
    | no_prediction => True
    | exact_behavior out => runs out /\ forall other, runs other -> other = out
    end.

  Definition return_safe (runs : option Value -> Prop) :=
    forall v, runs (Some v) -> contract v.

  Hypothesis return_checked : return_safe semantic.
  Hypothesis corresponds : forall out, semantic out <-> native out.

  Theorem native_partial_correctness : return_safe native.
  Proof.
    intros v ran. apply return_checked. apply (proj2 (corresponds _)). exact ran.
  Qed.

  Theorem transport_prediction : forall p,
    substantiated semantic p -> substantiated native p.
  Proof.
    intros [|out]; simpl.
    - auto.
    - intros [ran unique]. split.
      + apply (proj1 (corresponds out)). exact ran.
      + intros other observed. apply unique.
        apply (proj2 (corresponds other)). exact observed.
  Qed.

  Theorem contract_only_publication :
    return_safe native /\ substantiated native no_prediction.
  Proof. split; [apply native_partial_correctness | exact I]. Qed.
End EntryProperties.

Require Arrays.
Section BoundedChanges.
Open Scope Z_scope.
Variables initial low high : Z.
Inductive accumulated : Z -> Z -> Prop :=
| at_entry : accumulated 0 initial
| advance_sum : forall k x d, accumulated k x -> low <= d <= high ->
    accumulated (k+1) (x+d).

Theorem signed_envelope : forall k x, accumulated k x ->
  0 <= k /\ initial+k*low <= x <= initial+k*high.
Proof. intros k x H. induction H; nia. Qed.

Lemma add_selected_element : forall k x xs i,
  accumulated k x -> Forall (fun v => low <= v <= high) xs ->
  0 <= i < Z.of_nat (length xs) ->
  exists v, Arrays.read_at Z xs i = Some v /\ accumulated (k+1) (x+v).
Proof.
  intros k x xs i A P B.
  destruct (proj1 (Arrays.symbolic Z _ xs _ xs i (Arrays.complete Z _ xs P)) B)
    as [v [E V]].
  exists v. split; [exact E|now apply advance_sum].
Qed.

(* A break may follow either update independently. The counter cannot
   determine how many additions the accumulator has observed. *)
Lemma partial_break : forall limit k x counter result,
  accumulated k x -> k < limit ->
  (counter = k \/ counter = k+1) ->
  (result = x \/ exists d, low <= d <= high /\ result = x+d) ->
  0 <= counter <= limit /\
  exists visits, 0 <= visits <= limit /\
    initial+visits*low <= result <= initial+visits*high.
Proof.
  intros limit k x counter result A B C D.
  destruct (signed_envelope k x A) as [K E]. split; [lia|].
  destruct D as [D|[d [F D]]].
  - exists k. lia.
  - exists (k+1). nia.
Qed.

Inductive finished (limit : Z) : bool -> Z -> Z -> Prop :=
| sum_normal_exit : forall k x, accumulated k x -> k <= limit -> ~ k < limit ->
    finished limit false k x
| sum_break_exit : forall k x, accumulated k x -> k < limit ->
    finished limit true k x.

Theorem exit_envelope : forall limit early k x, finished limit early k x ->
  (if early then k < limit else k = limit) /\
  initial+k*low <= x <= initial+k*high.
Proof.
  intros limit early k x H. destruct H as [k x A B C|k x A B];
    pose proof (signed_envelope _ _ A); simpl; lia.
Qed.
End BoundedChanges.
