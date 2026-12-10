From Coq Require Import Arith Lia List ZArith.
Require Import PublicIntegers.
Import ListNotations.

Definition inside (l h x : nat) := l <= x /\ x <= h.

(* The endpoint rules used by u16-interval-v1. The top-level bound check
   is separate and applies to every intermediate expression. *)
Inductive endpoints : arithmetic -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
| plus_range a b c d : endpoints add a b c d (a+c) (b+d)
| minus_range a b c d : d <= a -> endpoints sub a b c d (a-d) (b-c)
| times_range a b c d : endpoints mul a b c d (a*c) (b*d)
| div_range a b c d : 0 < c -> endpoints divide a b c d (a / d) (b / c)
| rem_range a b c d : 0 < c -> endpoints remainder a b c d 0 (Nat.min b (d-1)).

Lemma endpoint_sound : forall op a b c d l h x y,
  endpoints op a b c d l h -> inside a b x -> inside c d y ->
  exists z, computes op x y z /\ inside l h z.
Proof.
  intros op a b c d l h x y rule [ax xb] [cy yd].
  destruct rule; unfold computes, inside.
  - exists (x+y). lia.
  - exists (x-y). lia.
  - exists (x*y). nia.
  - exists (Nat.div x y). split; [lia|]. split.
    + transitivity (a / y).
      * apply Nat.div_le_compat_l; lia.
      * apply Nat.div_le_mono; lia.
    + transitivity (b / y).
      * apply Nat.div_le_mono; lia.
      * apply Nat.div_le_compat_l; lia.
  - exists (Nat.modulo x y). split; [lia|]. split; [lia|].
    apply Nat.min_glb.
    + assert (x = y * (x / y) + x mod y) by (apply Nat.div_mod; lia).
      nia.
    + assert (x mod y < y) by (apply Nat.mod_upper_bound; lia). lia.
Qed.

(* Offsets are mathematical integers. Constructing a relation does not bypass
   the word bound on the computation that established the relation. *)
Definition at_offset (v : word) (origin delta : Z) :=
  Z.of_nat (number v) = (origin + delta)%Z.

Lemma evaluated_offset_add : forall x y r origin delta,
  at_offset x origin delta -> computes add (number x) (number y) (number r) ->
  at_offset r origin (delta + Z.of_nat (number y))%Z.
Proof. unfold at_offset, computes. intros. lia. Qed.

Lemma evaluated_offset_subtract : forall x y r origin delta,
  at_offset x origin delta -> computes sub (number x) (number y) (number r) ->
  at_offset r origin (delta - Z.of_nat (number y))%Z.
Proof. unfold at_offset, computes. intros x y r origin delta hx [ordered result]. lia. Qed.

Theorem subtraction_in_difference_bounds : forall functions rho x y vx vy lo hi,
  evaluates functions rho x vx -> evaluates functions rho y vy ->
  (lo <= Z.of_nat (number vx) - Z.of_nat (number vy) <= hi)%Z ->
  (0 <= lo)%Z -> (hi < 65536)%Z ->
  exists v, evaluates functions rho (binary sub x y) v /\
    (lo <= Z.of_nat (number v) <= hi)%Z.
Proof.
  intros functions rho x y vx vy lo hi ex ey fit lower upper.
  assert (ordered : number vy <= number vx) by lia.
  assert (valid : number vx - number vy < 65536).
  { apply Nat.le_lt_trans with (number vx).
    - apply Nat.le_sub_l.
    - exact (proj2_sig vx). }
  exists (exist _ (number vx - number vy) valid).
  split.
  - eapply binary_value; [exact ex | exact ey |]. split; [exact ordered | reflexivity].
  - change (lo <= Z.of_nat (number vx - number vy) <= hi)%Z.
    rewrite Nat2Z.inj_sub by exact ordered. lia.
Qed.

Theorem common_origin_subtraction : forall functions rho x y vx vy origin dx dy,
  evaluates functions rho x vx -> evaluates functions rho y vy ->
  at_offset vx origin dx -> at_offset vy origin dy ->
  (0 <= dx - dy < 65536)%Z ->
  exists v, evaluates functions rho (binary sub x y) v /\
    Z.of_nat (number v) = (dx - dy)%Z.
Proof.
  intros functions rho x y vx vy origin dx dy ex ey hx hy fits.
  unfold at_offset in hx, hy.
  destruct (subtraction_in_difference_bounds functions rho x y vx vy
    (dx-dy)%Z (dx-dy)%Z ex ey) as [v [ev bounds]]; try lia.
  exists v. split; [exact ev | lia].
Qed.

Definition negate_comparison (op : comparison) : comparison :=
  match op with eq => ne | ne => eq | lt => ge | le => gt | gt => le | ge => lt end.

Definition difference_holds (op : comparison) (difference limit : Z) : Prop :=
  match op with
  | eq => difference = limit | ne => difference <> limit
  | lt => (difference < limit)%Z | le => (difference <= limit)%Z
  | gt => (limit < difference)%Z | ge => (limit <= difference)%Z
  end.

Lemma observed_comparison_bounds : forall op a b taken,
  compare op a b = taken ->
  difference_holds (if taken then op else negate_comparison op) (Z.of_nat a - Z.of_nat b)%Z 0.
Proof.
  intros op a b taken observed. destruct op, taken; simpl in *;
    first [apply Nat.eqb_eq in observed | apply Nat.eqb_neq in observed
         | apply Bool.negb_true_iff, Nat.eqb_neq in observed
         | apply Bool.negb_false_iff, Nat.eqb_eq in observed
         | apply Nat.ltb_lt in observed | apply Nat.ltb_ge in observed
         | apply Nat.leb_le in observed | apply Nat.leb_gt in observed]; lia.
Qed.

Definition difference_edge := (nat * nat * Z)%type.

Definition comparison_edges (op : comparison) (left right : nat) (delta : Z)
    : list difference_edge :=
  match op with
  | eq => [(right, left, (-delta)%Z); (left, right, delta)]
  | ne => []
  | lt => [(right, left, (-delta - 1)%Z)]
  | le => [(right, left, (-delta)%Z)]
  | gt => [(left, right, (delta - 1)%Z)]
  | ge => [(left, right, delta)]
  end.

Definition edge_holds (values : nat -> Z) (edge : difference_edge) : Prop :=
  let '(source, target, upper) := edge in (values target - values source <= upper)%Z.

Lemma comparison_edges_hold : forall values op left right delta,
  difference_holds op (values left - values right + delta)%Z 0 ->
  Forall (edge_holds values) (comparison_edges op left right delta).
Proof. intros values op. destruct op; cbn; intros; repeat constructor; cbn; lia. Qed.

Inductive difference_path (edges : list difference_edge) : nat -> nat -> Z -> Prop :=
| empty_difference_path origin : difference_path edges origin origin 0
| extend_difference_path source via target prefix upper :
    difference_path edges source via prefix -> In (via, target, upper) edges ->
    difference_path edges source target (prefix + upper)%Z.

Theorem difference_path_holds : forall edges values source target upper,
  Forall (edge_holds values) edges -> difference_path edges source target upper ->
  (values target - values source <= upper)%Z.
Proof.
  intros edges values source target upper valid path.
  rewrite Forall_forall in valid.
  induction path as [origin | source via target prefix upper path IH member]; [lia |].
  specialize (valid _ member). cbn in valid. lia.
Qed.

Lemma difference_path_bounds : forall values left right delta forward backward,
  edge_holds values (right, left, forward) -> edge_holds values (left, right, backward) ->
  (delta - backward <= values left - values right + delta <= delta + forward)%Z.
Proof. unfold edge_holds. intros. lia. Qed.

Section Rules.
Variable functions : nat -> option (list nat * block).
Variable rho : env.
Inductive certified : expr -> nat -> nat -> Prop :=
| cert_literal v : certified (literal v) (number v) (number v)
| cert_local id l h v : lookup id rho = Some v -> inside l h (number v) ->
    certified (local id) l h
| cert_binary op x y a b c d l h : certified x a b -> certified y c d ->
    endpoints op a b c d l h -> h < 65536 -> certified (binary op x y) l h.

Theorem certified_evaluates : forall e l h, certified e l h ->
  exists v, evaluates functions rho e v /\ inside l h (number v).
Proof.
  intros e l h cert. induction cert as
    [v | id l h v found bounds | op x y a b c d l h cx IHx cy IHy rule fits].
  - exists v. split; [constructor|unfold inside; lia].
  - exists v. split; [constructor; assumption|assumption].
  - destruct IHx as [vx [ex bx]], IHy as [vy [ey bys]].
    destruct (endpoint_sound _ _ _ _ _ _ _ _ _ rule bx bys) as [z [operation range]].
    assert (valid : z < 65536) by (unfold inside in range; lia).
    exists (exist _ z valid). split; [eapply binary_value; eauto | exact range].
Qed.
End Rules.

Definition covers (l h : nat) (condition : comparison * nat) : Prop :=
  let (op,k) := condition in
  match op with
  | eq => l = k /\ h = k | ne => k < l \/ h < k
  | lt => h < k | le => h <= k | gt => k < l | ge => k <= l
  end.

Lemma covered_predicate : forall l h v c, inside l h v -> covers l h c ->
  compare (fst c) v (snd c) = true.
Proof.
  intros l h v [op k] range cover. destruct op; simpl in *; unfold inside in range.
  - apply Nat.eqb_eq. lia.
  - apply Bool.negb_true_iff, Nat.eqb_neq. lia.
  - apply Nat.ltb_lt. lia.
  - apply Nat.leb_le. lia.
  - apply Nat.ltb_lt. lia.
  - apply Nat.leb_le. lia.
Qed.

Definition in_residue (step residue value : Z) := (step | value - residue)%Z.

Lemma residue_add : forall a b step rx ry x y,
  (step | a)%Z -> (step | b)%Z -> in_residue a rx x -> in_residue b ry y ->
  in_residue step (rx + ry)%Z (x + y)%Z.
Proof.
  unfold in_residue. intros a b step rx ry x y [m hm] [n hn] [i hx] [j hy].
  replace x with (rx + i*a)%Z by lia.
  replace y with (ry + j*b)%Z by lia.
  rewrite hm, hn. exists (i*m + j*n)%Z. ring.
Qed.

Lemma residue_subtract : forall a b step rx ry x y,
  (step | a)%Z -> (step | b)%Z -> in_residue a rx x -> in_residue b ry y ->
  in_residue step (rx - ry)%Z (x - y)%Z.
Proof.
  unfold in_residue. intros a b step rx ry x y [m hm] [n hn] [i hx] [j hy].
  replace x with (rx + i*a)%Z by lia.
  replace y with (ry + j*b)%Z by lia.
  rewrite hm, hn. exists (i*m - j*n)%Z. ring.
Qed.

Lemma residue_multiply : forall a b step rx ry x y,
  (step | a * ry)%Z -> (step | b * rx)%Z -> (step | a * b)%Z ->
  in_residue a rx x -> in_residue b ry y -> in_residue step (rx * ry)%Z (x * y)%Z.
Proof.
  unfold in_residue. intros a b step rx ry x y [m hm] [n hn] [p hp] [i hx] [j hy].
  replace x with (rx + i*a)%Z by lia.
  replace y with (ry + j*b)%Z by lia.
  replace ((rx + i*a)*(ry + j*b) - rx*ry)%Z
    with (i*(a*ry) + j*(b*rx) + i*j*(a*b))%Z by ring.
  rewrite hm, hn, hp. exists (i*m + j*n + i*j*p)%Z. ring.
Qed.

Lemma residue_add_alias : forall step residue x y delta,
  in_residue step residue x -> (y = x + delta)%Z ->
  in_residue (2 * step)%Z (2 * residue + delta)%Z (x + y)%Z.
Proof. unfold in_residue. intros step residue x y delta [i hx] hy. exists i. nia. Qed.

Lemma residue_normalize : forall step residue value,
  (0 < step)%Z -> in_residue step residue value ->
  in_residue step (residue mod step)%Z value.
Proof.
  unfold in_residue. intros step residue value positive [q hq].
  pose proof (Z.div_mod residue step ltac:(lia)) as hmod.
  exists (q + residue / step)%Z. nia.
Qed.

Lemma normalized_residue_test : forall step residue value,
  (0 < step)%Z -> (0 <= residue < step)%Z -> in_residue step residue value ->
  (value mod step = residue)%Z.
Proof.
  unfold in_residue. intros step residue value positive normalized [q hq].
  replace value with (residue + q*step)%Z by lia.
  rewrite Z.mod_add by lia. now apply Z.mod_small.
Qed.

Lemma residue_excludes_word : forall step residue value excluded,
  in_residue step residue (Z.of_nat value) -> ~ in_residue step residue (Z.of_nat excluded) ->
  compare ne value excluded = true.
Proof. simpl. intros. apply Bool.negb_true_iff, Nat.eqb_neq. congruence. Qed.

Section Blocks.
Variable functions : nat -> option (list nat * block).
Variable predicates : list (comparison * nat).

Inductive certified_block : env -> block -> Prop :=
| cert_return rho e l h : certified rho e l h -> Forall (covers l h) predicates ->
    certified_block rho (ret e)
| cert_bind rho id e rest l h : certified rho e l h ->
    (forall v, inside l h (number v) -> certified_block ((id,v)::rho) rest) ->
    certified_block rho (bind id e rest).

Theorem certified_return_satisfies : forall rho body, certified_block rho body ->
  exists v, returns functions rho body v /\
    Forall (fun c => compare (fst c) (number v) (snd c) = true) predicates.
Proof.
  intros rho body proof. induction proof as [rho e l h cert all | rho id e rest l h cert cont IH].
  - destruct (certified_evaluates functions rho _ _ _ cert) as [v [ev bounds]].
    exists v. split; [constructor; assumption|].
    rewrite Forall_forall in *. intros c member. eapply covered_predicate; eauto.
  - destruct (certified_evaluates functions rho _ _ _ cert) as [v [ev bounds]].
    destruct (IH v bounds) as [result [done valid]].
    exists result. split; [eapply bind_value; eauto|exact valid].
Qed.
End Blocks.

(* Signatures identify a declaration. The premise for checking a return
   or argument is taken from that declaration in the same environment. *)
Section NamedRefinements.
Variable types : nat -> option (list (comparison * nat)).
Variable functions : nat -> option (list nat * block).

Definition satisfies_named (id : nat) (v : word) : Prop :=
  exists predicates, types id = Some predicates /\
    Forall (fun c => compare (fst c) (number v) (snd c) = true) predicates.

Theorem certified_named_argument : forall rho e id predicates lo hi,
  types id = Some predicates ->
  certified rho e lo hi ->
  Forall (covers lo hi) predicates ->
  exists v, evaluates functions rho e v /\ satisfies_named id v.
Proof.
  intros rho e id predicates lo hi declaration certificate conditions.
  destruct (certified_evaluates functions rho e lo hi certificate) as [v [ev bounds]].
  exists v. split; [exact ev|].
  exists predicates. split; [exact declaration|].
  rewrite Forall_forall in *. intros condition member.
  eapply covered_predicate; eauto.
Qed.

Theorem certified_named_return : forall rho body id predicates,
  types id = Some predicates ->
  certified_block predicates rho body ->
  exists v, returns functions rho body v /\ satisfies_named id v.
Proof.
  intros rho body id predicates declaration certificate.
  destruct (certified_return_satisfies functions predicates rho body certificate)
    as [v [returned valid]].
  exists v. split; [exact returned|].
  exists predicates. auto.
Qed.
End NamedRefinements.
