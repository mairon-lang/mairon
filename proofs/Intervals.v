From Coq Require Import Arith Lia List.
Require Import PublicIntegers.

Definition inside (l h x : nat) := l <= x /\ x <= h.

(* The endpoint rules used by u16-interval-v1. The top-level bound check
   is separate and applies to every intermediate expression. *)
Inductive endpoints : arithmetic -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
| plus_range a b c d : endpoints add a b c d (a+c) (b+d)
| minus_range a b c d : d <= a -> endpoints sub a b c d (a-d) (b-c)
| times_range a b c d : endpoints mul a b c d (a*c) (b*d)
| div_range a b c d : 0 < c -> endpoints divide a b c d 0 b
| rem_range a b c d : 0 < c -> endpoints remainder a b c d 0 (d-1).

Lemma endpoint_sound : forall op a b c d l h x y,
  endpoints op a b c d l h -> inside a b x -> inside c d y ->
  exists z, computes op x y z /\ inside l h z.
Proof.
  intros op a b c d l h x y rule [ax xb] [cy yd].
  destruct rule; unfold computes, inside.
  - exists (x+y). lia.
  - exists (x-y). lia.
  - exists (x*y). nia.
  - exists (Nat.div x y). split; [lia|].
    assert (x / y <= x) by (apply Nat.div_le_upper_bound; nia). lia.
  - exists (Nat.modulo x y). assert (x mod y < y) by (apply Nat.mod_upper_bound; lia). lia.
Qed.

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
