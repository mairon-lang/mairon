(* Big-step reference semantics for the public integer native IR. IDs refer
   to resolved declarations. No rule is provided for an undefined operation. *)
From Coq Require Import List Arith Bool Sorting.Permutation Ring ZArith.
Import ListNotations.

Definition word := { n : nat | n < 65536 }.
Definition number (w : word) : nat := proj1_sig w.
Inductive arithmetic := add | sub | mul | divide | remainder.
Inductive comparison := eq | ne | lt | le | gt | ge.

Definition compare (c : comparison) (a b : nat) : bool :=
  match c with
  | eq => a =? b | ne => negb (a =? b)
  | lt => a <? b | le => a <=? b | gt => b <? a | ge => b <=? a
  end.

Definition computes (op : arithmetic) (a b r : nat) : Prop :=
  match op with
  | add => r = a + b | sub => b <= a /\ r = a - b
  | mul => r = a * b | divide => b <> 0 /\ r = Nat.div a b
  | remainder => b <> 0 /\ r = Nat.modulo a b
  end.

Inductive expr :=
| literal (v : word) | local (id : nat)
| binary (op : arithmetic) (a b : expr)
| call (callee : nat) (args : list expr).
Inductive block :=
| ret (e : expr) | bind (id : nat) (e : expr) (rest : block)
| branch (id : nat) (c : comparison) (bound : nat) (yes no : block).

Definition env := list (nat * word).
Fixpoint lookup (id : nat) (rho : env) : option word :=
  match rho with
  | [] => None
  | (key,v)::rest => if key =? id then Some v else lookup id rest
  end.

Section Program.
Variable function_at : nat -> option (list nat * block).

Inductive evaluates : env -> expr -> word -> Prop :=
| constant_value rho v : evaluates rho (literal v) v
| local_value rho id v : lookup id rho = Some v -> evaluates rho (local id) v
| binary_value rho op a b x y r : evaluates rho a x -> evaluates rho b y ->
    computes op (number x) (number y) (number r) -> evaluates rho (binary op a b) r
| call_value rho id args params body vs r :
    function_at id = Some (params,body) -> arguments rho args vs ->
    length params = length vs -> returns (combine params vs) body r ->
    evaluates rho (call id args) r
with arguments : env -> list expr -> list word -> Prop :=
| no_arguments rho : arguments rho [] []
| next_argument rho e es v vs : evaluates rho e v -> arguments rho es vs ->
    arguments rho (e::es) (v::vs)
with returns : env -> block -> word -> Prop :=
| return_value rho e v : evaluates rho e v -> returns rho (ret e) v
| bind_value rho id e rest v r : evaluates rho e v -> returns ((id,v)::rho) rest r ->
    returns rho (bind id e rest) r
| branch_value rho id c bound yes no v r : lookup id rho = Some v ->
    returns rho (if compare c (number v) bound then yes else no) r ->
    returns rho (branch id c bound yes no) r.

Theorem division_requires_nonzero : forall a b r, computes divide a b r -> b <> 0.
Proof. intros a b r [nz _]. exact nz. Qed.
End Program.

Lemma computes_deterministic : forall op a b x y,
  computes op a b x -> computes op a b y -> x = y.
Proof. destruct op; unfold computes; intros; intuition congruence. Qed.

Inductive word_tree : expr -> Prop :=
| word_literal v : word_tree (literal v)
| word_local id : word_tree (local id)
| word_binary op x y : word_tree x -> word_tree y -> word_tree (binary op x y).

Theorem word_tree_evaluates_uniquely : forall functions rho e,
  word_tree e -> forall x y,
  evaluates functions rho e x -> evaluates functions rho e y -> number x = number y.
Proof.
  intros functions rho e tree.
  induction tree as [v | id | op left right left_tree IHl right_tree IHr];
    intros x y evx evy.
  - inversion evx; inversion evy; subst; reflexivity.
  - inversion evx; inversion evy; subst; congruence.
  - inversion evx as [| | rho1 op1 l1 r1 a1 b1 out1 ea1 eb1 calc1 |]; subst.
    inversion evy as [| | rho2 op2 l2 r2 a2 b2 out2 ea2 eb2 calc2 |]; subst.
    eapply (computes_deterministic op (number a1) (number b1)); [exact calc1 |].
    rewrite (IHl _ _ ea1 ea2), (IHr _ _ eb1 eb2). exact calc2.
Qed.

Theorem repeated_word_tree_cancels : forall functions rho e x y,
  word_tree e -> evaluates functions rho e x -> evaluates functions rho e y ->
  exists v, evaluates functions rho (binary sub e e) v /\ number v = 0.
Proof.
  intros functions rho e x y tree ex ey.
  pose proof (word_tree_evaluates_uniquely functions rho e tree x y ex ey) as same.
  assert (fits : 0 < 65536) by (apply Nat.lt_0_succ).
  exists (exist _ 0 fits). split; [| reflexivity].
  eapply binary_value; [exact ex | exact ey |].
  simpl. rewrite same, Nat.sub_diag. split; [apply Nat.le_refl | reflexivity].
Qed.

Lemma commuted_computations_agree : forall op a b x y,
  (op = add \/ op = mul) -> computes op a b x -> computes op b a y -> x = y.
Proof.
  intros op a b x y [-> | ->]; simpl; intros -> ->.
  - apply Nat.add_comm.
  - apply Nat.mul_comm.
Qed.

Theorem commuted_word_trees_agree : forall functions rho op left right x y,
  (op = add \/ op = mul) -> word_tree left -> word_tree right ->
  evaluates functions rho (binary op left right) x ->
  evaluates functions rho (binary op right left) y -> number x = number y.
Proof.
  intros functions rho op left right x y allowed lt rt ex ey.
  inversion ex as [| | rho1 op1 l1 r1 a1 b1 out1 ea1 eb1 calc1 |]; subst.
  inversion ey as [| | rho2 op2 l2 r2 a2 b2 out2 ea2 eb2 calc2 |]; subst.
  eapply (commuted_computations_agree op (number a1) (number b1)); [exact allowed | exact calc1 |].
  rewrite (word_tree_evaluates_uniquely functions rho left lt a1 b2 ea1 eb2).
  rewrite (word_tree_evaluates_uniquely functions rho right rt b1 a2 eb1 ea2). exact calc2.
Qed.

Definition group_value (op : arithmetic) (terms : list nat) : nat :=
  match op with
  | add => fold_right Nat.add 0 terms
  | mul => fold_right Nat.mul 1 terms
  | _ => 0
  end.

Lemma group_value_app : forall op left right,
  (op = add \/ op = mul) ->
  computes op (group_value op left) (group_value op right) (group_value op (left ++ right)).
Proof.
  intros op left right [-> | ->]; simpl;
    induction left as [|term rest IH]; simpl; try rewrite IH; ring.
Qed.

Inductive checked_group (op : arithmetic) : list nat -> word -> Prop :=
| group_leaf value : checked_group op [number value] value
| group_node left right x y result :
    checked_group op left x -> checked_group op right y ->
    computes op (number x) (number y) (number result) ->
    checked_group op (left ++ right) result.

Lemma checked_group_has_fold_value : forall op terms result,
  (op = add \/ op = mul) -> checked_group op terms result ->
  number result = group_value op terms.
Proof.
  intros op terms result allowed checked.
  induction checked as [v | left right x y result xl IHl yr IHr operation].
  - destruct allowed as [-> | ->]; simpl; ring.
  - eapply computes_deterministic; [exact operation |].
    rewrite IHl, IHr. now apply group_value_app.
Qed.

Theorem permuted_checked_groups_agree : forall op left right x y,
  (op = add \/ op = mul) -> checked_group op left x -> checked_group op right y ->
  Permutation left right -> number x = number y.
Proof.
  intros op left right x y allowed xl yr perm.
  rewrite (checked_group_has_fold_value op left x allowed xl).
  rewrite (checked_group_has_fold_value op right y allowed yr).
  clear xl yr x y.
  destruct allowed as [-> | ->].
  - change (fold_right Nat.add 0 left = fold_right Nat.add 0 right).
    induction perm as [|a l r same IH|a b l|l r s lr IHlr rs IHrs].
    + reflexivity.
    + simpl. now rewrite IH.
    + simpl. ring.
    + exact (eq_trans IHlr IHrs).
  - change (fold_right Nat.mul 1 left = fold_right Nat.mul 1 right).
    induction perm as [|a l r same IH|a b l|l r s lr IHlr rs IHrs].
    + reflexivity.
    + simpl. now rewrite IH.
    + simpl. ring.
    + exact (eq_trans IHlr IHrs).
Qed.

(* Evidence normalization works over integers. The word semantics above
   separately require every operation in the actual evaluation to fit. *)
Section PolynomialIdentities.
Local Open Scope Z_scope.
Variable value_at : nat -> Z.

Fixpoint factor_value (factors : list nat) : Z :=
  match factors with [] => 1 | id :: rest => value_at id * factor_value rest end.

Definition monomial := (Z * list nat)%type.
Definition monomial_value (term : monomial) : Z := fst term * factor_value (snd term).
Fixpoint polynomial_value (terms : list monomial) : Z :=
  match terms with [] => 0 | term :: rest => monomial_value term + polynomial_value rest end.

Definition multiply_monomial (left right : monomial) : monomial :=
  (fst left * fst right, snd left ++ snd right).

Fixpoint polynomial_product (left right : list monomial) : list monomial :=
  match left with
  | [] => []
  | term :: rest => map (multiply_monomial term) right ++ polynomial_product rest right
  end.

Lemma factor_value_append : forall left right,
  factor_value (left ++ right) = factor_value left * factor_value right.
Proof. induction left as [|id rest IH]; intros right; cbn [app factor_value]; try rewrite IH; ring. Qed.

Lemma sorted_factors_preserve_value : forall left right,
  Permutation left right -> factor_value left = factor_value right.
Proof.
  intros left right perm. induction perm as [|id l r same IH|a b rest|l r s lr IHlr rs IHrs].
  - reflexivity.
  - cbn [factor_value]. now rewrite IH.
  - cbn [factor_value]. ring.
  - exact (eq_trans IHlr IHrs).
Qed.

Lemma merge_equal_factors : forall factors a b,
  monomial_value (a, factors) + monomial_value (b, factors) = monomial_value (a + b, factors).
Proof. intros. unfold monomial_value. cbn [fst snd]. ring. Qed.

Lemma polynomial_value_append : forall left right,
  polynomial_value (left ++ right) = polynomial_value left + polynomial_value right.
Proof. induction left as [|term rest IH]; intros right; cbn [app polynomial_value]; try rewrite IH; ring. Qed.

Lemma distributed_monomial_value : forall term rhs,
  polynomial_value (map (multiply_monomial term) rhs) = monomial_value term * polynomial_value rhs.
Proof.
  intros term rhs. induction rhs as [|other rest IH]; cbn [map polynomial_value]; [ring |].
  rewrite IH. unfold multiply_monomial, monomial_value. cbn [fst snd]. rewrite factor_value_append. ring.
Qed.

Theorem distributed_polynomial_value : forall left right,
  polynomial_value (polynomial_product left right) = polynomial_value left * polynomial_value right.
Proof.
  induction left as [|term rest IH]; intros right; cbn [polynomial_product polynomial_value]; [ring |].
  rewrite polynomial_value_append, distributed_monomial_value, IH. ring.
Qed.

Lemma scaled_polynomial_value : forall terms scale,
  polynomial_value (map (fun term => (scale * fst term, snd term)) terms) =
  scale * polynomial_value terms.
Proof.
  induction terms as [|term rest IH]; intros scale; cbn [map polynomial_value]; [ring |].
  rewrite IH. unfold monomial_value. cbn [fst snd]. ring.
Qed.
End PolynomialIdentities.

Lemma exact_checked_word_quotient : forall quotient divisor result,
  computes divide (quotient * divisor) divisor result -> result = quotient.
Proof. intros quotient divisor result [nonzero ->]. now apply Nat.div_mul. Qed.

Lemma exact_checked_word_remainder : forall quotient divisor result,
  computes remainder (quotient * divisor) divisor result -> result = 0.
Proof. intros quotient divisor result [nonzero ->]. now apply Nat.mod_mul. Qed.
