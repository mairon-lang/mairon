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
