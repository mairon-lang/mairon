(* Logical scalar types and observation of comparison results. Public guard
   evaluation is partial: a protected Boolean has no ordinary guard rule. *)
From Coq Require Import Bool NArith.
Inductive classification := public | protected.
Definition join a b := match a,b with public,public => public | _,_ => protected end.
Inductive scalar := word | boolean.
Definition payload s := match s with word => N | boolean => bool end.
Inductive relation : scalar -> Type :=
| word_eq : relation word | word_ne : relation word | word_lt : relation word
| word_le : relation word | word_gt : relation word | word_ge : relation word
| bool_eq : relation boolean | bool_ne : relation boolean.
Definition evaluate s (r : relation s) : payload s -> payload s -> bool :=
  match r in relation t return payload t -> payload t -> bool with
  | word_eq => N.eqb | word_ne => fun a b => negb (N.eqb a b)
  | word_lt => N.ltb | word_le => N.leb | word_gt => fun a b => N.ltb b a
  | word_ge => fun a b => N.leb b a
  | bool_eq => Bool.eqb | bool_ne => fun a b => negb (Bool.eqb a b)
  end.

Definition observe {A : Type} (l : classification) (x : A) :=
  match l with public => Some x | protected => None end.

Theorem comparison_noninterference s (op : relation s) la lb a a' b b' :
  observe la a = observe la a' -> observe lb b = observe lb b' ->
  observe (join la lb) (evaluate s op a b) =
  observe (join la lb) (evaluate s op a' b').
Proof.
  destruct la,lb; simpl; intros A B; try reflexivity.
  inversion A; inversion B; reflexivity.
Qed.

Definition guard (label : classification) (b : bool) := observe label b.
Theorem guard_admitted_only_public label b v :
  guard label b = Some v -> label = public /\ b = v.
Proof. destruct label; simpl; intro H; [inversion H; auto|discriminate]. Qed.