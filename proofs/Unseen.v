(* Source-level model of moving and dropping opaque words. Slot names,
   operation order, and occupancy are public. Payloads are arbitrary. *)
From Coq Require Import Bool List Arith.
Import ListNotations.

Definition slots := nat -> option nat.
Definition occupied (v : option nat) := match v with Some _ => true | None => false end.
Definition same_public (a b : slots) := forall i, occupied (a i) = occupied (b i).
Definition put (s : slots) (i : nat) (v : option nat) : slots :=
  fun j => if Nat.eqb j i then v else s j.
Inductive operation := move (src dst : nat) | drop_slot (src : nat).

Definition step (s : slots) (op : operation) : option slots :=
  match op with
  | move i j =>
      if occupied (s i) && negb (occupied (s j))
      then Some (put (put s i None) j (s i)) else None
  | drop_slot i => if occupied (s i) then Some (put s i None) else None
  end.

Lemma put_public a b i x y : same_public a b -> occupied x = occupied y ->
  same_public (put a i x) (put b i y).
Proof. intros H E j. unfold put. destruct (Nat.eqb j i); auto. Qed.

Definition related (a b : option slots) :=
  match a, b with
  | Some x, Some y => same_public x y
  | None, None => True
  | _, _ => False
  end.

Lemma step_public a b op : same_public a b -> related (step a op) (step b op).
Proof.
  intro H. destruct op as [i j|i]; simpl; rewrite (H i).
  - rewrite (H j). destruct (occupied (b i) && negb (occupied (b j))); simpl; auto.
    apply put_public; [apply put_public; auto | apply H].
  - destruct (occupied (b i)); simpl; auto. apply put_public; auto.
Qed.

(* Observations are operation, slot addresses, and success or failure.
   Failure terminates the trace. There is no release operation. *)
Fixpoint trace (ops : list operation) (s : slots) : list (operation * bool) :=
  match ops with
  | [] => []
  | op :: rest =>
      match step s op with
      | None => [(op,false)]
      | Some next => (op,true) :: trace rest next
      end
  end.

Theorem opaque_trace_noninterference ops : forall a b,
  same_public a b -> trace ops a = trace ops b.
Proof.
  induction ops as [|op rest IH]; intros a b H; simpl; auto.
  pose proof (step_public a b op H) as R.
  destruct (step a op), (step b op); simpl in R; try contradiction; auto.
  f_equal. apply IH. exact R.
Qed.
