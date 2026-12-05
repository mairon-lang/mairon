(* Big-step reference semantics for the public integer native IR. IDs refer
   to resolved declarations. No rule is provided for an undefined operation. *)
From Coq Require Import List Arith Bool.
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
