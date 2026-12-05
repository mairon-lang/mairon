(* Trusted issuance places an object identity in the invocation state.
   Ordinary code chooses no object name and has no issuance transition.
   The host's object table and authenticated delivery are model assumptions. *)
From Coq Require Import Bool Arith.
Definition input_id := nat.
Inductive protected (A : Type) := sealed : A -> protected A.
Arguments sealed {A} _.
Definition authority := option input_id.
Definition host_inputs := input_id -> option nat.

Inductive read_result :=
| denied
| supplied (credential : protected nat).

(* The payload selected before permanently consuming the grant. *)
Definition scoped_result (objects : host_inputs) (grant : authority) : read_result :=
  match grant with
  | None => denied
  | Some id =>
      match objects id with
      | None => denied
      | Some payload => supplied (sealed payload)
      end
  end.
Definition observation (result : read_result) :=
  match result with denied => false | supplied _ => true end.
Definition available (v : option nat) := match v with Some _ => true | None => false end.

Theorem successful_read_is_scoped objects grant payload :
  scoped_result objects grant = supplied (sealed payload) ->
  exists id, grant = Some id /\ objects id = Some payload.
Proof.
  destruct grant as [id|]; simpl; [|discriminate].
  destruct (objects id) as [v|] eqn:E; simpl; [|discriminate].
  intro H. inversion H; subst. exists id. auto.
Qed.

Theorem read_observations_independent a b grant :
  (forall id, available (a id) = available (b id)) ->
  observation (scoped_result a grant) = observation (scoped_result b grant).
Proof.
  intro H. destruct grant as [id|]; simpl; [|reflexivity].
  specialize (H id). destruct (a id), (b id); simpl in *; congruence.
Qed.
Definition read objects grant : read_result * authority :=
  (scoped_result objects grant, None).
Theorem consumed_permanently objects grant :
  read objects (snd (read objects grant)) = (denied,None).
Proof. reflexivity. Qed.