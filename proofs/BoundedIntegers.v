(* Formal foundations for bounded integers:
   - Finite mathematical integer domains and families
   - Automatic representation selection and sufficiency (u8..u64, i8..i64)
   - Bit-level two's-complement encoding, sign/zero extension, narrowing, widening
   - Signed and unsigned interval arithmetic
   - Euclidean signed and unsigned division and remainder (matching x86-64 IDIV adjustment)
   - Mathematical comparison correspondence across signed/unsigned 64-bit domains
   - Modular numerical contracts

   Scope note: These theorems establish mathematical soundness of the abstract
   numerical, representation-transition, and comparison rules. Implementation-to-model
   correspondence with the Rust compiler and x86-64 instruction decoder remains an
   explicit trusted-computing-base boundary. *)

From Coq Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* 1. Finite mathematical integer domains and families *)

Record bounds := mk_bounds { lo : Z; hi : Z }.

Definition valid_bounds (b : bounds) : Prop := lo b <= hi b.

Definition in_bounds (b : bounds) (x : Z) : Prop := lo b <= x /\ x <= hi b.

Inductive num_family := Natural | Integer.

Definition in_family (f : num_family) (x : Z) : Prop :=
  match f with
  | Natural => 0 <= x
  | Integer => True
  end.

Theorem bounds_inhabited : forall b, valid_bounds b -> exists x, in_bounds b x.
Proof.
  intros [l h] H. unfold valid_bounds in H. simpl in H.
  exists l. unfold in_bounds. simpl. lia.
Qed.

(* 2. Native representations and automatic selection *)

Inductive int_rep := U8 | U16 | U32 | U64 | I8 | I16 | I32 | I64.

Definition rep_bits (r : int_rep) : Z :=
  match r with
  | U8 | I8 => 8
  | U16 | I16 => 16
  | U32 | I32 => 32
  | U64 | I64 => 64
  end.

Definition rep_signed (r : int_rep) : bool :=
  match r with
  | U8 | U16 | U32 | U64 => false
  | I8 | I16 | I32 | I64 => true
  end.

Definition rep_min (r : int_rep) : Z :=
  match r with
  | U8 | U16 | U32 | U64 => 0
  | I8 => -128
  | I16 => -32768
  | I32 => -2147483648
  | I64 => -9223372036854775808
  end.

Definition rep_max (r : int_rep) : Z :=
  match r with
  | U8 => 255
  | U16 => 65535
  | U32 => 4294967295
  | U64 => 18446744073709551615
  | I8 => 127
  | I16 => 32767
  | I32 => 2147483647
  | I64 => 9223372036854775807
  end.

Definition rep_contains (r : int_rep) (b : bounds) : Prop :=
  rep_min r <= lo b /\ hi b <= rep_max r.

Definition fits_rep_b (r : int_rep) (b : bounds) : bool :=
  (rep_min r <=? lo b) && (hi b <=? rep_max r).

Lemma fits_rep_b_true : forall r b,
  fits_rep_b r b = true <-> rep_contains r b.
Proof.
  intros r b. unfold fits_rep_b, rep_contains.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition select_rep (b : bounds) : option int_rep :=
  if hi b <? lo b then None
  else if 0 <=? lo b then
    if fits_rep_b U8 b then Some U8
    else if fits_rep_b U16 b then Some U16
    else if fits_rep_b U32 b then Some U32
    else if fits_rep_b U64 b then Some U64
    else None
  else
    if fits_rep_b I8 b then Some I8
    else if fits_rep_b I16 b then Some I16
    else if fits_rep_b I32 b then Some I32
    else if fits_rep_b I64 b then Some I64
    else None.

Theorem select_rep_sound : forall b r,
  select_rep b = Some r -> valid_bounds b /\ rep_contains r b.
Proof.
  intros b r H. unfold select_rep in H.
  destruct (hi b <? lo b) eqn:Eord; [discriminate|].
  apply Z.ltb_ge in Eord.
  destruct (0 <=? lo b) eqn:Enn.
  - destruct (fits_rep_b U8 b) eqn:E8;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E8]|].
    destruct (fits_rep_b U16 b) eqn:E16;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E16]|].
    destruct (fits_rep_b U32 b) eqn:E32;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E32]|].
    destruct (fits_rep_b U64 b) eqn:E64;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E64]|].
    discriminate.
  - destruct (fits_rep_b I8 b) eqn:E8;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E8]|].
    destruct (fits_rep_b I16 b) eqn:E16;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E16]|].
    destruct (fits_rep_b I32 b) eqn:E32;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E32]|].
    destruct (fits_rep_b I64 b) eqn:E64;
      [inversion H; subst; split; [exact Eord | apply fits_rep_b_true; exact E64]|].
    discriminate.
Qed.

Theorem rep_contains_member : forall r b x,
  rep_contains r b -> in_bounds b x -> rep_min r <= x /\ x <= rep_max r.
Proof.
  intros r b x [Hlo Hhi] [Hxlo Hxhi]. lia.
Qed.

(* 3. Bit-level encoding, sign/zero extension, narrowing, and intermediate widening *)

Definition mask (n : Z) (x : Z) : Z := x mod (2 ^ n).

Definition decode_unsigned (n : Z) (u : Z) : Z := u mod (2 ^ n).

Definition decode_signed (n : Z) (u : Z) : Z :=
  let v := u mod (2 ^ n) in
  if v <? 2 ^ (n - 1) then v else v - 2 ^ n.

Definition decode_rep (r : int_rep) (u : Z) : Z :=
  if rep_signed r then decode_signed (rep_bits r) u
  else decode_unsigned (rep_bits r) u.

Lemma zext_preserves_value : forall r x,
  rep_signed r = false ->
  rep_min r <= x <= rep_max r ->
  decode_unsigned (rep_bits r) (mask (rep_bits r) x) = x.
Proof.
  intros r x Hsign Hx.
  unfold decode_unsigned, mask.
  rewrite Z.mod_mod by (destruct r; simpl; lia).
  apply Z.mod_small.
  destruct r; simpl in *; try discriminate; lia.
Qed.

Lemma sext_preserves_value : forall r x,
  rep_signed r = true ->
  rep_min r <= x <= rep_max r ->
  decode_signed (rep_bits r) (mask (rep_bits r) x) = x.
Proof.
  intros r x Hsign Hx.
  unfold decode_signed, mask.
  rewrite Z.mod_mod by (destruct r; simpl; lia).
  destruct (Z_le_gt_dec 0 x) as [Hpos | Hneg].
  - rewrite Z.mod_small by (destruct r; simpl in *; try discriminate; lia).
    destruct (x <? 2 ^ (rep_bits r - 1)) eqn:Elt; [reflexivity|].
    apply Z.ltb_ge in Elt.
    destruct r; simpl in *; try discriminate; lia.
  - assert (Hmod : x mod (2 ^ rep_bits r) = x + 2 ^ rep_bits r).
    { rewrite <- (Z.mod_add x 1 (2 ^ rep_bits r)) by (destruct r; simpl; lia).
      rewrite Z.mul_1_l. apply Z.mod_small.
      destruct r; simpl in *; try discriminate; lia. }
    rewrite Hmod.
    destruct (x + 2 ^ rep_bits r <? 2 ^ (rep_bits r - 1)) eqn:Elt.
    + apply Z.ltb_lt in Elt.
      destruct r; simpl in *; try discriminate; lia.
    + lia.
Qed.

Theorem narrowing_preserves_value : forall r x,
  rep_min r <= x <= rep_max r ->
  decode_rep r (mask (rep_bits r) x) = x.
Proof.
  intros r x Hx. unfold decode_rep.
  destruct (rep_signed r) eqn:Hs.
  - apply sext_preserves_value; assumption.
  - apply zext_preserves_value; assumption.
Qed.

Lemma mask_nested : forall n x,
  (n = 8 \/ n = 16 \/ n = 32 \/ n = 64) ->
  mask n (mask 64 x) = mask n x.
Proof.
  intros n x Hn. unfold mask.
  assert (Hdiv : exists k, 2 ^ 64 = k * 2 ^ n /\ 0 < 2 ^ n).
  { destruct Hn as [-> | [-> | [-> | ->]]];
    [ exists (2 ^ 56) | exists (2 ^ 48) | exists (2 ^ 32) | exists 1 ];
    split; reflexivity || lia. }
  destruct Hdiv as [k [Hk Hpos]].
  pose proof (Z.div_mod x (2 ^ 64) ltac:(lia)) as Hdm.
  assert (Hx : x = x mod 2 ^ 64 + (x / 2 ^ 64 * k) * 2 ^ n).
  { rewrite Hdm at 1. rewrite Hk at 1. ring. }
  rewrite Hx at 2.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

Theorem narrowing_from_64_preserves_value : forall r x,
  rep_min r <= x <= rep_max r ->
  decode_rep r (mask (rep_bits r) (mask 64 x)) = x.
Proof.
  intros r x Hx.
  rewrite mask_nested by (destruct r; simpl; auto).
  apply narrowing_preserves_value. exact Hx.
Qed.

Theorem intermediate_widening_add_sound : forall r x y,
  (r = U64 \/ r = I64) ->
  rep_min r <= x + y <= rep_max r ->
  decode_rep r (mask 64 (mask 64 x + mask 64 y)) = x + y.
Proof.
  intros r x y Hr Hres.
  unfold mask. rewrite <- Z.add_mod by lia.
  destruct Hr as [-> | ->]; apply narrowing_preserves_value; exact Hres.
Qed.

Theorem intermediate_widening_sub_sound : forall r x y,
  (r = U64 \/ r = I64) ->
  rep_min r <= x - y <= rep_max r ->
  decode_rep r (mask 64 (mask 64 x - mask 64 y)) = x - y.
Proof.
  intros r x y Hr Hres.
  unfold mask. rewrite <- Zminus_mod.
  destruct Hr as [-> | ->]; apply narrowing_preserves_value; exact Hres.
Qed.

Theorem intermediate_widening_mul_sound : forall r x y,
  (r = U64 \/ r = I64) ->
  rep_min r <= x * y <= rep_max r ->
  decode_rep r (mask 64 (mask 64 x * mask 64 y)) = x * y.
Proof.
  intros r x y Hr Hres.
  unfold mask. rewrite <- Z.mul_mod by lia.
  destruct Hr as [-> | ->]; apply narrowing_preserves_value; exact Hres.
Qed.

(* 4. Signed and unsigned interval arithmetic *)

Theorem interval_add_sound : forall a b x y,
  in_bounds a x -> in_bounds b y ->
  in_bounds (mk_bounds (lo a + lo b) (hi a + hi b)) (x + y).
Proof.
  intros [al ah] [bl bh] x y [H1 H2] [H3 H4].
  unfold in_bounds in *. simpl in *. lia.
Qed.

Theorem interval_sub_sound : forall a b x y,
  in_bounds a x -> in_bounds b y ->
  in_bounds (mk_bounds (lo a - hi b) (hi a - lo b)) (x - y).
Proof.
  intros [al ah] [bl bh] x y [H1 H2] [H3 H4].
  unfold in_bounds in *. simpl in *. lia.
Qed.

(* The graph may fail to supply either endpoint independently. The fallback
   spans the analysis domain, not the graph's coefficient representation. *)
Definition intersect_difference (base : bounds) (lower upper : option Z) :=
  mk_bounds
    (Z.max (lo base) (match lower with Some n => n | None => -2^127 end))
    (Z.min (hi base) (match upper with Some n => n | None => 2^127-1 end)).

Theorem absent_difference_endpoint : forall base other,
  -2^127 <= lo base -> hi base <= 2^127-1 ->
  lo (intersect_difference base None other) = lo base /\
  hi (intersect_difference base other None) = hi base.
Proof.
  intros base other L H. split; [apply Z.max_l | apply Z.min_l]; assumption.
Qed.

Theorem interval_neg_sound : forall a x,
  in_bounds a x ->
  in_bounds (mk_bounds (- hi a) (- lo a)) (- x).
Proof.
  intros [al ah] x [H1 H2].
  unfold in_bounds in *. simpl in *. lia.
Qed.

Theorem interval_mul_sound : forall a b x y,
  in_bounds a x -> in_bounds b y ->
  let p1 := lo a * lo b in
  let p2 := lo a * hi b in
  let p3 := hi a * lo b in
  let p4 := hi a * hi b in
  in_bounds
    (mk_bounds (Z.min (Z.min p1 p2) (Z.min p3 p4))
               (Z.max (Z.max p1 p2) (Z.max p3 p4)))
    (x * y).
Proof.
  intros [al ah] [bl bh] x y [H1 H2] [H3 H4].
  unfold in_bounds in *. simpl in *.
  set (lo_m := Z.min (Z.min (al * bl) (al * bh)) (Z.min (ah * bl) (ah * bh))).
  set (hi_m := Z.max (Z.max (al * bl) (al * bh)) (Z.max (ah * bl) (ah * bh))).
  assert (Hlo1 : lo_m <= al * bl) by (unfold lo_m; lia).
  assert (Hlo2 : lo_m <= al * bh) by (unfold lo_m; lia).
  assert (Hlo3 : lo_m <= ah * bl) by (unfold lo_m; lia).
  assert (Hlo4 : lo_m <= ah * bh) by (unfold lo_m; lia).
  assert (Hhi1 : al * bl <= hi_m) by (unfold hi_m; lia).
  assert (Hhi2 : al * bh <= hi_m) by (unfold hi_m; lia).
  assert (Hhi3 : ah * bl <= hi_m) by (unfold hi_m; lia).
  assert (Hhi4 : ah * bh <= hi_m) by (unfold hi_m; lia).
  split.
  - destruct (Z_le_gt_dec 0 x) as [Hx | Hx].
    + assert (Hxy : x * bl <= x * y) by (apply Z.mul_le_mono_nonneg_l; lia).
      destruct (Z_le_gt_dec 0 bl) as [Hb | Hb].
      * assert (Hax : al * bl <= x * bl) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
      * assert (Hax : ah * bl <= x * bl) by (apply Z.mul_le_mono_nonpos_r; lia). lia.
    + assert (Hxy : x * bh <= x * y) by (apply Z.mul_le_mono_nonpos_l; lia).
      destruct (Z_le_gt_dec 0 bh) as [Hb | Hb].
      * assert (Hax : al * bh <= x * bh) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
      * assert (Hax : ah * bh <= x * bh) by (apply Z.mul_le_mono_nonpos_r; lia). lia.
  - destruct (Z_le_gt_dec 0 x) as [Hx | Hx].
    + assert (Hxy : x * y <= x * bh) by (apply Z.mul_le_mono_nonneg_l; lia).
      destruct (Z_le_gt_dec 0 bh) as [Hb | Hb].
      * assert (Hax : x * bh <= ah * bh) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
      * assert (Hax : x * bh <= al * bh) by (apply Z.mul_le_mono_nonpos_r; lia). lia.
    + assert (Hxy : x * y <= x * bl) by (apply Z.mul_le_mono_nonpos_l; lia).
      destruct (Z_le_gt_dec 0 bl) as [Hb | Hb].
      * assert (Hax : x * bl <= ah * bl) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
      * assert (Hax : x * bl <= al * bl) by (apply Z.mul_le_mono_nonpos_r; lia). lia.
Qed.

(* 5. Euclidean signed and unsigned division and remainder *)

(* Matches the x86-64 IDIV + remainder-adjustment sequence emitted by Shaper
   and decoded by Council: adjust truncated (quot, rem) when rem < 0. *)
Definition euclid_div (a b : Z) : Z :=
  let q := Z.quot a b in
  let r := Z.rem a b in
  if r <? 0 then (if 0 <? b then q - 1 else q + 1) else q.

Definition euclid_rem (a b : Z) : Z :=
  let r := Z.rem a b in
  if r <? 0 then (if 0 <? b then r + b else r - b) else r.

Lemma rem_abs_lt : forall a b, b <> 0 -> Z.abs (Z.rem a b) < Z.abs b.
Proof.
  intros a b Hnz.
  destruct (Z_le_gt_dec 0 a), (Z_le_gt_dec 0 b).
  - pose proof (Z.rem_bound_pos a b ltac:(lia) ltac:(lia)). lia.
  - rewrite <- (Z.opp_involutive b), Z.rem_opp_r by lia.
    pose proof (Z.rem_bound_pos a (-b) ltac:(lia) ltac:(lia)). lia.
  - rewrite <- (Z.opp_involutive a), Z.rem_opp_l by lia.
    pose proof (Z.rem_bound_pos (-a) b ltac:(lia) ltac:(lia)). lia.
  - rewrite <- (Z.opp_involutive a), <- (Z.opp_involutive b),
            Z.rem_opp_l, Z.rem_opp_r by lia.
    pose proof (Z.rem_bound_pos (-a) (-b) ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem euclid_div_rem_spec : forall a b,
  b <> 0 ->
  a = b * euclid_div a b + euclid_rem a b /\ 0 <= euclid_rem a b < Z.abs b.
Proof.
  intros a b Hnz.
  unfold euclid_div, euclid_rem.
  pose proof (Z.quot_rem' a b) as Hqr.
  pose proof (rem_abs_lt a b Hnz) as Habs.
  destruct (Z.rem a b <? 0) eqn:Hr.
  - apply Z.ltb_lt in Hr.
    destruct (0 <? b) eqn:Hb.
    + apply Z.ltb_lt in Hb. split; [rewrite Hqr at 1; ring | lia].
    + apply Z.ltb_ge in Hb. split; [rewrite Hqr at 1; ring | lia].
  - apply Z.ltb_ge in Hr. split; [exact Hqr | lia].
Qed.

Definition negative_part (b : bounds) := mk_bounds (lo b) (Z.min (-1) (hi b)).
Definition positive_part (b : bounds) := mk_bounds (Z.max 1 (lo b)) (hi b).
Definition hull (a b : bounds) := mk_bounds (Z.min (lo a) (lo b)) (Z.max (hi a) (hi b)).

Theorem nonzero_partition : forall b y,
  (in_bounds b y /\ y <> 0) <->
  (in_bounds (negative_part b) y \/ in_bounds (positive_part b) y).
Proof. intros; unfold in_bounds, negative_part, positive_part; simpl; lia. Qed.

Theorem empty_part_has_no_member : forall b y,
  ~ valid_bounds b -> ~ in_bounds b y.
Proof. unfold valid_bounds, in_bounds; intros; lia. Qed.

Theorem exclusion_survives_join : forall a b k x,
  (in_bounds a x /\ x <> k) \/ (in_bounds b x /\ x <> k) ->
  in_bounds (hull a b) x /\ x <> k.
Proof. unfold in_bounds, hull; simpl; intros; lia. Qed.

Theorem shifted_exclusion : forall x k delta : Z,
  x <> k -> x + delta <> k + delta.
Proof. intros; lia. Qed.

Theorem nonzero_guard_continuation : forall b x (zero_arm other_arm : Z -> Prop),
  in_bounds (negative_part b) x \/ in_bounds (positive_part b) x ->
  (x = 0 /\ zero_arm x) \/ (x <> 0 /\ other_arm x) ->
  other_arm x.
Proof.
  intros b x zero_arm other_arm part edge.
  apply (proj2 (nonzero_partition b x)) in part. tauto.
Qed.

(* The per-sign bound proofs are separate from physical IDIV safety. *)
Theorem partitioned_euclidean_bounds : forall a b nq nr pq pr x y,
  (forall u v, in_bounds a u -> in_bounds (negative_part b) v ->
    in_bounds nq (euclid_div u v) /\ in_bounds nr (euclid_rem u v)) ->
  (forall u v, in_bounds a u -> in_bounds (positive_part b) v ->
    in_bounds pq (euclid_div u v) /\ in_bounds pr (euclid_rem u v)) ->
  in_bounds a x -> in_bounds b y -> y <> 0 ->
  in_bounds (hull nq pq) (euclid_div x y) /\
  in_bounds (hull nr pr) (euclid_rem x y) /\
  x = y * euclid_div x y + euclid_rem x y /\ 0 <= euclid_rem x y < Z.abs y.
Proof.
  intros a b nq nr pq pr x y neg pos ax bin nz.
  pose proof (euclid_div_rem_spec x y nz) as spec.
  destruct (proj1 (nonzero_partition b y) (conj bin nz)) as [n|p].
  - specialize (neg x y ax n). unfold in_bounds, hull in *; simpl in *; lia.
  - specialize (pos x y ax p). unfold in_bounds, hull in *; simpl in *; lia.
Qed.

Theorem euclid_unique : forall a b q r,
  b <> 0 ->
  a = b * q + r ->
  0 <= r < Z.abs b ->
  q = euclid_div a b /\ r = euclid_rem a b.
Proof.
  intros a b q r Hnz Heq Hrem.
  destruct (euclid_div_rem_spec a b Hnz) as [Heq2 Hrem2].
  assert (Hdiff : b * (q - euclid_div a b) = euclid_rem a b - r).
  { rewrite Z.mul_sub_distr_l. lia. }
  assert (Habs : Z.abs (b * (q - euclid_div a b)) < Z.abs b) by (rewrite Hdiff; lia).
  rewrite Z.abs_mul in Habs.
  assert (Hq : q - euclid_div a b = 0).
  { destruct (Z.eq_dec (q - euclid_div a b) 0) as [H0 | Hneq]; [exact H0|].
    assert (Hge1 : 1 <= Z.abs (q - euclid_div a b)) by lia.
    assert (Hmul : Z.abs b * 1 <= Z.abs b * Z.abs (q - euclid_div a b))
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  rewrite Hq, Z.mul_0_r in Hdiff.
  lia.
Qed.

Theorem euclid_nonneg_agrees_with_unsigned : forall a b,
  0 <= a -> 0 < b ->
  euclid_div a b = a / b /\ euclid_rem a b = a mod b.
Proof.
  intros a b Ha Hb.
  destruct (euclid_unique a b (a / b) (a mod b)) as [Hq Hr].
  - lia.
  - apply Z.div_mod. lia.
  - pose proof (Z.mod_pos_bound a b Hb). lia.
  - split; symmetry; assumption.
Qed.

(* 6. Mathematical comparison correspondence *)

Inductive cmp_op := CEq | CNe | CLt | CLe | CGt | CGe.

Definition eval_cmp (op : cmp_op) (x y : Z) : bool :=
  match op with
  | CEq => x =? y
  | CNe => negb (x =? y)
  | CLt => x <? y
  | CLe => x <=? y
  | CGt => y <? x
  | CGe => y <=? x
  end.

Definition eval_u64_cmp (op : cmp_op) (ux uy : Z) : bool :=
  eval_cmp op (decode_unsigned 64 ux) (decode_unsigned 64 uy).

Definition eval_i64_cmp (op : cmp_op) (ux uy : Z) : bool :=
  eval_cmp op (decode_signed 64 ux) (decode_signed 64 uy).

Theorem unsigned_cmp_preserves_math : forall op a b x y,
  rep_contains U64 a -> rep_contains U64 b ->
  in_bounds a x -> in_bounds b y ->
  eval_u64_cmp op (mask 64 x) (mask 64 y) = eval_cmp op x y.
Proof.
  intros op a b x y Ha Hb Hx Hy.
  unfold eval_u64_cmp.
  pose proof (zext_preserves_value U64 x eq_refl (rep_contains_member U64 a x Ha Hx)) as Hdx.
  pose proof (zext_preserves_value U64 y eq_refl (rep_contains_member U64 b y Hb Hy)) as Hdy.
  cbn [rep_bits] in Hdx, Hdy.
  rewrite Hdx, Hdy.
  reflexivity.
Qed.

Theorem signed_cmp_preserves_math : forall op a b x y,
  rep_contains I64 a -> rep_contains I64 b ->
  in_bounds a x -> in_bounds b y ->
  eval_i64_cmp op (mask 64 x) (mask 64 y) = eval_cmp op x y.
Proof.
  intros op a b x y Ha Hb Hx Hy.
  unfold eval_i64_cmp.
  pose proof (sext_preserves_value I64 x eq_refl (rep_contains_member I64 a x Ha Hx)) as Hdx.
  pose proof (sext_preserves_value I64 y eq_refl (rep_contains_member I64 b y Hb Hy)) as Hdy.
  cbn [rep_bits] in Hdx, Hdy.
  rewrite Hdx, Hdy.
  reflexivity.
Qed.

(* Witnesses why equality/inequality also require a common 64-bit domain:
   -1 and 2^64 - 1 share identical 64-bit bit patterns while differing mathematically. *)
Theorem cross_sign_equality_aliasing :
  mask 64 (-1) = mask 64 18446744073709551615 /\ -1 <> 18446744073709551615.
Proof.
  split; [reflexivity | lia].
Qed.

(* 7. Modular numerical contracts *)

Theorem modular_numeric_contract : forall param_b ret_b arg_b (body : Z -> Z) x,
  (forall v, in_bounds param_b v -> in_bounds ret_b (body v)) ->
  lo param_b <= lo arg_b ->
  hi arg_b <= hi param_b ->
  in_bounds arg_b x ->
  in_bounds ret_b (body x).
Proof.
  intros param_b ret_b arg_b body x Hcallee Hlo Hhi [Hxlo Hxhi].
  apply Hcallee. unfold in_bounds. lia.
Qed.
