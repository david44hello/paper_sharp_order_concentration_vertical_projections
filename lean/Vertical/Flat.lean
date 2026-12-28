-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace Vertical.Flat

variable {d b : ℕ} (G : Geometry d b)

/-- Extend a vector by zero after its first `k` coordinates. -/
def spatial : Target G.k →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (fun j : Fin d => if h : j.val < G.k then x ⟨j.val, h⟩ else 0)
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply, Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    ext j
    simp only [PiLp.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

@[simp] lemma spatial_first (x : Target G.k) (i : Fin G.k) :
    spatial G x (i.castLE G.lt.le) = x i := by
  simp [spatial, i.isLt]

lemma spatial_injective : Function.Injective (spatial G) := by
  intro x y h
  funext i
  simpa using congrArg (fun z : Space d => z (i.castLE G.lt.le)) h

lemma finrank_range : Module.finrank ℝ (LinearMap.range (spatial G)) = G.k := by
  rw [LinearMap.finrank_range_of_inj (spatial_injective G)]
  simp [Target]

lemma coord_le_norm (x : Target G.k) (i : Fin G.k) :
    |x i| ≤ ‖spatial G x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spatial G x) (i.castLE G.lt.le)

/-- A deliberately coarse comparison which also handles the empty spatial block. -/
lemma norm_le (x : Target G.k) {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    ‖spatial G x‖ ≤ (d + 1 : ℝ) * r := by
  have hc (j : Fin d) : |spatial G x j| ≤ r := by
    change |if h : j.val < G.k then x ⟨j.val, h⟩ else 0| ≤ r
    split
    · exact hx _
    · simpa
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq.mpr
      ((hc i).trans (le_abs_self r))
    _ = (d : ℝ) * r ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ)]) (sq_nonneg _)

abbrev Domain := Target G.k × Target b

def embed (x : Domain G) : Point d b := (spatial G x.1, x.2)

lemma continuous_embed : Continuous (embed G) :=
  ((spatial G).continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd

def cube (n : ℕ) : Set (Target n) := Icc (fun _ => -2) (fun _ => 2)

def box : Set (Domain G) := cube G.k ×ˢ cube b

def μ : Measure (Point d b) := (volume.restrict (box G)).map (embed G)

lemma compact_box : IsCompact (box G) := isCompact_Icc.prod isCompact_Icc

instance finite : IsFiniteMeasure (μ G) := by
  have : IsFiniteMeasure (volume.restrict (box G)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact_box G).measure_lt_top⟩
  unfold μ
  infer_instance

lemma support_subset : (μ G).support ⊆ embed G '' box G := by
  have hc := (compact_box G).image (continuous_embed G)
  apply Measure.support_subset_of_isClosed hc.isClosed
  rw [mem_ae_iff, μ, Measure.map_apply (continuous_embed G).measurable
    hc.isClosed.measurableSet.compl, Measure.restrict_apply
      ((continuous_embed G).measurable hc.isClosed.measurableSet.compl)]
  exact measure_mono_null (fun x hx => (hx.1 ⟨x, hx.2, rfl⟩).elim) (measure_empty)

lemma compact_support : IsCompact (μ G).support :=
  ((compact_box G).image (continuous_embed G)).of_isClosed_subset
    (μ G).isClosed_support (support_subset G)

lemma zero_interior : (0 : Domain G) ∈ interior (box G) := by
  have h (n : ℕ) : cube n ∈ 𝓝 (0 : Target n) :=
    pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num)
  exact mem_interior_iff_mem_nhds.mpr (prod_mem_nhds (h G.k) (h b))

lemma support_eq : (μ G).support = embed G '' box G := by
  refine Subset.antisymm (support_subset G) (image_subset_iff.mpr ?_)
  have hi : interior (box G) ⊆ embed G ⁻¹' (μ G).support := by
    intro x hx
    have hs : x ∈ (volume.restrict (box G)).support :=
      Measure.interior_inter_support ⟨hx, by simp [Measure.support_eq_univ]⟩
    rw [mem_preimage, Measure.mem_support_iff_forall]
    intro s hs'
    exact ((Measure.mem_support_iff_forall x).mp hs _
      ((continuous_embed G).continuousAt.preimage_mem_nhds hs')).trans_le
      (Measure.le_map_apply (continuous_embed G).measurable.aemeasurable s)
  have hc : Convex ℝ (box G) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hcl := closure_minimal hi ((μ G).isClosed_support.preimage (continuous_embed G))
  rwa [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0, zero_interior G⟩,
    (compact_box G).isClosed.closure_eq] at hcl

lemma zero_support : (0 : Point d b) ∈ (μ G).support := by
  rw [support_eq]
  exact ⟨0, interior_subset (zero_interior G), Prod.ext (map_zero (spatial G)) rfl⟩

lemma below_one {R : ℝ} (hR : 0 ≤ R) (h1 : R ≤ 1) : G.belowDiameter (μ G) R := by
  let z : Domain G := (0, fun _ => 2)
  have hz : embed G z ∈ (μ G).support := by
    rw [support_eq]
    exact ⟨z, ⟨(interior_subset (zero_interior G)).1,
      fun _ => by norm_num [z], fun _ => le_rfl⟩, rfl⟩
  let i : Fin b := ⟨0, G.pos⟩
  refine ⟨0, zero_support G, embed G z, hz, Or.inr ⟨i, ?_⟩⟩
  apply (Real.rpow_le_one hR h1 (zero_le_one.trans (G.ge i))).trans_lt
  norm_num [embed, z]

/-- A uniform upper bound for the diameter and a convenient factor for shrinking boxes. -/
def scale (d : ℕ) : ℝ := 4 * (d + 1 : ℝ)

lemma scale_gt_one : 1 < scale d := by unfold scale; linarith [(Nat.cast_nonneg (α := ℝ) d)]

lemma cube_dist {n : ℕ} {x y : Target n} (hx : x ∈ cube n) (hy : y ∈ cube n) (i : Fin n) :
    |y i - x i| ≤ 4 := by
  have h₁ : -2 ≤ x i := hx.1 i
  have h₂ : x i ≤ 2 := hx.2 i
  have h₃ : -2 ≤ y i := hy.1 i
  have h₄ : y i ≤ 2 := hy.2 i
  rw [abs_le]
  constructor <;> linarith

lemma radius_lt_scale {R : ℝ} (h : G.belowDiameter (μ G) R) : R < scale d := by
  obtain ⟨p, hp, q, hq, hdist⟩ := h
  obtain ⟨x, hx, rfl⟩ := support_subset G hp
  obtain ⟨y, hy, rfl⟩ := support_subset G hq
  rcases hdist with hs | ⟨i, hi⟩
  · change R < ‖spatial G y.1 - spatial G x.1‖ at hs
    rw [← map_sub] at hs
    have hle := norm_le G (y.1 - x.1) (by norm_num : (0 : ℝ) ≤ 4)
      (cube_dist hx.1 hy.1)
    exact hs.trans_le (hle.trans_eq (mul_comm _ _))
  · by_contra! hR
    have h₄ : (4 : ℝ) ≤ scale d := by
      unfold scale
      linarith [(Nat.cast_nonneg (α := ℝ) d)]
    exact (hi.trans_le (cube_dist hx.2 hy.2 i)).not_ge
      (h₄.trans (hR.trans (Real.self_le_rpow_of_one_le (scale_gt_one.le.trans hR) (G.ge i))))

lemma beta_zero (p : Point d b) (R : ℝ) : G.betaSq (μ G) p R = 0 := by
  let V := LinearMap.range (spatial G)
  have hz : Geometry.planeCost (μ G) (G.ball p R) 0 V = 0 := by
    unfold Geometry.planeCost
    rw [← lintegral_zero (μ := (μ G).restrict (G.ball p R))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ G))] with q hq
    obtain ⟨x, _, rfl⟩ := support_subset G hq
    have hx : (embed G x).1 ∈ (V : Set (Space d)) := ⟨x.1, rfl⟩
    rw [sub_zero, Metric.infDist_zero_of_mem hx]
    simp
  apply nonpos_iff_eq_zero.mp
  unfold Geometry.betaSq
  refine iInf_le_of_le 0 (iInf_le_of_le V (iInf_le_of_le (finrank_range G) ?_))
  rw [hz, mul_zero]

lemma square_zero (p : Point d b) (R : ℝ) : G.squareIntegral (μ G) p R = 0 := by
  simp [Geometry.squareIntegral, beta_zero]

/-- A closed rectangle specified by a lower corner and the vector of side lengths. -/
def rect {n : ℕ} (x w : Target n) : Set (Target n) := Icc x (x + w)

lemma volume_rect {n : ℕ} (x w : Target n) (hw : ∀ i, 0 ≤ w i) :
    volume (rect x w) = ENNReal.ofReal (∏ i, w i) := by
  simp [rect, Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i)]

lemma volume_rect_const {n : ℕ} (x : Target n) {r : ℝ} (hr : 0 ≤ r) :
    volume (rect x (fun _ => r)) = ENNReal.ofReal (r ^ n) := by
  rw [volume_rect x _ (fun _ => hr)]
  simp

/-- The time side lengths scale with their individual weights. -/
def tile (x : Domain G) (c R : ℝ) : Set (Domain G) :=
  rect x.1 (fun _ => c * R) ×ˢ rect x.2 (fun i => c * R ^ G.weight i)

lemma volume_tile (x : Domain G) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) :
    volume (tile G x c R) = ENNReal.ofReal (c ^ (G.k + b) * R ^ G.dim) := by
  rw [tile, Measure.volume_eq_prod, Measure.prod_prod, volume_rect_const _ (mul_nonneg hc hR.le),
    volume_rect _ _ (fun _ => mul_nonneg hc (Real.rpow_nonneg hR.le _)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos hR, Geometry.dim, Real.rpow_add hR, Real.rpow_natCast,
    pow_add, mul_pow]
  ring

lemma measurable_ball (p : Point d b) (R : ℝ) : MeasurableSet (G.ball p R) := by
  unfold Geometry.ball
  rw [ofPred_and]
  refine MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const) ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const

lemma mass (p : Point d b) (R : ℝ) :
    μ G (G.ball p R) = volume ((embed G ⁻¹' G.ball p R) ∩ box G) := by
  rw [μ, Measure.map_apply (continuous_embed G).measurable (measurable_ball G p R),
    Measure.restrict_apply' (compact_box G).measurableSet]

lemma mem_outer {n : ℕ} {x y r : Target n} (hy : ∀ i, |y i - x i| < r i) :
    y ∈ rect (x - r) (fun i => 2 * r i) := by
  constructor
  · intro i
    change x i - r i ≤ y i
    linarith [(abs_lt.mp (hy i)).1]
  · intro i
    change y i ≤ x i - r i + 2 * r i
    linarith [(abs_lt.mp (hy i)).2]

lemma mass_upper (x : Domain G) {R : ℝ} (hR : 0 < R) :
    μ G (G.ball (embed G x) R) ≤ ENNReal.ofReal (2 ^ (G.k + b) * R ^ G.dim) := by
  let z : Domain G := (x.1 - (fun _ => R), x.2 - (fun i => R ^ G.weight i))
  rw [mass, ← volume_tile G z (by norm_num : (0 : ℝ) ≤ 2) hR]
  apply measure_mono
  rintro y ⟨⟨hs, ht⟩, _⟩
  change ‖spatial G y.1 - spatial G x.1‖ < R at hs
  rw [← map_sub] at hs
  exact ⟨mem_outer (x := x.1) (r := fun _ => R)
    (fun i => (coord_le_norm G (y.1 - x.1) i).trans_lt hs),
    mem_outer (x := x.2) (r := fun i => R ^ G.weight i) ht⟩

/-- Slide the lower corner inward at the left boundary. -/
def corner {n : ℕ} (x w : Target n) : Target n := fun i => max (-2) (x i - w i)

lemma mem_inner {n : ℕ} {x y w : Target n} (hx : x ∈ cube n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hy : y ∈ rect (corner x w) w) :
    y ∈ cube n ∧ ∀ i, |y i - x i| ≤ w i := by
  have h₁ (i : Fin n) : max (-2) (x i - w i) ≤ y i := hy.1 i
  have h₂ (i : Fin n) : y i ≤ max (-2) (x i - w i) + w i := hy.2 i
  have h₃ (i : Fin n) : -2 ≤ x i := hx.1 i
  have h₄ (i : Fin n) : x i ≤ 2 := hx.2 i
  refine ⟨⟨fun i => (le_max_left _ _).trans (h₁ i), fun i => ?_⟩, fun i => ?_⟩
  · refine (h₂ i).trans (le_sub_iff_add_le.mp (max_le ?_ ?_))
    · linarith [(hw i).2]
    · linarith [h₄ i]
  · rw [abs_le]
    constructor
    · linarith [(le_max_right _ _).trans (h₁ i)]
    · have hm : max (-2) (x i - w i) ≤ x i :=
        max_le (h₃ i) (sub_le_self _ (hw i).1)
      linarith [h₂ i]

lemma shrink {R : ℝ} (hR : 0 < R) :
    0 < R / scale d ∧ R / scale d < R ∧ (d + 1 : ℝ) * (R / scale d) < R := by
  have hD : 0 < scale d := zero_lt_one.trans scale_gt_one
  refine ⟨div_pos hR hD, div_lt_self hR scale_gt_one, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hD, mul_comm _ R]
  apply mul_lt_mul_of_pos_left _ hR
  unfold scale
  linarith [(Nat.cast_nonneg (α := ℝ) d)]

lemma mass_lower {x : Domain G} (hx : x ∈ box G) {R : ℝ} (hR : 0 < R)
    (hD : G.belowDiameter (μ G) R) :
    ENNReal.ofReal ((scale d ^ G.dim)⁻¹ * R ^ G.dim) ≤ μ G (G.ball (embed G x) R) := by
  let r := R / scale d
  have hs : 0 < scale d := zero_lt_one.trans scale_gt_one
  obtain ⟨hr, hrR, hrk⟩ := shrink (d := d) hR
  have hr1 : r ≤ 1 := (div_le_one hs).mpr (radius_lt_scale G hD).le
  let w : Target b := fun i => r ^ G.weight i
  let z : Domain G := (corner x.1 (fun _ => r), corner x.2 w)
  have hv : volume (tile G z 1 r) = ENNReal.ofReal ((scale d ^ G.dim)⁻¹ * R ^ G.dim) := by
    rw [volume_tile G z zero_le_one hr, one_pow, one_mul, Real.div_rpow hR.le hs.le,
      div_eq_inv_mul]
  rw [← hv, mass]
  apply measure_mono
  intro y hy
  simp only [tile, one_mul, mem_prod] at hy
  obtain ⟨hys, hxs⟩ := mem_inner (w := fun _ => r) hx.1 (fun _ => ⟨hr.le, hr1⟩) hy.1
  have hw (i : Fin b) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨Real.rpow_nonneg hr.le _, Real.rpow_le_one hr.le hr1 (zero_le_one.trans (G.ge i))⟩
  obtain ⟨hyt, hxt⟩ := mem_inner hx.2 hw hy.2
  refine ⟨⟨?_, fun i => (hxt i).trans_lt ?_⟩, hys, hyt⟩
  · change ‖spatial G y.1 - spatial G x.1‖ < R
    rw [← map_sub]
    exact (norm_le G (y.1 - x.1) hr.le hxs).trans_lt hrk
  · exact Real.rpow_lt_rpow hr.le hrR (zero_lt_one.trans_le (G.ge i))

/-- A single regularity threshold for all choices of the square budget. -/
def threshold : ℝ := max 1 (max (scale d ^ G.dim) (2 ^ (G.k + b)))

lemma one_le_threshold : 1 ≤ threshold G := le_max_left _ _

theorem admissible {A M : ℝ} (hA : threshold G ≤ A) (hM : 0 ≤ M) :
    G.Admissible (μ G) A⁻¹ A M := by
  have hA1 : 1 ≤ A := (one_le_threshold G).trans hA
  have hAl : scale d ^ G.dim ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hAu : 2 ^ (G.k + b) ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  have hs : 0 < scale d := zero_lt_one.trans scale_gt_one
  refine ⟨inferInstance, below_one G le_rfl zero_le_one,
    inv_pos.mpr (zero_lt_one.trans_le hA1), (inv_le_one_of_one_le₀ hA1).trans hA1, hM, ?_, ?_⟩
  · intro p hp R hR hD
    obtain ⟨x, hx, rfl⟩ := support_subset G hp
    have hpow : 0 ≤ R ^ G.dim := Real.rpow_nonneg hR.le _
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) hAl) hpow)).trans (mass_lower G hx hR hD),
      (mass_upper G x hR).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hAu hpow))⟩
  · intro p _ R _
    rw [square_zero]
    exact bot_le

/-- The fixed source used for every parameter, centered at the origin at radius one. -/
def σ : Measure (Point d b) := G.source (μ G) 0 1

theorem patches : G.patches (μ G) := by
  refine ⟨LinearMap.range (spatial G), fun _ _ => 0, finrank_range G, ?_⟩
  filter_upwards [(Measure.support_mem_ae (μ := μ G))] with p hp
  obtain ⟨x,_,rfl⟩ := support_subset G hp
  refine ⟨0,0,?_⟩
  rw [sub_zero]
  exact ⟨x.1,rfl⟩

theorem compactExample {A M : ℝ} (hA : threshold G ≤ A) (hM : 0 ≤ M) :
    G.compactExample A M (σ G) :=
  ⟨μ G, 0, 1, admissible G hA hM, compact_support G, patches G, zero_support G, one_pos,
    below_one G zero_le_one le_rfl, rfl⟩

lemma source_eq : σ G = (μ G).restrict (G.ball 0 1) := by
  have hz : G.zoom 0 1 = id := by
    funext p
    ext <;> simp [Geometry.zoom]
  simp [σ, Geometry.source, hz]

lemma rect_zero_abs {n : ℕ} {x : Target n} {r : ℝ} (hx : x ∈ rect 0 (fun _ => r)) (i : Fin n) :
    |x i| ≤ r := by
  rw [abs_of_nonneg (show 0 ≤ x i from hx.1 i)]
  simpa using hx.2 i

lemma mem_cube_of_abs {n : ℕ} {x : Target n} (hx : ∀ i, |x i| < 1) : x ∈ cube n := by
  constructor
  · intro i
    change -2 ≤ x i
    linarith [(abs_lt.mp (hx i)).1]
  · intro i
    change x i ≤ 2
    linarith [(abs_lt.mp (hx i)).2]

/-- The projected restriction dominates a fixed positive multiple of volume on the
open time cube.  The spatial factor is the volume of a single inscribed box. -/
theorem projected_lower {F : Set (Target b)} (hF : MeasurableSet F)
    (hsmall : ∀ y ∈ F, ∀ i, |y i| < 1) :
    ENNReal.ofReal ((1 / scale d) ^ G.k) * volume F ≤ ((σ G).map Prod.snd) F := by
  obtain ⟨hr, hr1, hrk⟩ := shrink (d := d) one_pos
  let S := rect (0 : Target G.k) (fun _ => 1 / scale d)
  have hv : volume (S ×ˢ F) = ENNReal.ofReal ((1 / scale d) ^ G.k) * volume F := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_rect_const _ hr.le]
  rw [← hv, source_eq, Measure.map_apply measurable_snd hF,
    Measure.restrict_apply (measurable_snd hF), μ, Measure.map_apply
      (continuous_embed G).measurable ((measurable_snd hF).inter (measurable_ball G 0 1)),
    Measure.restrict_apply' (compact_box G).measurableSet]
  apply measure_mono
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hx' (i : Fin G.k) := (rect_zero_abs hx i).trans_lt hr1
  have hy' := hsmall y hy
  refine ⟨⟨hy, ?_, fun i => ?_⟩, mem_cube_of_abs hx', mem_cube_of_abs hy'⟩
  · change ‖spatial G x - 0‖ < 1
    rw [sub_zero]
    exact (norm_le G x hr.le (rect_zero_abs hx)).trans_lt hrk
  · change |y i - 0| < (1 : ℝ) ^ G.weight i
    simpa using hy' i

/-- For a power above one the proposed upper bound is smaller than the
linear lower bound on a sufficiently small time cube. -/
lemma small_cube {t C m : ℝ} (hb : 0 < b) (ht : 1 < t) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C * (δ ^ b) ^ t < m * δ ^ b := by
  have ht' : 0 < t - 1 := sub_pos.mpr ht
  have hc : Continuous (fun δ : ℝ => C * (δ ^ b) ^ (t - 1)) :=
    continuous_const.mul ((Real.continuous_rpow_const ht'.le).comp (continuous_id.pow b))
  have h0 : C * ((0 : ℝ) ^ b) ^ (t - 1) < m := by
    rw [zero_pow hb.ne', Real.zero_rpow ht'.ne', mul_zero]
    exact hm
  have h : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), C * (δ ^ b) ^ (t - 1) < m :=
    hc.continuousAt.eventually (eventually_lt_nhds h0)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ1, hlt⟩ := (hp.and (((eventually_lt_nhds one_pos).and h).filter_mono
    nhdsWithin_le_nhds)).exists
  have hv : 0 < δ ^ b := pow_pos hδ _
  refine ⟨δ, hδ, hδ1, ?_⟩
  have he := mul_lt_mul_of_pos_right hlt hv
  rwa [mul_assoc, Real.rpow_sub_one hv.ne', div_mul_cancel₀ _ hv.ne'] at he

theorem not_powerBound {t C : ℝ} (ht : 1 < t) (hC : 0 < C) :
    ¬ powerBound ((σ G).map Prod.snd) t C := by
  have hs : 0 < scale d := zero_lt_one.trans scale_gt_one
  have hm : 0 < (1 / scale d) ^ G.k := by positivity
  obtain ⟨δ, hδ, hδ1, hlt⟩ := small_cube (C := C) G.pos ht hm
  let F := rect (0 : Target b) (fun _ => δ)
  have hF : MeasurableSet F := measurableSet_Icc
  have hlow := projected_lower G hF (fun _ hy i => (rect_zero_abs hy i).trans_lt hδ1)
  intro h
  have hle := hlow.trans (h F hF)
  have hv : 0 < δ ^ b := pow_pos hδ _
  rw [volume_rect_const _ hδ.le, ← ENNReal.ofReal_mul hm.le,
    ENNReal.ofReal_rpow_of_nonneg hv.le (zero_lt_one.trans ht).le,
    ← ENNReal.ofReal_mul hC.le] at hle
  exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hm hv)).mpr hlt).not_ge hle

/-- The compact flat obstruction in Theorem 1.2. The same source works for
all regularity constants above the threshold and all nonnegative square budgets. -/
theorem exists_compactExample_not_powerBound :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ M : ℝ, 0 ≤ M →
      ∀ t > (1 : ℝ), ∀ C > (0 : ℝ), ∃ ν : Measure (Point d b),
        G.compactExample A M ν ∧ ¬ powerBound (ν.map Prod.snd) t C := by
  refine ⟨threshold G, one_le_threshold G, ?_⟩
  intro A hA M hM t ht C hC
  exact ⟨σ G, compactExample G hA hM, not_powerBound G ht hC⟩

end Vertical.Flat
