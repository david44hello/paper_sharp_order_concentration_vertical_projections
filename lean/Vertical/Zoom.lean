-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.Normalize
public import Vertical.Dilution

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology
namespace Vertical.Zoom

variable {d b : ℕ} {G : Geometry d b} {μ σ : Measure (Point d b)}
  {p : Point d b} {R r l U M : ℝ}

/-- Normalize the entire measure before restricting to the unit ball. -/
def rescale (G : Geometry d b) (μ : Measure (Point d b)) (p : Point d b) (R : ℝ) :
    Measure (Point d b) :=
  (ENNReal.ofReal (R ^ G.dim))⁻¹ • μ.map (G.zoom p R)

def zoomHomeomorph (G : Geometry d b) (p : Point d b) (hR : 0 < R) :
    Point d b ≃ₜ Point d b where
  toFun := G.zoom p R
  invFun q := (R • q.1 + p.1, fun i => q.2 i * R ^ (G.weight i) + p.2 i)
  left_inv q := by
    apply Prod.ext
    · simp only [Geometry.zoom, smul_inv_smul₀ hR.ne', sub_add_cancel]
    · funext i
      simp only [Geometry.zoom, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne', sub_add_cancel]
  right_inv q := by
    apply Prod.ext
    · simp only [Geometry.zoom, add_sub_cancel_right, inv_smul_smul₀ hR.ne']
    · funext i
      simp only [Geometry.zoom, add_sub_cancel_right, mul_div_cancel_right₀ _
        (Real.rpow_pos_of_pos hR _).ne']
  continuous_toFun := by unfold Geometry.zoom; fun_prop
  continuous_invFun := by fun_prop

lemma zoom_surjective (G : Geometry d b) (p : Point d b) (hR : 0 < R) :
    Function.Surjective (G.zoom p R) :=
  (zoomHomeomorph G p hR).surjective

lemma zoom_embedding (G : Geometry d b) (p : Point d b) (hR : 0 < R) :
    MeasurableEmbedding (G.zoom p R) :=
  (zoomHomeomorph G p hR).toMeasurableEquiv.measurableEmbedding

lemma zoom_center (G : Geometry d b) (p : Point d b) (R : ℝ) : G.zoom p R p = 0 := by
  simp [Geometry.zoom]
  rfl

lemma zoom_spatial (G : Geometry d b) (p : Point d b) (hR : 0 < R) (x y : Point d b) :
    ‖(G.zoom p R y).1 - (G.zoom p R x).1‖ = ‖y.1 - x.1‖ / R := by
  simp only [Geometry.zoom, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]

lemma zoom_target (G : Geometry d b) (p : Point d b) (hR : 0 < R) (x y : Point d b)
    (i : Fin b) :
    |(G.zoom p R y).2 i - (G.zoom p R x).2 i| =
      |y.2 i - x.2 i| / R ^ (G.weight i) := by
  simp only [Geometry.zoom, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hR _)]

lemma preimage_ball (G : Geometry d b) (p : Point d b) (hR : 0 < R)
    (x : Point d b) (hr : 0 ≤ r) :
    G.zoom p R ⁻¹' G.ball (G.zoom p R x) r = G.ball x (R * r) := by
  ext y
  simp only [mem_preimage, Geometry.ball, mem_ofPred_eq, zoom_spatial G p hR,
    zoom_target G p hR, div_lt_iff₀' hR, div_lt_iff₀' (Real.rpow_pos_of_pos hR _),
    Real.mul_rpow hR.le hr]

lemma restrict_ball (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) (hr : 0 ≤ r) :
    (rescale G μ p R).restrict (G.ball (G.zoom p R x) r) =
      (ENNReal.ofReal (R ^ G.dim))⁻¹ • (μ.restrict (G.ball x (R * r))).map (G.zoom p R) := by
  rw [rescale, Measure.restrict_smul, (zoom_embedding G p hR).restrict_map,
    preimage_ball G p hR x hr]

lemma source_eq_restrict (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) :
    G.source μ p R = (rescale G μ p R).restrict (G.ball 0 1) := by
  simpa only [Geometry.source, zoom_center, mul_one] using
    (restrict_ball μ G p hR p zero_le_one).symm

lemma mem_support (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) :
    G.zoom p R x ∈ (rescale G μ p R).support ↔ x ∈ μ.support := by
  have he := zoom_embedding G p hR
  have ho : IsOpenMap (G.zoom p R) := (zoomHomeomorph G p hR).isOpenMap
  have hc : Continuous (G.zoom p R) := (zoomHomeomorph G p hR).continuous
  rw [rescale, Geometry.smul_support (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
    Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  constructor
  · intro h s hs
    have h' := h _ (ho.image_mem_nhds hs)
    rwa [he.map_apply, preimage_image_eq _ he.injective] at h'
  · intro h s hs
    rw [he.map_apply]
    exact h _ (hc.continuousAt.preimage_mem_nhds hs)

lemma locallyFinite (hμ : IsLocallyFiniteMeasure μ) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) : IsLocallyFiniteMeasure (rescale G μ p R) := by
  constructor
  intro y
  obtain ⟨x, rfl⟩ := zoom_surjective G p hR y
  obtain ⟨s, hs, hfin⟩ := hμ.finiteAtNhds x
  have ho : IsOpenMap (G.zoom p R) := (zoomHomeomorph G p hR).isOpenMap
  have he := zoom_embedding G p hR
  refine ⟨_, ho.image_mem_nhds hs, ?_⟩
  rw [rescale, smul_apply, smul_eq_mul, he.map_apply, preimage_image_eq _ he.injective]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _))) hfin

lemma belowDiameter_iff (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (hr : 0 ≤ r) :
    G.belowDiameter (rescale G μ p R) r ↔ G.belowDiameter μ (R * r) := by
  unfold Geometry.belowDiameter
  rw [(zoom_surjective G p hR).exists]
  simp only [mem_support μ G p hR]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  rw [(zoom_surjective G p hR).exists]
  simp only [mem_support μ G p hR, zoom_spatial G p hR, zoom_target G p hR,
    lt_div_iff₀' hR, lt_div_iff₀' (Real.rpow_pos_of_pos hR _), Real.mul_rpow hR.le hr]

/-- The affine offset is translated and rescaled, with the same direction subspace. -/
lemma infDist_zoom (G : Geometry d b) (p : Point d b) (hR : 0 < R)
    (x : Point d b) (a : Space d) (V : Submodule ℝ (Space d)) :
    Metric.infDist ((G.zoom p R x).1 - R⁻¹ • (a - p.1)) (V : Set (Space d)) =
      R⁻¹ * Metric.infDist (x.1 - a) (V : Set (Space d)) := by
  have hv : R⁻¹ • (V : Set (Space d)) = (V : Set (Space d)) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv]
    exact V.smul_mem_iff hR.ne'
  have he := infDist_smul₀ R⁻¹ (V : Set (Space d)) (x.1 - a)
  rw [hv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at he
  simpa only [Geometry.zoom, ← smul_sub, sub_sub_sub_cancel_right] using he

/-- The two factors in the cost come from mass and squared spatial distance. -/
lemma planeCost_rescale (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) (hr : 0 ≤ r)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    Geometry.planeCost (rescale G μ p R) (G.ball (G.zoom p R x) r)
      (R⁻¹ • (a - p.1)) V =
    (ENNReal.ofReal (R ^ G.dim))⁻¹ * (ENNReal.ofReal ((R⁻¹)^2) *
      Geometry.planeCost μ (G.ball x (R * r)) a V) := by
  unfold Geometry.planeCost
  rw [restrict_ball μ G p hR x hr, lintegral_smul_measure, smul_eq_mul,
    (zoom_embedding G p hR).lintegral_map, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro y
  rw [infDist_zoom G p hR, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

lemma beta_factor (G : Geometry d b) (hR : 0 < R) (hr : 0 ≤ r) :
    ENNReal.ofReal ((R * r) ^ (-G.dim - 2)) =
      ENNReal.ofReal (r ^ (-G.dim - 2)) * ((ENNReal.ofReal (R ^ G.dim))⁻¹ *
        ENNReal.ofReal ((R⁻¹)^2)) := by
  rw [Real.mul_rpow hR.le hr, mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hr _),
    Real.rpow_sub hR, Real.rpow_neg hR.le, Real.rpow_two, div_eq_mul_inv, ← inv_pow,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _)]

/-- Reindexing the infimum by the bijective change of offsets gives exact invariance. -/
theorem betaSq_rescale (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) (hr : 0 ≤ r) :
    G.betaSq (rescale G μ p R) (G.zoom p R x) r = G.betaSq μ x (R * r) := by
  have hs : Function.Surjective (fun a : Space d => R⁻¹ • (a - p.1)) := by
    intro a
    exact ⟨R • a + p.1, by simp only [add_sub_cancel_right, inv_smul_smul₀ hR.ne']⟩
  unfold Geometry.betaSq
  rw [← hs.iInf_comp]
  refine iInf_congr fun a => iInf_congr fun V => iInf_congr fun _ => ?_
  rw [planeCost_rescale μ G p hR x hr, beta_factor G hR hr, mul_assoc, mul_assoc]

/-- Invariance of the logarithmic radius integral, for an arbitrary integrand.
The measurable embedding handles the possibly nonmeasurable infimum in betaSq. -/
lemma lintegral_radius (f : ℝ → ℝ≥0∞) (hR : 0 < R) (r : ℝ) :
    (∫⁻ t in Ioo (0 : ℝ) r, f (R * t) * ENNReal.ofReal t⁻¹) =
      ∫⁻ t in Ioo (0 : ℝ) (R * r), f t * ENNReal.ofReal t⁻¹ := by
  have he := measurableEmbedding_mulLeft₀ hR.ne'
  have hi : (R * ·) ⁻¹' Ioo 0 (R * r) = Ioo 0 r := by
    ext t
    simp only [mem_preimage, mem_Ioo, mul_pos_iff_of_pos_left hR, mul_lt_mul_iff_right₀ hR]
  conv_rhs =>
    rw [← Real.smul_map_volume_mul_left hR.ne', abs_of_pos hR,
      Measure.restrict_smul, he.restrict_map, hi, lintegral_smul_measure,
      smul_eq_mul, he.lintegral_map, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [mul_inv, ENNReal.ofReal_mul (inv_pos.mpr hR).le, ENNReal.ofReal_inv_of_pos hR,
    mul_left_comm (ENNReal.ofReal R) (f (R * t)), ← mul_assoc (ENNReal.ofReal R),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top, one_mul]

theorem squareIntegral_rescale (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) (hr : 0 ≤ r) :
    G.squareIntegral (rescale G μ p R) (G.zoom p R x) r =
      (ENNReal.ofReal (R ^ G.dim))⁻¹ * G.squareIntegral μ x (R * r) := by
  unfold Geometry.squareIntegral
  rw [restrict_ball μ G p hR x hr, lintegral_smul_measure, smul_eq_mul,
    (zoom_embedding G p hR).lintegral_map]
  congr 1
  apply lintegral_congr
  intro y
  rw [← lintegral_radius (G.betaSq μ y) hR r]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [betaSq_rescale μ G p hR y ht.1.le]

lemma rescale_ball (μ : Measure (Point d b)) (G : Geometry d b)
    (p : Point d b) (hR : 0 < R) (x : Point d b) (hr : 0 ≤ r) :
    rescale G μ p R (G.ball (G.zoom p R x) r) =
      (ENNReal.ofReal (R ^ G.dim))⁻¹ * μ (G.ball x (R * r)) := by
  rw [rescale, smul_apply, smul_eq_mul, (zoom_embedding G p hR).map_apply,
    preimage_ball G p hR x hr]

lemma rescale_bound (G : Geometry d b) (hR : 0 < R) (hr : 0 ≤ r) (c : ℝ) :
    (ENNReal.ofReal (R ^ G.dim))⁻¹ * ENNReal.ofReal (c * (R * r) ^ G.dim) =
      ENNReal.ofReal (c * r ^ G.dim) := by
  have hs := Real.rpow_pos_of_pos hR G.dim
  rw [Real.mul_rpow hR.le hr, mul_left_comm c, ENNReal.ofReal_mul hs.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Changing the center and units preserves both growth constants and the square bound. -/
theorem admissible_rescale (hμ : G.Admissible μ l U M) (p : Point d b) (hR : 0 < R) :
    G.Admissible (rescale G μ p R) l U M := by
  refine ⟨locallyFinite hμ.locallyFinite G p hR, ?_, hμ.lowerPos, hμ.ordered,
    hμ.squareNonneg, ?_, ?_⟩
  · rw [belowDiameter_iff μ G p hR le_rfl, mul_zero]
    exact hμ.diameter
  · intro y hy r hr hD
    obtain ⟨x, rfl⟩ := zoom_surjective G p hR y
    rw [mem_support μ G p hR] at hy
    rw [belowDiameter_iff μ G p hR hr.le] at hD
    obtain ⟨hl, hu⟩ := hμ.growth x hy _ (mul_pos hR hr) hD
    rw [rescale_ball μ G p hR x hr.le, ← rescale_bound G hR hr.le l,
      ← rescale_bound G hR hr.le U]
    exact ⟨mul_le_mul_right hl _, mul_le_mul_right hu _⟩
  · intro y hy r hr
    obtain ⟨x, rfl⟩ := zoom_surjective G p hR y
    rw [mem_support μ G p hR] at hy
    rw [squareIntegral_rescale μ G p hR x hr.le, ← rescale_bound G hR hr.le M]
    exact mul_le_mul_right (hμ.square x hy _ (mul_pos hR hr)) _

/-- A normalized source is the restriction of an admissible whole-space measure
to the unit ball at a support point, with diameter strictly greater than one. -/
theorem normalized (h : G.normalized l U M σ) :
    ∃ μ, G.Admissible μ l U M ∧ 0 ∈ μ.support ∧ G.belowDiameter μ 1 ∧
      σ = μ.restrict (G.ball 0 1) := by
  obtain ⟨μ, p, R, hμ, hp, hR, hD, rfl⟩ := h
  refine ⟨rescale G μ p R, admissible_rescale hμ p hR, ?_, ?_, source_eq_restrict μ G p hR⟩
  · simpa only [zoom_center] using (mem_support μ G p hR p).mpr hp
  · rwa [belowDiameter_iff μ G p hR zero_le_one, mul_one]

end Vertical.Zoom
