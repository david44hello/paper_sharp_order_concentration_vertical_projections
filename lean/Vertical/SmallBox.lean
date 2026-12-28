-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxCell

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical.SmallBox
open GridGeometry Standardize

variable {d b : ℕ} {G : Geometry d b} {μ ν : Measure (Point d b)}
  {g ψ : Point d b → ℝ} {l U M r m e C : ℝ} {h s : ℕ}
  {t j : Shift d b} {a c : Index d b} {S J Q : Set (Point d b)}
  {center : Space d} {V : Submodule ℝ (Space d)}

/-- The entire layer in one translation. Disjointness is used separately
for the plane integral and for every term of the weighted series. -/
theorem layer_estimate [IsProbabilityMeasure (reweighted μ g)]
    (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hg : Integrable g μ) (hg₀ : 0 ≤ g) (hgm : Measurable g)
    (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h)
    (hs₁ : r / (4 * K (d + b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d + b))))
    (he : 0 ≤ e) (hmin : Plane.IsMinimizer G μ (box G t h a) center V) (i : Fin (G.k + 2))
    (j : Shift d b) :
    (∑ c ∈ layer G μ t h a s j,
      contribution G (input G r (reweighted μ g)) r i (quarter G t h a) (box G j s c) m
        (clip center V h e)) ≤
      coefficient G l r m ((reweighted μ g).real (box G t h a)) *
        (L h ^ G.dim * BoxCost.boxCostReal G μ (box G t h a) (L h)) +
      Local.comparisonConst d * e * error G j μ g s (box G t h a) := by
  let := hμ.locallyFinite
  have hsub := fun c (hc : c ∈ layer G μ t h a s j) => layer_subset hr hm hh hs₂ hc
  have hi := integrable_clip_sq (center := center) (V := V) (h := h)
    he (Mart.measure_box_lt_top G t μ h a).ne
  have hs := sum_boxes_le hsub hi (fun _ => sq_nonneg _)
  refine (Finset.sum_le_sum (s := layer G μ t h a s j) (fun c hc =>
    cell_estimate (center := center) (V := V) hμ hD hg hg₀ hgm hr hm hh hs₁ hs₂ he i hc)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hs.trans (clip_integral_le he hmin))
    (coefficient_nonneg G hμ.lowerPos hr m measureReal_nonneg))
    (mul_le_mul_of_nonneg_left (sum_error_le hg hg₀ hsub)
      (mul_nonneg (Local.comparisonConst_pos d).le he))

theorem smallBoxConstant_pos (G : Geometry d b) : 0 < smallBoxConstant G :=
  (Local.comparisonConst_pos d).trans_le (le_max_right _ _)

theorem absorb_scale (G : Geometry d b) {q B D : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hm : 1 ≤ m) (hu : L h < 64 * m * r) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    (Fintype.card (Shift d b) : ℝ) * (coefficient G l r m q * (L h ^ G.dim * B)) +
      Local.comparisonConst d * e * D ≤
      smallBoxConstant G * (m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * q * B / l + e * D) := by
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hpow := Real.rpow_le_rpow (L_pos h).le hu.le (BoxCost.dim_nonneg G)
  rw [Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by norm_num) hm₀.le] at hpow
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (Fintype.card (Shift d b) : ℝ) * (coefficient G l r m q *
          ((64 : ℝ) ^ G.dim * m ^ G.dim * r ^ G.dim * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hB) (coefficient_nonneg G hl hr m hq))
          (Nat.cast_nonneg _)
      _ = ((Fintype.card (Shift d b) : ℝ) * 2 * prefactor G * (64 : ℝ) ^ G.dim /
          massFactor G) * (m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * q * B / l) := by
        have hf := massFactor_pos G
        have hpr := Real.rpow_pos_of_pos hr G.dim
        unfold coefficient gain
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg he hD)

/-- Sum the whole layer over all shifts, keeping the increment integrals inside Q. -/
theorem second_grid [IsProbabilityMeasure (reweighted μ g)]
    (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hg : Integrable g μ) (hg₀ : 0 ≤ g) (hgm : Measurable g)
    (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h) (hu : L h < 64 * m * r)
    (hs₁ : r / (4 * K (d + b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d + b))))
    (he : 0 ≤ e) (hmin : Plane.IsMinimizer G μ (box G t h a) center V) (i : Fin (G.k + 2)) :
    contribution G (input G r (reweighted μ g)) r i (quarter G t h a) univ m
      (clip center V h e) ≤
      smallBoxConstant G *
        (m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * (reweighted μ g).real (box G t h a) *
          BoxCost.boxCostReal G μ (box G t h a) (L h) / l +
        e * ∑ j : Shift d b, error G j μ g s (box G t h a)) := by
  have hν : reweighted μ g ≪ μ := withDensity_absolutelyContinuous _ _
  refine (contribution_le_layer hν hr hm hh he i s).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    layer_estimate hμ hD hg hg₀ hgm hr hm hh hs₁ hs₂ he hmin i j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  exact absorb_scale G hμ.lowerPos hr hm hu he measureReal_nonneg BoxCost.boxCostReal_nonneg
    (Finset.sum_nonneg fun _ _ => error_nonneg)

theorem probability_scaled (G : Geometry d b) (r : ℝ)
    (hg : Integrable g μ) (hg₀ : 0 ≤ g) (h1 : ∫ p, g p ∂μ = 1) :
    IsProbabilityMeasure ((μ.withDensity fun p => ENNReal.ofReal (g p)).map (scale G r)) := by
  let := probability_reweighted hg hg₀ h1
  exact probability_input G r (reweighted μ g)

/-- Section 4, before the sum over outer boxes. No support restriction on g is
needed here. The second generation is fixed independently of the translation. -/
theorem second_grid_contribution
    (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hg : Integrable g μ) (hg₀ : 0 ≤ g) (hgm : Measurable g) (h1 : ∫ p, g p ∂μ = 1)
    (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h) (hu : L h < 64 * m * r)
    (hs₁ : r / (4 * K (d + b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d + b))))
    (he : 0 ≤ e) (hmin : Plane.IsMinimizer G μ (box G t h a) center V)
    (i : Fin (G.k + 2)) :
    let ν := μ.withDensity fun p => ENNReal.ofReal (g p)
    let η := ν.map (scale G r)
    let _ : IsProbabilityMeasure η := probability_scaled G r hg hg₀ h1
    let law := Shell.joint η (G.k + 1) (Shell.reference (E d b))
    let Q := box G t h a
    let W := unscale G r ⁻¹' quarter G t h a
    let ψ := fun p : Point d b => min (Plane.deviation center V (L h) p) e
    (∫ x in Shell.event i W univ m, ψ (unscale G r (x.2 i)) ^ 2 ∂law) ≤
      smallBoxConstant G *
        (m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * ν.real Q *
          BoxCost.boxCostReal G μ Q (L h) / l +
        e * ∑ j : Shift d b, ∑' k : ℕ, LocalRoot.dyadic k *
          ∫ p in Q, Mart.increment G j μ g (s + k) p ∂μ) := by
  let := probability_reweighted hg hg₀ h1
  have hr : 0 < r := (mul_pos_iff_of_pos_left (show 0 < 64 * m by
    have hm' := zero_lt_one.trans_le hm
    positivity)).mp ((L_pos h).trans hu)
  have H := second_grid hμ hD hg hg₀ hgm hr hm hh hu hs₁ hs₂ he hmin i
  rw [contribution, show liftSet G r univ = univ from preimage_univ] at H
  exact H

end Vertical.SmallBox
end
end
