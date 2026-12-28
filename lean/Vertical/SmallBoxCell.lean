-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxCover
public import Vertical.SmallBoxSum
public import Vertical.Local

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

theorem second_side_le (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h)
    (hs : L s < 2 * (r / (4 * K (d + b)))) : L s ≤ L h := by
  linarith only [small_size hs, hh, hr, mul_le_mul_of_nonneg_right hm hr.le,
    mul_le_mul_of_nonneg_right (two_le_K (d+b)) (L_pos s).le, L_pos s]

theorem localBound [IsLocallyFiniteMeasure μ] (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hle : L s ≤ L h) (he : 0 ≤ e) :
    LocalBound G μ g s (clip center V h e) e (Local.comparisonConst d) := by
  intro j c _
  exact Local.local_comparison_clippedPlane (G := G) (s := j) (a := c)
    center V hg hg₀ hle he

theorem clip_integral_le [IsLocallyFiniteMeasure μ] (he : 0 ≤ e)
    (hmin : Plane.IsMinimizer G μ (box G t h a) center V) :
    (∫ p in box G t h a, clip center V h e p ^ 2 ∂μ) ≤
      L h ^ G.dim * BoxCost.boxCostReal G μ (box G t h a) (L h) := by
  refine le_trans (Local.integral_clippedPlane_sq_le_planeCost
    (μ := μ) (G := G) (s := t) (h := h) (a := a) center V (L_pos h) he) ?_
  rw [hmin.boxCostReal_eq (L_pos h), ← mul_assoc, ← Real.rpow_add (L_pos h),
    show G.dim + (-G.dim - 2) = -2 by ring, Real.rpow_neg (L_pos h).le,
    Real.rpow_two, div_eq_inv_mul]

theorem prefactor_pos (G : Geometry d b) : 0 < prefactor G :=
  (Real.exp_pos _).trans_le (le_max_right _ _)

theorem gain_nonneg (G : Geometry d b) (m : ℝ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ gain G m q :=
  mul_nonneg (mul_pos (prefactor_pos G) (Real.exp_pos _)).le hq

theorem coefficient_nonneg (G : Geometry d b) (hl : 0 < l) (hr : 0 < r)
    (m : ℝ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ coefficient G l r m q :=
  div_nonneg (mul_nonneg (by norm_num) (gain_nonneg G m hq))
    (mul_pos (mul_pos (massFactor_pos G) hl) (Real.rpow_pos_of_pos hr _)).le

/-- Cancellation only in the first term. This includes v = 0. -/
theorem gain_local {A u v α I B R : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hα : 0 < α)
    (hu : α ≤ u) (hI : 0 ≤ I) (hR : 0 ≤ R) (hloc : B ≤ 2 * (v / u) * I + R) :
    min 1 (A / v) * B ≤ 2 * A / α * I + R := by
  have hγ : 0 ≤ min 1 (A / v) := le_min zero_le_one (div_nonneg hA hv)
  have hc : min 1 (A / v) * v ≤ A := by
    rcases hv.eq_or_lt with he | hp
    · rw [← he, mul_zero]
      exact hA
    · exact (le_div_iff₀ hp).mp (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_left hloc hγ).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left hR (min_le_left _ _))
  calc
    _ = 2 * (min 1 (A / v) * v) / u * I := by ring
    _ ≤ 2 * A / u * I := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
        (hα.trans_le hu).le) hI
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by positivity) hα hu) hI

variable [IsProbabilityMeasure (reweighted μ g)]

/-- One eligible cell, with both integrals now in physical coordinates. -/
theorem cell_estimate (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hg : Integrable g μ) (hg₀ : 0 ≤ g) (hgm : Measurable g)
    (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h)
    (hs₁ : r / (4 * K (d + b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d + b))))
    (he : 0 ≤ e) (i : Fin (G.k + 2)) (hc : c ∈ layer G μ t h a s j) :
    contribution G (input G r (reweighted μ g)) r i (quarter G t h a) (box G j s c) m
      (clip center V h e) ≤
      coefficient G l r m ((reweighted μ g).real (box G t h a)) *
        (∫ p in box G j s c, clip center V h e p ^ 2 ∂μ) +
      Local.comparisonConst d * e * error G j μ g s (box G j s c) := by
  let := hμ.locallyFinite
  have hα := mul_pos (mul_pos (massFactor_pos G) hμ.lowerPos) (Real.rpow_pos_of_pos hr G.dim)
  have hmass := layer_mass hμ hD hr hs₁ hc
  have hj := measurableSet_box G j s c
  have hloc := localBound (G := G) (center := center) (V := V) hg hg₀
    (second_side_le hr hm hh hs₂) he j c (hα.trans_le hmass)
  rw [Mart.boxAvg, ← reweighted_real hg hg₀ hj] at hloc
  refine (cell_gain hr hm hh hs₂ (layer_subset hr hm hh hs₂ hc) he i).trans ?_
  rw [setIntegral_reweighted hgm hg₀ hj]
  exact gain_local (gain_nonneg G m measureReal_nonneg) measureReal_nonneg hα hmass
    (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (Local.comparisonConst_pos d).le he) error_nonneg) hloc

end Vertical.SmallBox
end
end
