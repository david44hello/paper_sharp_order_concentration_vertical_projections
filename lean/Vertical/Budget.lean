-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.BudgetBase
public import Vertical.WeightedPacking
public import Vertical.Zoom
public import Vertical.Gauss
public import Vertical.Series

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace Vertical.Budget
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {l U M K : ℝ}
  {μ ν σ : Measure (Point d b)} {g : Point d b → ℝ}

theorem A_nonneg (hl : 0 ≤ l) : 0 ≤ A G μ ν l :=
  fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => WeightedPacking.charge_nonneg) hl

/-- Interchange the two finite sums before using the bound for each translated grid.
The division in A supplies the second factor of the inverse lower density. -/
theorem sum_A_le (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) (t : Finset ℕ) :
    (∑ h ∈ t, A G μ (weighted μ g) l h) ≤
      Fintype.card (Shift d b) * WeightedPacking.constant G * (M / l^2) * cost μ g (K * U) := by
  unfold A
  rw [← Finset.sum_div, Finset.sum_comm]
  calc
    _ ≤ (∑ _j : Shift d b, WeightedPacking.constant G * (M / l) * cost μ g (K * U)) / l :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
        WeightedPacking.sum_charge_le j hμ hD hK hg hs t) hμ.lowerPos.le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem summable_A (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) :
    Summable (A G μ (weighted μ g) l) :=
  summable_of_sum_le (A_nonneg hμ.lowerPos.le) (sum_A_le hμ hD hK hg hs)

theorem tsum_A_le (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) :
    (∑' h, A G μ (weighted μ g) l h) ≤
      Fintype.card (Shift d b) * WeightedPacking.constant G * (M / l^2) * cost μ g (K * U) :=
  (summable_A hμ hD hK hg hs).tsum_le_of_sum_le (sum_A_le hμ hD hK hg hs)

/-- Recover the ambient measure, then extend the density by zero.
The weighted probability and its entropy cost are unchanged. -/
theorem lift_reweight (hσ : G.normalized l U M σ) (hg : Reweight σ g K) :
    ∃ (μ : Measure (Point d b)) (f : Point d b → ℝ),
      G.Admissible μ l U M ∧ G.belowDiameter μ 1 ∧ Reweight μ f K ∧
      (∀ᵐ p ∂μ, p ∉ G.ball 0 1 → f p = 0) ∧
      weighted μ f = weighted σ g ∧ cost μ f K = cost σ g K := by
  obtain ⟨μ, hμ, _, hD, rfl⟩ := Zoom.normalized hσ
  let s := G.ball 0 1
  have hs : MeasurableSet s := (G.ball_isOpen 0 1).measurableSet
  have he : (fun p => s.indicator g p * Real.log (K * s.indicator g p)) =
      s.indicator (fun p => g p * Real.log (K * g p)) := by
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  refine ⟨μ, s.indicator g, hμ, hD, ?_, ae_of_all _ fun _ hp => indicator_of_notMem hp _, ?_, ?_⟩
  · refine ⟨hg.measurable.indicator hs, ?_, (integrable_indicator_iff hs).mpr hg.integrable,
      ?_, ?_⟩
    · intro p
      by_cases hp : p ∈ s
      · rw [indicator_of_mem hp]
        exact hg.nonneg p
      · rw [indicator_of_notMem hp]
        exact le_rfl
    · rw [integral_indicator hs]
      exact hg.mass
    · rw [he]
      exact (integrable_indicator_iff hs).mpr hg.finite
  · unfold weighted
    rw [← withDensity_indicator hs]
    congr 1
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  · unfold cost
    rw [he, integral_indicator hs]

theorem density_nonneg (α : Fin b → ℝ) (ν : Measure (Point d b)) (r : ℝ) (z : Point d b) :
    0 ≤ Gaussian.density α ν r z := by
  rw [Gaussian.density_eq_integral]
  exact integral_nonneg fun p => (Gaussian.kernel_pos α r z p).le

theorem error_nonneg (G : Geometry d b) (ν : Measure (Point d b)) (r : ℝ) :
    0 ≤ G.error ν r :=
  integral_nonneg fun z => mul_nonneg (density_nonneg G.weight ν r z) (le_max_right _ _)

/-- Use one coefficient for the constant term and the term proportional to M/l². -/
theorem total_le {P D x H a b : ℝ} (hx : 0 ≤ x) (hH : 1 ≤ H)
    (ha : a ≤ P * x * H) (hb : b ≤ D * H) :
    1 + a + b ≤ max (1 + D) P * (1 + x) * H := by
  calc
    _ ≤ H + P * x * H + D * H := add_le_add (add_le_add hH ha) hb
    _ = ((1 + D) + P * x) * H := by ring
    _ ≤ (max (1 + D) P + max (1 + D) P * x) * H :=
      mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)) (zero_le_one.trans hH)
    _ = _ := by ring

/-- A uniform shell estimate on the ambient admissible measure suffices for
the truncated integral bound on every normalized source. -/
theorem sufficient (G : Geometry d b) (K c C D : ℝ) (hK : Mart.rootFactor G ≤ K)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (control : ∀ (l U M : ℝ) (μ : Measure (Point d b)) (g : Point d b → ℝ),
      G.Admissible μ l U M → G.belowDiameter μ 1 → Reweight μ g (K * U) →
      (∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) → IsProbabilityMeasure (weighted μ g) →
      ∃ B : ℕ → ℝ, 0 ≤ B ∧ Summable B ∧ (∑' h, B h) ≤ D * cost μ g (K * U) ∧
        Bands.Controlled c C (A G μ (weighted μ g) l) B (G.error (weighted μ g))) :
    G.ErrorEstimate K := by
  let P : ℝ := Fintype.card (Shift d b) * WeightedPacking.constant G
  have hCm := mul_pos hC Bands.mass_pos
  refine ⟨C * Bands.mass * max (1 + D) P,
    mul_pos hCm ((add_pos one_pos hD).trans_le (le_max_left _ _)), ?_⟩
  intro l U M σ hσ g hg a ha ha'
  let _ := hσ.finite
  let _ := hg.probability
  have hH := cost_lower hg hσ.mass.2 (hσ.params.1.trans_le hσ.params.2.1)
    ((Mart.one_le_rootFactor G).trans hK)
  have hcont : ContinuousOn (G.error (weighted σ g)) (Icc a 1) :=
    (MMSE.continuousOn_excess G.weight (weighted σ g) G.k (weighted_supported hσ g)).mono
      (fun _ hr => ha.trans_le hr.1)
  obtain ⟨μ, f, hμ, hdiam, hf, hs, hw, hcost⟩ := lift_reweight hσ hg
  obtain ⟨B, hb, hB, hBcost, hctrl⟩ := control l U M μ f hμ hdiam hf hs hf.probability
  rw [← hw] at hcont
  rw [← hcost] at hH
  rw [← hw, ← hcost]
  have hi := hctrl.integral hc hC.le (A_nonneg hμ.lowerPos.le) hb
    (summable_A hμ hdiam hK hf hs) hB ha ha' hcont (fun r _ => error_nonneg G _ r)
  have ht := total_le (div_nonneg hμ.squareNonneg (sq_nonneg l)) hH
    (tsum_A_le hμ hdiam hK hf hs) hBcost
  refine (hi.trans (mul_le_mul_of_nonneg_left ht hCm.le)).trans_eq ?_
  simp only [P, mul_assoc]

end Vertical.Budget
