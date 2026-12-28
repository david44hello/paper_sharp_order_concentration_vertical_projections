-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartLimit
public import Vertical.MartRoots

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {r : Finset (Index d b)} {K l U M C : ℝ}

namespace Input

variable [IsLocallyFiniteMeasure μ] (I : Input G j μ g K r)
include I

/-- The unfloored maximum of any finite initial segment, including the empty one. -/
theorem lintegral_maximal_fin_le (n : ℕ) :
    (∫⁻ x, ⨆ h : Fin n, ENNReal.ofReal (avg G j μ g h.val x) ∂μ) ≤
      ENNReal.ofReal (2 * cost μ g K) := by
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal (running G j μ g K r n x) ∂μ) ?_ ?_
  · refine lintegral_mono fun x => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
    exact (avg_le_running K r h.val x).trans (running_mono G j μ g K r h.isLt x)
  · rw [← ofReal_integral_eq_lintegral_ofReal (I.running_int n)
      (.of_forall (I.running_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (I.running_le n)

/-- A nonnegative integral version for use under further sums and integrals. -/
theorem lintegral_increment_le :
    (∫⁻ x, ∑' h, ENNReal.ofReal (increment G j μ g h x) ∂μ) ≤
      ENNReal.ofReal (∫ x, g x * Real.log (K * g x) ∂μ) := by
  have hmeas (h : ℕ) := (measurable_increment G j μ g h).ennreal_ofReal.aemeasurable (μ := μ)
  rw [lintegral_tsum hmeas]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal I.tsum_D_le)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => D_nonneg) I.summable_D]
  exact le_of_eq (tsum_congr fun h => (ofReal_integral_eq_lintegral_ofReal
    (integrable_increment j G I.weight.integrable h) (.of_forall fun _ => increment_nonneg)).symm)

theorem lintegral_bounds :
    (∫⁻ x, ∑' h, ENNReal.ofReal (increment G j μ g h x) ∂μ) +
      (∫⁻ x, maximal G j μ g x ∂μ) ≤ ENNReal.ofReal (3 * cost μ g K) := by
  refine (add_le_add I.lintegral_increment_le I.lintegral_maximal_le).trans ?_
  have h0 := (I.levelEntropy_nonneg 0).trans (I.levelEntropy_le 0)
  have hc := zero_le_one.trans I.one_le_cost
  rw [← ENNReal.ofReal_add h0 (mul_nonneg (by norm_num) hc)]
  apply ENNReal.ofReal_le_ofReal
  unfold cost
  linarith

end Input

/-- The martingale estimates for a density carried by any finite family of roots.
The hypotheses concern the original measure, which need not be finite. -/
theorem martingale_local [IsLocallyFiniteMeasure μ]
    (hb : μ (forest G j r) ≤ ENNReal.ofReal K)
    (hs : g =ᵐ[μ] (forest G j r).indicator g) (hm : Measurable g) (hn : 0 ≤ g)
    (h1 : (∫ x, g x ∂μ) = 1)
    (he : IntegrableOn (fun x => g x * Real.log (K * g x)) (forest G j r) μ) :
    Summable (D G j μ g) ∧ Integrable (fun x => ⨆ h, avg G j μ g h x) μ ∧
    (∑' h, D G j μ g h) + (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 3 * cost μ g K :=
  (input_of_local (pos_of_forest hb hs h1) hb hs hm hn h1 he).bounds

/-- The unit-ball version with explicit root mass bound and the project's Reweight. -/
theorem martingale [IsLocallyFiniteMeasure μ] (hg : Reweight μ g K)
    (hb : μ (region G j) ≤ ENNReal.ofReal K)
    (hs : g =ᵐ[μ] (region G j).indicator g) :
    Summable (D G j μ g) ∧ Integrable (fun x => ⨆ h, avg G j μ g h x) μ ∧
    (∑' h, D G j μ g h) + (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 3 * cost μ g K := by
  have I : Input G j μ g K (roots G j) :=
    ⟨hg, pos_of_forest (r := roots G j) hb hs hg.mass, hb, hs⟩
  exact I.bounds

/-- The whole-space version for an admissible measure in normalized coordinates.
Only upper growth at radius one is used to control the roots. -/
theorem martingale_admissible (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hC : rootFactor G ≤ C) (hg : Reweight μ g (C * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    Summable (D G j μ g) ∧ Integrable (fun x => ⨆ h, avg G j μ g h x) μ ∧
    (∑' h, D G j μ g h) + (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 3 * cost μ g (C * U) := by
  let := hμ.locallyFinite
  exact (input_of_admissible j hμ hD hC hg hs).bounds

/-- For the restricted normalized source no enlargement of the mass factor is needed. -/
theorem martingale_normalized (j : Shift d b) (hμ : G.normalized l U M μ)
    (hC : 1 ≤ C) (hg : Reweight μ g (C * U)) :
    Summable (D G j μ g) ∧ Integrable (fun x => ⨆ h, avg G j μ g h x) μ ∧
    (∑' h, D G j μ g h) + (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 3 * cost μ g (C * U) := by
  let := hμ.finite
  exact (input_of_normalized j hμ hC hg).bounds

end Vertical.Mart
