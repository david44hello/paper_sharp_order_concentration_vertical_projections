-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Reduction
public import Vertical.Endpoint
public import Vertical.MMSE
public import Vertical.Fisher
public import Vertical.Mart

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open Gaussian GaussianLaw
namespace Geometry
variable {d b : ℕ} (G : Geometry d b)

def gaussianConstant : ℝ :=
  max (1 + Real.log (Endpoint.comparison G))
    (d * Real.log (Real.sqrt (2 * Real.pi)) + (1 + (d : ℝ)) / 2)

lemma gaussianConstant_nonneg : 0 ≤ G.gaussianConstant :=
  (add_nonneg zero_le_one (Real.log_nonneg (Endpoint.one_le_comparison G))).trans
    (le_max_left _ _)

/-- Lemma 2.1. The two dissipation identities give the spatial dimension
deficit with coefficient one on the expected excess. -/
theorem gaussianEstimate {K : ℝ} (hK : 1 ≤ K) : G.GaussianEstimate K := by
  have hC := G.gaussianConstant_nonneg
  refine ⟨2 * G.gaussianConstant + d / 2, by positivity, ?_⟩
  intro l U M σ hσ g hg a ha ha'
  let _ := hσ.finite
  let ν := weighted σ g
  let _ : IsProbabilityMeasure ν := hg.probability
  have hν : UnitSupported ν := weighted_supported hσ g
  have hH := cost_lower hg hσ.mass.2 (hσ.params.1.trans_le hσ.params.2.1) hK
  let joint := fun s : ℝ => ∫ z, entropyDensity G.weight ν s z
  let vertical := fun s : ℝ => ∫ v, verticalDensity G.weight ν s v *
    Real.log (verticalDensity G.weight ν s v)
  let gap := fun s => vertical s - joint s
  have hgap : ∀ s, 0 < s → DifferentiableAt ℝ gap s :=
    fun s hs => Fisher.differentiableAt_conditional_entropy G.weight hν hs
  have heq : (fun x => -joint x - -vertical x) = gap := by
    funext x
    exact neg_sub_neg _ _
  have hbot : ((d : ℝ) - G.k) * Real.log a - G.gaussianConstant * cost σ g (K * U) ≤ -joint a := by
    refine le_trans (sub_le_sub_left ?_ _) (Endpoint.entropy_lower hσ ha ha'.le hK hg)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hH)
  have htop : -joint 1 - -vertical 1 ≤ G.gaussianConstant := by
    rw [neg_sub_neg]
    exact (Fisher.conditional_entropy_one_upper G.weight hν).trans (le_max_right _ _)
  have hd := GaussFTC.lemma4_entropy_bound
    (hZ := fun s => -joint s) (hV := fun s => -vertical s)
    (m := MMSE.mmse G.weight ν) (e := MMSE.excess G.weight ν G.k)
    (gap' := deriv gap) (m' := deriv (MMSE.mmse G.weight ν)) (k := G.k)
    ha ha' (Nat.cast_nonneg d) hC hH
    (by rw [heq]; exact fun s hs => (hgap s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
    ((MMSE.continuousOn_excess G.weight ν G.k hν).mono (fun _ hs => ha.trans_le hs.1))
    (fun s hs => MMSE.mmse_bounds G.weight ν s hν (ha.trans hs.1))
    (by rw [heq]; exact fun s hs => (hgap s (ha.trans hs.1)).hasDerivAt)
    (fun s hs => MMSE.hasDerivAt_mmse G.weight ν s hν (ha.trans hs.1))
    (fun s hs => Fisher.conditional_entropy_deriv_lower G.weight hν (ha.trans hs.1) G.ge)
    (fun s hs => MMSE.mmse_le_add_excess_add_deriv G.weight ν G.k s hν (ha.trans hs.1) G.ge)
    htop hbot
  rw [neg_neg] at hd
  exact ⟨verticalDensity G.weight ν a, density_verticalLaw G.weight hν a,
    HeatIntegral.integrable_vertical_entropy G.weight hν ha, hd⟩

/-- The integral bound (4.2) is sufficient for all three theorems. -/
theorem of_error_estimate {K : ℝ} (hK : 1 ≤ K) (he : G.ErrorEstimate K) :
    G.Main ∧ G.Sharp ∧ G.Entropy := by
  have h := entropy_of_estimates hK (gaussianEstimate G hK) he
  exact ⟨h.main, Main.sharp G h.main, h⟩

end Geometry
end Vertical
