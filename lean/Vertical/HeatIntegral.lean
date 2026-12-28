-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralVertical
public import Vertical.HeatIntegralEnergy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-!
# Integrated heat identities for anisotropic Gaussian observations

* `rapid_deriv_entropyDensity` and `rapid_deriv_energyDensity` give bounds
  uniform over compact sets of positive scales. The Gaussian envelopes
  are stated explicitly below.
* `hasDerivAt_integral_entropyDensity` and `hasDerivAt_integral_energyDensity`
  justify interchanging the scale derivative and the volume integral.
* `integral_entropyDensity_heat` and `integral_energyDensity_heat` give
  the scalar dissipation identities. `integral_entropyDensity_heat_split`
  isolates the spatial Fisher term. `vertical_entropy_heat` gives the
  counterpart in the vertical variables.
* `integral_density_norm_posteriorMean_sq_heat` sums the energy formulas,
  retaining both the covariance trace term and the vertical contribution.

All statements allow arbitrary real weights unless a sign is required.
The entropy densities use the convention f log f. In the conditional
differential entropy formula below the vertical integral comes first.
-/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
  (hν : UnitSupported ν) {S : Set ℝ} {r : ℝ}
include hν

theorem deriv_entropyDensity_gaussian_bound (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    ∃ (A c : ℝ), 0 < c ∧ Integrable (fun z : P d b => Real.exp (A - c * (1 + ‖z‖) ^ 2))
      volume ∧ ∀ s ∈ S, ∀ z,
        ‖deriv (fun t => entropyDensity α ν t z) s‖ ≤ Real.exp (A - c * (1 + ‖z‖) ^ 2) :=
  (rapid_deriv_entropyDensity α hν hS hs).gaussian_dominated

theorem deriv_energyDensity_gaussian_bound (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    {g : P d b → ℝ} (hg : Continuous g) :
    ∃ (A c : ℝ), 0 < c ∧ Integrable (fun z : P d b => Real.exp (A - c * (1 + ‖z‖) ^ 2))
      volume ∧ ∀ s ∈ S, ∀ z,
        ‖deriv (fun t => energyDensity α ν g t z) s‖ ≤ Real.exp (A - c * (1 + ‖z‖) ^ 2) :=
  (rapid_deriv_energyDensity α hν hS hs hg).gaussian_dominated

theorem integral_density_norm_posteriorMean_sq_heat_le (hr : 0 < r) (ha : ∀ l, 0 ≤ α l) :
    r * deriv (fun s => ∫ z, density α ν s z * ‖posteriorMean α ν s z‖ ^ 2) r ≤
      -2 * (r ^ 2 * ∫ z, density α ν r z * ((normalizedCovariance α ν r z) ^ 2).trace) := by
  rw [integral_density_norm_posteriorMean_sq_heat α hν hr]
  exact mul_le_mul_of_nonpos_left (integral_trace_sq_le_meanDissipation α hν hr ha) (by norm_num)

/-- The vertical remainder is the weighted difference of the joint
and vertical Fisher integrals. No normalization or marginalization
theorem is needed for this exact analytic identity. -/
theorem conditional_entropy_heat (hr : 0 < r) :
    r * deriv (fun s =>
      (∫ v, verticalDensity α ν s v * Real.log (verticalDensity α ν s v)) -
        ∫ z, entropyDensity α ν s z) r =
      (d * (∫ z, density α ν r z) -
        ∫ z, density α ν r z * (normalizedCovariance α ν r z).trace) +
      ∑ l : Fin b, α l * r ^ (2 * α l) *
        ((∫ z, density α ν r z *
          partialD (.inr l) (fun q => Real.log (density α ν r q)) z ^ 2) -
         ∫ v, verticalDensity α ν r v *
          verticalD l (fun w => Real.log (verticalDensity α ν r w)) v ^ 2) := by
  have hv := (hasDerivAt_vertical_entropy α hν hr).differentiableAt.hasDerivAt
  have hz := (hasDerivAt_integral_entropyDensity α hν hr).differentiableAt.hasDerivAt
  refine (congrArg (fun x : ℝ => r * x) (hv.sub hz).deriv).trans ?_
  rw [mul_sub, vertical_entropy_heat α hν hr,
    integral_entropyDensity_heat_split α hν hr]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

end Vertical.HeatIntegral
