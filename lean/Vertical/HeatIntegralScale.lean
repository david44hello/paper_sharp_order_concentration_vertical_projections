-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralParts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-! Differentiation under the integral and the averaged heat identities. -/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
    {g : P d b → ℝ} {r : ℝ}

theorem compact_scales (hr : 0 < r) :
    ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioi 0 ∧ S ∈ 𝓝 r := by
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hr)
  exact ⟨_, isCompact_closedBall _ _, h, Metric.closedBall_mem_nhds r hδ⟩

variable (hν : UnitSupported ν)
include hν

theorem hasDerivAt_integral_entropyDensity (hr : 0 < r) :
    HasDerivAt (fun s => ∫ z, entropyDensity α ν s z)
      (∫ z, deriv (fun t => entropyDensity α ν t z) r) r := by
  obtain ⟨S,hS,hs,hm⟩ := compact_scales hr
  exact (rapid_entropyDensity α hν hS hs).hasDerivAt_integral
    (rapid_deriv_entropyDensity α hν hS hs) hm
    (fun _ ht z => (hasDerivAt_entropyDensity_scale α z hν (hs ht)).differentiableAt.hasDerivAt)

theorem hasDerivAt_integral_energyDensity (hr : 0 < r) (hg : Continuous g) :
    HasDerivAt (fun s => ∫ z, energyDensity α ν g s z)
      (∫ z, deriv (fun t => energyDensity α ν g t z) r) r := by
  obtain ⟨S,hS,hs,hm⟩ := compact_scales hr
  exact (rapid_energyDensity α hν hS hs hg).hasDerivAt_integral
    (rapid_deriv_energyDensity α hν hS hs hg) hm
    (fun _ ht z => (hasDerivAt_energyDensity_scale α z hν (hs ht) hg).differentiableAt.hasDerivAt)

theorem integrable_density_score_sq (hr : 0 < r) (k : Index d b) :
    Integrable (fun z => density α ν r z *
      partialD k (fun q => Real.log (density α ν r q)) z ^ 2) volume :=
  ((rapid_density α hν isCompact_singleton (singleton_pos hr)).mul
    (slow_score α hν isCompact_singleton (singleton_pos hr) k).sq).integrable rfl

theorem integrable_density_partialD_posterior_sq (hr : 0 < r) (hg : Continuous g)
    (k : Index d b) : Integrable (fun z => density α ν r z *
      partialD k (posterior α ν g r) z ^ 2) volume :=
  ((rapid_density α hν isCompact_singleton (singleton_pos hr)).mul
    (slow_partialD_posterior α hν isCompact_singleton (singleton_pos hr) hg k).sq).integrable rfl

omit hν [IsProbabilityMeasure ν] in
theorem integrable_density_gradientSq {f : P d b → ℝ}
    (h : ∀ k, Integrable (fun z => density α ν r z * partialD k f z ^ 2) volume) :
    Integrable (fun z => density α ν r z * gradientSq α r f z) volume := by
  simp only [gradientSq, Finset.mul_sum, mul_left_comm (density α ν r _)]
  exact integrable_finsetSum _ (fun k _ => (h k).const_mul _)

theorem integrable_entropyDissipation (hr : 0 < r) :
    Integrable (fun z => density α ν r z *
      gradientSq α r (fun q => Real.log (density α ν r q)) z) volume :=
  integrable_density_gradientSq α (integrable_density_score_sq α hν hr)

theorem integrable_energyDissipation (hr : 0 < r) (hg : Continuous g) :
    Integrable (fun z => density α ν r z * gradientSq α r (posterior α ν g r) z) volume :=
  integrable_density_gradientSq α (integrable_density_partialD_posterior_sq α hν hr hg)

/-- The entropy convention here is the integral of f log f. -/
theorem integral_entropyDensity_heat (hr : 0 < r) :
    r * deriv (fun s => ∫ z, entropyDensity α ν s z) r =
      -(∫ z, density α ν r z * gradientSq α r (fun q => Real.log (density α ν r q)) z) := by
  rw [(hasDerivAt_integral_entropyDensity α hν hr).deriv, ← integral_const_mul]
  simp_rw [entropyDensity_heat α _ hν hr]
  rw [integral_sub (integrable_heat_entropyDensity α hν hr)
    (integrable_entropyDissipation α hν hr), integral_heat_entropyDensity_zero α hν hr, zero_sub]

/-- Dissipation of the squared conditional expectation of any continuous test. -/
theorem integral_energyDensity_heat (hr : 0 < r) (hg : Continuous g) :
    r * deriv (fun s => ∫ z, energyDensity α ν g s z) r =
      -2 * ∫ z, density α ν r z * gradientSq α r (posterior α ν g r) z := by
  rw [(hasDerivAt_integral_energyDensity α hν hr hg).deriv, ← integral_const_mul]
  simp_rw [energyDensity_heat α _ hν hr hg, mul_assoc (2:ℝ)]
  rw [integral_sub (integrable_heat_energyDensity α hν hr hg)
    ((integrable_energyDissipation α hν hr hg).const_mul 2),
    integral_heat_energyDensity_zero α hν hr hg, integral_const_mul, zero_sub, neg_mul]

theorem hasDerivAt_entropyDissipation (hr : 0 < r) :
    HasDerivAt (fun s => ∫ z, entropyDensity α ν s z)
      ((-(∫ z, density α ν r z * gradientSq α r (fun q => Real.log (density α ν r q)) z)) / r)
      r := by
  apply (hasDerivAt_integral_entropyDensity α hν hr).differentiableAt.hasDerivAt.congr_deriv
  rw [eq_div_iff hr.ne', mul_comm]
  exact integral_entropyDensity_heat α hν hr

theorem hasDerivAt_energyDissipation (hr : 0 < r) (hg : Continuous g) :
    HasDerivAt (fun s => ∫ z, energyDensity α ν g s z)
      ((-2 * ∫ z, density α ν r z * gradientSq α r (posterior α ν g r) z) / r) r := by
  apply (hasDerivAt_integral_energyDensity α hν hr hg).differentiableAt.hasDerivAt.congr_deriv
  rw [eq_div_iff hr.ne', mul_comm]
  exact integral_energyDensity_heat α hν hr hg

end Vertical.HeatIntegral
