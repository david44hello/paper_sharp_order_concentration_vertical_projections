-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralDerivatives

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-!
A constant test function in the Haar integration by parts theorem eliminates
each diagonal second partial. The hypotheses involve only integrable functions
on the entire observation space.
-/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
    {g : P d b → ℝ} {r : ℝ}

theorem integral_partialD_zero (k : Index d b) {F : P d b → ℝ}
    (hi : Integrable F volume) (hj : Integrable (partialD k F) volume)
    (hd : ∀ z, LineDifferentiableAt ℝ F z (axis k)) :
    ∫ z, partialD k F z = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := fun _ : P d b => (1 : ℝ)) (f' := fun _ => 0)
    (g := F) (g' := partialD k F) (v := axis k) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hj) (by simpa using hi)
    (fun z _ => hasDerivAt_const _ _) (fun z _ => (hd z).hasLineDerivAt)
  simpa using h

theorem integral_heat_zero (r : ℝ) {F : P d b → ℝ}
    (hi : ∀ k, Integrable (partialD k F) volume)
    (hj : ∀ k, Integrable (partialD k (partialD k F)) volume)
    (hd : ∀ k z, LineDifferentiableAt ℝ (partialD k F) z (axis k)) :
    ∫ z, heat α r F z = 0 := by
  unfold heat
  rw [integral_finsetSum _ (fun k _ => (hj k).const_mul _)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_partialD_zero k (hi k) (hj k) (hd k), mul_zero]

theorem singleton_pos (hr : 0 < r) : ({r} : Set ℝ) ⊆ Ioi 0 := singleton_subset_iff.mpr hr

variable (hν : UnitSupported ν)
include hν

theorem lineDifferentiableAt_partialD_entropyDensity (r : ℝ) (k : Index d b) (z : P d b) :
    LineDifferentiableAt ℝ (partialD k (entropyDensity α ν r)) z (axis k) := by
  rw [show partialD k (entropyDensity α ν r) = (fun q =>
    (Real.log (density α ν r q) + 1) * partialD k (density α ν r) q) from
      funext (fun q => partialD_entropyDensity α r q hν k)]
  have hl := hasLineDerivAt_log_density α r z k hν
  have hf := hasLineDerivAt_partialD_moment α z hν (continuous_const (y := (1:ℝ))) r k
  unfold HasLineDerivAt at hl hf
  exact ((hl.add_const 1).mul hf).differentiableAt

theorem lineDifferentiableAt_partialD_energyDensity (r : ℝ) (hg : Continuous g)
    (k : Index d b) (z : P d b) :
    LineDifferentiableAt ℝ (partialD k (energyDensity α ν g r)) z (axis k) := by
  rw [show partialD k (energyDensity α ν g r) = (fun q =>
      2 * posterior α ν g r q * partialD k (moment α ν g r) q -
        posterior α ν g r q ^ 2 * partialD k (density α ν r) q) from
    funext (fun q => partialD_energyDensity α r q hν hg k)]
  have hp := hasLineDerivAt_posterior α r z k hν hg
  have hm := hasLineDerivAt_partialD_moment α z hν hg r k
  have hf := hasLineDerivAt_partialD_moment α z hν (continuous_const (y := (1:ℝ))) r k
  unfold HasLineDerivAt at hp hm hf
  exact (((hp.const_mul 2).mul hm).sub ((hp.fun_pow 2).mul hf)).differentiableAt

theorem integral_heat_entropyDensity_zero (hr : 0 < r) :
    ∫ z, heat α r (entropyDensity α ν r) z = 0 :=
  integral_heat_zero α r
    (fun k => (rapid_partialD_entropyDensity α hν isCompact_singleton
      (singleton_pos hr) k).integrable rfl)
    (fun k => (rapid_partialD_partialD_entropyDensity α hν isCompact_singleton
      (singleton_pos hr) k).integrable rfl)
    (lineDifferentiableAt_partialD_entropyDensity α hν r)

theorem integral_heat_energyDensity_zero (hr : 0 < r) (hg : Continuous g) :
    ∫ z, heat α r (energyDensity α ν g r) z = 0 :=
  integral_heat_zero α r
    (fun k => (rapid_partialD_energyDensity α hν isCompact_singleton
      (singleton_pos hr) hg k).integrable rfl)
    (fun k => (rapid_partialD_partialD_energyDensity α hν isCompact_singleton
      (singleton_pos hr) hg k).integrable rfl)
    (lineDifferentiableAt_partialD_energyDensity α hν r hg)

theorem integrable_entropyDensity (hr : 0 < r) : Integrable (entropyDensity α ν r) volume :=
  (rapid_entropyDensity α hν isCompact_singleton (singleton_pos hr)).integrable rfl

theorem integrable_energyDensity (hr : 0 < r) (hg : Continuous g) :
    Integrable (energyDensity α ν g r) volume :=
  (rapid_energyDensity α hν isCompact_singleton (singleton_pos hr) hg).integrable rfl

theorem integrable_heat_entropyDensity (hr : 0 < r) :
    Integrable (heat α r (entropyDensity α ν r)) volume :=
  (rapid_heat α isCompact_singleton (singleton_pos hr)
    (rapid_partialD_partialD_entropyDensity α hν isCompact_singleton
      (singleton_pos hr))).integrable rfl

theorem integrable_heat_energyDensity (hr : 0 < r) (hg : Continuous g) :
    Integrable (heat α r (energyDensity α ν g r)) volume :=
  (rapid_heat α isCompact_singleton (singleton_pos hr)
    (rapid_partialD_partialD_energyDensity α hν isCompact_singleton
      (singleton_pos hr) hg)).integrable rfl

end Vertical.HeatIntegral
