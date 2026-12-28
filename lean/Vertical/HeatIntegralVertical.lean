-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralFisher

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-! The vertical heat identity on its own volume space. The input is
pushed forward to zero spatial dimension as in Gaussian.verticalDensity. -/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} {r : ℝ}

theorem volume_zero_spatial :
    (volume : Measure (P 0 b)) = (volume : Measure (T b)).map (Prod.mk (0 : X 0)) := by
  change (volume : Measure (X 0)).prod volume = _
  rw [volume_euclideanSpace_eq_dirac, Measure.dirac_prod]

theorem integral_zero_spatial (f : P 0 b → ℝ) : (∫ z, f z) = ∫ v, f (0,v) := by
  rw [volume_zero_spatial, (measurableEmbedding_prodMk_left _).integral_map]

theorem integrable_zero_spatial {f : P 0 b → ℝ} (hi : Integrable f volume) :
    Integrable (fun v => f (0,v)) volume := by
  rw [volume_zero_spatial, (measurableEmbedding_prodMk_left _).integrable_map_iff] at hi
  exact hi

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem integrable_vertical_entropy (hr : 0 < r) :
    Integrable (fun v => verticalDensity α ν r v * Real.log (verticalDensity α ν r v))
      volume :=
  integrable_zero_spatial (integrable_entropyDensity α hν.vertical hr)

theorem integrable_vertical_score_sq (hr : 0 < r) (i : Fin b) :
    Integrable (fun v => verticalDensity α ν r v *
      verticalD i (fun w => Real.log (verticalDensity α ν r w)) v ^ 2) volume := by
  have e (v : T b) : verticalD i (fun w => Real.log (verticalDensity α ν r w)) v =
      partialD (.inr i) (fun q => Real.log (density α (ν.map verticalInput) r q)) (0,v) :=
    verticalD_eq v i (fun q => Real.log (density α (ν.map verticalInput) r q))
  simp_rw [e]
  exact integrable_zero_spatial (integrable_density_score_sq α hν.vertical hr (.inr i))

theorem vertical_entropy_heat (hr : 0 < r) :
    r * deriv (fun s => ∫ v, verticalDensity α ν s v * Real.log (verticalDensity α ν s v)) r =
      -(∑ i : Fin b, α i * r ^ (2 * α i) *
        ∫ v, verticalDensity α ν r v *
          verticalD i (fun w => Real.log (verticalDensity α ν r w)) v ^ 2) := by
  have h := integral_entropyDensity_heat_split α hν.vertical hr
  have e (i : Fin b) (v : T b) : verticalD i (fun w => Real.log (verticalDensity α ν r w)) v =
      partialD (.inr i) (fun q => Real.log (density α (ν.map verticalInput) r q)) (0,v) :=
    verticalD_eq v i (fun q => Real.log (density α (ν.map verticalInput) r q))
  simp_rw [e]
  simp only [integral_zero_spatial, Nat.cast_zero, zero_mul, Matrix.trace, Finset.univ_eq_empty,
    Finset.sum_empty, mul_zero, integral_zero, sub_zero, zero_add] at h
  exact h

theorem hasDerivAt_vertical_entropy (hr : 0 < r) :
    HasDerivAt (fun s => ∫ v, verticalDensity α ν s v * Real.log (verticalDensity α ν s v))
      ((-(∑ i : Fin b, α i * r ^ (2 * α i) *
        ∫ v, verticalDensity α ν r v *
          verticalD i (fun w => Real.log (verticalDensity α ν r w)) v ^ 2)) / r) r := by
  have h := (hasDerivAt_integral_entropyDensity α hν.vertical hr).differentiableAt
  simp only [integral_zero_spatial, entropyDensity] at h
  rw [← vertical_entropy_heat α hν hr, mul_div_cancel_left₀ _ hr.ne']
  exact h.hasDerivAt

end Vertical.HeatIntegral
