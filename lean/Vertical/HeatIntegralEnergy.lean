-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-! Summing over coordinates of the spatial posterior mean. -/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} {r : ℝ}

theorem normalizedCovariance_symm (ν : Measure (P d b)) (r : ℝ) (z : P d b) (i j : Fin d) :
    normalizedCovariance α ν r z i j = normalizedCovariance α ν r z j i := by
  simp only [normalizedCovariance, Matrix.of_apply, covariance]
  rw [show (fun p : P d b => p.1 i * p.1 j) = (fun p : P d b => p.1 j * p.1 i) by
    funext; exact mul_comm _ _, mul_comm (mean α ν r z i)]

theorem trace_sq_normalizedCovariance (ν : Measure (P d b)) (r : ℝ) (z : P d b) :
    ((normalizedCovariance α ν r z) ^ 2).trace =
      ∑ i, ∑ j, (normalizedCovariance α ν r z i j) ^ 2 := by
  rw [pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normalizedCovariance_symm α ν r z j i, pow_two]

/-- The squared vertical partial is summed over spatial coordinates. -/
def meanDissipation (ν : Measure (P d b)) (r : ℝ) (z : P d b) : ℝ :=
  r ^ 2 * ((normalizedCovariance α ν r z) ^ 2).trace +
    ∑ l : Fin b, α l * r ^ (2 * α l) *
      ∑ i : Fin d, (partialD (.inr l) (fun q => mean α ν r q i) z) ^ 2

theorem density_norm_posteriorMean_sq (ν : Measure (P d b)) (r : ℝ) (z : P d b) :
    density α ν r z * ‖posteriorMean α ν r z‖ ^ 2 =
      ∑ i : Fin d, energyDensity α ν (coord (.inl i)) r z := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (energyDensity_eq α ν (coord (.inl i)) r z).symm

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem meanDissipation_eq_sum (r : ℝ) (z : P d b) :
    meanDissipation α ν r z =
      ∑ i, gradientSq α r (fun q => mean α ν r q i) z := by
  simp_rw [gradientSq_mean α r z hν]
  rw [meanDissipation, trace_sq_normalizedCovariance, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  simp_rw [Finset.mul_sum]

theorem integrable_density_norm_posteriorMean_sq (hr : 0 < r) :
    Integrable (fun z => density α ν r z * ‖posteriorMean α ν r z‖ ^ 2) volume := by
  simp_rw [density_norm_posteriorMean_sq]
  exact integrable_finsetSum _ (fun i _ =>
    integrable_energyDensity α hν hr (continuous_coord (.inl i)))

theorem integrable_density_meanDissipation (hr : 0 < r) :
    Integrable (fun z => density α ν r z * meanDissipation α ν r z) volume := by
  simp_rw [meanDissipation_eq_sum α hν, Finset.mul_sum]
  exact integrable_finsetSum _ (fun i _ =>
    integrable_energyDissipation α hν hr (continuous_coord (.inl i)))

/-- Averaged dissipation for the whole vector of conditional spatial means. -/
theorem hasDerivAt_integral_density_norm_posteriorMean_sq (hr : 0 < r) :
    HasDerivAt (fun s => ∫ z, density α ν s z * ‖posteriorMean α ν s z‖ ^ 2)
      ((-2 * ∫ z, density α ν r z * meanDissipation α ν r z) / r) r := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
    (fun i _ => hasDerivAt_energyDissipation α hν hr (continuous_coord (.inl i)))
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_)
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    simp_rw [density_norm_posteriorMean_sq]
    exact integral_finsetSum _ (fun i _ =>
      integrable_energyDensity α hν hs (continuous_coord (.inl i)))
  · simp only [meanDissipation_eq_sum α hν, Finset.mul_sum, mean]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_energyDissipation α hν hr (continuous_coord (.inl i))),
      Finset.mul_sum, Finset.sum_div]

theorem integral_density_norm_posteriorMean_sq_heat (hr : 0 < r) :
    r * deriv (fun s => ∫ z, density α ν s z * ‖posteriorMean α ν s z‖ ^ 2) r =
      -2 * ∫ z, density α ν r z * meanDissipation α ν r z := by
  rw [(hasDerivAt_integral_density_norm_posteriorMean_sq α hν hr).deriv,
    mul_div_cancel₀ _ hr.ne']

theorem integrable_density_trace_sq (hr : 0 < r) :
    Integrable (fun z => density α ν r z * ((normalizedCovariance α ν r z) ^ 2).trace)
      volume := by
  simp_rw [trace_sq_normalizedCovariance, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have he (z : P d b) : normalizedCovariance α ν r z i j =
      partialD (.inl j) (posterior α ν (coord (.inl i)) r) z :=
    (partialD_mean α r z hν i j).symm
  simp_rw [he]
  exact integrable_density_partialD_posterior_sq α hν hr (continuous_coord (.inl i)) (.inl j)

/-- The sign of vertical dissipation gives the one-sided inequality needed
for the mean square error estimate. -/
theorem integral_trace_sq_le_meanDissipation (hr : 0 < r) (ha : ∀ l, 0 ≤ α l) :
    r ^ 2 * (∫ z, density α ν r z * ((normalizedCovariance α ν r z) ^ 2).trace) ≤
      ∫ z, density α ν r z * meanDissipation α ν r z := by
  rw [← integral_const_mul]
  apply integral_mono ((integrable_density_trace_sq α hν hr).const_mul _)
    (integrable_density_meanDissipation α hν hr)
  intro z
  dsimp only
  rw [mul_left_comm, meanDissipation]
  apply mul_le_mul_of_nonneg_left _ (density_pos α z hν r).le
  refine le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ => ?_))
  exact mul_nonneg (mul_nonneg (ha l) (Real.rpow_nonneg hr.le _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Vertical.HeatIntegral
