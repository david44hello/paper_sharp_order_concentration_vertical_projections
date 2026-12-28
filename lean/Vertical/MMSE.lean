-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw
public import Vertical.HeatIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.MMSE
open Gaussian HeatIntegral

/-! Normalized spatial mean squared error and the dimension deficit for
the anisotropic observation. All scale identities hold on the open
positive half-line. -/

variable {d b : ℕ} (α : Fin b → ℝ) (ν : Measure (P d b)) (k : ℕ) (r : ℝ)

/-- Expected trace of the conditional spatial covariance in noise units. -/
def mmse : ℝ :=
  ∫ z, Gaussian.density α ν r z * (normalizedCovariance α ν r z).trace

/-- Expected positive part of the quadratic trace deficit at dimension `k`. -/
def excess : ℝ :=
  ∫ z, Gaussian.density α ν r z * max (2 * (normalizedCovariance α ν r z).trace -
    ((normalizedCovariance α ν r z) ^ 2).trace - (k : ℝ)) 0

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem integrable_mmse (hr : 0 < r) :
    Integrable (fun z => Gaussian.density α ν r z * (normalizedCovariance α ν r z).trace) volume :=
  integrable_density_trace α hν hr

/-- Each diagonal entry is a weighted average of centered squares. -/
theorem trace_nonneg (z : P d b) :
    0 ≤ (normalizedCovariance α ν r z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, normalizedCovariance, Matrix.of_apply]
  refine Finset.sum_nonneg fun i _ => div_nonneg ?_ (sq_nonneg _)
  rw [covariance_eq_centered α r z hν]
  exact div_nonneg (integral_nonneg fun p =>
    mul_nonneg (kernel_pos α r z p).le (mul_self_nonneg _)) (density_pos α z hν r).le

theorem mmse_nonneg : 0 ≤ mmse α ν r :=
  integral_nonneg fun z => mul_nonneg (density_pos α z hν r).le (trace_nonneg α ν r hν z)

theorem spatial_fisher_eq (hr : 0 < r) :
    r ^ 2 * (∫ z, Gaussian.density α ν r z *
      ∑ i : Fin d, partialD (.inl i) (fun q => Real.log (Gaussian.density α ν r q)) z ^ 2) =
        (d : ℝ) - mmse α ν r := by
  rw [integral_spatial_fisher α hν hr, GaussianLaw.integral_density α hν hr, mul_one]
  rfl

theorem mmse_le_dim (hr : 0 < r) : mmse α ν r ≤ (d : ℝ) := by
  rw [← sub_nonneg, ← spatial_fisher_eq α ν r hν hr]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun z =>
    mul_nonneg (density_pos α z hν r).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem mmse_bounds (hr : 0 < r) : 0 ≤ mmse α ν r ∧ mmse α ν r ≤ (d : ℝ) :=
  ⟨mmse_nonneg α ν r hν, mmse_le_dim α ν r hν hr⟩

/-- Fubini cancels the observation kernel in the integrated unnormalized
posterior moment. The absolute integral reduces to the input moment of
the absolute value of the test. -/
theorem integral_moment (hr : 0 < r) {g : P d b → ℝ} (hg : Continuous g) :
    (∫ z, moment α ν g r z) = ∫ p, g p ∂ν := by
  have hc : Continuous (fun a : P d b × P d b => kernel α r a.1 a.2 * g a.2) :=
    (contDiff_kernel α r).continuous.mul (hg.comp continuous_snd)
  have hi : Integrable (fun a : P d b × P d b => kernel α r a.1 a.2 * g a.2)
      (volume.prod ν) := by
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun p => (GaussianLaw.integrable_kernel α hr p).mul_const (g p), ?_⟩
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (kernel_pos _ _ _ _),
      integral_mul_const, GaussianLaw.integral_kernel α hr, one_mul]
    exact hν.integrable hg.abs
  unfold moment
  rw [integral_integral_swap hi]
  simp only [integral_mul_const, GaussianLaw.integral_kernel α hr, one_mul]

/-- Unnormalizing the trace splits the conditional variance into the
second moment and the squared posterior mean, pointwise in the observation. -/
theorem sq_mul_density_trace (hr : 0 < r) (z : P d b) :
    r ^ 2 * (Gaussian.density α ν r z * (normalizedCovariance α ν r z).trace) =
      moment α ν (fun p => ‖p.1‖ ^ 2) r z - Gaussian.density α ν r z * ‖posteriorMean α ν r z‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, normalizedCovariance, Matrix.of_apply,
    EuclideanSpace.real_norm_sq_eq, moment, Finset.mul_sum]
  have hi (i : Fin d) : Integrable (fun p => kernel α r z p * p.1 i ^ 2) ν :=
    integrable_moment α z hν ((continuous_coord (.inl i)).pow 2) r
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change r ^ 2 * (Gaussian.density α ν r z * (covariance α ν r z i i / r ^ 2)) =
    moment α ν (fun p => p.1 i ^ 2) r z - Gaussian.density α ν r z * mean α ν r z i ^ 2
  rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne'), covariance, mul_sub,
    density_mul_posterior α z hν]
  simp only [pow_two]

theorem sq_mul_mmse (hr : 0 < r) :
    r ^ 2 * mmse α ν r = (∫ p, ‖p.1‖ ^ 2 ∂ν) -
      ∫ z, Gaussian.density α ν r z * ‖posteriorMean α ν r z‖ ^ 2 := by
  have hg : Continuous (fun p : P d b => ‖p.1‖ ^ 2) := by fun_prop
  rw [mmse, ← integral_const_mul]
  simp_rw [sq_mul_density_trace α ν r hν hr]
  rw [integral_sub ((rapid_moment α hν isCompact_singleton (singleton_pos hr) hg).integrable rfl)
    (integrable_density_norm_posteriorMean_sq α hν hr), integral_moment α ν r hν hr hg]

theorem differentiableAt_mmse (hr : 0 < r) : DifferentiableAt ℝ (mmse α ν) r := by
  have hE := hasDerivAt_integral_density_norm_posteriorMean_sq α hν hr
  have h := (hE.const_sub (∫ p, ‖p.1‖ ^ 2 ∂ν)).fun_div
    ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne')
  apply h.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (eq_div_iff (pow_ne_zero 2 (show 0 < s from hs).ne')).mpr
    ((mul_comm _ _).trans (sq_mul_mmse α ν s hν hs))

theorem hasDerivAt_mmse (hr : 0 < r) :
    HasDerivAt (mmse α ν) (deriv (mmse α ν) r) r :=
  (differentiableAt_mmse α ν r hν hr).hasDerivAt

theorem differentiableOn_mmse : DifferentiableOn ℝ (mmse α ν) (Ioi 0) :=
  fun s hs => (differentiableAt_mmse α ν s hν hs).differentiableWithinAt

/-- Differentiate the unnormalized variance identity on a neighborhood
of the scale. -/
theorem deriv_sq_mul_mmse (hr : 0 < r) :
    2 * r * mmse α ν r + r ^ 2 * deriv (mmse α ν) r =
      -deriv (fun s => ∫ z, Gaussian.density α ν s z * ‖posteriorMean α ν s z‖ ^ 2) r := by
  have h := ((hasDerivAt_id' r).fun_pow 2).fun_mul (hasDerivAt_mmse α ν r hν hr)
  have hE := (hasDerivAt_integral_density_norm_posteriorMean_sq α hν hr).differentiableAt
    |>.hasDerivAt.const_sub (∫ p, ‖p.1‖ ^ 2 ∂ν)
  have he := h.unique (hE.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with s hs using sq_mul_mmse α ν s hν hs))
  simpa using he

/-- Dropping the nonnegative vertical dissipation gives the spatial
trace-square estimate. -/
theorem integral_trace_sq_le_mmse_add_deriv (hr : 0 < r) (hα : ∀ i, 1 ≤ α i) :
    (∫ z, Gaussian.density α ν r z * ((normalizedCovariance α ν r z) ^ 2).trace) ≤
      mmse α ν r + r * deriv (mmse α ν) r / 2 := by
  have hE := integral_density_norm_posteriorMean_sq_heat_le α hν hr
    (fun i => zero_le_one.trans (hα i))
  have hm := congrArg (fun x : ℝ => r * x) (deriv_sq_mul_mmse α ν r hν hr)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hE, hm]

/-- Uniform decay of the excess integrand on compact sets of positive
scales. Use the posterior partial derivative bounds for all matrix entries. -/
theorem rapid_excess {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    Rapid S (fun s z => Gaussian.density α ν s z * max
      (2 * (normalizedCovariance α ν s z).trace -
        ((normalizedCovariance α ν s z) ^ 2).trace - (k : ℝ)) 0) := by
  have hc (i j : Fin d) : Slow S (fun s z => normalizedCovariance α ν s z i j) :=
    (slow_partialD_posterior α hν hS hs (continuous_coord (.inl i)) (.inl j)).congr
      fun s _ z => (partialD_mean α s z hν i j).symm
  have ht : Slow S (fun s z => (normalizedCovariance α ν s z).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Slow.sum Finset.univ fun i => hc i i
  have hq : Slow S (fun s z => ((normalizedCovariance α ν s z) ^ 2).trace) := by
    simp_rw [trace_sq_normalizedCovariance]
    exact Slow.sum Finset.univ fun i => Slow.sum Finset.univ fun j => (hc i j).sq
  have h := (((Slow.const 2).mul ht).sub hq).sub (Slow.const (k : ℝ))
  apply (rapid_density α hν hS hs).mul
  refine h.abs.mono (fun s hs' => (h.meas s hs').max measurable_const) ?_
  intro s _ z
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem integrable_excess (hr : 0 < r) :
    Integrable (fun z => Gaussian.density α ν r z * max
      (2 * (normalizedCovariance α ν r z).trace -
        ((normalizedCovariance α ν r z) ^ 2).trace - (k : ℝ)) 0) volume :=
  (rapid_excess α ν k hν isCompact_singleton (singleton_pos hr)).integrable rfl

theorem excess_nonneg : 0 ≤ excess α ν k r :=
  integral_nonneg fun z => mul_nonneg (density_pos α z hν r).le (le_max_right _ _)

theorem continuousAt_normalizedCovariance_entry (hr : 0 < r) (z : P d b) (i j : Fin d) :
    ContinuousAt (fun s => normalizedCovariance α ν s z i j) r := by
  have hc (l : Fin d) : ContinuousAt (fun s => mean α ν s z l) r :=
    (hasDerivAt_posterior_scale α z hν hr (continuous_coord (.inl l))).continuousAt
  have hp := (hasDerivAt_posterior_scale α z hν hr
    ((continuous_coord (.inl i)).mul (continuous_coord (.inl j)))).continuousAt
  exact (hp.sub ((hc i).mul (hc j))).div (continuousAt_id.pow 2) (pow_ne_zero 2 hr.ne')

theorem continuousAt_excess_integrand (hr : 0 < r) (z : P d b) :
    ContinuousAt (fun s => Gaussian.density α ν s z * max
      (2 * (normalizedCovariance α ν s z).trace -
        ((normalizedCovariance α ν s z) ^ 2).trace - (k : ℝ)) 0) r := by
  have hc := continuousAt_normalizedCovariance_entry α ν r hν hr z
  have ht : ContinuousAt (fun s => (normalizedCovariance α ν s z).trace) r := by
    simp only [ContinuousAt, Matrix.trace, Matrix.diag_apply]
    exact tendsto_finsetSum _ fun i _ => hc i i
  have hq : ContinuousAt (fun s => ((normalizedCovariance α ν s z) ^ 2).trace) r := by
    simp only [ContinuousAt, trace_sq_normalizedCovariance]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hc i j).pow 2
  exact (hasDerivAt_density_scale α z hν hr).continuousAt.mul
    ((((continuousAt_const.mul ht).sub hq).sub continuousAt_const).max continuousAt_const)

/-- The positive part is continuous even where the deficit changes sign.
A single integrable bound works throughout a neighborhood of `r`. -/
theorem continuousAt_excess (hr : 0 < r) : ContinuousAt (excess α ν k) r := by
  obtain ⟨S,hS,hs,hm⟩ := compact_scales hr
  have h := rapid_excess α ν k hν hS hs
  obtain ⟨B,hB,H⟩ := h.dominated
  unfold ContinuousAt excess
  apply tendsto_integral_filter_of_dominated_convergence B _ _ hB
  · exact ae_of_all _ fun z => continuousAt_excess_integrand α ν k r hν hr z
  · exact eventually_of_mem hm fun s hs' => (h.meas s hs').aestronglyMeasurable
  · exact eventually_of_mem hm fun s hs' => ae_of_all _ (H s hs')

theorem continuousOn_excess : ContinuousOn (excess α ν k) (Ioi 0) :=
  fun s hs => (continuousAt_excess α ν k s hν hs).continuousWithinAt

/-- Averaging the pointwise positive-part inequality, with the mass of
the observation density evaluated explicitly. -/
theorem two_mul_mmse_sub_trace_sq_le (hr : 0 < r) :
    2 * mmse α ν r - (∫ z, Gaussian.density α ν r z *
      ((normalizedCovariance α ν r z) ^ 2).trace) - (k : ℝ) ≤ excess α ν k r := by
  have ht := (integrable_mmse α ν r hν hr).const_mul (2 : ℝ)
  have hq := integrable_density_trace_sq α hν hr
  have hk := (GaussianLaw.integrable_density α hν hr).mul_const (k : ℝ)
  calc
    _ = ∫ z, (2 * (Gaussian.density α ν r z * (normalizedCovariance α ν r z).trace) -
          Gaussian.density α ν r z * ((normalizedCovariance α ν r z) ^ 2).trace) -
          Gaussian.density α ν r z * (k : ℝ) := by
      rw [integral_sub (ht.sub' hq) hk, integral_sub ht hq, integral_const_mul,
        integral_mul_const, GaussianLaw.integral_density α hν hr, one_mul, mmse]
    _ ≤ _ := by
      apply integral_mono ((ht.sub' hq).sub' hk) (integrable_excess α ν k r hν hr)
      intro z
      dsimp only
      rw [mul_left_comm (2 : ℝ), ← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (density_pos α z hν r).le

/-- Pointwise differential inequality in the form used by
`GaussFTC.integrated_gap_bound`. -/
theorem mmse_le_add_excess_add_deriv (hr : 0 < r) (hα : ∀ i, 1 ≤ α i) :
    mmse α ν r ≤ (k : ℝ) + excess α ν k r + r * deriv (mmse α ν) r / 2 := by
  linarith only [two_mul_mmse_sub_trace_sq_le α ν k r hν hr,
    integral_trace_sq_le_mmse_add_deriv α ν r hν hr hα]

end Vertical.MMSE
