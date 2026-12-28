-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.GaussianLaw
public import Vertical.HeatIntegral

@[expose] public section
noncomputable section

open MeasureTheory
namespace Vertical.Fisher
open Gaussian GaussianLaw HeatIntegral

/-!
# Conditional entropy production

For each vertical coordinate the joint score averages to the marginal
score on each spatial slice. Centering there gives an exact square for
the difference of the two Fisher integrals. At unit scale a comparison
with an independent standard spatial Gaussian bounds the entropy gap.
-/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
  (hν : UnitSupported ν) {r : ℝ}

include hν

/-- In a vertical derivative of the kernel the multiplier is independent
of the spatial observation. Its absolute integral in space is continuous
in the input and hence integrable on the support. -/
theorem integrable_kernelFirst_spatial_prod (hr : 0 < r) (i : Fin b) (v : T b) :
    Integrable (fun a : X d × P d b => kernelFirst α r (a.1,v) a.2 (.inr i))
      (volume.prod ν) := by
  have hc : Continuous (fun a : X d × P d b => kernelFirst α r (a.1,v) a.2 (.inr i)) := by
    unfold kernelFirst kernel logFactor
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).2
  constructor
  · refine ae_of_all _ fun p => ?_
    have hk : Integrable (fun y : X d => kernel α r (y,v) p) volume := by
      apply Integrable.of_integral_ne_zero
      rw [integral_kernel_spatial α hr]
      exact (kernel_pos _ _ _ _).ne'
    exact hk.mul_const ((p.2 i - v i) / r ^ (2 * α i))
  · simp only [kernelFirst, coord, variance_vertical, norm_mul, Real.norm_eq_abs,
      abs_of_pos (kernel_pos _ _ _ _), integral_mul_const, integral_kernel_spatial α hr]
    apply hν.integrable
    unfold verticalInput kernel logFactor
    fun_prop

private theorem density_score_eq (r : ℝ) (k : Index d b) (z : P d b) :
    Gaussian.density α ν r z * partialD k (fun q => Real.log (Gaussian.density α ν r q)) z =
      ∫ p, kernelFirst α r z p k ∂ν := by
  rw [← partialD_density_eq α hν r k]
  change partialD k (moment α ν (fun _ => 1) r) z = _
  simpa only [mul_one] using partialD_moment α z hν (continuous_const (y := (1 : ℝ))) r k

theorem integrable_density_score_spatial (hr : 0 < r) (i : Fin b) (v : T b) :
    Integrable (fun y : X d => Gaussian.density α ν r (y,v) *
      partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) (y,v)) volume := by
  simp only [density_score_eq α hν]
  exact (integrable_kernelFirst_spatial_prod α hν hr i v).integral_prod_left

/-- The score identity on every spatial slice, with both densities explicit. -/
theorem integral_density_score_spatial (hr : 0 < r) (i : Fin b) (v : T b) :
    (∫ y : X d, Gaussian.density α ν r (y,v) *
      partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) (y,v)) =
    verticalDensity α ν r v * verticalD i (fun w => Real.log (verticalDensity α ν r w)) v := by
  have he := verticalD_eq v i (fun q => Real.log (Gaussian.density α (ν.map verticalInput) r q))
  unfold verticalDensity
  rw [he, density_score_eq α hν.vertical,
    integral_map measurable_verticalInput.aemeasurable
      (continuous_kernelFirst α r (0,v) (.inr i)).aestronglyMeasurable]
  simp only [density_score_eq α hν]
  rw [integral_integral_swap (integrable_kernelFirst_spatial_prod α hν hr i v)]
  simp only [kernelFirst, coord, variance_vertical, integral_mul_const,
    integral_kernel_spatial α hr, verticalInput]

omit hν in
private theorem centered_square {E : Type} [MeasureSpace E] {w g : E → ℝ}
    (hw : Integrable w volume) (hg : Integrable (fun x => w x * g x) volume)
    (h₂ : Integrable (fun x => w x * g x ^ 2) volume) {m c : ℝ}
    (hm : (∫ x, w x) = m) (hc : (∫ x, w x * g x) = m * c) :
    (∫ x, w x * g x ^ 2) - m * c ^ 2 = ∫ x, w x * (g x - c) ^ 2 := by
  have he (x : E) : w x * (g x - c) ^ 2 =
      w x * g x ^ 2 - w x * g x * (2 * c) + w x * c ^ 2 := by ring
  simp only [he]
  rw [integral_add,
    integral_sub h₂ (hg.mul_const _), integral_mul_const, integral_mul_const, hm, hc]
  · ring
  · exact h₂.sub (hg.mul_const (2 * c))
  · exact hw.mul_const (c ^ 2)

/-- The loss in each vertical Fisher integral is the mean squared difference
between the joint score and the marginal score. -/
theorem vertical_fisher_difference_eq (hr : 0 < r) (i : Fin b) :
    (∫ z, Gaussian.density α ν r z *
      partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) z ^ 2) -
    (∫ v, verticalDensity α ν r v *
      verticalD i (fun w => Real.log (verticalDensity α ν r w)) v ^ 2) =
    ∫ v, ∫ y : X d, Gaussian.density α ν r (y,v) *
      (partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) (y,v) -
        verticalD i (fun w => Real.log (verticalDensity α ν r w)) v) ^ 2 := by
  have h₂ : Integrable (fun z : P d b => Gaussian.density α ν r z *
      partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) z ^ 2)
      (volume.prod volume) := integrable_density_score_sq α hν hr (.inr i)
  rw [show (volume : Measure (P d b)) = volume.prod volume from rfl,
    integral_prod_symm _ h₂, ← integral_sub h₂.integral_prod_right
    (integrable_vertical_score_sq α hν hr i)]
  apply integral_congr_ae
  filter_upwards [h₂.prod_left_ae] with v hv
  exact centered_square (g := fun y : X d =>
    partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) (y,v))
    (integrable_density_spatial α hν hr v) (integrable_density_score_spatial α hν hr i v)
    hv (integral_density_spatial α hν hr v) (integral_density_score_spatial α hν hr i v)

theorem vertical_fisher_difference_nonneg (hr : 0 < r) (i : Fin b) :
    0 ≤ (∫ z, Gaussian.density α ν r z *
      partialD (.inr i) (fun q => Real.log (Gaussian.density α ν r q)) z ^ 2) -
      ∫ v, verticalDensity α ν r v *
        verticalD i (fun w => Real.log (verticalDensity α ν r w)) v ^ 2 := by
  rw [vertical_fisher_difference_eq α hν hr i]
  exact integral_nonneg fun v => integral_nonneg fun y =>
    mul_nonneg (density_pos α (y,v) hν r).le (sq_nonneg _)

/-- The derivative in the dimension deficit estimate exists at every positive scale. -/
theorem differentiableAt_conditional_entropy (hr : 0 < r) :
    DifferentiableAt ℝ (fun s =>
      (∫ v, verticalDensity α ν s v * Real.log (verticalDensity α ν s v)) -
        ∫ z, entropyDensity α ν s z) r :=
  (hasDerivAt_vertical_entropy α hν hr).differentiableAt.sub
    (hasDerivAt_integral_entropyDensity α hν hr).differentiableAt

/-- The dimension deficit is at most the logarithmic scale derivative
of the conditional differential entropy. -/
theorem conditional_entropy_deriv_lower (hr : 0 < r) (hα : ∀ i, 1 ≤ α i) :
    d - (∫ z, Gaussian.density α ν r z * (normalizedCovariance α ν r z).trace) ≤
    r * deriv (fun s =>
      (∫ v, verticalDensity α ν s v * Real.log (verticalDensity α ν s v)) -
        ∫ z, entropyDensity α ν s z) r := by
  rw [conditional_entropy_heat α hν hr, integral_density α hν hr, mul_one]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (vertical_fisher_difference_nonneg α hν hr i)
  exact mul_nonneg (zero_le_one.trans (hα i)) (Real.rpow_pos_of_pos hr _).le

omit hν

/-! The spatial comparison law is the Gaussian kernel with no vertical
coordinates, centered at the origin and evaluated at scale one. -/

private def spatialPDF (y : X d) : ℝ :=
  kernel (fun _ : Fin 0 => 0) 1 (y,0) (0 : P d 0)

private theorem integral_spatialPDF (d : ℕ) : (∫ y : X d, spatialPDF y) = 1 := by
  unfold spatialPDF
  rw [integral_kernel_spatial _ zero_lt_one]
  simp [kernel]

private theorem log_spatialPDF (y : X d) :
    Real.log (spatialPDF y) =
      -(d * Real.log (Real.sqrt (2 * Real.pi))) - ‖y‖ ^ 2 / 2 := by
  rw [spatialPDF, kernel, Real.log_exp, Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq]
  simp [logFactor, coord, Gaussian.variance, Finset.sum_sub_distrib, Finset.sum_div]

private theorem log_comparison {f u : ℝ} (hf : 0 < f) (hu : 0 < u) (y : X d) :
    f * Real.log u - f * Real.log f ≤
      spatialPDF y * u - f + f * (d * Real.log (Real.sqrt (2 * Real.pi))) +
        f * ‖y‖ ^ 2 / 2 := by
  have hg : 0 < spatialPDF y := kernel_pos _ _ _ _
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (mul_pos hg hu) hf)) hf.le
  rw [Real.log_div (mul_pos hg hu).ne' hf.ne', Real.log_mul hg.ne' hu.ne',
    log_spatialPDF, mul_sub f (spatialPDF y * u / f), mul_div_cancel₀ _ hf.ne'] at h
  linarith only [h]

include hν

/-- Compare the joint density with the product of the vertical marginal
and the standard spatial Gaussian. Both integrate to one, leaving only
the spatial Gaussian normalization and second moment. -/
theorem conditional_entropy_upper (hr : 0 < r) :
    (∫ v, verticalDensity α ν r v * Real.log (verticalDensity α ν r v)) -
      (∫ z, entropyDensity α ν r z) ≤
    d * Real.log (Real.sqrt (2 * Real.pi)) + (1 + d * r ^ 2) / 2 := by
  let C := d * Real.log (Real.sqrt (2 * Real.pi))
  have hf := GaussianLaw.integrable_density α hν hr
  have hg : Integrable (spatialPDF (d := d)) volume :=
    .of_integral_ne_zero (by rw [integral_spatialPDF]; exact one_ne_zero)
  have hgu : Integrable (fun z : P d b => spatialPDF z.1 * verticalDensity α ν r z.2) volume :=
    hg.mul_prod (integrable_verticalDensity α hν hr)
  have hmass : (∫ z : P d b, spatialPDF z.1 * verticalDensity α ν r z.2) = 1 := by
    rw [show (volume : Measure (P d b)) = volume.prod volume from rfl,
      integral_prod_mul, integral_spatialPDF, integral_verticalDensity α hν hr, one_mul]
  have hm := (continuous_density α hν r).measurable
  have hn := fun z => (density_pos α z hν r).le
  have hy := (integrable_weight hm hn (fun z => ‖z.1‖ ^ 2)).mp
    (integrable_spatial_norm_sq α hν hr)
  have hy' : (∫ z, Gaussian.density α ν r z * ‖z.1‖ ^ 2) ≤ 1 + d * r ^ 2 :=
    (integral_weight hm hn (fun z => ‖z.1‖ ^ 2)).symm.trans_le
      (spatial_second_moment_le α hν hr)
  have hv := integrable_density_log_verticalDensity α hν hr
  have he := GaussianLaw.integrable_entropyDensity α hν hr
  rw [← integral_density_log_verticalDensity α hν hr, ← integral_sub hv he]
  calc
    _ ≤ ∫ z : P d b, spatialPDF z.1 * verticalDensity α ν r z.2 - Gaussian.density α ν r z +
          Gaussian.density α ν r z * C + Gaussian.density α ν r z * ‖z.1‖ ^ 2 / 2 := by
      apply integral_mono (hv.sub he) (((hgu.sub hf).add (hf.mul_const C)).add (hy.div_const 2))
      exact fun z => log_comparison (density_pos α z hν r) (verticalDensity_pos α r z.2 hν) z.1
    _ = C + (∫ z, Gaussian.density α ν r z * ‖z.1‖ ^ 2) / 2 := by
      rw [integral_add, integral_add, integral_sub hgu hf, integral_mul_const,
        integral_div, hmass, integral_density α hν hr, sub_self, zero_add, one_mul]
      · exact hgu.sub hf
      · exact hf.mul_const C
      · exact (hgu.sub hf).add (hf.mul_const C)
      · exact hy.div_const 2
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hy' (by norm_num)) C

/-- At the upper endpoint the constant depends only on the spatial dimension. -/
theorem conditional_entropy_one_upper :
    (∫ v, verticalDensity α ν 1 v * Real.log (verticalDensity α ν 1 v)) -
      (∫ z, entropyDensity α ν 1 z) ≤
    d * Real.log (Real.sqrt (2 * Real.pi)) + (1 + (d : ℝ)) / 2 := by
  simpa only [one_pow, mul_one] using conditional_entropy_upper α hν zero_lt_one

end Vertical.Fisher
