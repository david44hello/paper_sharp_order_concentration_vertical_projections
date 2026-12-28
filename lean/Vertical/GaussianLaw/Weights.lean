-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Log

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-! Expectations involving the original input, noise, and posterior weights. -/

variable {d b : ℕ} (α : Fin b → ℝ) {r : ℝ}

theorem integral_kernel_test (hr : 0 < r) (p : P d b)
    {g : P d b → ℝ} (hg : Measurable g) :
    (∫ z, kernel α r z p * g z) = ∫ n, g (observe α r (p,n)) ∂noise d b := by
  rw [← integral_weight (measurable_kernel_obs α r p) (fun z => (kernel_pos α r z p).le) g,
    ← map_noise α hr p, integral_map (by fun_prop) hg.aestronglyMeasurable]

theorem integral_kernel_centered_sq (hr : 0 < r) (p : P d b) (k : Index d b) :
    (∫ z, kernel α r z p * (coord k z - coord k p) ^ 2) = Gaussian.variance α r k := by
  rw [integral_kernel_test α hr p (g := fun z => (coord k z - coord k p) ^ 2) (by fun_prop)]
  simp only [coord_observe, add_sub_cancel_left, mul_pow]
  rw [integral_const_mul, integral_noise_coord_sq, mul_one, variance_eq_sq α hr]

theorem integrable_kernel_centered_sq (hr : 0 < r) (p : P d b) (k : Index d b) :
    Integrable (fun z => kernel α r z p * (coord k z - coord k p) ^ 2) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_kernel_centered_sq α hr]
  exact (variance_pos α hr k).ne'

theorem integral_kernel_coord_sq (hr : 0 < r) (p : P d b) (k : Index d b) :
    (∫ z, kernel α r z p * coord k z ^ 2) = coord k p ^ 2 + Gaussian.variance α r k := by
  rw [integral_kernel_test α hr p (g := fun z => coord k z ^ 2) (by fun_prop)]
  let s := r ^ weight α k
  have he : (fun n => coord k (observe α r (p,n)) ^ 2) =
      fun n => coord k p ^ 2 + (2 * coord k p * s) * coord k n + s ^ 2 * coord k n ^ 2 := by
    funext n
    rw [coord_observe]
    dsimp [s]
    ring
  have h1 := (integrable_noise_coord k).const_mul (2 * coord k p * s)
  have h2 := (integrable_noise_coord_sq k).const_mul (s ^ 2)
  rw [he, integral_add ((integrable_const _).fun_add h1) h2, integral_add (integrable_const _) h1,
    integral_const_mul, integral_noise_coord, integral_const_mul, integral_noise_coord_sq]
  simp [variance_eq_sq α hr, s]

theorem integrable_kernel_coord_sq (hr : 0 < r) (p : P d b) (k : Index d b) :
    Integrable (fun z => kernel α r z p * coord k z ^ 2) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_kernel_coord_sq α hr]
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (variance_pos α hr k)).ne'

/-- The displacement cancels the input exactly on the coupling. -/
theorem log_kernel_observe (hr : 0 < r) (p n : P d b) :
    Real.log (kernel α r (observe α r (p,n)) p) =
      ∑ k : Index d b, (-Real.log (Real.sqrt (2 * Real.pi)) - weight α k * Real.log r -
        coord k n ^ 2 / 2) := by
  rw [kernel, Real.log_exp]
  apply Finset.sum_congr rfl
  intro k _
  rw [logFactor, coord_observe, variance_eq_sq α hr]
  have hs := (Real.rpow_pos_of_pos hr (weight α k)).ne'
  field_simp
  ring

theorem integrable_log_kernel_noise (hr : 0 < r) (p : P d b) :
    Integrable (fun n => Real.log (kernel α r (observe α r (p,n)) p)) (noise d b) := by
  simp only [log_kernel_observe α hr]
  apply integrable_finsetSum
  exact fun k _ => (integrable_const _).sub ((integrable_noise_coord_sq k).div_const 2)

theorem integrable_kernel_log_kernel (hr : 0 < r) (p : P d b) :
    Integrable (fun z => kernel α r z p * Real.log (kernel α r z p)) volume := by
  apply (integrable_weight (measurable_kernel_obs α r p) (fun z => (kernel_pos α r z p).le)
    (fun z => Real.log (kernel α r z p))).mp
  rw [← map_noise α hr p,
    integrable_map_measure (measurable_kernel_obs α r p).log.aestronglyMeasurable (by fun_prop)]
  exact integrable_log_kernel_noise α hr p

theorem integrable_log_kernel_observe (ν : Measure (P d b)) [IsFiniteMeasure ν] (hr : 0 < r) :
    Integrable (fun a => Real.log (kernel α r (observe α r a) a.1)) (ν.prod (noise d b)) := by
  have he : (fun a : P d b × P d b => Real.log (kernel α r (observe α r a) a.1)) =
      fun a => Real.log (kernel α r (observe α r (0,a.2)) (0 : P d b)) := by
    funext a
    rcases a with ⟨p,n⟩
    rw [log_kernel_observe α hr, log_kernel_observe α hr]
  rw [he]
  exact (integrable_log_kernel_noise α hr 0).comp_snd ν

variable {ν : Measure (P d b)} [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem integrable_log_posterior_weight (hr : 0 < r) :
    Integrable (fun a => Real.log (kernel α r (observe α r a) a.1 /
      Gaussian.density α ν r (observe α r a))) (ν.prod (noise d b)) := by
  have hd := integrable_log_density α hν hr
  rw [law_eq_map α hν hr, integrable_map_measure
    (continuous_density α hν r).measurable.log.aestronglyMeasurable
    (continuous_observe α r).measurable.aemeasurable] at hd
  simp only [Real.log_div (kernel_pos _ _ _ _).ne' (density_pos α _ hν r).ne']
  exact (integrable_log_kernel_observe α ν hr).sub hd

theorem integrable_weighted_log_posterior (hr : 0 < r) :
    Integrable (fun a => kernel α r a.2 a.1 *
      Real.log (kernel α r a.2 a.1 / Gaussian.density α ν r a.2)) (ν.prod volume) := by
  have hk : Measurable (fun a : P d b × P d b => kernel α r a.2 a.1) := by
    unfold kernel logFactor
    fun_prop
  have hm : Measurable (fun a : P d b × P d b =>
      Real.log (kernel α r a.2 a.1 / Gaussian.density α ν r a.2)) :=
    (hk.div ((continuous_density α hν r).measurable.comp measurable_snd)).log
  have hi : Integrable (fun a => Real.log (kernel α r a.2 a.1 / Gaussian.density α ν r a.2))
      ((ν.prod (noise d b)).map (fun a => (a.1, observe α r a))) :=
    (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).mpr
      (integrable_log_posterior_weight α hν hr)
  rw [map_joint α ν hr, integrable_withDensity_iff_integrable_smul' hk.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (kernel_pos _ _ _ _).le, smul_eq_mul] using hi

theorem integrable_density_log_verticalDensity (hr : 0 < r) :
    Integrable (fun z => Gaussian.density α ν r z * Real.log (verticalDensity α ν r z.2))
      volume := by
  have h := integrable_log_verticalDensity α hν hr
  rw [← law_map_snd α hν hr, integrable_map_measure
    (continuous_verticalDensity α hν r).measurable.log.aestronglyMeasurable
    measurable_snd.aemeasurable] at h
  exact (integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) (fun z => Real.log (verticalDensity α ν r z.2))).mp h

theorem integral_density_log_verticalDensity (hr : 0 < r) :
    (∫ z, Gaussian.density α ν r z * Real.log (verticalDensity α ν r z.2)) =
      ∫ v, verticalDensity α ν r v * Real.log (verticalDensity α ν r v) := by
  rw [← integral_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) (fun v => Real.log (verticalDensity α ν r v))]
  change _ = ∫ v, Real.log (verticalDensity α ν r v) ∂verticalLaw α ν r
  rw [← law_map_snd α hν hr, integral_map measurable_snd.aemeasurable
    (continuous_verticalDensity α hν r).measurable.log.aestronglyMeasurable]
  exact (integral_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) (fun z => Real.log (verticalDensity α ν r z.2))).symm

end Vertical.GaussianLaw
