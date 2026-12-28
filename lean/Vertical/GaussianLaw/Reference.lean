-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Limit
public import Vertical.GaussianLaw.Log

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-! The standard Gaussian reference law on the target space. -/

variable {d b : ℕ}

def referencePDF (v : T b) : ℝ :=
  kernel (fun _ : Fin b => 0) 1 (0,v) (0 : P 0 b)

theorem referencePDF_pos (v : T b) : 0 < referencePDF v :=
  kernel_pos _ _ _ _

theorem continuous_referencePDF : Continuous (referencePDF (b := b)) := by
  unfold referencePDF kernel logFactor
  fun_prop

theorem referencePDF_eq_prod (v : T b) :
    referencePDF v = ∏ i, gaussianPDFReal 0 1 (v i) := by
  rw [referencePDF, kernel_eq_pdf _ zero_lt_one, Fintype.prod_sum_type]
  have hs : sqScale 1 = 1 := by
    ext
    change (1 : ℝ) ^ 2 = 1
    norm_num
  simp [coord, hs]

theorem density_standard_vertical :
    Vertical.density (Measure.pi (fun _ : Fin b => gaussianReal 0 1)) referencePDF := by
  refine ⟨continuous_referencePDF.measurable, fun v => (referencePDF_pos v).le, ?_⟩
  simp only [referencePDF_eq_prod]
  exact pi_gaussian_density (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero)

theorem log_referencePDF (v : T b) :
    Real.log (referencePDF v) =
      b * (-Real.log (Real.sqrt (2 * Real.pi))) - verticalSq v / 2 := by
  rw [referencePDF, kernel, Real.log_exp, Fintype.sum_sum_type]
  simp [logFactor, coord, Gaussian.variance, verticalSq, Finset.sum_sub_distrib,
    Finset.sum_div]

variable {α : Fin b → ℝ} {ν : Measure (P d b)} [IsProbabilityMeasure ν]
  (hν : UnitSupported ν)
include hν

theorem integrable_log_referencePDF_input :
    Integrable (fun v => Real.log (referencePDF v)) (ν.map Prod.snd) := by
  have hc : Continuous (fun v : T b => Real.log (referencePDF v)) :=
    continuous_referencePDF.log fun v => (referencePDF_pos v).ne'
  rw [integrable_map_measure hc.aestronglyMeasurable measurable_snd.aemeasurable]
  exact hν.integrable (hc.comp continuous_snd)

theorem integrable_log_referencePDF (α : Fin b → ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun v => Real.log (referencePDF v)) (verticalLaw α ν r) := by
  let := verticalLaw_probability α hν hr
  simp only [log_referencePDF]
  exact (integrable_const _).sub ((integrable_verticalSq α hν hr).div_const 2)

theorem integrable_vertical_relative_entropy (α : Fin b → ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun v => verticalDensity α ν r v *
      Real.log (verticalDensity α ν r v / referencePDF v)) volume := by
  apply (integrable_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) _).mp
  simp only [Real.log_div (verticalDensity_pos α r _ hν).ne' (referencePDF_pos _).ne']
  exact (integrable_log_verticalDensity α hν hr).sub (integrable_log_referencePDF hν α hr)

theorem tendsto_integral_log_referencePDF (hα : ∀ i, 0 < α i) :
    Tendsto (fun r => ∫ v, Real.log (referencePDF v) ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, Real.log (referencePDF v) ∂ν.map Prod.snd)) := by
  apply tendsto_integral_verticalLaw hν hα
    (A := |(b : ℝ) * (-Real.log (Real.sqrt (2 * Real.pi)))|) (B := 1 / 2)
    (continuous_referencePDF.log fun v => (referencePDF_pos v).ne') (by norm_num)
  intro v
  rw [Real.norm_eq_abs, log_referencePDF]
  apply (abs_sub _ _).trans
  have h : 0 ≤ verticalSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg (show 0 ≤ verticalSq v / 2 by positivity)]
  exact le_of_eq (by ring)

end Vertical.GaussianLaw
