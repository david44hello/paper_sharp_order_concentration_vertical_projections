-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-! Weak convergence and convergence of second moments on the vertical
space use the same coupling. Only strictly positive exponents are needed. -/

variable {d b : ℕ} {α : Fin b → ℝ} {ν : Measure (P d b)}

theorem tendsto_observe_vertical (hα : ∀ i, 0 < α i) (a : P d b × P d b) :
    Tendsto (fun r => (observe α r a).2) (𝓝[>] 0) (𝓝 a.1.2) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Tendsto (fun r : ℝ => r ^ α i) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const 0 (α i) (.inr (hα i).le)).tendsto
    rw [Real.zero_rpow (hα i).ne'] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul, add_zero] using!
    (tendsto_const_nhds (x := a.1.2 i)).add (h.mul (tendsto_const_nhds (x := a.2.2 i)))

private theorem verticalSq_bound (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (a : P d b × P d b) :
    verticalSq (observe α r a).2 ≤ 2 * verticalSq a.1.2 + 2 * verticalSq a.2.2 := by
  unfold verticalSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change (a.1.2 i + r ^ α i * a.2.2 i) ^ 2 ≤ _
  have h : (r ^ α i * a.2.2 i) ^ 2 ≤ a.2.2 i ^ 2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    exact pow_le_one₀ (Real.rpow_pos_of_pos hr _).le (Real.rpow_le_one hr.le hr' (hα i).le)
  nlinarith [sq_nonneg (a.1.2 i - r ^ α i * a.2.2 i)]

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν) (hα : ∀ i, 0 < α i)
include hν hα

/-- Convergence holds for continuous tests of at most quadratic growth. -/
theorem tendsto_integral_verticalLaw {g : T b → ℝ} (hg : Continuous g)
    {A B : ℝ} (hB : 0 ≤ B) (hbound : ∀ v, ‖g v‖ ≤ A + B * verticalSq v) :
    Tendsto (fun r => ∫ v, g v ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, g v ∂ν.map Prod.snd)) := by
  let μ := ν.prod (noise d b)
  let F := fun (r : ℝ) (a : P d b × P d b) => g (observe α r a).2
  let f := fun a : P d b × P d b => g a.1.2
  let bound := fun a : P d b × P d b =>
    A + B * (2 * verticalSq a.1.2 + 2 * verticalSq a.2.2)
  have hi : Integrable bound μ := by
    have h1 : Integrable (fun p => verticalSq p.2) ν := by
      apply hν.integrable
      unfold verticalSq
      fun_prop
    have h2 : Integrable (fun n => verticalSq n.2) (noise d b) :=
      integrable_finsetSum _ fun i _ => integrable_noise_coord_sq (.inr i)
    exact (integrable_const A).add ((((h1.comp_fst _).const_mul 2).add
      ((h2.comp_snd _).const_mul 2)).const_mul B)
  have ht : Tendsto (fun r => ∫ a, F r a ∂μ) (𝓝[>] 0) (𝓝 (∫ a, f a ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound _ _ hi
    · exact ae_of_all _ fun a => (hg.tendsto _).comp (tendsto_observe_vertical hα a)
    · exact Eventually.of_forall fun r =>
        (hg.comp (continuous_observe α r).snd).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hr'
      exact ae_of_all _ fun a => (hbound _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (verticalSq_bound hα hr (le_of_lt hr') a) hB))
  have he : (∫ a, f a ∂μ) = ∫ v, g v ∂ν.map Prod.snd := by
    rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    simpa [f, μ] using integral_fun_fst (μ := ν) (ν := noise d b) (fun p => g p.2)
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← law_map_snd α hν hr, law_eq_map α hν hr,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    integral_map (continuous_observe α r).measurable.aemeasurable
      (show Continuous (fun z : P d b => g z.2) from hg.comp continuous_snd).aestronglyMeasurable]

theorem tendsto_verticalLaw_weak (g : BoundedContinuousFunction (T b) ℝ) :
    Tendsto (fun r => ∫ v, g v ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, g v ∂ν.map Prod.snd)) :=
  tendsto_integral_verticalLaw hν hα g.continuous (A := ‖g‖) (B := 0) le_rfl
    (fun v => by simpa using g.norm_coe_le_norm v)

theorem tendsto_integral_verticalSq :
    Tendsto (fun r => ∫ v, verticalSq v ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, verticalSq v ∂ν.map Prod.snd)) := by
  apply tendsto_integral_verticalLaw hν hα (A := 0) (B := 1)
    (by unfold verticalSq; fun_prop) zero_le_one
  intro v
  have h : 0 ≤ verticalSq v := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp [abs_of_nonneg h]

theorem tendsto_integral_vertical_norm_sq :
    Tendsto (fun r => ∫ v, ‖v‖ ^ 2 ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, ‖v‖ ^ 2 ∂ν.map Prod.snd)) := by
  apply tendsto_integral_verticalLaw hν hα (A := 0) (B := 1) (by fun_prop) zero_le_one
  intro v
  simpa [abs_of_nonneg (sq_nonneg ‖v‖)] using norm_sq_le_verticalSq v

theorem tendsto_integral_verticalDensity_mul_sq :
    Tendsto (fun r => ∫ v, verticalDensity α ν r v * verticalSq v) (𝓝[>] 0)
      (𝓝 (∫ v, verticalSq v ∂ν.map Prod.snd)) := by
  apply (tendsto_integral_verticalSq hν hα).congr'
  exact Eventually.of_forall fun r => integral_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) verticalSq

end Vertical.GaussianLaw
