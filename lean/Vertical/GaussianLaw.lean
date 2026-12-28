-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Reference
public import Vertical.GaussianLaw.Weights

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-!
# Global laws of the anisotropic Gaussian observations

* `noise_map_coord`, `noise_independent` and `independent_input_noise` describe
  the fixed coupling in `observation_law`. The joint version is `map_joint`.
* `integral_kernel`, `integral_density`, `integral_verticalDensity` give the
  normalizations. `integral_density_spatial` identifies the marginal pointwise.
* `integral_coord_sq` and `integral_verticalSq` are exact moment identities.
  `tendsto_integral_verticalLaw` handles continuous tests of quadratic growth.
* `integrable_entropyDensity`, `integrable_vertical_entropyDensity` and
  `integrable_weighted_log_posterior` give absolute integrability. The Gaussian
  reference log integral converges by `tendsto_integral_log_referencePDF`.
-/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
  (hν : UnitSupported ν) {r : ℝ}

include hν

/-- The original density and explicit vector observation on one probability
space for all positive scales. -/
theorem observation_law (hr : 0 < r) :
    volume.withDensity (fun z => ENNReal.ofReal (Gaussian.density α ν r z)) =
      (ν.prod (noise d b)).map
        (fun a => (a.1.1 + r • a.2.1, fun i => a.1.2 i + r ^ α i * a.2.2 i)) :=
  law_eq_map α hν hr

theorem integral_density_test (hr : 0 < r) {g : P d b → ℝ} (hg : Measurable g) :
    (∫ z, Gaussian.density α ν r z * g z) =
      ∫ a, g (observe α r a) ∂ν.prod (noise d b) := by
  rw [← integral_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) g, observation_law α hν hr]
  exact integral_map (continuous_observe α r).measurable.aemeasurable hg.aestronglyMeasurable

theorem integrable_density_test_iff (hr : 0 < r) {g : P d b → ℝ} (hg : Measurable g) :
    Integrable (fun z => Gaussian.density α ν r z * g z) volume ↔
      Integrable (fun a => g (observe α r a)) (ν.prod (noise d b)) := by
  rw [← integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) g, observation_law α hν hr]
  exact integrable_map_measure hg.aestronglyMeasurable
    (continuous_observe α r).measurable.aemeasurable

theorem integrable_density_norm_sq (hr : 0 < r) :
    Integrable (fun z => Gaussian.density α ν r z * ‖z‖ ^ 2) volume :=
  (integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) _).mp (integrable_norm_sq α hν hr)

theorem integrable_verticalDensity_mul_sq (hr : 0 < r) :
    Integrable (fun v => verticalDensity α ν r v * verticalSq v) volume :=
  (integrable_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) _).mp (integrable_verticalSq α hν hr)

theorem integral_verticalDensity_mul_sq (hr : 0 < r) :
    (∫ v, verticalDensity α ν r v * verticalSq v) =
      (∫ v, verticalSq v ∂ν.map Prod.snd) + ∑ i, r ^ (2 * α i) :=
  (integral_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) verticalSq).symm.trans
      (integral_verticalSq α hν hr)

/-- The spatial observation has second moment at most `1 + d` at scale one. -/
theorem spatial_second_moment_le (hr : 0 < r) :
    (∫ z, ‖z.1‖ ^ 2 ∂law α ν r) ≤ 1 + d * r ^ 2 := by
  rw [integral_spatial_norm_sq α hν hr]
  apply add_le_add_left
  have h : (fun p : P d b => ‖p.1‖ ^ 2) ≤ᵐ[ν] (fun _ => (1 : ℝ)) := by
    filter_upwards [hν] with p hp
    exact pow_le_one₀ (norm_nonneg _) hp.1
  simpa using integral_mono_ae (hν.integrable (by fun_prop)) (integrable_const _) h

omit hν in
theorem integrable_kernel_norm_sq (hr : 0 < r) (p : P d b) :
    Integrable (fun z => kernel α r z p * ‖z‖ ^ 2) volume := by
  have hi := integrable_finsetSum Finset.univ
    (fun k _ => integrable_kernel_coord_sq α hr p k)
  apply hi.mono' ((measurable_kernel_obs α r p).mul (by fun_prop)).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  have hk := kernel_pos α r z p
  change ‖kernel α r z p * ‖z‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le (sq_nonneg ‖z‖)),
    ← Finset.mul_sum, Fintype.sum_sum_type]
  apply mul_le_mul_of_nonneg_left _ hk.le
  change ‖z‖ ^ 2 ≤ (∑ j, z.1 j ^ 2) + verticalSq z.2
  rw [← EuclideanSpace.real_norm_sq_eq, Prod.norm_def]
  have hv := norm_sq_le_verticalSq z.2
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    exact hv.trans (le_add_of_nonneg_left (sq_nonneg ‖z.1‖))
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right ((sq_nonneg ‖z.2‖).trans hv)

omit hν in
theorem integral_kernel_spatial_error_sq (hr : 0 < r) (p : P d b) :
    (∫ z, kernel α r z p * ‖z.1 - p.1‖ ^ 2) = d * r ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  change (∫ z, ∑ j : Fin d, kernel α r z p *
    (coord (.inl j) z - coord (.inl j) p) ^ 2) = _
  rw [integral_finsetSum _ (fun j _ => integrable_kernel_centered_sq α hr p (.inl j))]
  simp [integral_kernel_centered_sq α hr p]

theorem integrable_verticalSq_input : Integrable verticalSq (ν.map Prod.snd) := by
  have hc : Continuous (verticalSq (b := b)) := by unfold verticalSq; fun_prop
  rw [integrable_map_measure hc.aestronglyMeasurable measurable_snd.aemeasurable]
  exact hν.integrable (hc.comp continuous_snd)

/-- For a single coordinate only the exponent at that coordinate must be positive. -/
theorem tendsto_integral_vertical_coord_sq (i : Fin b) (hi : 0 < α i) :
    Tendsto (fun r => ∫ v, v i ^ 2 ∂verticalLaw α ν r) (𝓝[>] 0)
      (𝓝 (∫ v, v i ^ 2 ∂ν.map Prod.snd)) := by
  rw [integral_map measurable_snd.aemeasurable
    (show Continuous (fun v : T b => v i ^ 2) by fun_prop).aestronglyMeasurable]
  have hpos : 0 < 2 * α i := by positivity
  have h := (Real.continuousAt_rpow_const 0 (2 * α i) (.inr hpos.le)).tendsto
  rw [Real.zero_rpow hpos.ne'] at h
  have t := (tendsto_const_nhds (x := ∫ p, p.2 i ^ 2 ∂ν)).add (h.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (integral_vertical_coord_sq α hν hr i).symm

end Vertical.GaussianLaw
