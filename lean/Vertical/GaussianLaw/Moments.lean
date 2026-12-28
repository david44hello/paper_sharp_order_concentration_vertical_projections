-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Law

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-! Moments under the fixed coupling and under the density laws. -/

variable {d b : ℕ}

theorem integral_noise_coord (k : Index d b) :
    (∫ n, coord k n ∂noise d b) = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [← noise_map_coord k, integral_map (continuous_coord k).measurable.aemeasurable
    (by fun_prop)] at h
  exact h

theorem integral_noise_coord_sq (k : Index d b) :
    (∫ n, coord k n ^ 2 ∂noise d b) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simp only [sub_zero, NNReal.coe_one] at h
  rw [← noise_map_coord k, integral_map (continuous_coord k).measurable.aemeasurable
    (by fun_prop)] at h
  exact h

theorem integrable_noise_coord_sq (k : Index d b) :
    Integrable (fun n => coord k n ^ 2) (noise d b) :=
  .of_integral_ne_zero (by rw [integral_noise_coord_sq]; exact one_ne_zero)

theorem integrable_noise_coord (k : Index d b) : Integrable (coord k) (noise d b) :=
  ((memLp_two_iff_integrable_sq (continuous_coord k).aestronglyMeasurable).2
    (integrable_noise_coord_sq k)).integrable (by norm_num)

variable (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
  (hν : UnitSupported ν) {r : ℝ}
include hν

theorem integral_coord_sq (hr : 0 < r) (k : Index d b) :
    (∫ z, coord k z ^ 2 ∂law α ν r) =
      (∫ p, coord k p ^ 2 ∂ν) + Gaussian.variance α r k := by
  rw [law_eq_map α hν hr, integral_map (continuous_observe α r).measurable.aemeasurable
    (by fun_prop), variance_eq_sq α hr k]
  let s := r ^ weight α k
  have he : (fun a : P d b × P d b => coord k (observe α r a) ^ 2) =
      fun a => coord k a.1 ^ 2 + (2 * s) * (coord k a.1 * coord k a.2) +
        s ^ 2 * coord k a.2 ^ 2 := by
    funext a
    rw [coord_observe]
    dsimp [s]
    ring
  have h1 := (hν.integrable (g := fun p => coord k p ^ 2) (by fun_prop)).comp_fst (noise d b)
  have h2 := ((hν.integrable (continuous_coord k)).mul_prod
    (integrable_noise_coord k)).const_mul (2 * s)
  have h3 := ((integrable_noise_coord_sq k).comp_snd ν).const_mul (s ^ 2)
  rw [he, integral_add (h1.fun_add h2) h3, integral_add h1 h2,
    integral_const_mul, integral_prod_mul (coord k) (coord k), integral_noise_coord,
    integral_const_mul, integral_fun_fst (fun p => coord k p ^ 2),
    integral_fun_snd (fun n => coord k n ^ 2)]
  simp [integral_noise_coord_sq, s]

theorem integrable_coord_sq (hr : 0 < r) (k : Index d b) :
    Integrable (fun z => coord k z ^ 2) (law α ν r) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_coord_sq α hν hr]
  exact (add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _)
    (variance_pos α hr k)).ne'

theorem integrable_density_coord_sq (hr : 0 < r) (k : Index d b) :
    Integrable (fun z => Gaussian.density α ν r z * coord k z ^ 2) volume :=
  (integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) _).mp (integrable_coord_sq α hν hr k)

theorem integral_density_coord_sq (hr : 0 < r) (k : Index d b) :
    (∫ z, Gaussian.density α ν r z * coord k z ^ 2) =
      (∫ p, coord k p ^ 2 ∂ν) + Gaussian.variance α r k :=
  (integral_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) (fun z => coord k z ^ 2)).symm.trans
      (integral_coord_sq α hν hr k)

theorem integral_vertical_coord_sq (hr : 0 < r) (i : Fin b) :
    (∫ v, (v i) ^ 2 ∂verticalLaw α ν r) = (∫ p, p.2 i ^ 2 ∂ν) + r ^ (2 * α i) := by
  rw [← law_map_snd α hν hr, integral_map measurable_snd.aemeasurable
    (show Continuous (fun v : T b => (v i) ^ 2) by fun_prop).aestronglyMeasurable]
  exact integral_coord_sq α hν hr (.inr i)

theorem integrable_vertical_coord_sq (hr : 0 < r) (i : Fin b) :
    Integrable (fun v => (v i) ^ 2) (verticalLaw α ν r) := by
  rw [← law_map_snd α hν hr, integrable_map_measure
    (show Continuous (fun v : T b => (v i) ^ 2) by fun_prop).aestronglyMeasurable
    measurable_snd.aemeasurable]
  exact integrable_coord_sq α hν hr (.inr i)

/-- Euclidean second moment on the target. The native norm on the space of
functions is instead the supremum norm. -/
def verticalSq (v : T b) : ℝ := ∑ i, v i ^ 2

omit hν in
theorem norm_sq_le_verticalSq (v : T b) : ‖v‖ ^ 2 ≤ verticalSq v := by
  have h : 0 ≤ verticalSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) h).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) h, sq_abs]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem integrable_verticalSq (hr : 0 < r) :
    Integrable verticalSq (verticalLaw α ν r) :=
  integrable_finsetSum _ fun i _ => integrable_vertical_coord_sq α hν hr i

theorem integrable_vertical_norm_sq (hr : 0 < r) :
    Integrable (fun v => ‖v‖ ^ 2) (verticalLaw α ν r) := by
  apply (integrable_verticalSq α hν hr).mono' (by fun_prop)
  exact ae_of_all _ fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact norm_sq_le_verticalSq v

theorem integral_verticalSq (hr : 0 < r) :
    (∫ v, verticalSq v ∂verticalLaw α ν r) =
      (∫ v, verticalSq v ∂ν.map Prod.snd) + ∑ i, r ^ (2 * α i) := by
  have hc : Continuous (verticalSq (b := b)) := by unfold verticalSq; fun_prop
  rw [integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]
  unfold verticalSq
  rw [integral_finsetSum _ (fun i _ => integrable_vertical_coord_sq α hν hr i),
    integral_finsetSum _ (fun i _ => hν.integrable (g := fun p => p.2 i ^ 2) (by fun_prop))]
  simp only [integral_vertical_coord_sq α hν hr, Finset.sum_add_distrib]

theorem integrable_spatial_norm_sq (hr : 0 < r) :
    Integrable (fun z => ‖z.1‖ ^ 2) (law α ν r) := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ fun i _ => integrable_coord_sq α hν hr (.inl i)

theorem integral_spatial_norm_sq (hr : 0 < r) :
    (∫ z, ‖z.1‖ ^ 2 ∂law α ν r) = (∫ p, ‖p.1‖ ^ 2 ∂ν) + d * r ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  change (∫ z, ∑ j : Fin d, coord (.inl j) z ^ 2 ∂law α ν r) =
    (∫ p, ∑ j : Fin d, coord (.inl j) p ^ 2 ∂ν) + _
  rw [integral_finsetSum _ (fun j _ => integrable_coord_sq α hν hr (.inl j)),
    integral_finsetSum _ (fun j _ => hν.integrable (g := fun p => coord (.inl j) p ^ 2) (by fun_prop))]
  simp [integral_coord_sq α hν hr, Finset.sum_add_distrib]

theorem integrable_norm_sq (hr : 0 < r) :
    Integrable (fun z => ‖z‖ ^ 2) (law α ν r) := by
  have ht := integrable_vertical_norm_sq α hν hr
  rw [← law_map_snd α hν hr, integrable_map_measure (by fun_prop)
    measurable_snd.aemeasurable] at ht
  apply ((integrable_spatial_norm_sq α hν hr).add ht).mono' (by fun_prop)
  refine ae_of_all _ fun z => ?_
  change ‖‖z‖ ^ 2‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z‖), Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg ‖z.1‖)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg ‖z.2‖)

end Vertical.GaussianLaw
