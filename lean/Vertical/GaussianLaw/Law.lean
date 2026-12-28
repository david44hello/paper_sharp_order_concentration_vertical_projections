-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GaussianLaw.Core

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

private theorem marginal {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {τ : Measure F} [SFinite μ] [SFinite τ]
    {w : E × F → ℝ} (hw : Measurable w) (hpos : ∀ a, 0 ≤ w a)
    (hi : ∀ y, Integrable (fun x => w (x,y)) μ) :
    ((μ.prod τ).withDensity (fun a => ENNReal.ofReal (w a))).map Prod.snd =
      τ.withDensity (fun y => ENNReal.ofReal (∫ x, w (x,y) ∂μ)) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
    show Prod.snd ⁻¹' s = (univ : Set E) ×ˢ s by ext; simp,
    setLIntegral_prod_symm _ hw.ennreal_ofReal.aemeasurable, Measure.restrict_univ,
    withDensity_apply _ hs]
  exact lintegral_congr fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ fun x => hpos (x,y))).symm

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} {r : ℝ}

/-- Joint law of the input and observation. This retains the original input
as the first coordinate and uses the given (possibly singular) input law. -/
theorem map_joint (ν : Measure (P d b)) (hr : 0 < r) :
    (ν.prod (noise d b)).map (fun a => (a.1, observe α r a)) =
      (ν.prod volume).withDensity (fun a => ENNReal.ofReal (kernel α r a.2 a.1)) := by
  have hc : Measurable (fun a : P d b × P d b => ENNReal.ofReal (kernel α r a.2 a.1)) := by
    unfold kernel logFactor
    fun_prop
  have hm : Measurable (fun a : P d b × P d b => (a.1, observe α r a)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (hc.indicator hs).aemeasurable]
  refine lintegral_congr fun p => ?_
  have hps : MeasurableSet (Prod.mk p ⁻¹' s) := measurable_prodMk_left hs
  have ha : Measurable (fun n => observe α r (p,n)) := by fun_prop
  change noise d b ((fun n => observe α r (p,n)) ⁻¹' (Prod.mk p ⁻¹' s)) = _
  rw [← Measure.map_apply ha hps, map_noise α hr p, withDensity_apply _ hps,
    ← lintegral_indicator hps]
  refine lintegral_congr fun z => ?_
  by_cases hz : (p,z) ∈ s
  · rw [indicator_of_mem (show z ∈ Prod.mk p ⁻¹' s from hz), indicator_of_mem hz]
  · rw [indicator_of_notMem (show z ∉ Prod.mk p ⁻¹' s from hz), indicator_of_notMem hz]

section Finite
variable [IsFiniteMeasure ν] (hν : UnitSupported ν)
include hν

theorem continuous_density (r : ℝ) : Continuous (Gaussian.density α ν r) :=
  (differentiable_moment α r hν (contDiff_const (c := (1 : ℝ)))).continuous

theorem continuous_verticalDensity (r : ℝ) : Continuous (verticalDensity α ν r) :=
  (continuous_density α hν.vertical r).comp (f := fun v => (0,v)) (by fun_prop)

def law (α : Fin b → ℝ) (ν : Measure (P d b)) (r : ℝ) : Measure (P d b) :=
  volume.withDensity (fun z => ENNReal.ofReal (Gaussian.density α ν r z))

def verticalLaw (α : Fin b → ℝ) (ν : Measure (P d b)) (r : ℝ) : Measure (T b) :=
  volume.withDensity (fun v => ENNReal.ofReal (verticalDensity α ν r v))

/-- The anisotropic convolution as a pushforward with a single noise source,
simultaneously valid for every positive scale. -/
theorem law_eq_map (hr : 0 < r) :
    law α ν r = (ν.prod (noise d b)).map (observe α r) := by
  have hc : Measurable (fun a : P d b × P d b => kernel α r a.2 a.1) := by
    unfold kernel logFactor
    fun_prop
  have hm : Measurable (fun a : P d b × P d b => (a.1, observe α r a)) := by fun_prop
  have h := marginal (τ := volume) hc (fun a => (kernel_pos α r a.2 a.1).le)
    (fun z => hν.integrable (continuous_kernel α r z))
  rw [← map_joint α ν hr, Measure.map_map measurable_snd hm] at h
  simp only [law, density_eq_integral]
  exact h.symm

omit hν in
theorem integral_kernel_spatial (hr : 0 < r) (p : P d b) (v : T b) :
    (∫ y : X d, kernel α r (y,v) p) = kernel α r (0,v) (verticalInput p) := by
  have hc : Continuous (fun y : X d => kernel α r (y,v) p) := by
    unfold kernel logFactor
    fun_prop
  rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    integral_map (PiLp.volume_preserving_toLp (Fin d)).measurable.aemeasurable
      hc.aestronglyMeasurable]
  simp only [kernel_eq_pdf α hr, Fintype.prod_sum_type, coord, weight, Real.rpow_one,
    verticalInput, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [integral_mul_const,
    integral_fintype_prod_volume_eq_prod (fun j => gaussianPDFReal (p.1 j) (sqScale r))]
  have hv : sqScale r ≠ 0 := ne_of_gt (show 0 < r ^ 2 from sq_pos_of_pos hr)
  simp [integral_gaussianPDFReal_eq_one _ hv]

theorem integrable_kernel_spatial_prod (hr : 0 < r) (v : T b) :
    Integrable (fun a : X d × P d b => kernel α r (a.1,v) a.2) (volume.prod ν) := by
  have hc : Continuous (fun a : X d × P d b => kernel α r (a.1,v) a.2) := by
    unfold kernel logFactor
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).2
  constructor
  · refine ae_of_all _ fun p => Integrable.of_integral_ne_zero ?_
    rw [integral_kernel_spatial α hr]
    exact (kernel_pos _ _ _ _).ne'
  · simp only [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _ _ _), integral_kernel_spatial α hr]
    apply hν.integrable
    unfold verticalInput kernel logFactor
    fun_prop

theorem integrable_density_spatial (hr : 0 < r) (v : T b) :
    Integrable (fun y : X d => Gaussian.density α ν r (y,v)) volume := by
  simp only [density_eq_integral]
  exact (integrable_kernel_spatial_prod α hν hr v).integral_prod_left

/-- Integration in the Euclidean spatial variable, for every vertical point. -/
theorem integral_density_spatial (hr : 0 < r) (v : T b) :
    (∫ y : X d, Gaussian.density α ν r (y,v)) = verticalDensity α ν r v := by
  simp only [density_eq_integral]
  rw [integral_integral_swap (integrable_kernel_spatial_prod α hν hr v),
    verticalDensity_eq_integral]
  simp only [integral_kernel_spatial α hr]

theorem law_map_snd (hr : 0 < r) :
    (law α ν r).map Prod.snd = verticalLaw α ν r := by
  have hn : ∀ z, 0 ≤ Gaussian.density α ν r z := by
    intro z
    rw [density_eq_integral]
    exact integral_nonneg fun p => (kernel_pos α r z p).le
  have h := marginal (τ := volume) (continuous_density α hν r).measurable hn
    (integrable_density_spatial α hν hr)
  simp only [integral_density_spatial α hν hr] at h
  exact h

theorem verticalLaw_eq_map (hr : 0 < r) :
    verticalLaw α ν r = (ν.prod (noise d b)).map
      (fun a i => a.1.2 i + r ^ α i * a.2.2 i) := by
  rw [← law_map_snd α hν hr, law_eq_map α hν hr,
    Measure.map_map measurable_snd (continuous_observe α r).measurable]
  rfl

end Finite

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem law_probability (hr : 0 < r) : IsProbabilityMeasure (law α ν r) := by
  rw [law_eq_map α hν hr]
  infer_instance

theorem verticalLaw_probability (hr : 0 < r) : IsProbabilityMeasure (verticalLaw α ν r) := by
  rw [verticalLaw_eq_map α hν hr]
  infer_instance

theorem integral_density (hr : 0 < r) : (∫ z, Gaussian.density α ν r z) = 1 :=
  integral_one_of_probability (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) (law_probability α hν hr)

theorem integrable_density (hr : 0 < r) : Integrable (Gaussian.density α ν r) volume :=
  .of_integral_ne_zero (by rw [integral_density α hν hr]; exact one_ne_zero)

theorem integral_verticalDensity (hr : 0 < r) : (∫ v, verticalDensity α ν r v) = 1 :=
  integral_one_of_probability (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) (verticalLaw_probability α hν hr)

theorem integrable_verticalDensity (hr : 0 < r) : Integrable (verticalDensity α ν r) volume :=
  .of_integral_ne_zero (by rw [integral_verticalDensity α hν hr]; exact one_ne_zero)

theorem density_verticalLaw (r : ℝ) :
    Vertical.density (verticalLaw α ν r) (verticalDensity α ν r) :=
  ⟨(continuous_verticalDensity α hν r).measurable, fun v => (verticalDensity_pos α r v hν).le, rfl⟩

theorem density_map_snd (hr : 0 < r) :
    Vertical.density ((law α ν r).map Prod.snd) (verticalDensity α ν r) := by
  rw [law_map_snd α hν hr]
  exact density_verticalLaw α hν r

end Vertical.GaussianLaw
