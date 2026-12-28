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

/-! Quadratic control of the logarithms. The reference input in a log
weight can be different from the input defining the observation law. -/

variable {d b : ℕ} (α : Fin b → ℝ) {r : ℝ}

def logBound (r : ℝ) (z : P d b) : ℝ :=
  ∑ k : Index d b,
    (|(-Real.log (Real.sqrt (2 * Real.pi)) - weight α k * Real.log r)| +
      (2 + 2 * coord k z ^ 2) / (2 * Gaussian.variance α r k))

theorem coord_le_one {p : P d b} (hp : ‖p.1‖ ≤ 1 ∧ ∀ i, |p.2 i| ≤ 1)
    (k : Index d b) : |coord k p| ≤ 1 := by
  cases k with
  | inl j =>
    simpa only [coord, Real.norm_eq_abs] using (PiLp.norm_apply_le p.1 j).trans hp.1
  | inr i => exact hp.2 i

theorem abs_log_kernel_le (hr : 0 < r) (z p : P d b)
    (hp : ‖p.1‖ ≤ 1 ∧ ∀ i, |p.2 i| ≤ 1) :
    |Real.log (kernel α r z p)| ≤ logBound α r z := by
  rw [kernel, Real.log_exp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  unfold logFactor
  apply (abs_sub _ _).trans
  have hv := variance_pos α hr k
  have hs : coord k p ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (by simpa using coord_le_one hp k) :
      coord k p ^ 2 ≤ (1 : ℝ) ^ 2)
  rw [abs_of_nonneg (show 0 ≤ (coord k p - coord k z) ^ 2 /
    (2 * Gaussian.variance α r k) by positivity)]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  nlinarith [sq_nonneg (coord k p + coord k z)]

theorem integrable_logBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (r : ℝ) {Z : Ω → P d b} (hZ : ∀ k, Integrable (fun x => coord k (Z x) ^ 2) μ) :
    Integrable (fun x => logBound α r (Z x)) μ := by
  apply integrable_finsetSum
  intro k _
  exact (integrable_const _).add (((integrable_const _).add ((hZ k).const_mul 2)).div_const _)

section Reference
variable {σ : Measure (P d b)} [IsFiniteMeasure σ] (hσ : UnitSupported σ)
include hσ

theorem density_bounds (hr : 0 < r) (z : P d b) :
    σ.real univ * Real.exp (-logBound α r z) ≤ Gaussian.density α σ r z ∧
    Gaussian.density α σ r z ≤ σ.real univ * Real.exp (logBound α r z) := by
  have hi := hσ.integrable (continuous_kernel α r z)
  have h : ∀ᵐ p ∂σ, Real.exp (-logBound α r z) ≤ kernel α r z p ∧
      kernel α r z p ≤ Real.exp (logBound α r z) := by
    filter_upwards [hσ] with p hp
    obtain ⟨hl, hu⟩ := abs_le.mp (abs_log_kernel_le α hr z p hp)
    simpa only [Real.exp_log (kernel_pos _ _ _ _)] using
      And.intro (Real.exp_le_exp.mpr hl) (Real.exp_le_exp.mpr hu)
  rw [density_eq_integral]
  constructor
  · simpa only [integral_const, smul_eq_mul] using
      integral_mono_ae (integrable_const _) hi (h.mono fun p hp => hp.1)
  · simpa only [integral_const, smul_eq_mul] using
      integral_mono_ae hi (integrable_const _) (h.mono fun p hp => hp.2)

variable [NeZero σ]

theorem density_pos_finite (hr : 0 < r) (z : P d b) : 0 < Gaussian.density α σ r z :=
  (mul_pos measureReal_univ_pos (Real.exp_pos _)).trans_le (density_bounds α hσ hr z).1

theorem abs_log_density_le (hr : 0 < r) (z : P d b) :
    |Real.log (Gaussian.density α σ r z)| ≤ |Real.log (σ.real univ)| + logBound α r z := by
  have hm : 0 < σ.real univ := measureReal_univ_pos
  obtain ⟨hl, hu⟩ := density_bounds α hσ hr z
  have h1 := Real.log_le_log (mul_pos hm (Real.exp_pos _)) hl
  have h2 := Real.log_le_log (density_pos_finite α hσ hr z) hu
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h1 h2
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (Real.log (σ.real univ))]
  · exact h2.trans (add_le_add (le_abs_self _) le_rfl)

/-- Integrability for any test law with finite coordinate second moments. -/
theorem integrable_log_density_comp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hr : 0 < r) {Z : Ω → P d b} (hm : Measurable Z)
    (hZ : ∀ k, Integrable (fun x => coord k (Z x) ^ 2) μ) :
    Integrable (fun x => Real.log (Gaussian.density α σ r (Z x))) μ := by
  apply ((integrable_const |Real.log (σ.real univ)|).add (integrable_logBound α r hZ)).mono'
  · exact ((continuous_density α hσ r).measurable.comp hm).log.aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_log_density_le α hσ hr (Z x)

end Reference

variable {ν : Measure (P d b)} [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem integrable_log_reference (hr : 0 < r) {σ : Measure (P d b)} [IsFiniteMeasure σ]
    [NeZero σ] (hσ : UnitSupported σ) :
    Integrable (fun z => Real.log (Gaussian.density α σ r z)) (law α ν r) := by
  let := law_probability α hν hr
  exact integrable_log_density_comp α hσ hr measurable_id (integrable_coord_sq α hν hr)

theorem integrable_log_density (hr : 0 < r) :
    Integrable (fun z => Real.log (Gaussian.density α ν r z)) (law α ν r) :=
  integrable_log_reference α hν hr hν

theorem integrable_log_verticalDensity (hr : 0 < r) :
    Integrable (fun v => Real.log (verticalDensity α ν r v)) (verticalLaw α ν r) := by
  let := verticalLaw_probability α hν hr
  apply integrable_log_density_comp α hν.vertical hr (Z := fun v => (0,v)) (by fun_prop)
  rintro (j|i)
  · exact Fin.elim0 j
  · exact integrable_vertical_coord_sq α hν hr i

theorem integrable_entropyDensity (hr : 0 < r) :
    Integrable (entropyDensity α ν r) volume :=
  (integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) _).mp (integrable_log_density α hν hr)

theorem integrable_vertical_entropyDensity (hr : 0 < r) :
    Integrable (fun v => verticalDensity α ν r v * Real.log (verticalDensity α ν r v)) volume :=
  (integrable_weight (continuous_verticalDensity α hν r).measurable
    (fun v => (verticalDensity_pos α r v hν).le) _).mp (integrable_log_verticalDensity α hν hr)

theorem entropyLE_verticalLaw (hr : 0 < r) :
    Vertical.entropyLE (verticalLaw α ν r)
      (∫ v, verticalDensity α ν r v * Real.log (verticalDensity α ν r v)) :=
  ⟨_, density_verticalLaw α hν r, integrable_vertical_entropyDensity α hν hr, le_rfl⟩

theorem integrable_density_log_ratio (hr : 0 < r) {σ : Measure (P d b)} [IsFiniteMeasure σ]
    [NeZero σ] (hσ : UnitSupported σ) :
    Integrable (fun z => Gaussian.density α ν r z *
      Real.log (Gaussian.density α ν r z / Gaussian.density α σ r z)) volume := by
  apply (integrable_weight (continuous_density α hν r).measurable
    (fun z => (density_pos α z hν r).le) _).mp
  simp only [Real.log_div (density_pos α _ hν r).ne' (density_pos_finite α hσ hr _).ne']
  exact (integrable_log_density α hν hr).sub (integrable_log_reference α hν hr hσ)

end Vertical.GaussianLaw
