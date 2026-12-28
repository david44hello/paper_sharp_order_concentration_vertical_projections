-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

variable {d b : ℕ}

/-- The bounded projection region for the unit ball. -/
def cube (b : ℕ) : Set (Target b) := Metric.ball 0 1

lemma cube_measurable : MeasurableSet (cube b) := Metric.isOpen_ball.measurableSet

instance cube_finite : IsFiniteMeasure ((volume : Measure (Target b)).restrict (cube b)) :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)

instance cube_ne : NeZero ((volume : Measure (Target b)).restrict (cube b)) := by
  constructor
  intro h
  have hp : (0 : Target b) ∈ (volume : Measure (Target b)).support := by
    simp [Measure.support_eq_univ]
  have hpos := (Measure.mem_support_iff_forall _).mp hp _ (Metric.ball_mem_nhds _ one_pos)
  change 0 < volume (cube b) at hpos
  rw [← Measure.restrict_apply_univ, h] at hpos
  simp at hpos

namespace Geometry
variable {G : Geometry d b} {μ σ : Measure (Point d b)} {l U M : ℝ}

lemma ball_isOpen (G : Geometry d b) (p : Point d b) (R : ℝ) :
    IsOpen (G.ball p R) := by
  simp only [ball, ofPred_and, ofPred_forall]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)

lemma zoom_measurable (G : Geometry d b) (p : Point d b) (R : ℝ) :
    Measurable (G.zoom p R) := by
  unfold zoom
  fun_prop

lemma normalized.params (h : G.normalized l U M σ) : 0 < l ∧ l ≤ U ∧ 0 ≤ M := by
  obtain ⟨_, _, _, hμ, _⟩ := h
  exact ⟨hμ.lowerPos, hμ.ordered, hμ.squareNonneg⟩

lemma normalized.mass (h : G.normalized l U M σ) :
    ENNReal.ofReal l ≤ σ univ ∧ σ univ ≤ ENNReal.ofReal U := by
  obtain ⟨μ, p, R, hμ, hp, hR, hD, rfl⟩ := h
  have hpow := Real.rpow_pos_of_pos hR G.dim
  have hscale : 0 < ENNReal.ofReal (R ^ G.dim) := ENNReal.ofReal_pos.mpr hpow
  have hg := hμ.growth p hp R hR hD
  rw [ENNReal.ofReal_mul hμ.lowerPos.le, ENNReal.ofReal_mul (hμ.lowerPos.le.trans hμ.ordered)] at hg
  rw [source, smul_apply, smul_eq_mul, Measure.map_apply (G.zoom_measurable p R)
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, mul_comm]
  constructor
  · simpa only [mul_assoc, ENNReal.mul_inv_cancel hscale.ne' ENNReal.ofReal_ne_top, mul_one] using
      mul_le_mul_left hg.1 (ENNReal.ofReal (R ^ G.dim))⁻¹
  · simpa only [mul_assoc, ENNReal.mul_inv_cancel hscale.ne' ENNReal.ofReal_ne_top, mul_one] using
      mul_le_mul_left hg.2 (ENNReal.ofReal (R ^ G.dim))⁻¹

lemma normalized.finite (h : G.normalized l U M σ) : IsFiniteMeasure σ :=
  ⟨h.mass.2.trans_lt ENNReal.ofReal_lt_top⟩

lemma normalized.projected (h : G.normalized l U M σ) : ∀ᵐ x ∂σ, x.2 ∈ cube b := by
  obtain ⟨μ, p, R, _, _, hR, _, rfl⟩ := h
  have hm : MeasurableSet {x : Point d b | ¬ x.2 ∈ cube b} :=
    (cube_measurable.preimage measurable_snd).compl
  rw [ae_iff, source, smul_apply, smul_eq_mul,
    Measure.map_apply (G.zoom_measurable _ _) hm, Measure.restrict_apply
      ((G.zoom_measurable _ _ ) hm)]
  have he : G.zoom p R ⁻¹' {x : Point d b | ¬ x.2 ∈ cube b} ∩ G.ball p R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply hx.1
    rw [cube, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    simp only [zoom, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hR _)]
    exact (div_lt_one (Real.rpow_pos_of_pos hR _)).mpr (hx.2.2 i)
  rw [he, measure_empty, mul_zero]

end Geometry

end Vertical
