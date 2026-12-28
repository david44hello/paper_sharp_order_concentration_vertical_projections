-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Geometry
variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)} {l U M t : ℝ}

lemma smul_support {c : ℝ≥0∞} (hc : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext p
  simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul,
    pos_iff_ne_zero, mul_ne_zero_iff, hc, ne_eq, not_false_eq_true, true_and]

lemma scale_inf {ι : Sort*} (f : ι → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞) :
    (⨅ i, c * f i) = c * ⨅ i, f i := by
  refine le_antisymm ?_ (le_iInf fun i => mul_le_mul_right (iInf_le f i) _)
  have hle : c⁻¹ * (⨅ i, c * f i) ≤ ⨅ i, f i := by
    refine le_iInf fun i => ?_
    calc
      _ ≤ c⁻¹ * (c * f i) := mul_le_mul_right (iInf_le (fun j => c * f j) i) _
      _ = f i := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc ht, one_mul]
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc ht, one_mul] using mul_le_mul_right hle c

lemma beta_smul (G : Geometry d b) {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞)
    (p : Point d b) (r : ℝ) :
    G.betaSq (c • μ) p r = c * G.betaSq μ p r := by
  unfold betaSq planeCost
  simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  simp_rw [mul_left_comm (ENNReal.ofReal (r ^ (-G.dim - 2))) c, scale_inf _ hc ht]

/-- Spatial costs are linear in mass. Integrating them against the same measure
gives exactly the quadratic scaling of the square estimate. -/
theorem square_smul (G : Geometry d b) {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞)
    (p : Point d b) (R : ℝ) :
    G.squareIntegral (c • μ) p R = c^2 * G.squareIntegral μ p R := by
  unfold squareIntegral
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  simp_rw [G.beta_smul hc ht, mul_assoc c, lintegral_const_mul' c _ ht]
  rw [sq, mul_assoc]

theorem Admissible.dilute (h : G.Admissible μ l U M) (ht : 0 < t) :
    G.Admissible (ENNReal.ofReal t • μ) (t * l) (t * U) (t^2 * M) := by
  have ht' := (ENNReal.ofReal_pos.mpr ht).ne'
  have hs := smul_support (μ := μ) ht'
  have hd (r : ℝ) : G.belowDiameter (ENNReal.ofReal t • μ) r ↔ G.belowDiameter μ r := by
    simp only [belowDiameter, hs]
  refine ⟨?_, (hd _).mpr h.diameter, mul_pos ht h.lowerPos,
    mul_le_mul_of_nonneg_left h.ordered ht.le, mul_nonneg (sq_nonneg _) h.squareNonneg, ?_, ?_⟩
  · constructor
    intro p
    obtain ⟨s, hsp, hsfin⟩ := h.locallyFinite.finiteAtNhds p
    exact ⟨s, hsp, by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsfin⟩
  · intro p hp R hR hD
    rw [hs] at hp
    have hg := h.growth p hp R hR ((hd _).mp hD)
    rw [smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ENNReal.ofReal_mul ht.le,
      ENNReal.ofReal_mul ht.le]
    exact ⟨mul_le_mul_right hg.1 _, mul_le_mul_right hg.2 _⟩
  · intro p hp R hR
    rw [hs] at hp
    rw [G.square_smul ht' ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow ht.le]
    exact mul_le_mul_right (h.square p hp R hR) _

theorem Admissible.relax (h : G.Admissible μ l U M) {l' U' M' : ℝ}
    (hl' : 0 < l') (hl : l' ≤ l) (hu : U ≤ U') (hm : M ≤ M') :
    G.Admissible μ l' U' M' := by
  refine ⟨h.locallyFinite, h.diameter, hl', hl.trans (h.ordered.trans hu),
    h.squareNonneg.trans hm, ?_, ?_⟩
  · intro p hp R hR hD
    have hg := h.growth p hp R hR hD
    exact ⟨le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl
      (Real.rpow_nonneg hR.le _))) hg.1,
      hg.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu
      (Real.rpow_nonneg hR.le _)))⟩
  · intro p hp R hR
    exact (h.square p hp R hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hR.le _)))

end Geometry
end Vertical
