-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.GridGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Bands
open GridGeometry

/-- For `0 < c`, the upper endpoint is twice the lower endpoint at every generation. -/
def window (c : ℝ) (h : ℕ) := Ioc (L h / (2*c)) (L h / c)

lemma mem_window {c r : ℝ} {h : ℕ} (hc : 0 < c)
    (hl : c*r ≤ L h) (hu : L h < 2*(c*r)) : r ∈ window c h := by
  refine ⟨(div_lt_iff₀ (by positivity : 0 < 2*c)).mpr (by linarith),
    (le_div_iff₀ hc).mpr (by linarith)⟩

def contribution (S : Set ℝ) (a : ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  S.indicator (fun r => a * ENNReal.ofReal r⁻¹)

lemma measurable_contribution {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ≥0∞) :
    Measurable (contribution S a) :=
  (measurable_const.mul (by fun_prop)).indicator hS

lemma integrate_window {c : ℝ} (hc : 0 < c) (h : ℕ) (a : ℝ≥0∞) :
    (∫⁻ r, contribution (window c h) a r) ≤ a := by
  have hl := L_pos h
  let z := L h / (2*c)
  have hz : 0 < z := by unfold z; positivity
  have hw : window c h = Ioc z (2*z) := by
    unfold window z
    rw [show 2*(L h/(2*c)) = L h/c by field_simp]
  rw [contribution, hw, lintegral_indicator measurableSet_Ioc]
  calc
    _ ≤ ∫⁻ _r in Ioc z (2*z), a * ENNReal.ofReal z⁻¹ := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro r hr
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_div] using one_div_le_one_div_of_le hz hr.1.le
    _ = a := by
      rw [setLIntegral_const, Real.volume_Ioc, show 2*z - z = z by ring, mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hz.ne', ENNReal.ofReal_one, mul_one]

lemma integrate_large {m : ℝ} (hm : 0 < m) :
    (∫⁻ r, contribution (Ioc (1/(32*m)) 1) 1 r) ≤ ENNReal.ofReal (32*m) := by
  rw [contribution, lintegral_indicator measurableSet_Ioc]
  calc
    _ ≤ ∫⁻ _r in Ioc (1/(32*m)) 1, ENNReal.ofReal (32*m) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro r hr
      have hk : 0 < r := lt_trans (by positivity : 0 < 1/(32*m)) hr.1
      rw [one_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div, div_le_iff₀ hk, mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < 32*m)).mp hr.1 |>.le
    _ ≤ _ := by
      rw [setLIntegral_const, Real.volume_Ioc]
      apply mul_le_of_le_one_right'
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))

def band (c : ℝ) (A : ℕ → ℝ≥0∞) (r : ℝ) :=
  ∑' h : ℕ, contribution (window c h) (A h) r

lemma measurable_band (c : ℝ) (A : ℕ → ℝ≥0∞) : Measurable (band c A) :=
  Measurable.tsum (fun i => measurable_contribution (S := window c i) measurableSet_Ioc (A i))

lemma le_band {c r : ℝ} (A : ℕ → ℝ≥0∞) {h : ℕ} (hc : 0 < c)
    (hl : c*r ≤ L h) (hu : L h < 2*(c*r)) :
    A h * ENNReal.ofReal r⁻¹ ≤ band c A r := by
  have hw := mem_window hc hl hu
  exact le_trans (le_of_eq (indicator_of_mem hw (fun s => A h * ENNReal.ofReal s⁻¹)).symm)
    (le_tsum (f := fun i => contribution (window c i) (A i) r) h)

lemma integrate_band {c : ℝ} (hc : 0 < c) (A : ℕ → ℝ≥0∞) :
    (∫⁻ r, band c A r) ≤ ∑' h, A h := by
  unfold band
  rw [lintegral_tsum (f := fun i => contribution (window c i) (A i))
    (fun i => (measurable_contribution measurableSet_Ioc _).aemeasurable)]
  exact tsum_le_tsum (fun h => integrate_window hc h (A h))

def charge (m c : ℝ) (A B : ℕ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  contribution (Ioc (1/(32*m)) 1) 1 r + band (32*m) A r + band c B r

lemma measurable_charge (m c : ℝ) (A B : ℕ → ℝ≥0∞) :
    Measurable (charge m c A B) :=
  ((measurable_contribution measurableSet_Ioc _).add (measurable_band _ _)).add (measurable_band _ _)

lemma integrate_charge {m c : ℝ} (hm : 1 ≤ m) (hc : 0 < c) (A B : ℕ → ℝ≥0∞) :
    (∫⁻ r, charge m c A B r) ≤
      ENNReal.ofReal (32*m) * (1 + (∑' h, A h) + (∑' h, B h)) := by
  have hm' := zero_lt_one.trans_le hm
  have ht : 1 ≤ ENNReal.ofReal (32*m) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold charge
  rw [lintegral_add_right _ (measurable_band _ _), lintegral_add_right _ (measurable_band _ _),
    mul_add, mul_add, mul_one]
  exact add_le_add (add_le_add (integrate_large hm')
    ((integrate_band (by positivity : 0 < 32*m) A).trans (le_mul_of_one_le_left' ht)))
    ((integrate_band hc B).trans (le_mul_of_one_le_left' ht))

end Bands
end Vertical
