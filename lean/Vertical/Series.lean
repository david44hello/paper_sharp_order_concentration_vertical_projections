-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Bands

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Bands
open GridGeometry

def mass : ℝ := ∑' n : ℕ, Real.exp (-(n : ℝ))

lemma mass_pos : 0 < mass :=
  lt_of_lt_of_le (Real.exp_pos _) (Real.summable_exp_neg_nat.le_tsum 0
    (fun _ _ => (Real.exp_pos _).le))

def price (C : ℝ) (n : ℕ) := C * Real.exp (-(n : ℝ)) / (32*((n : ℝ)+1))

lemma price_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ price C n := by
  unfold price; positivity

/-- The factor 32m compensates for integrating the coarse scales. -/
lemma absorb {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (n : ℕ) :
    ((n : ℝ)+1)^p * Real.exp (-a * ((n:ℝ)+1)^2) ≤
      price (32 * Real.exp ((p+2)^2/(4*a))) n := by
  have hx : 0 < (n:ℝ)+1 := by positivity
  have ht : Real.log ((n:ℝ)+1) ≤ (n:ℝ) := by
    simpa using Real.log_le_sub_one_of_pos hx
  have h1 : Real.log ((n:ℝ)+1) * p - a * ((n:ℝ)+1)^2 + Real.log ((n:ℝ)+1) ≤
      (p+2)^2/(4*a) - n := by
    have hq : (p+2) * ((n:ℝ)+1) - a * ((n:ℝ)+1)^2 ≤ (p+2)^2/(4*a) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2*a*((n:ℝ)+1)-(p+2))]
    linarith only [hq,ht,hp,mul_le_mul_of_nonneg_right ht hp]
  rw [price, le_div_iff₀ (by positivity), Real.rpow_def_of_pos hx]
  have he := Real.exp_le_exp.mpr h1
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hx, Real.exp_sub] at he
  rw [neg_mul, Real.exp_neg, Real.exp_neg]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

variable {c C : ℝ} {A B : ℕ → ℝ} {f : ℝ → ℝ}

def majorant (c C : ℝ) (A B : ℕ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (price C n) *
    charge (n+1) c (fun h => ENNReal.ofReal (A h)) (fun h => ENNReal.ofReal (B h)) r

lemma integrate_majorant (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hA : Summable A) (hB : Summable B) :
    (∫⁻ r, majorant c C A B r) ≤ ENNReal.ofReal (C * mass * (1 + (∑' h, A h) + ∑' h, B h)) := by
  let A' := fun i => ENNReal.ofReal (A i)
  let B' := fun i => ENNReal.ofReal (B i)
  let v := 1 + (∑' i, A' i) + ∑' i, B' i
  have he : ENNReal.ofReal (1 + (∑' i, A i) + ∑' i, B i) = v := by
    rw [ENNReal.ofReal_add (add_nonneg zero_le_one (tsum_nonneg ha)) (tsum_nonneg hb),
      ENNReal.ofReal_add zero_le_one (tsum_nonneg ha), ENNReal.ofReal_one,
      ENNReal.ofReal_tsum_of_nonneg ha hA, ENNReal.ofReal_tsum_of_nonneg hb hB]
  have hmass := mass_pos
  rw [ENNReal.ofReal_mul (mul_nonneg hC hmass.le), he, ENNReal.ofReal_mul hC, mass,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) Real.summable_exp_neg_nat,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  unfold majorant
  rw [lintegral_tsum (f := fun n r => ENNReal.ofReal (price C n) * charge (n+1) c A' B' r)
    (fun n => (measurable_const.mul (measurable_charge _ _ _ _)).aemeasurable)]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (integrate_charge
    (show 1 ≤ (n:ℝ)+1 by simp) hc A' B') _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (price_nonneg hC n), price,
    div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_mul hC]

/-- A nonnegative series of shell masses, split at the two dyadic generations. -/
def Controlled (c C : ℝ) (A B : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ T : ℕ → ℝ, 0 ≤ T ∧ Summable T ∧ f r ≤ ∑' n, T n ∧
    ∀ n : ℕ, let m := (n:ℝ)+1
             (1 < 32*m*r → T n ≤ price C n) ∧
             (32*m*r ≤ 1 → ∃ h k, 32*m*r ≤ L h ∧ L h < 64*m*r ∧
               c*r ≤ L k ∧ L k < 2*(c*r) ∧ T n ≤ price C n * (A h + B k))

lemma Controlled.le_majorant (h : Controlled c C A B f) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (f r / r) ≤ majorant c C A B r := by
  obtain ⟨T,hT,hTs,ht,hs⟩ := h r hr hr'
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ht hr.le)).trans ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (tsum_nonneg hT),
    ENNReal.ofReal_tsum_of_nonneg hT hTs, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro n
  dsimp only
  let m := (n:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  rcases lt_or_ge 1 (32*m*r) with hlarge|hsmall
  · have hw : r ∈ Ioc (1/(32*m)) 1 :=
      ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith),hr'⟩
    unfold charge contribution
    change r ∈ Ioc (1/(32*((n:ℝ)+1))) 1 at hw
    rw [indicator_of_mem hw, one_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((hs n).1 hlarge))
      ((le_add_right le_rfl).trans (le_add_right le_rfl))
  obtain ⟨i,j,hi,hi',hj,hj',htn⟩ := (hs n).2 hsmall
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal htn) _).trans ?_
  rw [ENNReal.ofReal_mul (price_nonneg hC n), mul_assoc,
    ENNReal.ofReal_add (ha i) (hb j), add_mul]
  apply mul_le_mul_right
  exact add_le_add ((le_band (fun h => ENNReal.ofReal (A h)) (by positivity : 0 < 32*m) hi (by linarith)).trans
    (le_add_left le_rfl)) (le_band (fun h => ENNReal.ofReal (B h)) hc hj hj')

lemma Controlled.integral (h : Controlled c C A B f) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hA : Summable A) (hB : Summable B)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hf : ContinuousOn f (Icc a 1))
    (hfn : ∀ r ∈ Ioc a 1, 0 ≤ f r) :
    (∫ r in a..1, f r / r) ≤ C * mass * (1 + (∑' i, A i) + ∑' i, B i) := by
  have hm := mass_pos
  rw [intervalIntegral.integral_of_le ha₁.le]
  have hnn : 0 ≤ C * mass * (1 + (∑' i, A i) + ∑' i, B i) :=
    mul_nonneg (mul_nonneg hC hm.le) (add_nonneg (add_nonneg zero_le_one (tsum_nonneg ha))
      (tsum_nonneg hb))
  apply (ENNReal.ofReal_le_ofReal_iff hnn).mp
  have hi : IntegrableOn (fun r => f r / r) (Ioc a 1) := by
    have hi' := hf.div continuousOn_id (fun x hx => (ha₀.trans_le hx.1).ne')
    exact hi'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a 1)] (fun r => f r / r) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => div_nonneg (hfn r hr) (ha₀.trans hr.1).le
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans ?_ (integrate_majorant hc hC ha hb hA hB)
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioc a 1) _)
  exact setLIntegral_mono' measurableSet_Ioc fun r hr => h.le_majorant hc hC ha hb
    (ha₀.trans hr.1) hr.2

end Bands
end Vertical
