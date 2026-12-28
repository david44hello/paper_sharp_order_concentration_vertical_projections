-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartStep
public import Vertical.Hellinger

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {h k : ℕ} {a : Index d b} {x : Point d b}
  {r : Finset (Index d b)} {K : ℝ}

/-- Input on a finite family of generation-zero boxes. The mass bound is on the
union, and all integrals and averages are for the original measure. -/
structure Input (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (K : ℝ) (r : Finset (Index d b)) : Prop where
  weight : Reweight μ g K
  pos : 0 < K
  bound : μ (forest G j r) ≤ ENNReal.ofReal K
  supp : g =ᵐ[μ] (forest G j r).indicator g

def base (G : Geometry d b) (j : Shift d b) (K : ℝ) (r : Finset (Index d b)) :
    Point d b → ℝ := (forest G j r).indicator fun _ => K⁻¹

def levelEntropy (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (K : ℝ) (h : ℕ) : ℝ :=
  ∫ x, g x * Real.log (K * avg G j μ g h x) ∂μ

theorem root_log {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : v = 0 → u = 0) (hK : 0 < K) :
    (Real.sqrt u - Real.sqrt v)^2 ≤
      u * Real.log (K * u) - u * Real.log (K * v) - u + v := by
  rcases hv.eq_or_lt with h | hp
  · simp [hz h.symm, h.symm]
  refine (Hellinger.root_entropy hu hp).trans ?_
  rcases hu.eq_or_lt with h | hu'
  · simp [h.symm]
  rw [Real.log_div hu'.ne' hp.ne', Real.log_mul hK.ne' hu'.ne',
    Real.log_mul hK.ne' hp.ne']
  exact le_of_eq (by ring)

theorem entropy_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : v = 0 → u = 0)
    (hK : 0 < K) :
    u * Real.log (K * v) ≤ u * Real.log (K * u) - u + v := by
  linarith only [root_log hu hv hz hK, sq_nonneg (Real.sqrt u - Real.sqrt v)]

namespace Input

variable (I : Input G j μ g K r)
include I

theorem base_integrable : Integrable (base G j K r) μ :=
  (integrableOn_const (I.bound.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator
    (measurableSet_forest G j r)

theorem integral_base_le : (∫ x, base G j K r x ∂μ) ≤ 1 := by
  rw [base, integral_indicator (measurableSet_forest G j r), setIntegral_const, smul_eq_mul,
    ← div_eq_mul_inv, div_le_iff₀ I.pos, one_mul]
  simpa only [measureReal_def, ENNReal.toReal_ofReal I.pos.le] using
    ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne I.bound

theorem base_nonneg (x : Point d b) : 0 ≤ base G j K r x :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr I.pos.le) x

theorem base_zero_iff (x : Point d b) : base G j K r x = 0 ↔ x ∉ forest G j r := by
  by_cases hx : x ∈ forest G j r <;> simp [base, hx, I.pos.ne']

theorem log_base (x : Point d b) : Real.log (K * base G j K r x) = 0 := by
  by_cases hx : x ∈ forest G j r <;> simp [base, hx, I.pos.ne']

theorem avg_step (h : ℕ) : Step G j h (avg G j μ g h) := step_avg I.supp h

variable [IsLocallyFiniteMeasure μ]

theorem avg_int (h : ℕ) : Integrable (avg G j μ g h) μ :=
  integrable_avg j G I.weight.integrable h

theorem avg_mass (h : ℕ) : (∫ x, avg G j μ g h x ∂μ) = 1 :=
  (integral_avg G j I.weight.integrable h).trans I.weight.mass

theorem levelEntropy_nonneg (h : ℕ) : 0 ≤ levelEntropy G j μ g K h := by
  have ht := (I.avg_step h).log_mul K
  have hle : (∫ x, avg G j μ g h x ∂μ) - (∫ x, base G j K r x ∂μ) ≤
      ∫ x, avg G j μ g h x * Real.log (K * avg G j μ g h x) ∂μ := by
    rw [← integral_sub (I.avg_int h) I.base_integrable]
    refine integral_mono ((I.avg_int h).sub I.base_integrable)
      (ht.integrable_mul (I.avg_int h)) fun x => ?_
    have htang := entropy_tangent (avg_nonneg (G := G) (j := j) (μ := μ) (h := h)
      (x := x) I.weight.nonneg) (I.base_nonneg x)
      (fun he => avg_zero_off I.supp ((I.base_zero_iff x).mp he) h) I.pos
    rw [I.log_base, mul_zero] at htang
    linarith only [htang]
  rw [I.avg_mass, ht.integral_avg_mul I.weight.integrable le_rfl] at hle
  exact (sub_nonneg.mpr I.integral_base_le).trans hle

theorem levelEntropy_le (h : ℕ) :
    levelEntropy G j μ g K h ≤ ∫ x, g x * Real.log (K * g x) ∂μ := by
  have ht := (I.avg_step h).log_mul K
  have hg := I.weight.integrable
  have hle : levelEntropy G j μ g K h ≤
      ∫ x, g x * Real.log (K * g x) - g x + avg G j μ g h x ∂μ := by
    refine integral_mono_ae (ht.integrable_mul hg) ((I.weight.finite.sub' hg).add
      (I.avg_int h)) ?_
    filter_upwards [ae_zero_of_avg_zero G j hg I.weight.nonneg h] with x hx
    exact entropy_tangent (I.weight.nonneg x) (avg_nonneg I.weight.nonneg) hx I.pos
  rw [integral_add (I.weight.finite.sub' hg) (I.avg_int h), integral_sub I.weight.finite hg,
    I.avg_mass, I.weight.mass, sub_add_cancel] at hle
  exact hle

theorem one_le_cost : 1 ≤ cost μ g K :=
  le_add_of_nonneg_right ((I.levelEntropy_nonneg 0).trans (I.levelEntropy_le 0))

theorem D_le_sub (h : ℕ) :
    D G j μ g h ≤ levelEntropy G j μ g K (h+1) - levelEntropy G j μ g K h := by
  have hg := I.weight.integrable
  have ht := (I.avg_step h).log_mul K
  have ht' := (I.avg_step (h+1)).log_mul K
  have hi := I.avg_int (h+1)
  have h1 := ht'.integrable_mul hi
  have h2 := ht.integrable_mul hi
  have hz := ae_zero_of_avg_zero G j hi (fun _ => avg_nonneg I.weight.nonneg) h
  rw [avg_avg G j hg (Nat.le_succ h)] at hz
  have hle : D G j μ g h ≤ ∫ x,
      avg G j μ g (h+1) x * Real.log (K * avg G j μ g (h+1) x) -
      avg G j μ g (h+1) x * Real.log (K * avg G j μ g h x) -
      avg G j μ g (h+1) x + avg G j μ g h x ∂μ := by
    refine integral_mono_ae (integrable_increment j G hg h)
      (((h1.sub' h2).sub' hi).add (I.avg_int h)) ?_
    filter_upwards [hz] with x hx
    exact root_log (avg_nonneg I.weight.nonneg) (avg_nonneg I.weight.nonneg) hx I.pos
  rw [integral_add ((h1.sub' h2).sub' hi) (I.avg_int h), integral_sub (h1.sub' h2) hi,
    integral_sub h1 h2, I.avg_mass, I.avg_mass, sub_add_cancel,
    ht'.integral_avg_mul hg le_rfl, ht.integral_avg_mul hg (Nat.le_succ h)] at hle
  exact hle

theorem sum_D_le (n : ℕ) :
    ∑ h ∈ Finset.range n, D G j μ g h ≤ (∫ x, g x * Real.log (K * g x) ∂μ) := by
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => I.D_le_sub i)).trans ?_
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (I.levelEntropy_nonneg 0)).trans (I.levelEntropy_le n)

theorem summable_D : Summable (D G j μ g) :=
  summable_of_sum_range_le (fun _ => D_nonneg) I.sum_D_le

theorem tsum_D_le :
    ∑' h, D G j μ g h ≤ (∫ x, g x * Real.log (K * g x) ∂μ) :=
  I.summable_D.tsum_le_of_sum_range_le I.sum_D_le

end Input
end Vertical.Mart
