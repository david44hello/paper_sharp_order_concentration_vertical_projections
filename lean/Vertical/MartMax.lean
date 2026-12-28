-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartEntropy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {h k : ℕ} {a : Index d b} {x : Point d b}
  {r : Finset (Index d b)} {K : ℝ}

/-- Maximal average over the first n generations with the floor 1/K on the forest.
The floor enables a telescoping proof of the maximal inequality. -/
def running (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (K : ℝ) (r : Finset (Index d b)) : ℕ → Point d b → ℝ
  | 0 => base G j K r
  | n+1 => fun x => max (running G j μ g K r n x) (avg G j μ g n x)

theorem running_mono (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (K : ℝ) (r : Finset (Index d b)) :
    Monotone (running G j μ g K r) :=
  monotone_nat_of_le_succ fun n x => by rw [running]; exact le_max_left _ _

theorem avg_le_running (K : ℝ) (r : Finset (Index d b)) (h : ℕ) (x : Point d b) :
    avg G j μ g h x ≤ running G j μ g K r (h+1) x := by
  rw [running]
  exact le_max_right _ _

/-- A jump to a new maximum is at most the current density times the log jump. -/
theorem max_le_log_jump {p q : ℝ} (hp : 0 ≤ p) (hz : p = 0 → q = 0) (hK : 0 < K) :
    max p q ≤ p + q * Real.log (K * max p q) - q * Real.log (K * p) := by
  rcases le_or_gt q p with h | h
  · rw [max_eq_left h, add_sub_cancel_right]
  rw [max_eq_right h.le]
  have hp' : 0 < p := hp.lt_of_ne fun e => h.ne (e.symm.trans (hz e.symm).symm)
  have hq := hp'.trans h
  have hl := Real.log_le_sub_one_of_pos (div_pos hp' hq)
  rw [Real.log_div hp'.ne' hq.ne'] at hl
  have hv := mul_le_mul_of_nonneg_left hl hq.le
  rw [mul_sub q (p / q), mul_div_cancel₀ _ hq.ne'] at hv
  rw [Real.log_mul hK.ne' hq.ne', Real.log_mul hK.ne' hp'.ne']
  linarith only [hv]

/-- Young's inequality with half the maximum available for absorption. -/
theorem log_mul_le_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : v = 0 → u = 0)
    (hK : 0 < K) :
    u * Real.log (K * v) ≤ u * Real.log (K * u) + v / 2 := by
  rcases hu.eq_or_lt with h | hu'
  · simp [h.symm]
    exact div_nonneg hv (by norm_num)
  have hv' := hv.lt_of_ne fun he => hu'.ne' (hz he.symm)
  have hl := Real.log_le_sub_one_of_pos (div_pos (half_pos hv') hu')
  rw [Real.log_div (half_pos hv').ne' hu'.ne', Real.log_div hv'.ne' (by norm_num)] at hl
  have hvu := mul_le_mul_of_nonneg_left hl hu'.le
  rw [mul_sub u (v / 2 / u), mul_div_cancel₀ _ hu'.ne'] at hvu
  rw [Real.log_mul hK.ne' hu'.ne', Real.log_mul hK.ne' hv'.ne']
  linarith only [hvu, mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hu'.le]

namespace Input

variable (I : Input G j μ g K r)
include I

theorem running_nonneg (n : ℕ) (x : Point d b) : 0 ≤ running G j μ g K r n x :=
  (I.base_nonneg x).trans (running_mono G j μ g K r (Nat.zero_le n) x)

theorem running_zero_off (n : ℕ) (hx : x ∉ forest G j r) : running G j μ g K r n x = 0 := by
  induction n with
  | zero => exact (I.base_zero_iff x).mpr hx
  | succ n ih => simp only [running, ih, avg_zero_off I.supp hx n, max_self]

theorem running_zero_iff (n : ℕ) (x : Point d b) :
    running G j μ g K r n x = 0 ↔ x ∉ forest G j r := by
  refine ⟨fun he => (I.base_zero_iff x).mp ?_, I.running_zero_off n⟩
  exact le_antisymm ((running_mono G j μ g K r (Nat.zero_le n) x).trans he.le)
    (I.base_nonneg x)

/-- Just before or just after processing level n, the record is a level n test. -/
theorem running_step (n : ℕ) : Step G j n (running G j μ g K r n) ∧
    Step G j n (running G j μ g K r (n+1)) := by
  have hbase : Step G j 0 (running G j μ g K r 0) := by
    refine step_of_zero_off (measurable_const.indicator (measurableSet_forest G j r))
      ?_ (fun x hx => I.running_zero_off 0 hx)
    intro x y he
    have hiff : x ∈ forest G j r ↔ y ∈ forest G j r := by rw [mem_forest, he, mem_forest]
    by_cases hx : x ∈ forest G j r
    · simp [running, base, hx, hiff.mp hx]
    · simp [running, base, hx, mt hiff.mpr hx]
  have hs (k : ℕ) (ht : Step G j k (running G j μ g K r k)) :
      Step G j k (running G j μ g K r (k+1)) := by
    refine step_of_zero_off ?_ ?_ (fun x hx => I.running_zero_off (k+1) hx)
    · rw [running]
      exact ht.meas.max (I.avg_step k).meas
    · intro x y he
      simp only [running, ht.same he, (I.avg_step k).same he]
  induction n with
  | zero => exact ⟨hbase, hs _ hbase⟩
  | succ n ih =>
    have ht := ih.2.refine (Nat.le_succ n)
    exact ⟨ht, hs _ ht⟩

variable [IsLocallyFiniteMeasure μ]

theorem running_int (n : ℕ) : Integrable (running G j μ g K r n) μ := by
  induction n with
  | zero => exact I.base_integrable
  | succ n ih => rw [running]; exact ih.sup (I.avg_int n)

theorem running_log_bound (n : ℕ) :
    (∫ x, running G j μ g K r n x ∂μ) ≤
      1 + ∫ x, g x * Real.log (K * running G j μ g K r n x) ∂μ := by
  induction n with
  | zero =>
    simp only [running, I.log_base, mul_zero, integral_zero, add_zero]
    exact I.integral_base_le
  | succ n ih =>
    have ht := (I.running_step n).1.log_mul K
    have ht' := (I.running_step n).2.log_mul K
    have hi := I.running_int n
    have h1 := ht'.integrable_mul (I.avg_int n)
    have h2 := ht.integrable_mul (I.avg_int n)
    have hsum : Integrable (fun x => running G j μ g K r n x +
        avg G j μ g n x * Real.log (K * running G j μ g K r (n+1) x)) μ := hi.add h1
    have hle : (∫ x, running G j μ g K r (n+1) x ∂μ) ≤ ∫ x, running G j μ g K r n x +
        avg G j μ g n x * Real.log (K * running G j μ g K r (n+1) x) -
        avg G j μ g n x * Real.log (K * running G j μ g K r n x) ∂μ := by
      refine integral_mono (I.running_int (n+1)) (hsum.sub' h2) fun x => ?_
      rw [running]
      exact max_le_log_jump (I.running_nonneg n x)
        (fun hz => avg_zero_off I.supp ((I.running_zero_iff n x).mp hz) n) I.pos
    rw [integral_sub hsum h2, integral_add hi h1,
      ht'.integral_avg_mul I.weight.integrable le_rfl,
      ht.integral_avg_mul I.weight.integrable le_rfl] at hle
    linarith only [hle, ih]

theorem running_le (n : ℕ) :
    (∫ x, running G j μ g K r n x ∂μ) ≤ 2 * cost μ g K := by
  have hi := I.running_int n
  have ht := (I.running_step n).1.log_mul K
  have hle : (∫ x, g x * Real.log (K * running G j μ g K r n x) ∂μ) ≤
      ∫ x, g x * Real.log (K * g x) + running G j μ g K r n x / 2 ∂μ := by
    refine integral_mono_ae (ht.integrable_mul I.weight.integrable)
      (I.weight.finite.add (hi.div_const 2)) ?_
    filter_upwards [I.supp] with x hx
    refine log_mul_le_half (I.weight.nonneg x) (I.running_nonneg n x) (fun hz => ?_) I.pos
    exact hx.trans (indicator_of_notMem ((I.running_zero_iff n x).mp hz) g)
  rw [integral_add I.weight.finite (hi.div_const 2), integral_div] at hle
  unfold cost
  linarith only [I.running_log_bound n, hle]

end Input
end Vertical.Mart
