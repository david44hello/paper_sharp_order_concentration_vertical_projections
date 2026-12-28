-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralBounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

variable {d b : ℕ} {S : Set ℝ} (α : Fin b → ℝ)

theorem abs_coord_le (k : Index d b) (z : P d b) : |coord k z| ≤ ‖z‖ := by
  rw [Prod.norm_def, ← Real.norm_eq_abs]
  cases k with
  | inl i => exact (PiLp.norm_apply_le z.1 i).trans (le_max_left _ _)
  | inr i => exact (norm_le_pi_norm z.2 i).trans (le_max_right _ _)

theorem coord_diff_le (k : Index d b) (z p : P d b) (hp : ‖p‖ ≤ 1) :
    |coord k p - coord k z| ≤ radius z :=
  (abs_sub _ _).trans (add_le_add ((abs_coord_le k p).trans hp) (abs_coord_le k z))

theorem norm_sq_le_coord_sum (z : P d b) : ‖z‖ ^ 2 ≤ ∑ k : Index d b, coord k z ^ 2 := by
  rw [Prod.norm_def, Fintype.sum_sum_type]
  have ht : ‖z.2‖ ≤ Real.sqrt (∑ i : Fin b, z.2 i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => z.2 j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  change _ ≤ (∑ i, z.1 i ^ 2) + ∑ i, z.2 i ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    have hl := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [Real.sq_sqrt (by positivity)] at hl
    exact hl.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

theorem radius_sq_le (z p : P d b) (hp : ‖p‖ ≤ 1) :
    radius z ^ 2 ≤ 8 + 2 * ∑ k : Index d b, (coord k p - coord k z) ^ 2 := by
  have hc (k : Index d b) : coord k (p - z) = coord k p - coord k z := by
    cases k <;> rfl
  have ht := norm_sq_le_coord_sum (p-z)
  simp only [hc] at ht
  have h : radius z ≤ 2 + ‖p - z‖ := by
    unfold radius
    linarith [norm_le_norm_add_norm_sub p z]
  apply (pow_le_pow_left₀ (radius_pos z).le h 2).trans
  nlinarith [sq_nonneg (‖p-z‖ - 2)]

theorem continuousOn_variance (hs : S ⊆ Ioi 0) (k : Index d b) :
    ContinuousOn (fun r => variance α r k) S :=
  continuousOn_id.rpow_const (fun _ hr => Or.inl (ne_of_gt (hs hr)))

def prefactorLog (α : Fin b → ℝ) (r : ℝ) (k : Index d b) :=
  -Real.log (Real.sqrt (2 * Real.pi)) - weight α k * Real.log r

theorem continuousOn_prefactorLog (hs : S ⊆ Ioi 0) (k : Index d b) :
    ContinuousOn (fun r => prefactorLog α r k) S :=
  continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_id.log fun _ hr => ne_of_gt (hs hr)))

/-- Uniform Gaussian decay, before integrating in the input law. -/
theorem kernel_gaussian_bound (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    ∃ (A c : ℝ), 0 < c ∧ ∀ r ∈ S, ∀ z p : P d b, ‖p‖ ≤ 1 →
      kernel α r z p ≤ Real.exp (A - c * radius z ^ 2) := by
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (f := fun r => ∑ k : Index d b, prefactorLog α r k)
    (continuousOn_finsetSum _ fun k _ => continuousOn_prefactorLog α hs k)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn
    (f := fun r => ∑ k : Index d b, variance α r k)
    (continuousOn_finsetSum _ fun k _ => continuousOn_variance α hs k)
  let V := |M| + 1
  have hV : 0 < V := by unfold V; positivity
  let c := 1 / (4 * V)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨B + c * 8, c, hc, fun r hr z p hp => ?_⟩
  have hv (k : Index d b) : variance α r k ≤ V := by
    have hh := Finset.single_le_sum (f := variance α r)
      (fun i _ => (variance_pos α (hs hr) i).le) (Finset.mem_univ k)
    exact hh.trans ((le_abs_self _).trans ((show |∑ i : Index d b, variance α r i| ≤ M by
      simpa using hM r hr).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
  have hq : (2*c) * (∑ k : Index d b, (coord k p - coord k z) ^ 2) ≤
      ∑ k : Index d b, (coord k p - coord k z) ^ 2 / (2 * variance α r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hvp := variance_pos α (show 0 < r from hs hr) k
    calc
      _ = (coord k p - coord k z) ^ 2 / (2 * V) := by unfold c; field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (hv k) (by norm_num))
  have hpre : ∑ k : Index d b, prefactorLog α r k ≤ B := by
    exact (le_abs_self _).trans (by simpa using hB r hr)
  unfold kernel
  apply Real.exp_le_exp.mpr
  simp only [logFactor, Finset.sum_sub_distrib]
  simp only [prefactorLog, Finset.sum_sub_distrib] at hpre
  linarith [mul_le_mul_of_nonneg_left (radius_sq_le z p hp) hc.le]

theorem exp_mul_radius_pow_le {A c : ℝ} (hc : 0 < c) (n : ℕ) (z : P d b) :
    Real.exp (A - c * radius z ^ 2) * radius z ^ n ≤ Real.exp A * n.factorial / c ^ n := by
  have hr := radius_pos z
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp (c * radius z ^ 2) (by positivity) n)
  have hp : radius z ≤ radius z ^ 2 := by nlinarith [one_le_radius z]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = Real.exp (A - c * radius z ^ 2) * (c * radius z) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp (A - c * radius z ^ 2) * (Real.exp (c * radius z ^ 2) * n.factorial) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hp hc.le) n).trans hh) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]

theorem rapid_gaussian {A c : ℝ} (hc : 0 < c) :
    Rapid S (fun _ (z : P d b) => Real.exp (A - c * radius z ^ 2)) := by
  refine ⟨fun _ _ => by unfold radius; fun_prop, fun n =>
    ⟨c/2, half_pos hc, Real.exp A * (n.factorial : ℝ) / (c/2) ^ n, fun _ _ z => ?_⟩⟩
  rw [abs_of_pos (Real.exp_pos _), mul_right_comm, ← Real.exp_add,
    show A - c * radius z ^ 2 + c / 2 * radius z ^ 2 =
      A - c / 2 * radius z ^ 2 by ring]
  exact exp_mul_radius_pow_le (half_pos hc) n z

theorem Rapid.gaussian_dominated {F : ℝ → P d b → ℝ} (h : Rapid S F) :
    ∃ (A c : ℝ), 0 < c ∧ Integrable (fun z : P d b => Real.exp (A - c * radius z ^ 2)) volume ∧
      ∀ r ∈ S, ∀ z, ‖F r z‖ ≤ Real.exp (A - c * radius z ^ 2) := by
  obtain ⟨A,c,hc,H⟩ := h.gaussian
  exact ⟨A,c,hc,(rapid_gaussian (A := A) (S := univ) hc).integrable (mem_univ 0),H⟩

end Vertical.HeatIntegral
