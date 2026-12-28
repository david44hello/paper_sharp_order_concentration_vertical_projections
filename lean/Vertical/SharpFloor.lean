-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
@[expose] public section
noncomputable section
namespace Vertical.SharpFloor

theorem choose_depth (x c : ℝ) (hc : 0 < c) (hx : 4 ≤ c * x) :
    ∃ N : ℕ, 2 ≤ N ∧ (N:ℝ) ≤ c * x ∧
      1 / ((N:ℝ)-1) ≤ (2/c + 1) / (1+x) := by
  let N : ℕ := ⌊c * x⌋₊
  have hN_le : (N : ℝ) ≤ c * x := by
    dsimp [N]
    exact Nat.floor_le (by linarith)
  have hN_lt : c * x < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one (c * x)
  have hN_two : (2 : ℝ) ≤ (N : ℝ) := by
    linarith
  have hhalf : c * x / 2 ≤ (N : ℝ) - 1 := by
    linarith
  have hxpos : 0 < x := by
    by_contra h
    have hnonpos : c * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)
    linarith
  have hscaled : x ≤ (2 / c) * ((N : ℝ) - 1) := by
    calc
      x = (2 / c) * (c * x / 2) := by
        field_simp [ne_of_gt hc]
      _ ≤ (2 / c) * ((N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hhalf
          (le_of_lt (div_pos (by norm_num) hc))
  have hbig : 1 + x ≤ (2 / c + 1) * ((N : ℝ) - 1) := by
    nlinarith [hscaled]
  have hdenN : 0 < (N : ℝ) - 1 := by
    linarith
  have hdenx : 0 < 1 + x := by
    linarith
  refine ⟨N, ?_, hN_le, ?_⟩
  · exact_mod_cast hN_two
  · apply (div_le_div_iff₀ hdenN hdenx).2
    simpa only [one_mul] using hbig

end Vertical.SharpFloor
