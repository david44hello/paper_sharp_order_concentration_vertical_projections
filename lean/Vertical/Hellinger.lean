-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports

@[expose] public section
noncomputable section

namespace Vertical.Hellinger

theorem root_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ x * Real.log (x / y) - x + y := by
  rcases eq_or_lt_of_le hx with hzero | hxpos
  · have hxzero : x = 0 := hzero.symm
    subst x
    simp [Real.sq_sqrt (le_of_lt hy)]
  · have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have hlogroot :
        Real.log (Real.sqrt y / Real.sqrt x) =
          (Real.log y - Real.log x) / 2 := by
      rw [Real.log_div (ne_of_gt hsy) (ne_of_gt hsx)]
      simp only [Real.log_sqrt, hx, le_of_lt hy]
      ring
    have hlog :=
      Real.log_le_sub_one_of_pos (div_pos hsy hsx)
    rw [hlogroot] at hlog
    have hmul :=
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * x by positivity)
    have hcancel :
        x * (Real.sqrt y / Real.sqrt x) =
          Real.sqrt x * Real.sqrt y := by
      calc
        x * (Real.sqrt y / Real.sqrt x) =
            (Real.sqrt x)^2 * (Real.sqrt y / Real.sqrt x) := by
              rw [Real.sq_sqrt hx]
        _ = Real.sqrt x * Real.sqrt y := by
              field_simp [ne_of_gt hsx]
    rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hy)]
    nlinarith only [hmul, hcancel, Real.sq_sqrt hx,
      Real.sq_sqrt (le_of_lt hy)]

end Vertical.Hellinger
