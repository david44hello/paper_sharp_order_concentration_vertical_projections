-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.ShellEstimate

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace ShellEstimate
open GridGeometry Standardize LargeBox

variable {d b : ℕ} {G : Geometry d b} {l u M K₀ : ℝ}
  {μ : Measure (Point d b)} {g : Point d b → ℝ}

def scaleRatio (d b : ℕ) := 1 / (4 * K (d + b))

lemma scaleRatio_pos (d b : ℕ) : 0 < scaleRatio d b :=
  one_div_pos.mpr (mul_pos (by norm_num) (K_pos _))

/-- The simplex in each standardized noise shell is charged either to the
coarse-scale term or to one generation of each of the two grids. -/
theorem controlled (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hg : Reweight μ g K₀) (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0)
    [IsProbabilityMeasure (weighted μ g)] :
    Bands.Controlled (scaleRatio d b) (Rates.allowance G (SmallBox.smallBoxConstant G))
      (Budget.A G μ (weighted μ g) l) (IncrementSum.total G μ g) (G.error (weighted μ g)) := by
  intro r hr _
  let ν := weighted μ g
  let η := ν.map (scale G r)
  have hν := supported hg hs
  have hw : Integrable (W G) (law G r ν) := Standardize.integrable_W G hν hr G.k
  let T := fun n : ℕ => Rates.simplex G *
    ∫ x in Shell.event 0 univ univ ((n:ℝ)+1), W G x ∂law G r ν
  have hsum : HasSum T (Rates.simplex G * ∫ x, W G x ∂law G r ν) :=
    (Tail.hasSum_integral_event (G.k+1) η (Shell.reference (E d b)) hw).mul_left _
  have hn := (Rates.simplex_pos G).le
  have hc := (SmallBox.smallBoxConstant_pos G).le
  refine ⟨T, fun _ => mul_nonneg hn (integral_nonneg (W_nonneg G)), hsum.summable,
    (Standardize.integral_excess_le_integral_W G hν hr).trans_eq hsum.tsum_eq.symm, ?_⟩
  intro n
  let m := (n:ℝ)+1
  have hm : 1 ≤ m := by simp [m]
  have hmp := zero_lt_one.trans_le hm
  constructor
  · intro _
    exact (mul_le_mul_of_nonneg_left (SmallW.integral_W_le_coarse G r ν hm) hn).trans
      (Rates.coarse_price G hc n)
  intro hsmall
  obtain ⟨h,⟨hl,hu⟩,_⟩ := existsUnique_L (by positivity : 0 < 32*m*r) hsmall
  have hu' : L h < 64*m*r := by linarith
  obtain ⟨s,hs₁,hs₂,_⟩ := secondary_cover G hr hm hl
  have he : scaleRatio d b * r = r / (4 * K (d+b)) := by
    simp [scaleRatio, div_eq_mul_inv, mul_comm]
  refine ⟨h,s,hl,hu',he.trans_le hs₁,by rw [he]; exact hs₂,?_⟩
  exact (mul_le_mul_of_nonneg_left (fine hμ hD hg hs hr hm hl hu' hs₁ hs₂) hn).trans
    (Rates.fine_price G hc n (Budget.A_nonneg hμ.lowerPos.le h) IncrementSum.total_nonneg)

end ShellEstimate
namespace Geometry

open ShellEstimate
variable {d b : ℕ} (G : Geometry d b)

/-- Equation (4.2), uniformly in the lower truncation, at the cost normalization
given by the finite collection of root boxes. -/
theorem error_estimate : G.ErrorEstimate (Mart.rootFactor G) := by
  apply Budget.sufficient G (Mart.rootFactor G) (scaleRatio d b)
    (Rates.allowance G (SmallBox.smallBoxConstant G)) (IncrementSum.C G)
    le_rfl (scaleRatio_pos d b) (Rates.allowance_pos G (SmallBox.smallBoxConstant_pos G).le)
    (IncrementSum.C_pos G)
  intro l u M μ g hμ hD hg hs hp
  exact ⟨IncrementSum.total G μ g, fun _ => IncrementSum.total_nonneg,
    IncrementSum.summable_total hμ hD le_rfl hg hs, IncrementSum.tsum_total_le hμ hD le_rfl hg hs,
    controlled hμ hD hg hs⟩

/-- Theorem 1.3. Projection entropy of all finite-entropy reweightings. -/
theorem entropy : G.Entropy :=
  entropy_of_estimates (Mart.one_le_rootFactor G)
    (gaussianEstimate G (Mart.one_le_rootFactor G)) (error_estimate G)

/-- Theorem 1.1. Density and power estimates after normalization. -/
theorem main : G.Main := (entropy G).main

/-- Theorem 1.2. Both sharp orders, with compact witnesses for the upper bounds. -/
theorem sharp : G.Sharp := Main.sharp G (main G)

end Geometry
end Vertical
