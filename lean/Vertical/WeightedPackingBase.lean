-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GridGeometry
public import Vertical.BoxCost

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Vertical.WeightedPacking
open GridGeometry

variable {d b : ℕ}

/-- Cells meeting the unit ball whose inner eighth-margin box meets the support. -/
def eligible (G : Geometry d b) (μ : Measure (Point d b)) (j : Shift d b) (h : ℕ) :
    Finset (Index d b) :=
  (finite_boxes_meeting_ball G j h 0 1).toFinset.filter
    (fun a => (eighth G j h a ∩ μ.support).Nonempty)

/-- The contribution of generation h to the weighted packing sum in a fixed grid. -/
def charge (G : Geometry d b) (μ ν : Measure (Point d b)) (j : Shift d b) (h : ℕ) : ℝ :=
  ∑ a ∈ eligible G μ j h, BoxCost.boxCostReal G μ (box G j h a) (L h) * ν.real (box G j h a)

theorem mem_eligible {G : Geometry d b} {μ : Measure (Point d b)} {j : Shift d b}
    {h : ℕ} {a : Index d b} :
    a ∈ eligible G μ j h ↔
      (box G j h a ∩ G.ball 0 1).Nonempty ∧ (eighth G j h a ∩ μ.support).Nonempty := by
  simp only [eligible, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]

theorem charge_nonneg {G : Geometry d b} {μ ν : Measure (Point d b)} {j : Shift d b} {h : ℕ} :
    0 ≤ charge G μ ν j h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg BoxCost.boxCostReal_nonneg measureReal_nonneg

end Vertical.WeightedPacking
