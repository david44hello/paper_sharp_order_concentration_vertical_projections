-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.WeightedPackingBase

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Classical

namespace Vertical.Budget
open GridGeometry

/-- The sum of the weighted charges at generation h, divided by the lower density. -/
def A {d b : ℕ} (G : Geometry d b) (μ ν : Measure (Point d b)) (l : ℝ) (h : ℕ) : ℝ :=
  (∑ j : Shift d b, WeightedPacking.charge G μ ν j h) / l

end Vertical.Budget
