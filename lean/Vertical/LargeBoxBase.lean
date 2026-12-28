-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.StandardizeBase
public import Vertical.Shell
public import Vertical.SimplexId

@[expose] public section
noncomputable section

open MeasureTheory

namespace Vertical.LargeBox

open Standardize

variable {d b : ℕ}

/-- The standardized observation and the conditionally independent posterior draws. -/
abbrev Sample (G : Geometry d b) := E d b × (Fin (G.k + 2) → E d b)

/-- Squared exterior product of the standardized spatial differences. -/
def W (G : Geometry d b) (x : Sample G) : ℝ :=
  SimplexId.W G.k (fun i j => x.2 i (.inl j))

/-- Joint law in standardized coordinates at scale `r`. -/
def law (G : Geometry d b) (r : ℝ) (ν : Measure (Point d b)) [IsProbabilityMeasure ν] :
    Measure (Sample G) :=
  Shell.joint (ν.map (scale G r)) (G.k + 1) (Shell.reference (E d b))

theorem W_nonneg (G : Geometry d b) (x : Sample G) : 0 ≤ W G x :=
  SimplexId.W_nonneg _ _

instance law_probability (G : Geometry d b) (r : ℝ)
    (ν : Measure (Point d b)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law G r ν) :=
  Shell.joint_probability _ _ _ Shell.reference_normalized

end Vertical.LargeBox
end
end
