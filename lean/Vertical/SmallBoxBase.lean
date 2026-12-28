-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.StandardizeBase
public import Vertical.MartBase
public import Vertical.LocalRoot
public import Vertical.Local
public import Vertical.Shell
public import Vertical.Plane

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.SmallBox
open GridGeometry Standardize

variable {d b : ℕ}

def reweighted (μ : Measure (Point d b)) (g : Point d b → ℝ) : Measure (Point d b) :=
  μ.withDensity fun p => ENNReal.ofReal (g p)

def input (G : Geometry d b) (r : ℝ) (ν : Measure (Point d b)) : Measure (E d b) :=
  ν.map (scale G r)

def liftSet (G : Geometry d b) (r : ℝ) (S : Set (Point d b)) : Set (E d b) :=
  unscale G r ⁻¹' S

def clip (center : Space d) (V : Submodule ℝ (Space d)) (h : ℕ) (e : ℝ)
    (p : Point d b) : ℝ :=
  min (Plane.deviation center V (L h) p) e

/-- The contribution of one sample with physical observation and sample restrictions. -/
def contribution (G : Geometry d b) (η : Measure (E d b)) [IsProbabilityMeasure η]
    (r : ℝ) (i : Fin (G.k + 2)) (W J : Set (Point d b)) (m : ℝ)
    (ψ : Point d b → ℝ) : ℝ :=
  ∫ x in Shell.event i (liftSet G r W) (liftSet G r J) m,
    ψ (unscale G r (x.2 i)) ^ 2 ∂Shell.joint η (G.k + 1) (Shell.reference (E d b))

/-- Weighted increments on a physical set, at the second generation and below. -/
def error (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (s : ℕ) (S : Set (Point d b)) : ℝ :=
  ∑' k : ℕ, LocalRoot.dyadic k * ∫ p in S, Mart.increment G j μ g (s + k) p ∂μ

/-- The clipped local estimate needed from the single-grid argument. -/
def LocalBound (G : Geometry d b) (μ : Measure (Point d b)) (g : Point d b → ℝ)
    (s : ℕ) (ψ : Point d b → ℝ) (e C : ℝ) : Prop :=
  ∀ (j : Shift d b) (c : Index d b), 0 < μ.real (box G j s c) →
    (∫ p in box G j s c, ψ p ^ 2 * g p ∂μ) ≤
      2 * Mart.boxAvg G j μ g s c * (∫ p in box G j s c, ψ p ^ 2 ∂μ) +
        C * e * error G j μ g s (box G j s c)

/-- Intersect the outer eighth and meet the support in the inner eighth. -/
def cells (G : Geometry d b) (μ : Measure (Point d b)) (t : Shift d b)
    (h : ℕ) (a : Index d b) (s : ℕ) (j : Shift d b) : Set (Index d b) :=
  {c | (box G j s c ∩ eighth G t h a).Nonempty ∧
    (eighth G j s c ∩ μ.support).Nonempty}

theorem cells_finite (G : Geometry d b) (μ : Measure (Point d b)) (t : Shift d b)
    (h : ℕ) (a : Index d b) (s : ℕ) (j : Shift d b) :
    (cells G μ t h a s j).Finite := by
  obtain ⟨p, hp⟩ := box_nonempty G t h a
  refine (finite_boxes_meeting_ball G j s p (K d * L h)).subset ?_
  intro c hc
  obtain ⟨q, hq, hq'⟩ := hc.1
  exact ⟨q, hq, box_subset_ball hp (eighth_subset_box hq')⟩

def layer (G : Geometry d b) (μ : Measure (Point d b)) (t : Shift d b)
    (h : ℕ) (a : Index d b) (s : ℕ) (j : Shift d b) : Finset (Index d b) :=
  (cells_finite G μ t h a s j).toFinset

def prefactor (G : Geometry d b) : ℝ :=
  max ((2 : ℝ) ^ (Module.finrank ℝ (E d b) / 2 : ℝ) + (G.k + 1 : ℕ)) (Real.exp (5 / 2))

def gain (G : Geometry d b) (m q : ℝ) : ℝ :=
  prefactor G * Real.exp (-(1 / 64) * m ^ 2) * q

/-- Lower growth on the ball of radius L s / 8 in an eligible second cell. -/
def massFactor (G : Geometry d b) : ℝ :=
  (1 / 8 : ℝ) ^ G.dim * (1 / (4 * K (d + b))) ^ G.dim

/-- Uniform multiplier of the unweighted integral on every eligible second cell. -/
def coefficient (G : Geometry d b) (l r m q : ℝ) : ℝ :=
  2 * gain G m q / (massFactor G * l * r ^ G.dim)

def constant (G : Geometry d b) (C : ℝ) : ℝ :=
  max ((Fintype.card (Shift d b) : ℝ) * 2 * prefactor G * (64 : ℝ) ^ G.dim /
    massFactor G) C

/-- The constant depends on the geometry alone. -/
def smallBoxConstant (G : Geometry d b) : ℝ := constant G (Local.comparisonConst d)

end Vertical.SmallBox
end
end
