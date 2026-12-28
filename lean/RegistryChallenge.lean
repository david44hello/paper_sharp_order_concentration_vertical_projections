-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Target (b : ℕ) := Fin b → ℝ
abbrev Point (d b : ℕ) := Space d × Target b

/-- The fixed parameters on which the constants are allowed to depend. -/
structure Geometry (d b : ℕ) where
  pos : 0 < b
  k : ℕ
  lt : k < d
  weight : Fin b → ℝ
  ge : ∀ i, 1 ≤ weight i

namespace Geometry

variable {d b : ℕ} (G : Geometry d b)

def dim : ℝ := G.k + ∑ i, G.weight i

/-- Open ball for the maximum distance, written coordinate by coordinate. -/
def ball (p : Point d b) (R : ℝ) : Set (Point d b) :=
  {q | ‖q.1 - p.1‖ < R ∧ ∀ i, |q.2 i - p.2 i| < R ^ (G.weight i)}

/-- For nonnegative R, this is R strictly below the support diameter, including
the case of unbounded support. -/
def belowDiameter (μ : Measure (Point d b)) (R : ℝ) : Prop :=
  ∃ p ∈ μ.support, ∃ q ∈ μ.support,
    R < ‖q.1 - p.1‖ ∨ ∃ i, R ^ (G.weight i) < |q.2 i - p.2 i|

def planeCost (μ : Measure (Point d b)) (Q : Set (Point d b))
    (a : Space d) (V : Submodule ℝ (Space d)) : ℝ≥0∞ :=
  ∫⁻ p in Q, ENNReal.ofReal ((Metric.infDist (p.1 - a) (V : Set (Space d))) ^ 2) ∂μ

/-- The square of the Jones number. The offsets range over all spatial points. -/
def betaSq (μ : Measure (Point d b)) (p : Point d b) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (a : Space d) (V : Submodule ℝ (Space d)) (_ : Module.finrank ℝ V = G.k),
    ENNReal.ofReal (r ^ (-G.dim - 2)) * planeCost μ (G.ball p r) a V

def squareIntegral (μ : Measure (Point d b)) (p : Point d b) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in G.ball p R, (∫⁻ r in Ioo (0 : ℝ) R,
    G.betaSq μ q r * ENNReal.ofReal r⁻¹) ∂μ

structure Admissible (μ : Measure (Point d b)) (l U M : ℝ) : Prop where
  locallyFinite : IsLocallyFiniteMeasure μ
  diameter : G.belowDiameter μ 0
  lowerPos : 0 < l
  ordered : l ≤ U
  squareNonneg : 0 ≤ M
  growth : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → G.belowDiameter μ R →
    ENNReal.ofReal (l * R ^ G.dim) ≤ μ (G.ball p R) ∧
    μ (G.ball p R) ≤ ENNReal.ofReal (U * R ^ G.dim)
  square : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
    G.squareIntegral μ p R ≤ ENNReal.ofReal (M * R ^ G.dim)

def zoom (p : Point d b) (R : ℝ) (q : Point d b) : Point d b :=
  (R⁻¹ • (q.1 - p.1), fun i => (q.2 i - p.2 i) / R ^ (G.weight i))

/-- Restrict the original ball, then normalize its coordinates and mass.
This is the measure used after restriction to the unit ball. -/
def source (μ : Measure (Point d b)) (p : Point d b) (R : ℝ) : Measure (Point d b) :=
  (ENNReal.ofReal (R ^ G.dim))⁻¹ • (μ.restrict (G.ball p R)).map (G.zoom p R)

def normalized (l U M : ℝ) (σ : Measure (Point d b)) : Prop :=
  ∃ (μ : Measure (Point d b)) (p : Point d b) (R : ℝ),
    G.Admissible μ l U M ∧ p ∈ μ.support ∧ 0 < R ∧ G.belowDiameter μ R ∧
      σ = G.source μ p R

end Geometry

variable {d b : ℕ}

def density (τ : Measure (Target b)) (w : Target b → ℝ) : Prop :=
  Measurable w ∧ 0 ≤ w ∧ τ = volume.withDensity (fun y => ENNReal.ofReal (w y))

def lpBound (τ : Measure (Target b)) (ε K : ℝ) : Prop :=
  ∃ w, density τ w ∧ eLpNorm w (ENNReal.ofReal (1 + ε)) volume ≤ ENNReal.ofReal K

def powerBound (τ : Measure (Target b)) (θ K : ℝ) : Prop :=
  ∀ F : Set (Target b), MeasurableSet F → τ F ≤ ENNReal.ofReal K * volume F ^ θ

def entropyLE (τ : Measure (Target b)) (C : ℝ) : Prop :=
  ∃ w, density τ w ∧ Integrable (fun y => w y * Real.log (w y)) volume ∧
    (∫ y, w y * Real.log (w y)) ≤ C

def cost {X : Type*} [MeasurableSpace X] (σ : Measure X) (g : X → ℝ) (K : ℝ) : ℝ :=
  1 + ∫ x, g x * Real.log (K * g x) ∂σ

structure Reweight {X : Type*} [MeasurableSpace X] (σ : Measure X)
    (g : X → ℝ) (K : ℝ) : Prop where
  measurable : Measurable g
  nonneg : 0 ≤ g
  integrable : Integrable g σ
  mass : ∫ x, g x ∂σ = 1
  finite : Integrable (fun x => g x * Real.log (K * g x)) σ

namespace Geometry
variable (G : Geometry d b)

/-- Theorem 1.1 with a single choice of constants for the geometry. -/
def Main : Prop :=
  ∃ c c' C : ℝ, 0 < c ∧ 0 < c' ∧ 0 < C ∧
    ∀ (l U M : ℝ) (σ : Measure (Point d b)), G.normalized l U M σ →
      lpBound (σ.map Prod.snd) (c / (1 + M / l^2)) (C * U) ∧
      powerBound (σ.map Prod.snd) (c' / (1 + M / l^2)) (C * U)

/-- Theorem 1.3. The restricted source represents every finite-entropy probability reweighting carried by the ball. -/
def Entropy : Prop :=
  ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
    ∀ (l U M : ℝ) (σ : Measure (Point d b)), G.normalized l U M σ →
      ∀ g, Reweight σ g (K * U) →
        entropyLE ((σ.withDensity (fun x => ENNReal.ofReal (g x))).map Prod.snd)
          (C * (1 + M / l^2) * cost σ g (K * U))

def powers (A M : ℝ) : Set ℝ :=
  {θ | 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ σ, G.normalized A⁻¹ A M σ →
     powerBound (σ.map Prod.snd) θ C}

def gains (A M : ℝ) : Set ℝ :=
  {ε | 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ σ, G.normalized A⁻¹ A M σ →
     lpBound (σ.map Prod.snd) ε C}

/-- The measure is carried by countably many translates of one vertical plane.
The support may also contain limit points outside this union. -/
def patches (μ : Measure (Point d b)) : Prop :=
  ∃ (V : Submodule ℝ (Space d)) (a : ℕ → ℕ → Space d), Module.finrank ℝ V = G.k ∧
    ∀ᵐ p ∂μ, ∃ j i, p.1 - a j i ∈ V

def compactExample (A M : ℝ) (σ : Measure (Point d b)) : Prop :=
  ∃ (μ : Measure (Point d b)) (p : Point d b) (R : ℝ),
    G.Admissible μ A⁻¹ A M ∧ IsCompact μ.support ∧ G.patches μ ∧ p ∈ μ.support ∧
      0 < R ∧ G.belowDiameter μ R ∧ σ = G.source μ p R

/-- Bounds on the supremum of `S` and compact counterexamples to `P` above `hi`. `Sharp` pairs each exponent set with its defining estimate. -/
def rangeEstimate (S : Set ℝ) (P : Measure (Target b) → ℝ → ℝ → Prop)
    (A M lo hi : ℝ) : Prop :=
  S.Nonempty ∧ BddAbove S ∧ lo ≤ sSup S ∧ sSup S ≤ hi ∧
    ∀ t > hi, ∀ C > (0 : ℝ), ∃ σ, G.compactExample A M σ ∧ ¬ P (σ.map Prod.snd) t C

/-- Theorem 1.2 with its separate large-parameter threshold for the integrability gain. -/
def Sharp : Prop :=
  ∃ c C A₀ C₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ A₀ ∧ 0 < C₀ ∧
    ∀ A ≥ A₀, ∀ M : ℝ, 0 ≤ M →
      G.rangeEstimate (G.powers A M) powerBound A M (c / (1 + A^2*M)) (C / (1 + A^2*M)) ∧
      (C₀ ≤ A^2*M → G.rangeEstimate (G.gains A M) lpBound A M
         (c / (1 + A^2*M)) (C / (1 + A^2*M)))

end Geometry
end Vertical

namespace Vertical.Geometry
variable {d b : ℕ} (G : Geometry d b)

/-- Theorem 1.1. Take d, b ≥ 1, 0 ≤ k < d and fixed weights αᵢ ≥ 1. Use the maximum of Euclidean spatial distance and the b quantities |Δtᵢ|^(1/αᵢ). Put s = k + Σᵢ αᵢ. For a locally finite Borel measure of support diameter D > 0, possibly infinite, require growth between l R^s and U R^s with 0 < l ≤ U for 0 < R < D, and the vertical square bound M R^s with M ≥ 0 for all R > 0, at all support centers. The square integral uses dμ(q) on B(p,R) and dr/r on 0 < r < R. Its integrand is r^(-s-2) times the infimum, over affine spatial k-planes P, of the integral of dist(x,P)² against μ on B(q,r). In an open ball centered on the support with 0 < R < D, subtract the center and divide space by R, each projected coordinate by R^αᵢ and mass by R^s. Call the resulting measure σ. The normalized projection has a Lebesgue density with L^(1 + c/(1 + M/l²)) norm at most C U. The mass over every Borel set F is at most C U times |F|^(c′/(1 + M/l²)). The positive constants depend only on d, b, k and the weights. -/
theorem main : G.Main := by sorry

/-- Theorem 1.2. Take d, b ≥ 1, 0 ≤ k < d and fixed weights αᵢ ≥ 1. Use the maximum of Euclidean spatial distance and the b quantities |Δtᵢ|^(1/αᵢ). Put s = k + Σᵢ αᵢ. For a locally finite Borel measure of support diameter D > 0, possibly infinite, require growth between l R^s and U R^s with 0 < l ≤ U for 0 < R < D, and the vertical square bound M R^s with M ≥ 0 for all R > 0, at all support centers. The square integral uses dμ(q) on B(p,R) and dr/r on 0 < r < R. Its integrand is r^(-s-2) times the infimum, over affine spatial k-planes P, of the integral of dist(x,P)² against μ on B(q,r). In an open ball centered on the support with 0 < R < D, subtract the center and divide space by R, each projected coordinate by R^αᵢ and mass by R^s. Call the resulting measure σ. Set U = A and l = 1/A. For all sufficiently large A and all M ≥ 0, the supremum of the positive concentration powers is comparable to 1/(1 + A²M). The same holds for positive gains in the density exponent when A²M is sufficiently large. For either supremum a single finite positive bound must work for every such measure and normalized ball at the given parameters and exponent. Compact examples carried by countably many vertical plane patches force both upper bounds. The comparison factors and thresholds depend only on d, b, k and the weights. -/
theorem sharp : G.Sharp := by sorry

/-- Theorem 1.3. Take d, b ≥ 1, 0 ≤ k < d and fixed weights αᵢ ≥ 1. Use the maximum of Euclidean spatial distance and the b quantities |Δtᵢ|^(1/αᵢ). Put s = k + Σᵢ αᵢ. For a locally finite Borel measure of support diameter D > 0, possibly infinite, require growth between l R^s and U R^s with 0 < l ≤ U for 0 < R < D, and the vertical square bound M R^s with M ≥ 0 for all R > 0, at all support centers. The square integral uses dμ(q) on B(p,R) and dr/r on 0 < r < R. Its integrand is r^(-s-2) times the infimum, over affine spatial k-planes P, of the integral of dist(x,P)² against μ on B(q,r). In an open ball centered on the support with 0 < R < D, subtract the center and divide space by R, each projected coordinate by R^αᵢ and mass by R^s. Call the resulting measure σ. For each nonnegative measurable g with ∫ g dσ = 1 and finite H = 1 + ∫ g log(K U g) dσ, the projected probability has a Lebesgue density w with w log w integrable and ∫ w log w ≤ C (1 + M/l²) H. The constants K ≥ 1 and C > 0 depend only on d, b, k and the weights. -/
theorem entropy : G.Entropy := by sorry

end Vertical.Geometry
