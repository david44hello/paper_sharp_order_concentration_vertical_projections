-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Product
public import Vertical.ProductGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.ProductSquare

open Product

variable {d b : ℕ} (G : Geometry d b)

private lemma sfinite_of_probability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : IsProbabilityMeasure μ) : SFinite μ := by infer_instance

/-- Integrate a majorant depending only on the stopped pair. Both the map
and the product are used in the inequality direction, so this also applies
to a lower integral of an infimum over planes. -/
lemma ball_lintegral_le {N : ℕ} (hN : 2 ≤ N) (p : Data G) {R : ℝ} (hR : 0 < R)
    (f : Point d b → ℝ≥0∞) (g : ℝ × ℝ → ℝ≥0∞)
    (hfg : ∀ q : Data G, f (embed G q) ≤ g q.1) :
    (∫⁻ q in G.ball (embed G p) R, f q ∂law G N) ≤
      (∫⁻ z in Stopped.box (alpha G) p.1 R, g z ∂Stopped.mu (alpha G) N) *
        ENNReal.ofReal (upper G * R ^ exponent G) := by
  let _ := Stopped.probability hN (alpha G)
  have := sfinite_of_probability (flat_probability G)
  rw [law, Measure.restrict_map (embed_continuous G).measurable
    (G.ball_isOpen _ _).measurableSet]
  refine (lintegral_map_le f (embed_continuous G).measurable.aemeasurable).trans ?_
  refine (lintegral_mono_set (preimage_subset G p R)).trans ?_
  rw [base, rect, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ?_
  rw [← lintegral_mul_const' _ g ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  refine (lintegral_mono fun y => hfg (z, y)).trans ?_
  change (∫⁻ _y in tile G p.2 R, g z ∂flat G) ≤ _
  rw [setLIntegral_const]
  exact mul_le_mul_right (tile_upper G p.2 hR) _

/-- A point on the trial plane agrees with the sample on all free spatial
coordinates. Only the active spatial displacement remains. -/
lemma plane_error (p q : Data G) :
    Metric.infDist ((embed G q).1 - EuclideanSpace.single (j₀ G) p.1.1)
      (LinearMap.range (Flat.spatial G) : Set (Space d)) ^ 2 ≤ (q.1.1 - p.1.1)^2 := by
  let y : Target G.k := fun i => q.2 (.inl i)
  have hy : Flat.spatial G y ∈ (LinearMap.range (Flat.spatial G) : Set (Space d)) :=
    ⟨y, rfl⟩
  apply sq_le_sq.mpr
  rw [abs_of_nonneg Metric.infDist_nonneg]
  refine (Metric.infDist_le_dist_of_mem hy).trans ?_
  change dist (Flat.spatial G y + EuclideanSpace.single (j₀ G) q.1.1 -
    EuclideanSpace.single (j₀ G) p.1.1) (Flat.spatial G y) ≤ _
  rw [dist_eq_norm, sub_right_comm, add_sub_cancel_left, EuclideanSpace.single,
    EuclideanSpace.single, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

/-- The free coordinates in the inner ball cancel their contribution to the
normalization of the Jones number. -/
lemma scale {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-G.dim - 2)) * ENNReal.ofReal (upper G * r ^ exponent G) =
      ENNReal.ofReal ((r ^ alpha G * r^2)⁻¹) * ENNReal.ofReal (upper G) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have he : -G.dim - 2 = -(alpha G + 2) + -exponent G := by rw [dim_eq G]; ring
  rw [he, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le,
    Real.rpow_add hr, Real.rpow_ofNat, mul_mul_mul_comm, inv_mul_cancel₀ (by positivity),
    mul_one]

lemma beta_le {N : ℕ} (hN : 2 ≤ N) (p : Data G) {r : ℝ} (hr : 0 < r) :
    G.betaSq (law G N) (embed G p) r ≤
      Stopped.cost (alpha G) N p.1 r p.1.1 * ENNReal.ofReal (upper G) := by
  unfold Geometry.betaSq
  refine iInf_le_of_le (EuclideanSpace.single (j₀ G) p.1.1)
    (iInf_le_of_le (LinearMap.range (Flat.spatial G))
      (iInf_le_of_le (Flat.finrank_range G) ?_))
  unfold Geometry.planeCost Stopped.cost
  refine (mul_le_mul_right (ball_lintegral_le G hN p hr _
    (fun z => ENNReal.ofReal ((z.1 - p.1.1)^2))
    (fun q => ENNReal.ofReal_le_ofReal (plane_error G p q))) _).trans ?_
  rw [← mul_assoc, mul_right_comm, scale G hr, mul_right_comm]

lemma radial_le {N : ℕ} (hN : 2 ≤ N) (p : Data G) (R : ℝ) :
    (∫⁻ r in Ioo (0 : ℝ) R,
      G.betaSq (law G N) (embed G p) r * ENNReal.ofReal r⁻¹) ≤
      (∫⁻ r in Ioc 0 R, Stopped.trial (alpha G) N p.1 r) * ENNReal.ofReal (upper G) := by
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_set Ioo_subset_Ioc_self).trans ?_
  apply setLIntegral_mono' measurableSet_Ioc
  intro r hr
  unfold Stopped.trial
  rw [mul_right_comm _ (ENNReal.ofReal r⁻¹) (ENNReal.ofReal (upper G))]
  exact mul_le_mul_left (beta_le G hN p hr.1) _

/-- The second application of the ball comparison contributes the volume
of the free coordinates at the outer radius. -/
lemma square_le {N : ℕ} (hN : 2 ≤ N) (p : Data G) {R : ℝ} (hR : 0 < R) :
    G.squareIntegral (law G N) (embed G p) R ≤
      Stopped.growth (alpha G) * ((1 + 2*N) *
        (Stopped.growth (alpha G) * ENNReal.ofReal (R ^ alpha G))) *
        ENNReal.ofReal (upper G) * ENNReal.ofReal (upper G * R ^ exponent G) := by
  unfold Geometry.squareIntegral
  refine (ball_lintegral_le G hN p hR _
    (fun z => (∫⁻ r in Ioc 0 R, Stopped.trial (alpha G) N z r) * ENNReal.ofReal (upper G))
    (fun q => radial_le G hN q R)).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (mul_le_mul_left
    (Stopped.trial_square (alpha_ge G) hN hR p.1) _) _

/-- The square estimate for the product law, uniformly in the stopping period. -/
theorem square_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 2 ≤ N → ∀ p ∈ (Product.law G N).support,
      ∀ R : ℝ, 0 < R →
        G.squareIntegral (Product.law G N) p R ≤ ENNReal.ofReal (K * N * R ^ G.dim) := by
  have hu : 0 < upper G := by unfold upper; positivity
  refine ⟨3 * (18 * 2 ^ alpha G)^2 * (upper G)^2, by positivity, ?_⟩
  intro N hN p hp R hR
  obtain ⟨q, _, rfl⟩ := support_subset G hN hp
  refine (square_le G hN q hR).trans ?_
  have hn : 1 + 2 * (N : ℝ≥0∞) ≤ ENNReal.ofReal (3 * N) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    exact_mod_cast (show 1 + 2 * N ≤ 3 * N by omega)
  grw [hn]
  unfold Stopped.growth
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [dim_eq G, Real.rpow_add hR]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Vertical.ProductSquare
