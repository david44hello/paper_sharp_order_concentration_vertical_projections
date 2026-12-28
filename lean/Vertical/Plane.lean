-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.BoxCost
public import Vertical.PlaneMin

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.Plane
open BoxCost

variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)}
  {Q S : Set (Point d b)} {p q : Point d b} {L K r R l U M : ℝ}

variable {a : Space d} {V : Submodule ℝ (Space d)}

/-! ## Deviation on the interior of a box -/

/-- The normalized spatial distance to the affine plane with offset `a` and
direction `V`. -/
def deviation (a : Space d) (V : Submodule ℝ (Space d)) (L : ℝ) (p : Point d b) : ℝ :=
  Metric.infDist (p.1 - a) (V : Set (Space d)) / L

/-- The supremum of deviations on a set, typically the support in the inner box. -/
def maxDeviation (a : Space d) (V : Submodule ℝ (Space d)) (L : ℝ)
    (S : Set (Point d b)) : ℝ :=
  sSup (deviation a V L '' S)

theorem deviation_nonneg (hL : 0 < L) : 0 ≤ deviation a V L p :=
  div_nonneg Metric.infDist_nonneg hL.le

theorem deviation_continuous (a : Space d) (V : Submodule ℝ (Space d)) (L : ℝ) :
    Continuous (deviation (b := b) a V L) :=
  ((Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)).div_const _

theorem planeDist_le_add (p q : Point d b) (a : Space d) (V : Submodule ℝ (Space d)) :
    Metric.infDist (p.1 - a) (V : Set (Space d)) ≤
      Metric.infDist (q.1 - a) (V : Set (Space d)) + ‖q.1 - p.1‖ := by
  have h := Metric.infDist_le_infDist_add_dist (x := p.1 - a) (y := q.1 - a)
    (s := (V : Set (Space d)))
  rwa [dist_comm, dist_eq_norm, sub_sub_sub_cancel_right] at h

theorem deviation_le_add (hL : 0 < L) (p q : Point d b) :
    deviation a V L p ≤ deviation a V L q + ‖q.1 - p.1‖ / L := by
  unfold deviation
  rw [← add_div]
  exact div_le_div_of_nonneg_right (planeDist_le_add p q a V) hL.le

theorem spatial_bounded_of_diameter (hd : DiameterLE G Q R) (hp : p ∈ Q) :
    Bornology.IsBounded (Prod.fst '' Q) := by
  refine (Metric.isBounded_closedBall (x := p.1) (r := R)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hd p hp q hq).1

/-- This bound holds on all of the box for any direction through the barycenter. -/
theorem deviation_le_of_diameter (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (h0 : μ Q ≠ 0) (hL : 0 < L) (hd : DiameterLE G Q (K * L)) (hp : p ∈ Q) :
    deviation (barycenter μ Q) V L p ≤ K := by
  apply (div_le_iff₀ hL).mpr
  have h := Metric.infDist_le_dist_of_mem (x := p.1 - barycenter μ Q)
    (show (0 : Space d) ∈ (V : Set (Space d)) from V.zero_mem)
  rw [dist_zero_right] at h
  exact h.trans (norm_sub_barycenter_le hm hf h0 fun q hq => (hd p hp q hq).1)

/-- Radius coefficient for the growth estimate. The choice works also for
`K < 1` and uses only the given diameter constant. -/
def radiusFactor (K : ℝ) : ℝ := (8 * (K + 1))⁻¹

def lowerConstant (G : Geometry d b) (K : ℝ) : ℝ := radiusFactor K ^ G.dim / 4

theorem radiusFactor_pos (hK : 0 ≤ K) : 0 < radiusFactor K := by
  unfold radiusFactor
  positivity

theorem lowerConstant_pos (G : Geometry d b) (hK : 0 ≤ K) :
    0 < lowerConstant G K :=
  div_pos (Real.rpow_pos_of_pos (radiusFactor_pos hK) _) (by norm_num)

private theorem radius_bounds {x : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hxK : x ≤ K * L)
    (hL : 0 < L) :
    radiusFactor K * x ≤ L / 8 ∧ radiusFactor K * x ≤ x / 2 := by
  have hpos : 0 < 8 * (K + 1) := by positivity
  unfold radiusFactor
  rw [inv_mul_eq_div]
  constructor
  · rw [div_le_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

/-- Lower bound for the unnormalized cost of any plane. On the small ball,
every spatial point is at least half the original distance from the plane. -/
theorem planeCost_lower_ball (hμ : G.Admissible μ l U M)
    (hp : p ∈ μ.support) (hr : 0 < r) (hD : G.belowDiameter μ r)
    (hin : G.ball p r ⊆ Q)
    (hrx : r ≤ Metric.infDist (p.1 - a) (V : Set (Space d)) / 2) :
    ENNReal.ofReal ((Metric.infDist (p.1 - a) (V : Set (Space d)) / 2) ^ 2 *
      (l * r ^ G.dim)) ≤ Geometry.planeCost μ Q a V := by
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  refine (mul_le_mul_right (hμ.growth p hp r hr hD).1 _).trans ?_
  unfold Geometry.planeCost
  refine le_trans ?_ (lintegral_mono_set hin)
  rw [← setLIntegral_const]
  have hc : Continuous (fun q : Point d b =>
      Metric.infDist (q.1 - a) (V : Set (Space d)) ^ 2) :=
    ((Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)).pow 2
  refine setLIntegral_mono hc.measurable.ennreal_ofReal fun q hq =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (div_nonneg Metric.infDist_nonneg (by norm_num : (0 : ℝ) ≤ 2)) ?_ 2)
  linarith [planeDist_le_add p q a V, hq.1]

private theorem lower_normalize {x : ℝ} (G : Geometry d b) (hx : 0 ≤ x)
    (hK : 0 ≤ K) (hL : 0 < L) (l : ℝ) :
    lowerConstant G K * l * (x / L) ^ (G.dim + 2) =
      L ^ (-G.dim - 2) * ((x / 2) ^ 2 * (l * (radiusFactor K * x) ^ G.dim)) := by
  rw [Real.div_rpow hx hL.le, show -G.dim - 2 = -(G.dim + 2) by ring,
    Real.rpow_neg hL.le, Real.rpow_add_of_nonneg hx (dim_nonneg G) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, Real.mul_rpow (radiusFactor_pos hK).le hx]
  unfold lowerConstant
  ring

/-- From a pointwise bound by `K`, lower growth gives the required
power of the deviation. The diameter hypothesis is only on the inner radius. -/
theorem IsMinimizer.lower_of_deviation_le (h : IsMinimizer G μ Q a V)
    (hμ : G.Admissible μ l U M) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q)
    (hf : Geometry.planeCost μ Q a V ≠ ∞) (hdev : deviation a V L p ≤ K) :
    lowerConstant G K * l * deviation a V L p ^ (G.dim + 2) ≤ boxCostReal G μ Q L := by
  let x := Metric.infDist (p.1 - a) (V : Set (Space d))
  have hx : 0 ≤ x := Metric.infDist_nonneg
  have hxK : x ≤ K * L := (div_le_iff₀ hL).mp hdev
  rw [h.boxCostReal_eq hL, deviation, lower_normalize G hx hK hL]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases hx.eq_or_lt with hzero | hpos
  · change (x / 2) ^ 2 * (l * (radiusFactor K * x) ^ G.dim) ≤ _
    rw [← hzero, zero_div, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact ENNReal.toReal_nonneg
  · obtain ⟨hrL, hrx⟩ := radius_bounds hx hK hxK hL
    have hr := mul_pos (radiusFactor_pos hK) hpos
    exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
      (planeCost_lower_ball hμ hp hr (belowDiameter_mono hr.le hrL hD)
        ((ball_mono hr.le hrL).trans hin) hrx)

/-- Finite positive mass follows from the stated inner ball and diameter. -/
theorem eligible_mass (hμ : G.Admissible μ l U M) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hd : DiameterLE G Q (K * L))
    (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q) :
    μ Q ≠ 0 ∧ μ Q ≠ ∞ := by
  have hr : 0 < L / 8 := by positivity
  have hpQ := hin (center_mem_ball G p hr)
  have hl := hμ.lowerPos
  refine ⟨ne_of_gt (lt_of_lt_of_le ?_ ((hμ.growth p hp _ hr hD).1.trans (measure_mono hin))),
    (measure_lt_top hμ (by positivity : 0 ≤ K * L + 1)
      (hd.subset_ball hpQ (by positivity) (lt_add_one _))).ne⟩
  positivity

/-- Section 4 pointwise estimate. The plane goes through the spatial
barycenter. The ball inclusion is needed only at the point being tested. -/
theorem IsMinimizer.deviation_bounds (h : IsMinimizer G μ Q (barycenter μ Q) V)
    (hμ : G.Admissible μ l U M) (hm : MeasurableSet Q) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hd : DiameterLE G Q (K * L))
    (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q) :
    deviation (barycenter μ Q) V L p ≤ K ∧
    lowerConstant G K * l * deviation (barycenter μ Q) V L p ^ (G.dim + 2) ≤
      boxCostReal G μ Q L := by
  obtain ⟨h0, hf⟩ := eligible_mass hμ hK hL hD hd hp hin
  have hpQ := hin (center_mem_ball G p (by positivity : 0 < L / 8))
  have hdev := deviation_le_of_diameter (V := V) hm hf h0 hL hd hpQ
  have htop := planeCost_ne_top hm hf (spatial_bounded_of_diameter hd hpQ) (barycenter μ Q) V
  exact ⟨hdev, h.lower_of_deviation_le hμ hK hL hD hp hin htop hdev⟩

/-! ## Supremum over the inner support

No closedness of the inner box is needed. The inequalities define a closed
set of permissible deviations, so they pass to the supremum.
-/

theorem deviation_le_maxDeviation (hp : p ∈ S) (h : ∀ q ∈ S, deviation a V L q ≤ K) :
    deviation a V L p ≤ maxDeviation a V L S :=
  le_csSup (show BddAbove (deviation a V L '' S) from
    ⟨K, forall_mem_image.mpr h⟩) (mem_image_of_mem _ hp)

theorem maxDeviation_bounds_of_pointwise {c B s : ℝ} (hs : 0 ≤ s) (hL : 0 < L)
    (hne : S.Nonempty) (h : ∀ p ∈ S, deviation a V L p ≤ K ∧
      c * deviation a V L p ^ s ≤ B) :
    0 ≤ maxDeviation a V L S ∧ maxDeviation a V L S ≤ K ∧
      c * maxDeviation a V L S ^ s ≤ B := by
  have hne' := hne.image (deviation a V L)
  have hu : K ∈ upperBounds (deviation a V L '' S) :=
    forall_mem_image.mpr fun p hp => (h p hp).1
  have hc : IsClosed {t : ℝ | c * t ^ s ≤ B} :=
    isClosed_le (continuous_const.mul (Real.continuous_rpow_const hs)) continuous_const
  have hsub : deviation a V L '' S ⊆ {t : ℝ | c * t ^ s ≤ B} :=
    forall_mem_image.mpr fun p hp => (h p hp).2
  obtain ⟨p, hp⟩ := hne
  exact ⟨(deviation_nonneg hL).trans
    (deviation_le_maxDeviation hp fun q hq => (h q hq).1), csSup_le hne' hu,
    closure_minimal hsub hc (csSup_mem_closure hne' ⟨K, hu⟩)⟩

/-- The geometric large-error estimate holds for the full supremum, with
the same constant as the pointwise bound. Here `S` denotes the inner box. -/
theorem IsMinimizer.maxDeviation_bounds (h : IsMinimizer G μ Q (barycenter μ Q) V)
    (hμ : G.Admissible μ l U M) (hm : MeasurableSet Q) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hd : DiameterLE G Q (K * L))
    (hne : (S ∩ μ.support).Nonempty) (hin : ∀ p ∈ S ∩ μ.support, G.ball p (L / 8) ⊆ Q) :
    0 ≤ maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ∧
    maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ≤ K ∧
    lowerConstant G K * l * maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ^ (G.dim + 2) ≤
      boxCostReal G μ Q L :=
  maxDeviation_bounds_of_pointwise (add_nonneg (dim_nonneg G) (by norm_num)) hL hne
    (fun p hp => h.deviation_bounds hμ hm hK hL hD hd hp.2 (hin p hp))

/-- Combined form for a normalized eligible box. All mass and spatial
boundedness conditions for minimization follow from the box hypotheses. -/
theorem exists_minimizer_bounds (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hm : MeasurableSet Q) (hK : 0 ≤ K) (hL : 0 < L) (hL1 : L ≤ 1)
    (hd : DiameterLE G Q (K * L)) (hne : (S ∩ μ.support).Nonempty)
    (hin : ∀ p ∈ S ∩ μ.support, G.ball p (L / 8) ⊆ Q) :
    ∃ V, IsMinimizer G μ Q (barycenter μ Q) V ∧
      0 ≤ maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ∧
      maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ≤ K ∧
      lowerConstant G K * l *
        maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ^ (G.dim + 2) ≤
          boxCostReal G μ Q L := by
  have hD' : G.belowDiameter μ (L / 8) := belowDiameter_mono (by positivity) (by linarith) hD
  obtain ⟨p, hp⟩ := hne
  have hf := (eligible_mass hμ hK hL hD' hd hp.2 (hin p hp)).2
  have hpQ := hin p hp (center_mem_ball G p (by positivity : 0 < L / 8))
  obtain ⟨V, hV⟩ := exists_minimizer G hm hf (spatial_bounded_of_diameter hd hpQ)
  exact ⟨V, hV, hV.maxDeviation_bounds hμ hm hK hL hD' hd ⟨p, hp⟩ hin⟩

/-! ## The large-error branch -/

/-- Absorbing the power lost by dividing by the large deviation uses at most
half the exponential decay. This includes equality at the threshold. -/
theorem large_error_decay {c c₀ c₁ D B s m : ℝ} (hc : 0 < c) (hl : 0 < l) (hs : 0 ≤ s)
    (hrate : c₁ * s ≤ c₀ / 2) (hlarge : Real.exp (-c₁ * m ^ 2) ≤ D)
    (hlower : c * l * D ^ (s + 2) ≤ B) :
    Real.exp (-c₀ * m ^ 2) * D ^ 2 ≤
      c⁻¹ * Real.exp (-c₀ * m ^ 2 / 2) * (B / l) := by
  have hD := (Real.exp_pos _).trans_le hlarge
  have hsD : Real.exp (-c₀ * m ^ 2 / 2) ≤ D ^ s := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hlarge hs)
    rw [← Real.exp_mul, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hrate (sq_nonneg m)]
  let t := -c₀ * m ^ 2 / 2
  calc
    _ = Real.exp t * Real.exp t * D ^ 2 := by
      rw [← Real.exp_add, show t + t = -c₀ * m ^ 2 by unfold t; ring]
    _ ≤ Real.exp t * D ^ s * D ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsD
        (Real.exp_pos _).le) (sq_nonneg _)
    _ = c⁻¹ * Real.exp t * ((c * l * D ^ (s + 2)) / l) := by
      rw [Real.rpow_add hD, Real.rpow_two]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlower hl.le)
      (by positivity)

/-- The factor multiplying the event mass in the large-error branch, after
including its exponential weight. -/
theorem IsMinimizer.large_error (h : IsMinimizer G μ Q (barycenter μ Q) V)
    (hμ : G.Admissible μ l U M) (hm : MeasurableSet Q) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hd : DiameterLE G Q (K * L))
    (hne : (S ∩ μ.support).Nonempty) (hin : ∀ p ∈ S ∩ μ.support, G.ball p (L / 8) ⊆ Q)
    {c₀ c₁ m : ℝ} (hrate : c₁ * G.dim ≤ c₀ / 2)
    (hlarge : Real.exp (-c₁ * m ^ 2) ≤ maxDeviation (barycenter μ Q) V L (S ∩ μ.support)) :
    Real.exp (-c₀ * m ^ 2) * maxDeviation (barycenter μ Q) V L (S ∩ μ.support) ^ 2 ≤
      (lowerConstant G K)⁻¹ * Real.exp (-c₀ * m ^ 2 / 2) * (boxCostReal G μ Q L / l) :=
  large_error_decay (lowerConstant_pos G hK) hμ.lowerPos (dim_nonneg G) hrate hlarge
    (h.maxDeviation_bounds hμ hm hK hL hD hd hne hin).2.2

/-- The bound on the sum of squared deviations for a finite list of interior
samples, with the exponential weight already included. In the application
the index type is `Fin (G.k + 2)`. -/
theorem IsMinimizer.large_error_samples (h : IsMinimizer G μ Q (barycenter μ Q) V)
    (hμ : G.Admissible μ l U M) (hm : MeasurableSet Q) (hK : 0 ≤ K) (hL : 0 < L)
    (hD : G.belowDiameter μ (L / 8)) (hd : DiameterLE G Q (K * L))
    (hne : (S ∩ μ.support).Nonempty) (hin : ∀ p ∈ S ∩ μ.support, G.ball p (L / 8) ⊆ Q)
    {c₀ c₁ m : ℝ} (hrate : c₁ * G.dim ≤ c₀ / 2)
    (hlarge : Real.exp (-c₁ * m ^ 2) ≤ maxDeviation (barycenter μ Q) V L (S ∩ μ.support))
    {ι : Type*} [Fintype ι] (P : ι → Point d b) (hP : ∀ i, P i ∈ S ∩ μ.support) :
    Real.exp (-c₀ * m ^ 2) * (∑ i, deviation (barycenter μ Q) V L (P i) ^ 2) ≤
      Fintype.card ι * ((lowerConstant G K)⁻¹ * Real.exp (-c₀ * m ^ 2 / 2) *
        (boxCostReal G μ Q L / l)) := by
  have hu : ∀ q ∈ S ∩ μ.support, deviation (barycenter μ Q) V L q ≤ K :=
    fun q hq => (h.deviation_bounds hμ hm hK hL hD hd hq.2 (hin q hq)).1
  have hsup := h.large_error hμ hm hK hL hD hd hne hin hrate hlarge
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (deviation_nonneg hL) (deviation_le_maxDeviation (hP i) hu) 2)
      (Real.exp_pos _).le) hsup) ?_
  simp

/-! ## Normalization of the squared distance -/

/-- The integral identity for the minimizing plane before any truncation. -/
theorem IsMinimizer.lintegral_deviation_sq (h : IsMinimizer G μ Q a V) (hL : 0 < L) :
    (∫⁻ p in Q, ENNReal.ofReal (deviation a V L p ^ 2) ∂μ) =
      ENNReal.ofReal (L ^ G.dim) * boxCost G μ Q L := by
  rw [h.boxCost_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hL, show G.dim + (-G.dim - 2) = -2 by ring,
    Real.rpow_neg hL.le, Real.rpow_two, Geometry.planeCost,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (by positivity), deviation, div_pow, div_eq_inv_mul]

theorem IsMinimizer.integral_deviation_sq (h : IsMinimizer G μ Q a V) (hL : 0 < L) :
    (∫ p in Q, deviation a V L p ^ 2 ∂μ) = L ^ G.dim * boxCostReal G μ Q L := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((deviation_continuous a V L).pow 2).aestronglyMeasurable,
    h.lintegral_deviation_sq hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

end Vertical.Plane
