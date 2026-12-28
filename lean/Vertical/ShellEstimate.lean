-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Budget
public import Vertical.IncrementSum
public import Vertical.ShellCover
public import Vertical.LargeBox
public import Vertical.SmallW
public import Vertical.Rates
public import Vertical.SmallBox
public import Vertical.Standardize

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace ShellEstimate
open LargeBox Standardize GridGeometry WeightedPacking BoxCost

variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {l u M K₀ r m : ℝ} {h s : ℕ} {j : Shift d b} {a : Index d b}

lemma weighted_ac : weighted μ g ≪ μ := withDensity_absolutelyContinuous _ _

lemma in_ball (hg : Reweight μ g K₀) (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) :
    ∀ᵐ p ∂weighted μ g, p ∈ G.ball 0 1 := by
  rw [weighted, ae_withDensity_iff hg.measurable.ennreal_ofReal]
  filter_upwards [hs] with p hp hn
  exact by_contra fun h => hn (by rw [hp h, ENNReal.ofReal_zero])

lemma supported (hg : Reweight μ g K₀) (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0) :
    Gaussian.UnitSupported (weighted μ g) := by
  filter_upwards [in_ball hg hs] with p hp
  exact ⟨by simpa using hp.1.le, fun i => by simpa using (hp.2 i).le⟩

variable [IsProbabilityMeasure (weighted μ g)]

/-- For one eligible cell, split at a threshold fixed by the dimension.
The error retains its restriction to Q until after both grid sums. -/
theorem one_box (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hg : Reweight μ g K₀) (hr : 0 < r) (hm : 1 ≤ m)
    (hl : 32 * m * r ≤ L h) (hu : L h < 64 * m * r)
    (hs₁ : r / (4 * K (d+b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d+b))))
    (ha : a ∈ eligible G μ j h) (hw : Integrable (W G) (law G r (weighted μ g))) :
    (∫ x in Shell.event 0 (SmallBox.liftSet G r (quarter G j h a)) univ m,
      W G x ∂law G r (weighted μ g)) ≤
      Rates.costFactor G (SmallBox.smallBoxConstant G) * Rates.profile G m *
        (boxCostReal G μ (box G j h a) (L h) * (weighted μ g).real (box G j h a) / l +
          ∑ t : Shift d b, SmallBox.error G t μ g s (box G j h a)) := by
  let _ := hμ.locallyFinite
  have hac : weighted μ g ≪ μ := weighted_ac
  have hC := (SmallBox.smallBoxConstant_pos G).le
  let Q := box G j h a
  have hx : 0 ≤ (weighted μ g).real Q * boxCostReal G μ Q (L h) / l :=
    div_nonneg (mul_nonneg measureReal_nonneg boxCostReal_nonneg) hμ.lowerPos.le
  have hy : 0 ≤ ∑ t : Shift d b, SmallBox.error G t μ g s Q :=
    Finset.sum_nonneg fun _ _ => IncrementSum.error_nonneg
  obtain ⟨⟨p,hp,_⟩,hel⟩ := mem_eligible.mp ha
  obtain ⟨V,hmin⟩ := Plane.exists_minimizer G (measurableSet_box G j h a)
    (Mart.measure_box_lt_top G j μ h a).ne
    (Plane.spatial_bounded_of_diameter (diameterLE_box G j h a) hp)
  rw [mul_comm (boxCostReal _ _ _ _)]
  rcases le_total (Rates.cutoff G m)
    (Plane.maxDeviation (Plane.barycenter μ Q) V (L h) (eighth G j h a ∩ μ.support))
      with hlarge|hsmall
  · have ht := ShellCover.event_quarter_le G (weighted μ g) j a hr hm hl
    exact (integral_W_le_large hμ hD hac hr hm hl hu hel hmin (Rates.rate_mul G)
      hlarge ht hw).trans (Rates.large_rate G hm hC hx hy)
  · let e := Rates.cutoff G m
    have he : 0 < e := Rates.cutoff_pos G m
    refine le_trans ?_ (Rates.small_rate G hm hC hx hy)
    apply SmallW.integral_W_le_small hμ hD hac hr hm hl hu hel hmin he hsmall hw
    intro i
    have hi := SmallBox.second_grid_contribution hμ hD hg.integrable hg.nonneg hg.measurable
      hg.mass hm hl hu hs₁ hs₂ he.le hmin i
    dsimp only at hi
    rw [show m ^ G.dim * Real.exp (-(1/64)*m^2) *
        ((weighted μ g).real Q * boxCostReal G μ Q (L h) / l) =
        m ^ G.dim * Real.exp (-(1/64)*m^2) * (weighted μ g).real Q *
        boxCostReal G μ Q (L h) / l by ring]
    exact hi

theorem fine (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hg : Reweight μ g K₀) (hs : ∀ᵐ p ∂μ, p ∉ G.ball 0 1 → g p = 0)
    (hr : 0 < r) (hm : 1 ≤ m) (hl : 32 * m * r ≤ L h) (hu : L h < 64 * m * r)
    (hs₁ : r / (4 * K (d+b)) ≤ L s) (hs₂ : L s < 2 * (r / (4 * K (d+b)))) :
    (∫ x in Shell.event 0 univ univ m, W G x ∂law G r (weighted μ g)) ≤
      Rates.costFactor G (SmallBox.smallBoxConstant G) * Rates.profile G m *
        (Budget.A G μ (weighted μ g) l h +
          (Fintype.card (Shift d b) : ℝ) * IncrementSum.total G μ g s) := by
  have hw : Integrable (W G) (law G r (weighted μ g)) :=
    Standardize.integrable_W G (supported hg hs) hr G.k
  have hc := Rates.factor_pos G (SmallBox.smallBoxConstant_pos G).le
  have hp := Rates.profile_pos G hm
  refine (ShellCover.integral_event_le_sum weighted_ac (in_ball hg hs) hr hm hl hw).trans ?_
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a ha =>
    one_box hμ hD hg hr hm hl hu hs₁ hs₂ ha hw).trans ?_
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc hp).le
  refine add_le_add ?_ (IncrementSum.sum_eligible_le hμ hg h s)
  simp only [Budget.A, WeightedPacking.charge, Finset.sum_div]
  exact le_rfl

end ShellEstimate
end Vertical
