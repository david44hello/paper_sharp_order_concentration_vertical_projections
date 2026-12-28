-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.LargeBoxBase
public import Vertical.SmallBoxBase
public import Vertical.WeightedPackingBase
public import Vertical.GridGeometry
public import Vertical.Tail

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Vertical.ShellCover

open LargeBox Standardize GridGeometry

variable {d b : ℕ} {G : Geometry d b} {r m : ℝ} {h : ℕ}
  {μ ν : Measure (Point d b)}

/-- Undoing the change of scale recovers the physical input law. -/
theorem unscale_preserving (G : Geometry d b) (ν : Measure (Point d b)) (hr : 0 < r) :
    MeasurePreserving (unscale G r) (ν.map (scale G r)) ν := by
  refine ⟨(continuous_unscale G r).measurable, ?_⟩
  rw [Measure.map_map (continuous_unscale G r).measurable (continuous_scale G r).measurable,
    show unscale G r ∘ scale G r = id from funext (unscale_scale G hr), Measure.map_id]

/-- An observation in the quarter-margin box places its entire standardized
radius-`m` ball in the eighth-margin box at this same generation. -/
theorem ball_subset_lift_eighth {j : Shift d b} {a : Index d b} {z : E d b}
    (hr : 0 < r) (hm : 1 ≤ m) (hsize : 32 * m * r ≤ L h)
    (hz : z ∈ SmallBox.liftSet G r (quarter G j h a)) :
    Metric.ball z m ⊆ SmallBox.liftSet G r (eighth G j h a) := by
  intro y hy
  change unscale G r z ∈ quarter G j h a at hz
  change unscale G r y ∈ eighth G j h a
  apply mem_eighth_of_standardDist_lt hz hr hm hsize
  rw [← dist_scale, scale_unscale G hr, scale_unscale G hr]
  exact Metric.mem_ball.mp hy

variable [IsProbabilityMeasure ν]

/-- All posterior draws, returned to physical coordinates, lie simultaneously
in the unit ball and the support of the original measure almost surely. -/
theorem ae_unscale_samples (hac : ν ≪ μ) (hν : ∀ᵐ p ∂ν, p ∈ G.ball 0 1) (hr : 0 < r) :
    ∀ᵐ x ∂law G r ν, ∀ i, unscale G r (x.2 i) ∈ G.ball 0 1 ∩ μ.support := by
  have hs : ∀ᵐ p ∂ν, p ∈ μ.support := hac.ae_le (Measure.support_mem_ae (μ := μ))
  apply ae_all_iff.mpr
  intro i
  have hi := Shell.sample_preserving (ν.map (scale G r)) (Shell.reference (E d b))
    (n := G.k + 1) i Shell.reference_normalized
  exact ((unscale_preserving G ν hr).comp hi).quasiMeasurePreserving.ae (hν.and hs)

/-- The fixed-generation quarter cover can be restricted to eligible boxes.
The same box contains every physical draw in its eighth-margin portion. -/
theorem ae_event_cover (hac : ν ≪ μ) (hν : ∀ᵐ p ∂ν, p ∈ G.ball 0 1)
    (hr : 0 < r) (hm : 1 ≤ m) (hsize : 32 * m * r ≤ L h) :
    ∀ᵐ x ∂law G r ν, x ∈ Shell.event (0 : Fin (G.k + 2)) univ univ m →
      ∃ (j : Shift d b) (a : Index d b), a ∈ WeightedPacking.eligible G μ j h ∧
        x ∈ Shell.event 0 (SmallBox.liftSet G r (quarter G j h a)) univ m ∧
        ∀ i, unscale G r (x.2 i) ∈ eighth G j h a := by
  filter_upwards [ae_unscale_samples hac hν hr] with x hx he
  obtain ⟨j, a, hz⟩ := exists_quarter G h (unscale G r x.1)
  have hdraw : ∀ i, unscale G r (x.2 i) ∈ eighth G j h a :=
    fun i => ball_subset_lift_eighth (G := G) (j := j) (a := a) (z := x.1)
      hr hm hsize hz (Metric.mem_ball.mpr (he.2.2.1 i))
  refine ⟨j, a, WeightedPacking.mem_eligible.mpr ?_, ⟨hz, he.2⟩, hdraw⟩
  exact ⟨⟨_, eighth_subset_box (hdraw 0), (hx 0).1⟩, ⟨_, hdraw 0, (hx 0).2⟩⟩

/-- Integrate a finite cover with possible overlap. Outside the set being
covered the indicator on the left vanishes. Inside, one summand suffices. -/
private theorem integral_le_sum_of_ae_cover {X ι κ : Type*} [MeasurableSpace X] [Fintype ι]
    {ρ : Measure X} {f : X → ℝ} {A : Set X} (s : ι → Finset κ) (U : ι → κ → Set X)
    (hf : Integrable f ρ) (hpos : ∀ x, 0 ≤ f x) (hA : MeasurableSet A)
    (hU : ∀ j a, MeasurableSet (U j a))
    (hcov : ∀ᵐ x ∂ρ, x ∈ A → ∃ j, ∃ a ∈ s j, x ∈ U j a) :
    (∫ x in A, f x ∂ρ) ≤ ∑ j, ∑ a ∈ s j, ∫ x in U j a, f x ∂ρ := by
  let g (j : ι) (a : κ) := (U j a).indicator f
  have hg (j : ι) (a : κ) : Integrable (g j a) ρ := hf.indicator (hU j a)
  have hsum (j : ι) : Integrable (fun x => ∑ a ∈ s j, g j a x) ρ :=
    integrable_finsetSum _ (fun a _ => hg j a)
  rw [← integral_indicator hA]
  calc
    _ ≤ ∫ x, ∑ j, ∑ a ∈ s j, g j a x ∂ρ := by
      refine integral_mono_ae (hf.indicator hA) (integrable_finsetSum _ (fun j _ => hsum j)) ?_
      filter_upwards [hcov] with x hx
      have hg₀ (j : ι) (a : κ) : 0 ≤ g j a x := indicator_apply_nonneg (fun _ => hpos x)
      have hs₀ (j : ι) : 0 ≤ ∑ a ∈ s j, g j a x := Finset.sum_nonneg (fun a _ => hg₀ j a)
      by_cases hxA : x ∈ A
      · obtain ⟨j, a, ha, hxa⟩ := hx hxA
        calc
          A.indicator f x = g j a x := by simp only [g, indicator_of_mem hxA, indicator_of_mem hxa]
          _ ≤ ∑ c ∈ s j, g j c x := Finset.single_le_sum (fun c _ => hg₀ j c) ha
          _ ≤ ∑ k, ∑ c ∈ s k, g k c x := Finset.single_le_sum (fun k _ => hs₀ k) (Finset.mem_univ j)
      · rw [indicator_of_notMem hxA]
        exact Finset.sum_nonneg (fun j _ => hs₀ j)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hsum j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun a _ => hg j a)]
      exact Finset.sum_congr rfl fun a _ => integral_indicator (hU j a)

/-- At fixed generation, the shell integral is bounded by the sum over
eligible boxes of the integrals localized at their quarter margins. -/
theorem integral_event_le_sum (hac : ν ≪ μ) (hν : ∀ᵐ p ∂ν, p ∈ G.ball 0 1)
    (hr : 0 < r) (hm : 1 ≤ m) (hsize : 32 * m * r ≤ L h)
    (hW : Integrable (W G) (law G r ν)) :
    (∫ x in Shell.event (0 : Fin (G.k + 2)) univ univ m, W G x ∂law G r ν) ≤
      ∑ j : Shift d b, ∑ a ∈ WeightedPacking.eligible G μ j h,
        ∫ x in Shell.event 0 (SmallBox.liftSet G r (quarter G j h a)) univ m,
          W G x ∂law G r ν := by
  refine integral_le_sum_of_ae_cover (fun j => WeightedPacking.eligible G μ j h)
    (fun j a => Shell.event (0 : Fin (G.k + 2)) (SmallBox.liftSet G r (quarter G j h a)) univ m)
    hW (W_nonneg G) (Shell.measurable_event _ .univ .univ _) ?_ ?_
  · intro j a
    exact Shell.measurable_event _
      ((measurableSet_quarter G j h a).preimage (continuous_unscale G r).measurable) .univ m
  · filter_upwards [ae_event_cover hac hν hr hm hsize] with x hx he
    obtain ⟨j, a, ha, hxa, -⟩ := hx he
    exact ⟨j, a, ha, hxa⟩

/-- The localized Gaussian shell estimate retains the input mass of the
physical box. It applies to every cell, including cells of zero mass. -/
theorem event_quarter_le (G : Geometry d b) (ν : Measure (Point d b)) [IsProbabilityMeasure ν]
    (j : Shift d b) (a : Index d b) (hr : 0 < r) (hm : 1 ≤ m) (hsize : 32 * m * r ≤ L h) :
    (law G r ν).real
        (Shell.event (0 : Fin (G.k + 2)) (SmallBox.liftSet G r (quarter G j h a)) univ m) ≤
      Tail.tailConstant (G.k + 1) (Module.finrank ℝ (E d b)) *
        Real.exp (-(1 / 64) * m ^ 2) * ν.real (box G j h a) := by
  have hU : MeasurableSet (SmallBox.liftSet G r (quarter G j h a)) :=
    (measurableSet_quarter G j h a).preimage (continuous_unscale G r).measurable
  have hQ : MeasurableSet (SmallBox.liftSet G r (box G j h a)) :=
    (measurableSet_box G j h a).preimage (continuous_unscale G r).measurable
  have hloc : ∀ z ∈ SmallBox.liftSet G r (quarter G j h a),
      Metric.ball z m ⊆ SmallBox.liftSet G r (box G j h a) :=
    fun _ hz _ hy => eighth_subset_box (ball_subset_lift_eighth hr hm hsize hz hy)
  have hmass : (ν.map (scale G r)).real (SmallBox.liftSet G r (box G j h a)) =
      ν.real (box G j h a) :=
    (unscale_preserving G ν hr).measureReal_preimage (measurableSet_box G j h a).nullMeasurableSet
  rw [← hmass]
  exact Tail.gaussian_event_le (ν.map (scale G r)) (n := G.k + 1) 0 hU hQ hloc hm

end Vertical.ShellCover
end
end
