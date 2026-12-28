-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical.SmallBox
open GridGeometry Standardize

variable {d b : ℕ} {G : Geometry d b} {μ ν : Measure (Point d b)}
  {g ψ : Point d b → ℝ} {l U M r m e C : ℝ} {h s : ℕ}
  {t j : Shift d b} {a c : Index d b} {S J Q : Set (Point d b)}
  {center : Space d} {V : Submodule ℝ (Space d)}

theorem probability_reweighted (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (h1 : ∫ p, g p ∂μ = 1) : IsProbabilityMeasure (reweighted μ g) := by
  constructor
  rw [reweighted, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀),
    h1, ENNReal.ofReal_one]

theorem reweighted_real (hg : Integrable g μ) (hg₀ : 0 ≤ g) (hS : MeasurableSet S) :
    (reweighted μ g).real S = ∫ p in S, g p ∂μ := by
  rw [measureReal_def, reweighted, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Filter.Eventually.of_forall hg₀),
    ENNReal.toReal_ofReal (integral_nonneg hg₀)]

theorem setIntegral_reweighted (hgm : Measurable g) (hg₀ : 0 ≤ g) (hS : MeasurableSet S)
    (ψ : Point d b → ℝ) :
    (∫ p in S, ψ p ^ 2 ∂reweighted μ g) = ∫ p in S, ψ p ^ 2 * g p ∂μ := by
  rw [reweighted, setIntegral_withDensity_eq_setIntegral_toReal_smul hgm.ennreal_ofReal
    (by simp) _ hS]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hg₀ p), smul_eq_mul, mul_comm])

instance probability_input (G : Geometry d b) (r : ℝ) (ν : Measure (Point d b))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (input G r ν) := by
  constructor
  rw [input, Measure.map_apply (continuous_scale G r).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem preserving_unscale (G : Geometry d b) (hr : 0 < r) (ν : Measure (Point d b)) :
    MeasurePreserving (unscale G r) (input G r ν) ν := by
  refine ⟨(continuous_unscale G r).measurable, ?_⟩
  rw [input, Measure.map_map (continuous_unscale G r).measurable
    (continuous_scale G r).measurable, show unscale G r ∘ scale G r = id from
      funext (unscale_scale G hr), Measure.map_id]

theorem measurable_liftSet (G : Geometry d b) (r : ℝ) (hS : MeasurableSet S) :
    MeasurableSet (liftSet G r S) :=
  hS.preimage (continuous_unscale G r).measurable

theorem input_real (G : Geometry d b) (hr : 0 < r) (ν : Measure (Point d b))
    (hS : MeasurableSet S) : (input G r ν).real (liftSet G r S) = ν.real S := by
  rw [measureReal_def, measureReal_def, liftSet,
    (preserving_unscale G hr ν).measure_preimage hS.nullMeasurableSet]

theorem setIntegral_input (G : Geometry d b) (hr : 0 < r) (ν : Measure (Point d b))
    (ψ : Point d b → ℝ) (S : Set (Point d b)) :
    (∫ x in liftSet G r S, ψ (unscale G r x) ^ 2 ∂input G r ν) =
      ∫ p in S, ψ p ^ 2 ∂ν := by
  exact (preserving_unscale G hr ν).setIntegral_preimage_emb
    (homeomorph G hr).symm.measurableEmbedding (fun p => ψ p ^ 2) S

theorem clip_sq_le (he : 0 ≤ e) (p : Point d b) :
    clip center V h e p ^ 2 ≤ e ^ 2 :=
  pow_le_pow_left₀ (clip_nonneg he p) (min_le_right _ _) _

theorem integrable_clip_sq (he : 0 ≤ e) (hf : μ S ≠ ∞) :
    IntegrableOn (fun p => clip center V h e p ^ 2) S μ := by
  refine (integrableOn_const (C := e ^ 2) hf).mono'
    (measurable_clip.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact clip_sq_le he p

variable [IsProbabilityMeasure ν]

theorem integrable_scaled_clip (G : Geometry d b) (r : ℝ) (ν : Measure (Point d b))
    [IsProbabilityMeasure ν] (he : 0 ≤ e) :
    Integrable (fun x => clip center V h e (unscale G r x) ^ 2) (input G r ν) := by
  refine (integrable_const (e ^ 2)).mono'
    (((measurable_clip.comp (continuous_unscale G r).measurable).pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact clip_sq_le he _

/-- Gaussian gain on a physical cell, including a cell of zero input mass. -/
theorem cell_gain (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h)
    (hs : L s < 2 * (r / (4 * K (d + b)))) (hsub : box G j s c ⊆ box G t h a)
    (he : 0 ≤ e) (i : Fin (G.k + 2)) :
    contribution G (input G r ν) r i (quarter G t h a) (box G j s c) m (clip center V h e) ≤
      min 1 (gain G m (ν.real (box G t h a)) / ν.real (box G j s c)) *
        ∫ p in box G j s c, clip center V h e p ^ 2 ∂ν := by
  have hj := measurableSet_box G j s c
  have hq := measurableSet_box G t h a
  have hloc : ∀ z ∈ liftSet G r (quarter G t h a), Metric.ball z m ⊆
      liftSet G r (box G t h a) :=
    fun _ hz _ hx => eighth_subset_box (mem_eighth_of_dist hr hm hh hz hx)
  have hd : ∀ x ∈ liftSet G r (box G j s c), ∀ y ∈ liftSet G r (box G j s c),
      dist x y ≤ 1 := by
    intro x hx y hy
    have hx' : unscale G r x ∈ box G j s c := hx
    have hy' : unscale G r y ∈ box G j s c := hy
    have ht := standardDist_lt_one_of_box hx' hy' (small_size hs)
    rw [← dist_scale, scale_unscale G hr, scale_unscale G hr] at ht
    exact ht.le
  have hgain := Shell.gaussian_gain (n := G.k + 1) i (input G r ν)
    (measurable_liftSet G r (measurableSet_quarter G t h a))
    (measurable_liftSet G r hj) (measurable_liftSet G r hq) (preimage_mono hsub) hloc hd
    (zero_le_one.trans hm) (ψ := fun x => clip center V h e (unscale G r x))
    (measurable_clip.comp (continuous_unscale G r).measurable)
    (integrable_scaled_clip G r ν he).integrableOn
  rw [input_real G hr ν hq, input_real G hr ν hj, setIntegral_input G hr ν] at hgain
  exact hgain

end Vertical.SmallBox
end
end
