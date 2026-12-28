-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxPullback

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

/-- Overlap between the different translations is allowed. -/
theorem cover_integral {X ι κ : Type*} [MeasurableSpace X] [Fintype ι]
    {ρ : Measure X} {f : X → ℝ} {A : Set X} {B : ι → κ → Set X}
    (F : ι → Finset κ) (hA : MeasurableSet A) (hB : ∀ j c, MeasurableSet (B j c))
    (hf : Integrable f ρ) (hf₀ : 0 ≤ f)
    (hcov : ∀ᵐ x ∂ρ, x ∈ A → ∃ j, ∃ c ∈ F j, x ∈ B j c) :
    (∫ x in A, f x ∂ρ) ≤ ∑ j, ∑ c ∈ F j, ∫ x in B j c, f x ∂ρ := by
  let H (j : ι) (c : κ) := (B j c).indicator f
  have hi (j : ι) (c : κ) (_ : c ∈ F j) : Integrable (H j c) ρ :=
    hf.indicator (hB j c)
  have hi' (j : ι) (_ : j ∈ Finset.univ) :
      Integrable (fun x => ∑ c ∈ F j, H j c x) ρ :=
    integrable_finsetSum _ (hi j)
  have hn (x : X) (j : ι) (c : κ) (_ : c ∈ F j) : 0 ≤ H j c x :=
    Set.indicator_nonneg (fun y _ => hf₀ y) x
  have hn' (x : X) (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ ∑ c ∈ F j, H j c x :=
    Finset.sum_nonneg (hn x j)
  calc
    _ = ∫ x, A.indicator f x ∂ρ := (integral_indicator hA).symm
    _ ≤ ∫ x, ∑ j, ∑ c ∈ F j, H j c x ∂ρ := by
      refine integral_mono_ae (hf.indicator hA) (integrable_finsetSum _ hi') ?_
      filter_upwards [hcov] with x hx
      by_cases hxA : x ∈ A
      · obtain ⟨j, c, hc, hxc⟩ := hx hxA
        rw [indicator_of_mem hxA, ← indicator_of_mem hxc f]
        exact (Finset.single_le_sum (hn x j) hc).trans
          (Finset.single_le_sum (hn' x) (Finset.mem_univ j))
      · rw [indicator_of_notMem hxA]
        exact Finset.sum_nonneg (hn' x)
    _ = _ := by
      rw [integral_finsetSum _ hi']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (hi j)]
      exact Finset.sum_congr rfl fun c _ => integral_indicator (hB j c)

variable [IsProbabilityMeasure ν]

theorem sample_support (hν : ν ≪ μ) (hr : 0 < r) (i : Fin (G.k + 2)) :
    ∀ᵐ x ∂Shell.joint (input G r ν) (G.k+1) (Shell.reference (E d b)),
      unscale G r (x.2 i) ∈ μ.support := by
  have hs : ∀ᵐ p ∂ν, p ∈ μ.support := hν.ae_le Measure.support_mem_ae
  exact ((preserving_unscale G hr ν).comp
    (Shell.sample_preserving (input G r ν) (Shell.reference (E d b)) (n := G.k+1)
      i Shell.reference_normalized)).quasiMeasurePreserving.ae hs

/-- A finite physical cover of the full event, up to a null set for the joint law. -/
theorem contribution_le_layer (hν : ν ≪ μ) (hr : 0 < r) (hm : 1 ≤ m)
    (hh : 32 * m * r ≤ L h) (he : 0 ≤ e) (i : Fin (G.k + 2)) (s : ℕ) :
    contribution G (input G r ν) r i (quarter G t h a) univ m (clip center V h e) ≤
      ∑ j, ∑ c ∈ layer G μ t h a s j,
        contribution G (input G r ν) r i (quarter G t h a) (box G j s c) m
          (clip center V h e) := by
  have hW := measurable_liftSet G r (measurableSet_quarter G t h a)
  have hi := integrable_scaled_clip (center := center) (V := V) (h := h) G r ν he
  have hj := ((Shell.sample_preserving (input G r ν) (Shell.reference (E d b))
    (n := G.k+1) i Shell.reference_normalized).integrable_comp
      hi.aestronglyMeasurable).mpr hi
  unfold contribution
  refine cover_integral (layer G μ t h a s)
    (Shell.measurable_event i hW (measurable_liftSet G r MeasurableSet.univ) m)
    (fun j c => Shell.measurable_event i hW (measurable_liftSet G r
      (measurableSet_box G j s c)) m) hj (fun _ => sq_nonneg _) ?_
  filter_upwards [sample_support hν hr i] with x hx
  intro hev
  obtain ⟨j, c, hc, hxc⟩ := layer_covers hx
    (mem_eighth_of_dist hr hm hh hev.1 (hev.2.2.1 i)) s
  exact ⟨j, c, hc, hev.1, hxc, hev.2.2⟩

end Vertical.SmallBox
end
end
