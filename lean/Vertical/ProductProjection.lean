-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.ProductGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open scoped Classical
namespace Product
variable {d b : ℕ} (G : Geometry d b)

def interval (N j : ℕ) (i : Fin b) : Set ℝ :=
  if i = i₀ G then Stopped.F (alpha G) N j else Icc 0 1

lemma slab_eq (N j : ℕ) : slab G N j = pi univ (interval G N j) := by
  ext y
  simp only [slab, mem_ofPred_eq, mem_pi, mem_univ, forall_const]
  constructor
  · rintro ⟨hf,hu⟩ i
    unfold interval
    split
    · subst i; exact hf
    · exact hu ⟨i,by assumption⟩
  · intro h
    exact ⟨by simpa [interval] using h (i₀ G),
      fun i => by simpa [interval,i.property] using h i.val⟩

lemma slab_measurable (N j : ℕ) : MeasurableSet (slab G N j) := by
  rw [slab_eq]
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  unfold interval
  split
  · exact Stopped.measurable_F _ _ _
  · exact measurableSet_Icc

lemma slab_volume (N j : ℕ) : volume (slab G N j) = (2⁻¹ : ℝ≥0∞) ^ (N*j) := by
  rw [slab_eq, volume_pi, Measure.pi_pi, Finset.prod_eq_single (i₀ G)]
  · simpa [interval] using Stopped.volume_F (alpha G) N j
  · intro i _ hi
    simp [interval, hi, Real.volume_Icc]
  · simp

lemma slab_mass {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ j ≤ law G N (Prod.snd ⁻¹' slab G N j) := by
  let _ : IsProbabilityMeasure (flat G) := flat_probability G
  let _ : SFinite (flat G) := by unfold flat; infer_instance
  let _ := Stopped.probability hN (alpha G)
  have hp := Stopped.projection_lower hN (alpha G) j
  rw [Measure.map_apply measurable_snd (Stopped.measurable_F _ _ _)] at hp
  rw [law, Measure.map_apply (embed_continuous G).measurable
    ((slab_measurable G _ _).preimage measurable_snd)]
  have hu : flat G (unit G) = 1 := by
    have hf := flat_probability G
    simpa [flat, Measure.restrict_apply, unit] using hf.measure_univ
  have hs : (Prod.snd ⁻¹' Stopped.F (alpha G) N j) ×ˢ unit G ⊆
      embed G ⁻¹' (Prod.snd ⁻¹' slab G N j) := by
    rintro p ⟨hp,hy⟩
    change (embed G p).2 (i₀ G) ∈ _ ∧ ∀ i : Rest G, (embed G p).2 i.val ∈ Icc (0:ℝ) 1
    rw [first_apply]
    refine ⟨hp, fun i => ?_⟩
    rw [rest_apply]
    exact ⟨hy.1 _,hy.2 _⟩
  refine hp.trans (le_trans ?_ (measure_mono (μ := base G N) hs))
  rw [base, Measure.prod_prod (ν := flat G) (μ := Stopped.mu (alpha G) N), hu, mul_one]

end Product
end Vertical
