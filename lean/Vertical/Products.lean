-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.ProductGrowth
public import Vertical.ProductProjection
public import Vertical.Sharp

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open scoped Classical
namespace Product
variable {d b : ℕ} (G : Geometry d b)

lemma dim_ge_one : 1 ≤ G.dim := by
  rw [dim_eq]
  exact (alpha_ge G).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (weight_ge G i)))

lemma diameter {N : ℕ} (hN : 2 ≤ N) : G.belowDiameter (law G N) 0 := by
  let _ := probability G hN
  have hs : ∀ᵐ p ∂law G N, p ∈ (law G N).support := Measure.support_mem_ae
  obtain ⟨p,hp⟩ := hs.exists
  let R := 1 / (1 + big G)
  have hb := big_pos G
  have hd : 0 < 1 + big G := by positivity
  have hr : 0 < R := one_div_pos.mpr hd
  have hsmall : R ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right hb.le)
  have hlt : big G * R ^ G.dim < 1 := by
    have hle : R ^ G.dim ≤ R := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hsmall (dim_ge_one G)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hb.le)
    unfold R
    rw [← mul_div_assoc, mul_one, div_lt_one hd]
    linarith
  by_contra h
  have hall : ∀ᵐ q ∂law G N, q ∈ G.ball p R := by
    filter_upwards [hs] with q hq
    have hm : ¬(0 < ‖q.1 - p.1‖ ∨ ∃ i, (0 : ℝ) ^ G.weight i < |q.2 i - p.2 i|) :=
      fun hh => h ⟨p,hp,q,hq,hh⟩
    push Not at hm
    refine ⟨hm.1.trans_lt hr, fun i => ?_⟩
    have hi := hm.2 i
    rw [Real.zero_rpow (zero_lt_one.trans_le (G.ge i)).ne'] at hi
    exact hi.trans_lt (Real.rpow_pos_of_pos hr _)
  have hball := upper_growth G hN hp hr
  rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hall, measure_univ] at hball
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hball
  exact hlt.not_ge (by simpa using hreal)

/-- Every stopped pair fixes the additional spatial coordinate, independently
of the free coordinates. The exceptional paths have zero measure. -/
theorem patches {N : ℕ} (hN : 2 ≤ N) : G.patches (law G N) := by
  let V := LinearMap.range (Flat.spatial G)
  let a := fun j i => EuclideanSpace.single (j₀ G) (Stopped.xStop N j i)
  let _ := Stopped.probability hN (alpha G)
  let _ := flat_probability G
  refine ⟨V,a,Flat.finrank_range G,?_⟩
  have hm : MeasurableSet {p : Point d b | ∃ j i, p.1 - a j i ∈ V} := by
    simp only [ofPred_exists]
    exact .iUnion fun j => .iUnion fun i =>
      V.isClosed_of_finiteDimensional.measurableSet.preimage
        (measurable_fst.sub (measurable_const (a := a j i)))
  apply (ae_map_iff (p := fun p : Point d b => ∃ j i, p.1 - a j i ∈ V)
    (embed_continuous G).measurable.aemeasurable hm).mpr
  have hs := (Measure.quasiMeasurePreserving_fst (ν := flat G)).ae
    (Stopped.ae_stops (alpha G) N)
  filter_upwards [hs] with p hp
  obtain ⟨j,i,_,hx,_⟩ := hp
  refine ⟨j,i,?_⟩
  change Flat.spatial G (fun k => p.2 (.inl k)) + EuclideanSpace.single (j₀ G) p.1.1 -
    EuclideanSpace.single (j₀ G) (Stopped.xStop N j i) ∈ V
  rw [hx,add_sub_cancel_right]
  exact ⟨_,rfl⟩

theorem thin_of_square (hs : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ p ∈ (law G N).support, ∀ R : ℝ, 0 < R →
      G.squareIntegral (law G N) p R ≤ ENNReal.ofReal (K * N * R ^ G.dim)) : G.ThinProducts := by
  obtain ⟨K,hK,h⟩ := hs
  have hl := lower_pos G
  have hu := big_pos G
  refine ⟨min (lower G) (big G), big G, K, lt_min hl hu, hu, hK, ?_⟩
  intro N hN
  let _ := probability G hN
  refine ⟨law G N, ?_, compact G hN, patches G hN, slab G N, fun j =>
    ⟨slab_measurable G N j, slab_volume G N j, slab_mass G hN j⟩⟩
  refine ⟨inferInstance, diameter G hN, lt_min hl hu, min_le_right _ _, by positivity, ?_, h N hN⟩
  intro p hp R hr hD
  exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Real.rpow_nonneg hr.le G.dim))).trans (lower_growth G hN hp hr hD), upper_growth G hN hp hr⟩

end Product
end Vertical
