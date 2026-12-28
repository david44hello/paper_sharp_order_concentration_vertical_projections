-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Product
public import Vertical.Normalize

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open scoped Classical
namespace Product
variable {d b : ℕ} (G : Geometry d b)

lemma active_apply (x : Data G) : (embed G x).1 (j₀ G) = x.1.1 := by
  simp [embed, Flat.spatial, j₀, EuclideanSpace.single]

lemma space_apply (x : Data G) (i : Fin G.k) :
    (embed G x).1 (i.castLE G.lt.le) = x.2 (.inl i) := by
  have he : i.castLE G.lt.le ≠ j₀ G := by
    intro h
    have : i.val = G.k := congrArg Fin.val h
    exact i.isLt.ne this
  simp [embed, Flat.spatial_first, EuclideanSpace.single, he]

@[simp] lemma first_apply (x : Data G) : (embed G x).2 (i₀ G) = x.1.2 := by
  simp [embed, fill]

@[simp] lemma rest_apply (x : Data G) (i : Rest G) :
    (embed G x).2 i.val = x.2 (.inr i) := by
  simp [embed, fill, i.property]

lemma spatial_bound (x y : Data G) (i : Fin d) :
    |(embed G y).1 i - (embed G x).1 i| ≤ ‖(embed G y).1 - (embed G x).1‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((embed G y).1 - (embed G x).1) i

lemma preimage_subset (p : Data G) (R : ℝ) :
    embed G ⁻¹' G.ball (embed G p) R ⊆ rect G p R := by
  intro q hq
  have hx := fun i => (spatial_bound G p q i).trans_lt hq.1
  have ht := hq.2
  refine ⟨⟨by simpa only [active_apply] using hx (j₀ G),
    by simpa only [first_apply, alpha] using ht (i₀ G)⟩, ?_⟩
  intro i
  cases i with
  | inl i => simpa [space_apply, wt] using hx (i.castLE G.lt.le)
  | inr i => simpa only [rest_apply, wt] using ht i.val

lemma ball_of_rect {p q : Data G} {R : ℝ} (hR : 0 < R) (hq : q ∈ rect G p R) :
    ‖(embed G q).1 - (embed G p).1‖ < (d + 2 : ℝ) * R ∧
      ∀ i, |(embed G q).2 i - (embed G p).2 i| < R ^ G.weight i := by
  constructor
  · let y : Target G.k := fun i => q.2 (.inl i)
    let x : Target G.k := fun i => p.2 (.inl i)
    have h : ‖Flat.spatial G (y-x)‖ ≤ (d + 1 : ℝ) * R :=
      Flat.norm_le G (y-x) hR.le (fun i => by simpa [y,x,wt] using (hq.2 (.inl i)).le)
    have he : (embed G q).1 - (embed G p).1 =
        Flat.spatial G (y-x) + EuclideanSpace.single (j₀ G) (q.1.1 - p.1.1) := by
      rw [map_sub]
      ext i
      simp [embed, y, x, EuclideanSpace.single, PiLp.single_apply]
      split <;> ring
    rw [he]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    linarith [hq.1.1]
  · intro i
    by_cases hi : i = i₀ G
    · subst i
      rw [first_apply, first_apply]
      exact hq.1.2
    · let j : Rest G := ⟨i,hi⟩
      change |(embed G q).2 j.val - (embed G p).2 j.val| < _
      rw [rest_apply, rest_apply]
      exact hq.2 (.inr j)

lemma rect_subset (p : Data G) {R : ℝ} (hr : 0 < R) :
    rect G p (R / (d + 2 : ℝ)) ⊆ embed G ⁻¹' G.ball (embed G p) R := by
  intro q hq
  have hd : (1 : ℝ) < d + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨hx,ht⟩ := ball_of_rect G (div_pos hr (by linarith)) hq
  rw [mul_div_cancel₀ _ (by linarith : (d + 2 : ℝ) ≠ 0)] at hx
  exact ⟨hx, fun i => (ht i).trans_le (Real.rpow_le_rpow (by positivity)
    (div_lt_self hr hd).le (zero_le_one.trans (G.ge i)))⟩

lemma support_subset {N : ℕ} (hN : 2 ≤ N) :
    (law G N).support ⊆ embed G '' ((Stopped.mu (alpha G) N).support ×ˢ unit G) := by
  let _ := Stopped.probability hN (alpha G)
  let _ := flat_probability G
  apply Measure.support_subset_of_isClosed
    (((Stopped.compact_support _ _).prod (unit_compact G)).image (embed_continuous G)).isClosed
  have h1 : ∀ᵐ z ∂Stopped.mu (alpha G) N, z ∈ (Stopped.mu (alpha G) N).support :=
    Measure.support_mem_ae
  have h2 : ∀ᵐ y ∂flat G, y ∈ unit G := ae_restrict_mem measurableSet_Icc
  apply ae_map_iff ((embed_continuous G).measurable.aemeasurable)
    (((Stopped.compact_support _ _).prod (unit_compact G)).image
      (embed_continuous G)).measurableSet |>.mpr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := flat G)).ae h1,
    (Measure.quasiMeasurePreserving_snd (μ := Stopped.mu (alpha G) N)).ae h2]
    with p hp hq using mem_image_of_mem _ ⟨hp,hq⟩

lemma compact {N : ℕ} (hN : 2 ≤ N) : IsCompact (law G N).support :=
  (((Stopped.compact_support _ _).prod (unit_compact G)).image
    (embed_continuous G)).of_isClosed_subset Measure.isClosed_support (support_subset G hN)

end Product
end Vertical
