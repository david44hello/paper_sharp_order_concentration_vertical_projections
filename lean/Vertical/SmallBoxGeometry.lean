-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxBase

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

@[simp] theorem mem_layer : c ∈ layer G μ t h a s j ↔ c ∈ cells G μ t h a s j :=
  Set.Finite.mem_toFinset _

theorem layer_covers {p : Point d b} (hp : p ∈ μ.support) (hq : p ∈ eighth G t h a)
    (s : ℕ) : ∃ j, ∃ c ∈ layer G μ t h a s j, p ∈ box G j s c := by
  obtain ⟨j, c, hc⟩ := exists_quarter G s p
  exact ⟨j, c, mem_layer.mpr ⟨⟨p, quarter_subset_box hc, hq⟩,
    ⟨p, quarter_subset_eighth hc, hp⟩⟩, quarter_subset_box hc⟩

theorem small_size (hs : L s < 2 * (r / (4 * K (d + b)))) :
    2 * K (d + b) * L s ≤ r := by
  have hd : 0 < 4 * K (d + b) := by have := K_pos (d+b); positivity
  rw [← mul_div_assoc, lt_div_iff₀ hd] at hs
  linarith only [hs]

theorem layer_subset (hr : 0 < r) (hm : 1 ≤ m) (hh : 32 * m * r ≤ L h)
    (hs : L s < 2 * (r / (4 * K (d + b)))) (hc : c ∈ layer G μ t h a s j) :
    box G j s c ⊆ box G t h a := by
  apply box_subset_of_meets_eighth (mem_layer.mp hc).1
  have hk : K d ≤ K (d + b) := by simp [K]
  linarith only [small_size hs, hh, hr, mul_le_mul_of_nonneg_right hm hr.le,
    mul_le_mul_of_nonneg_right hk (L_pos s).le]

theorem massFactor_pos (G : Geometry d b) : 0 < massFactor G := by
  have := K_pos (d+b)
  unfold massFactor
  positivity

theorem layer_mass (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hr : 0 < r) (hs : r / (4 * K (d + b)) ≤ L s) (hc : c ∈ layer G μ t h a s j) :
    massFactor G * l * r ^ G.dim ≤ μ.real (box G j s c) := by
  obtain ⟨p, hpc, hp⟩ := (mem_layer.mp hc).2
  have hK := K_pos (d+b)
  have h₀ : 0 < (1 : ℝ) / (4 * K (d + b)) := by positivity
  have ht : 1 / (4 * K (d + b)) * r ≤ L s := by
    rwa [div_mul_eq_mul_div, one_mul]
  refine le_trans ?_ (BoxCost.mass_lower_real hμ hD (L_pos s) (L_le_one s) hp
    (ball_subset_box hpc) (mul_pos (K_pos d) (L_pos s)).le
    (box_subset_ball (eighth_subset_box hpc)))
  calc
    _ = (1 / 8 : ℝ) ^ G.dim * l * (1 / (4 * K (d + b)) * r) ^ G.dim := by
      rw [massFactor, Real.mul_rpow h₀.le hr.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_pos h₀ hr).le ht (BoxCost.dim_nonneg G))
      (mul_nonneg (by positivity) hμ.lowerPos.le)

theorem mem_eighth_of_dist {z x : E d b} (hr : 0 < r) (hm : 1 ≤ m)
    (hh : 32 * m * r ≤ L h) (hz : z ∈ liftSet G r (quarter G t h a)) (hx : dist x z < m) :
    unscale G r x ∈ eighth G t h a := by
  refine mem_eighth_of_standardDist_lt (z := unscale G r z) hz hr hm hh ?_
  rwa [← dist_scale, scale_unscale G hr, scale_unscale G hr]

theorem clip_nonneg (he : 0 ≤ e) (p : Point d b) :
    0 ≤ clip center V h e p := le_min (Plane.deviation_nonneg (L_pos h)) he

theorem measurable_clip : Measurable (clip (b := b) center V h e) :=
  ((Plane.deviation_continuous center V (L h)).min continuous_const).measurable

theorem clip_lipschitz (hle : L s ≤ L h) (p q : Point d b) :
    clip center V h e p ≤ clip center V h e q + ‖q.1 - p.1‖ / L s := by
  have h₀ := div_nonneg (norm_nonneg (q.1 - p.1)) (L_pos s).le
  unfold clip
  rw [← min_add_add_right]
  exact le_min ((min_le_left _ _).trans ((Plane.deviation_le_add (L_pos h) p q).trans
    (add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) (L_pos s) hle) _)))
    ((min_le_right _ _).trans (le_add_of_nonneg_right h₀))

end Vertical.SmallBox
end
end
