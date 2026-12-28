-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.LargeBox
public import Vertical.SmallBoxBase
public import Vertical.Tail

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Vertical.SmallW

open GridGeometry Standardize LargeBox Plane

variable {d b : ℕ} {G : Geometry d b} {r m : ℝ}
  {μ ν : Measure (Point d b)} [IsProbabilityMeasure ν]

/-- The unrestricted shell estimate, used on the coarse range of scales.
No restriction on the input scale is needed in standardized coordinates. -/
theorem integral_W_le_coarse (G : Geometry d b) (r : ℝ)
    (ν : Measure (Point d b)) [IsProbabilityMeasure ν] (hm : 1 ≤ m) :
    (∫ x in Shell.event 0 univ univ m, W G x ∂law G r ν) ≤
      Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) *
        Tail.tailConstant (G.k + 1) (Module.finrank ℝ (E d b)) *
        Real.exp (-(1 / 64) * m ^ 2) := by
  have htail := Tail.gaussian_event_univ_le (ν.map (scale G r))
    (0 : Fin (G.k + 2)) hm
  have hC := mul_nonneg (Volume.volumeConstant_pos d G.k).le
    (pow_nonneg (zero_le_one.trans hm) (2 * G.k + 2))
  rw [mul_assoc _ (Tail.tailConstant _ _)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_).trans
    (mul_le_mul_of_nonneg_left htail hC)
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (W_nonneg G x)]
  exact LargeBox.W_le hm hx

variable {j : Shift d b} {h : ℕ} {a : Index d b} {l u M e B : ℝ}
  {V : Submodule ℝ (Space d)}

/-- With no restriction on the draw, the event is independent of the distinguished
index. Only the integrand in the contribution still uses that index. -/
theorem contribution_univ_eq (G : Geometry d b) (ν : Measure (Point d b))
    [IsProbabilityMeasure ν] (r : ℝ) (i : Fin (G.k + 2)) (U : Set (Point d b))
    (m : ℝ) (ψ : Point d b → ℝ) :
    SmallBox.contribution G (ν.map (scale G r)) r i U univ m ψ =
      ∫ x in Shell.event 0 (unscale G r ⁻¹' U) univ m,
        ψ (unscale G r (x.2 i)) ^ 2 ∂law G r ν := by
  rfl

/-- A squared clipped deviation is integrable under the whole joint law. -/
theorem integrable_clip_sq (G : Geometry d b) (ν : Measure (Point d b))
    [IsProbabilityMeasure ν] (r : ℝ) (i : Fin (G.k + 2)) (z : Space d)
    (V : Submodule ℝ (Space d)) (h : ℕ) (he : 0 < e) :
    Integrable (fun x : Sample G => SmallBox.clip z V h e (unscale G r (x.2 i)) ^ 2)
      (law G r ν) := by
  have hc : Continuous (SmallBox.clip (b := b) z V h e) :=
    (deviation_continuous z V (L h)).min continuous_const
  have hu : Continuous (fun x : Sample G => unscale G r (x.2 i)) := by fun_prop
  refine Integrable.of_bound ((hc.comp hu).pow 2).aestronglyMeasurable (e ^ 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_min (deviation_nonneg (L_pos h)) he.le) (min_le_right _ _) 2

/-- On the eighth-box support the supremum bound makes clipping exact, so
the plane estimate applies directly to the clipped deviations. -/
theorem W_le_small (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hr : 0 < r) (hm : 1 ≤ m) (hlo : 32 * m * r ≤ L h) (hhi : L h < 64 * m * r)
    (helig : (eighth G j h a ∩ μ.support).Nonempty)
    (hmin : IsMinimizer G μ (box G j h a) (barycenter μ (box G j h a)) V)
    (hsmall : maxDeviation (barycenter μ (box G j h a)) V (L h)
      (eighth G j h a ∩ μ.support) ≤ e)
    {x : Sample G} (hx : x ∈ Shell.event 0 (unscale G r ⁻¹' quarter G j h a) univ m)
    (hsupp : ∀ i, unscale G r (x.2 i) ∈ μ.support) :
    W G x ≤ Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) *
      ∑ i, SmallBox.clip (barycenter μ (box G j h a)) V h e (unscale G r (x.2 i)) ^ 2 := by
  have hD' : G.belowDiameter μ (L h / 8) :=
    BoxCost.belowDiameter_mono (div_nonneg (L_pos h).le (by norm_num))
      (by linarith [L_le_one h]) hD
  obtain ⟨p, hp, hps⟩ := helig
  have hd := diameterLE_box G j h a
  obtain ⟨h0, hf⟩ := eligible_mass hμ (K_pos d).le (L_pos h) hD' hd hps (ball_subset_box hp)
  have hu : ∀ q ∈ eighth G j h a ∩ μ.support,
      deviation (barycenter μ (box G j h a)) V (L h) q ≤ K d :=
    fun _ hq => deviation_le_of_diameter (measurableSet_box G j h a) hf h0 (L_pos h) hd
      (eighth_subset_box hq.1)
  have hclip (i : Fin (G.k + 2)) :
      SmallBox.clip (barycenter μ (box G j h a)) V h e (unscale G r (x.2 i)) =
        deviation (barycenter μ (box G j h a)) V (L h) (unscale G r (x.2 i)) := by
    have hi : unscale G r (x.2 i) ∈ eighth G j h a ∩ μ.support :=
      ⟨mem_eighth_of_event hr hm hlo hx i, hsupp i⟩
    exact min_eq_left ((deviation_le_maxDeviation hi hu).trans hsmall)
  simp_rw [hclip]
  exact LargeBox.W_le_plane hr hm hx _ V hmin.rank (L_pos h) hhi.le

/-- Small-deviation branch on one eligible box, with a common upper bound
for each of the individual clipped contributions. -/
theorem integral_W_le_small (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hac : ν ≪ μ) (hr : 0 < r) (hm : 1 ≤ m)
    (hlo : 32 * m * r ≤ L h) (hhi : L h < 64 * m * r)
    (helig : (eighth G j h a ∩ μ.support).Nonempty)
    (hmin : IsMinimizer G μ (box G j h a) (barycenter μ (box G j h a)) V)
    (he : 0 < e)
    (hsmall : maxDeviation (barycenter μ (box G j h a)) V (L h)
      (eighth G j h a ∩ μ.support) ≤ e)
    (hW : Integrable (W G) (law G r ν))
    (hB : ∀ i, SmallBox.contribution G (ν.map (scale G r)) r i (quarter G j h a) univ m
      (SmallBox.clip (barycenter μ (box G j h a)) V h e) ≤ B) :
    (∫ x in Shell.event 0 (unscale G r ⁻¹' quarter G j h a) univ m, W G x ∂law G r ν) ≤
      Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) * ((G.k : ℝ) + 2) * B := by
  let A : Set (Sample G) := Shell.event 0 (unscale G r ⁻¹' quarter G j h a) univ m
  let C := Volume.volumeConstant d G.k * m ^ (2 * G.k + 2)
  let z := barycenter μ (box G j h a)
  let f (i : Fin (G.k + 2)) (x : Sample G) := SmallBox.clip z V h e (unscale G r (x.2 i)) ^ 2
  have hA : MeasurableSet A := Shell.measurable_event _
    ((measurableSet_quarter G j h a).preimage (continuous_unscale G r).measurable) .univ m
  have hC : 0 ≤ C := mul_nonneg (Volume.volumeConstant_pos d G.k).le
    (pow_nonneg (zero_le_one.trans hm) _)
  have hi (i : Fin (G.k + 2)) : Integrable (f i) ((law G r ν).restrict A) :=
    (integrable_clip_sq G ν r i z V h he).integrableOn
  have hsum : Integrable (fun x => ∑ i, f i x) ((law G r ν).restrict A) :=
    integrable_finsetSum _ fun i _ => hi i
  have hb (i : Fin (G.k + 2)) : (∫ x in A, f i x ∂law G r ν) ≤ B := by
    simpa only [contribution_univ_eq] using hB i
  calc
    _ ≤ ∫ x in A, C * (∑ i, f i x) ∂law G r ν := by
      refine setIntegral_mono_on_ae hW.integrableOn (hsum.const_mul C) hA ?_
      filter_upwards [ae_unscale_mem_support G hr hac] with x hsupp hx
      exact W_le_small hμ hD hr hm hlo hhi helig hmin hsmall hx hsupp
    _ = C * ∑ i, (∫ x in A, f i x ∂law G r ν) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ C * ∑ _i : Fin (G.k + 2), B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) hC
    _ = _ := by simp [C, mul_assoc]

end Vertical.SmallW
end
end
