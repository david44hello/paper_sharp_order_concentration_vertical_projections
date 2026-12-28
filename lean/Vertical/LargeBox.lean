-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.LargeBoxBase
public import Vertical.Volume
public import Vertical.Plane

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Vertical.LargeBox

open Standardize GridGeometry

variable {d b : ℕ} {G : Geometry d b} {r m : ℝ}

/-! ### The geometry of a standardized draw -/

theorem standardDist_unscale (G : Geometry d b) (hr : 0 < r) (p z : E d b) :
    standardDist G r (unscale G r p) (unscale G r z) = dist p z := by
  rw [← dist_scale, scale_unscale G hr, scale_unscale G hr]

theorem W_eq_unscale (G : Geometry d b) (hr : 0 < r) (x : Sample G) :
    W G x = SimplexId.W G.k (fun i j => (unscale G r (x.2 i)).1 j / r) := by
  apply congrArg (SimplexId.W (d := d) G.k)
  funext i j
  rw [← scale_inl G, scale_unscale G hr]

variable {i : Fin (G.k + 2)} {U J : Set (E d b)} {x : Sample G}

/-- The observation is a common center for all the draws. -/
theorem unscale_pair_le (G : Geometry d b) (hr : 0 < r)
    {i : Fin (G.k + 2)} {x : Sample G} (hx : x ∈ Shell.event i U J m)
    (s t : Fin (G.k + 2)) :
    ‖(unscale G r (x.2 s)).1 - (unscale G r (x.2 t)).1‖ ≤ 2 * m * r := by
  apply (div_le_iff₀ hr).mp
  refine (space_div_le_standardDist G hr _ _).trans ?_
  rw [standardDist_unscale G hr, two_mul]
  exact (dist_triangle_right _ _ x.1).trans (add_le_add (hx.2.2.1 s).le (hx.2.2.1 t).le)

/-- The shell bound independent of any plane, using unit scale. -/
theorem W_le (hm : 1 ≤ m) (hx : x ∈ Shell.event i U J m) :
    W G x ≤ Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) := by
  rw [W_eq_unscale G zero_lt_one]
  exact Volume.W_le G (fun t => (unscale G 1 (x.2 t)).1) zero_lt_one hm
    (unscale_pair_le G zero_lt_one hx)

/-- Plane-sensitive shell bound in terms of the original physical points. -/
theorem W_le_plane (hr : 0 < r) (hm : 1 ≤ m) (hx : x ∈ Shell.event i U J m)
    (z : Space d) (V : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V = G.k)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ 64 * m * r) :
    W G x ≤ Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) *
      ∑ t, Plane.deviation z V s (unscale G r (x.2 t)) ^ 2 := by
  rw [W_eq_unscale G hr]
  exact Volume.W_le_plane G (fun t => (unscale G r (x.2 t)).1) z V hV hr hm
    (unscale_pair_le G hr hx) hs hsr

variable {j : Shift d b} {h : ℕ} {a : Index d b}

/-- Every draw lies in the eighth interior when the observation is in the quarter. -/
theorem mem_eighth_of_event (hr : 0 < r) (hm : 1 ≤ m) (hlo : 32 * m * r ≤ L h)
    (hx : x ∈ Shell.event i (unscale G r ⁻¹' quarter G j h a) J m)
    (t : Fin (G.k + 2)) : unscale G r (x.2 t) ∈ eighth G j h a := by
  refine mem_eighth_of_standardDist_lt (z := unscale G r x.1) hx.1 hr hm hlo ?_
  rw [standardDist_unscale G hr]
  exact hx.2.2.1 t

/-! ### Marginals and support -/

variable {μ ν : Measure (Point d b)} [IsProbabilityMeasure ν]

theorem unscale_sample_preserving (G : Geometry d b) (hr : 0 < r)
    (ν : Measure (Point d b)) [IsProbabilityMeasure ν] (i : Fin (G.k + 2)) :
    MeasurePreserving (fun x : Sample G => unscale G r (x.2 i)) (law G r ν) ν := by
  have hu : MeasurePreserving (unscale G r) (ν.map (scale G r)) ν := by
    refine ⟨(continuous_unscale G r).measurable, ?_⟩
    rw [Measure.map_map (continuous_unscale G r).measurable (continuous_scale G r).measurable,
      show unscale G r ∘ scale G r = id from funext (unscale_scale G hr), Measure.map_id]
  exact hu.comp (Shell.sample_preserving (ν.map (scale G r)) (Shell.reference (E d b))
    i Shell.reference_normalized)

theorem ae_unscale_mem_support (G : Geometry d b) (hr : 0 < r) (hac : ν ≪ μ) :
    ∀ᵐ x ∂law G r ν, ∀ t, unscale G r (x.2 t) ∈ μ.support := by
  have hs : ∀ᵐ p ∂ν, p ∈ μ.support := hac.ae_le Measure.support_mem_ae
  exact ae_all_iff.mpr fun t =>
    (unscale_sample_preserving G hr ν t).quasiMeasurePreserving.ae hs

theorem diameterLE_box (G : Geometry d b) (j : Shift d b) (h : ℕ) (a : Index d b) :
    BoxCost.DiameterLE G (box G j h a) (K d * L h) := by
  intro p hp q hq
  have hqp := box_subset_ball hp hq
  exact ⟨hqp.1.le, fun t => (hqp.2 t).le⟩

/-! ### Large maximum deviation -/

open Plane BoxCost

variable {l u M c₁ T : ℝ} {V : Submodule ℝ (Space d)}

/-- On an eligible grid box, the weighted pointwise estimate absorbs the two
powers of the maximum deviation before the event probability is used. -/
theorem exp_mul_W_le_large (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hr : 0 < r) (hm : 1 ≤ m) (hlo : 32 * m * r ≤ L h) (hhi : L h < 64 * m * r)
    (helig : (eighth G j h a ∩ μ.support).Nonempty)
    (hmin : IsMinimizer G μ (box G j h a) (barycenter μ (box G j h a)) V)
    (hrate : c₁ * G.dim ≤ (1 / 64) / 2)
    (hlarge : Real.exp (-c₁ * m ^ 2) ≤ maxDeviation (barycenter μ (box G j h a)) V
      (L h) (eighth G j h a ∩ μ.support))
    (hx : x ∈ Shell.event i (unscale G r ⁻¹' quarter G j h a) J m)
    (hsupp : ∀ t, unscale G r (x.2 t) ∈ μ.support) :
    Real.exp (-(1 / 64) * m ^ 2) * W G x ≤
      Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) *
        (((G.k : ℝ) + 2) * ((lowerConstant G (K d))⁻¹ *
          Real.exp (-(1 / 64) * m ^ 2 / 2) * (boxCostReal G μ (box G j h a) (L h) / l))) := by
  have hD' : G.belowDiameter μ (L h / 8) :=
    belowDiameter_mono (div_nonneg (L_pos h).le (by norm_num)) (by linarith [L_le_one h]) hD
  have hs := hmin.large_error_samples hμ (measurableSet_box G j h a)
    (K_pos d).le (L_pos h) hD' (diameterLE_box G j h a) helig
    (fun _ hp => ball_subset_box hp.1) hrate hlarge
    (fun t => unscale G r (x.2 t))
    (fun t => ⟨mem_eighth_of_event hr hm hlo hx t, hsupp t⟩)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at hs
  have hw := W_le_plane hr hm hx (barycenter μ (box G j h a)) V hmin.rank (L_pos h) hhi.le
  refine (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg (Volume.volumeConstant_pos _ _).le
    (pow_nonneg (zero_le_one.trans hm) _))

/-- Cancel the positive weight shared by a pointwise bound and a probability bound. -/
private theorem setIntegral_le_of_weight {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsFiniteMeasure ρ] {A : Set X} {f : X → ℝ} {w C q : ℝ}
    (hA : MeasurableSet A) (hf : Integrable f ρ) (hw : 0 < w) (hC : 0 ≤ C)
    (htail : ρ.real A ≤ T * w * q) (hb : ∀ᵐ x ∂ρ, x ∈ A → w * f x ≤ C) :
    (∫ x in A, f x ∂ρ) ≤ T * q * C := by
  apply le_of_mul_le_mul_left _ hw
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ _ in A, C ∂ρ := setIntegral_mono_on_ae (hf.const_mul w).integrableOn
      (integrable_const C).integrableOn hA hb
    _ = ρ.real A * C := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ T * w * q * C := mul_le_mul_of_nonneg_right htail hC
    _ = _ := by ring

/-- Large-deviation branch of Section 4 for the actual box and its quarter.
The tail estimate (4.3) is used once, with the same weight as in
`exp_mul_W_le_large`. -/
theorem integral_W_le_large (hμ : G.Admissible μ l u M) (hD : G.belowDiameter μ 1)
    (hac : ν ≪ μ) (hr : 0 < r) (hm : 1 ≤ m)
    (hlo : 32 * m * r ≤ L h) (hhi : L h < 64 * m * r)
    (helig : (eighth G j h a ∩ μ.support).Nonempty)
    (hmin : IsMinimizer G μ (box G j h a) (barycenter μ (box G j h a)) V)
    (hrate : c₁ * G.dim ≤ (1 / 64) / 2)
    (hlarge : Real.exp (-c₁ * m ^ 2) ≤ maxDeviation (barycenter μ (box G j h a)) V
      (L h) (eighth G j h a ∩ μ.support))
    (htail : (law G r ν).real
      (Shell.event 0 (unscale G r ⁻¹' quarter G j h a) univ m) ≤
      T * Real.exp (-(1 / 64) * m ^ 2) * ν.real (box G j h a))
    (hW : Integrable (W G) (law G r ν)) :
    (∫ x in Shell.event 0 (unscale G r ⁻¹' quarter G j h a) univ m, W G x ∂law G r ν) ≤
      Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) * ((G.k : ℝ) + 2) *
        (lowerConstant G (K d))⁻¹ * T * Real.exp (-(1 / 64) * m ^ 2 / 2) *
        (ν.real (box G j h a) * boxCostReal G μ (box G j h a) (L h) / l) := by
  let C := Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) *
    (((G.k : ℝ) + 2) * ((lowerConstant G (K d))⁻¹ *
      Real.exp (-(1 / 64) * m ^ 2 / 2) * (boxCostReal G μ (box G j h a) (L h) / l)))
  have hC : 0 ≤ C := by
    have hl := hμ.lowerPos
    have hm' := zero_le_one.trans hm
    have hv := Volume.volumeConstant_pos d G.k
    have hc := lowerConstant_pos G (K_pos d).le
    have hb : 0 ≤ boxCostReal G μ (box G j h a) (L h) := boxCostReal_nonneg
    unfold C
    positivity
  have hU := (measurableSet_quarter G j h a).preimage (continuous_unscale G r).measurable
  have hA := Shell.measurable_event (0 : Fin (G.k + 2)) hU .univ m
  refine (setIntegral_le_of_weight hA hW (Real.exp_pos _) hC htail ?_).trans ?_
  · filter_upwards [ae_unscale_mem_support G hr hac] with x hsupp hx
    exact exp_mul_W_le_large hμ hD hr hm hlo hhi helig hmin hrate hlarge hx hsupp
  · unfold C
    exact le_of_eq (by ring)

end Vertical.LargeBox
end
end
