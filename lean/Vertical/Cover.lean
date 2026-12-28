-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Normalize
public import Vertical.Dilution

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Geometry
variable {d b : ℕ} (G : Geometry d b)

def rescale (R : ℝ) : Target b →ₗ[ℝ] Target b where
  toFun x := fun i => x i / R ^ G.weight i
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [mul_div_assoc]

def pull (p : Point d b) (R : ℝ) (y : Target b) : Target b :=
  p.2 + fun i => y i * R ^ G.weight i

lemma pull_zoom (p q : Point d b) {R : ℝ} (hR : 0 < R) :
    G.pull p R (G.zoom p R q).2 = q.2 := by
  ext i
  simp [pull, zoom, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']

lemma volume_pull (p : Point d b) {R : ℝ} (hR : 0 < R) (F : Set (Target b)) :
    volume (G.pull p R ⁻¹' F) = ENNReal.ofReal |LinearMap.det (G.rescale R)| * volume F := by
  have he : G.pull p R ⁻¹' F = G.rescale R '' ((p.2 + ·) ⁻¹' F) := by
    ext y
    constructor
    · intro hy
      refine ⟨fun i => y i * R ^ G.weight i, hy, ?_⟩
      ext i
      simp [rescale, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hR _).ne']
    · rintro ⟨x, hx, rfl⟩
      change G.pull p R (G.rescale R x) ∈ F
      have h : G.pull p R (G.rescale R x) = p.2 + x := by
        ext i
        simp [pull, rescale, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
      rw [h]
      exact hx
  rw [he, Measure.addHaar_image_linearMap, measure_preimage_add]

lemma zoom_mass (μ : Measure (Point d b)) (p : Point d b) {R : ℝ} (hR : 0 < R)
    {F : Set (Target b)} (hF : MeasurableSet F) :
    μ (Prod.snd ⁻¹' F ∩ G.ball p R) =
      ENNReal.ofReal (R ^ G.dim) * (G.source μ p R).map Prod.snd (G.pull p R ⁻¹' F) := by
  have hm : Measurable (G.pull p R) := by unfold pull; fun_prop
  have hpre : G.zoom p R ⁻¹' (Prod.snd ⁻¹' (G.pull p R ⁻¹' F)) = Prod.snd ⁻¹' F := by
    ext x
    simp only [mem_preimage, G.pull_zoom p x hR]
  have hm' : MeasurableSet (Prod.snd ⁻¹' (G.pull p R ⁻¹' F) : Set (Point d b)) :=
    (hF.preimage hm).preimage measurable_snd
  rw [Measure.map_apply measurable_snd (hF.preimage hm), source, smul_apply, smul_eq_mul,
    Measure.map_apply (G.zoom_measurable p R) hm', hpre, Measure.restrict_apply
      (hF.preimage measurable_snd), ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
      ENNReal.ofReal_ne_top, one_mul]

variable {G} {μ : Measure (Point d b)} {A M θ C R : ℝ}

/-- A uniform estimate on all normalized balls of a compactly supported measure
implies an estimate on its whole projection with a single finite constant. -/
theorem compact_cover (hc : IsCompact μ.support) (hR : 0 < R) (hθ : 0 < θ)
    (hC : 0 < C)
    (hpow : ∀ p ∈ μ.support, powerBound ((G.source μ p R).map Prod.snd) θ C) :
    ∃ K : ℝ, 0 ≤ K ∧ powerBound (μ.map Prod.snd) θ K := by
  classical
  have hcov : μ.support ⊆ ⋃ p : μ.support, G.ball p.val R := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    exact ⟨by simpa using hR, fun i => by simpa using Real.rpow_pos_of_pos hR (G.weight i)⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun p : μ.support => G.ball p.val R)
    (fun p => G.ball_isOpen _ _) hcov
  let D := |LinearMap.det (G.rescale R)|
  let c := R ^ G.dim * (C * D ^ θ)
  have hD : 0 ≤ D := abs_nonneg _
  have hdim := Real.rpow_pos_of_pos hR G.dim
  have hp : 0 ≤ c := by unfold c; positivity
  refine ⟨s.card * c, by positivity, ?_⟩
  intro F hF
  rw [Measure.map_apply measurable_snd hF]
  let Q := fun p : μ.support => Prod.snd ⁻¹' F ∩ G.ball p.val R
  have hsub : (Prod.snd ⁻¹' F : Set (Point d b)) ≤ᵐ[μ] ⋃ p ∈ s, Q p := by
    filter_upwards [μ.support_mem_ae] with x hx hxF
    obtain ⟨p, hp, hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨p, hp, hxF, hx'⟩
  refine (measure_mono_ae hsub).trans ((measure_biUnion_finset_le s Q).trans ?_)
  have each (p : μ.support) : μ (Q p) ≤ ENNReal.ofReal c * volume F ^ θ := by
    have hm : Measurable (G.pull p.val R) := by unfold pull; fun_prop
    rw [show Q p = Prod.snd ⁻¹' F ∩ G.ball p.val R from rfl, G.zoom_mass μ p.val hR hF]
    refine le_trans (mul_le_mul_right (hpow p p.property _ (hF.preimage hm)) _) ?_
    rw [G.volume_pull p.val hR, ENNReal.mul_rpow_of_nonneg _ _ hθ.le]
    unfold c
    rw [ENNReal.ofReal_mul hdim.le, ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_rpow_of_nonneg hD hθ.le]
    simp only [D, mul_assoc]
    exact le_rfl
  refine (Finset.sum_le_sum (fun p _ => each p)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg s.card),
      ENNReal.ofReal_natCast, mul_assoc]

end Geometry
end Vertical
