-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Normalize
public import Vertical.LpPower
public import Vertical.Dual
public import Vertical.Limit

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

variable {d b : ℕ} {G : Geometry d b} {σ : Measure (Point d b)}
  {l U M C K : ℝ}

/-- A probability density on a finite source of mass at most U has nonnegative
entropy relative to the uniform upper scale K U when K ≥ 1. -/
lemma cost_lower [IsFiniteMeasure σ] {g : Point d b → ℝ}
    (h : Reweight σ g (K * U)) (hm : σ univ ≤ ENNReal.ofReal U)
    (hu : 0 < U) (hk : 1 ≤ K) : 1 ≤ cost σ g (K * U) := by
  have hku : U ≤ K * U := by nlinarith
  have hpos : 0 < K * U := hu.trans_le hku
  have hle : σ.real univ ≤ K * U :=
    (ENNReal.toReal_le_of_le_ofReal hu.le hm).trans hku
  have he : ∀ x, g x - 1 / (K * U) ≤ g x * Real.log (K * U * g x) := by
    intro x
    have hy := Limit.entropy_young (mul_nonneg hpos.le (h.nonneg x)) 0
    rw [Real.exp_zero] at hy
    have heq : K * U * (1 / (K * U)) = 1 := by field_simp
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hy, heq]
  have hineq := integral_mono (h.integrable.sub (integrable_const (1 / (K * U)))) h.finite he
  simp only [Pi.sub_apply] at hineq
  rw [integral_sub h.integrable (integrable_const _), h.mass, integral_const, smul_eq_mul,
      ← mul_div_assoc, mul_one] at hineq
  unfold cost
  exact le_add_of_nonneg_right ((sub_nonneg.mpr ((div_le_one hpos).mpr hle)).trans hineq)

/-- The variational tests may be taken against Lebesgue measure on the unit cube
when the projected probability is carried by it. -/
lemma entropyLE.to_tests {τ : Measure (Target b)} [IsProbabilityMeasure τ]
    (he : entropyLE τ C) (hs : ∀ᵐ y ∂τ, y ∈ cube b) :
    Limit.VariationalBound τ (volume.restrict (cube b)) C := by
  obtain ⟨w, ⟨hw, hw0, heq⟩, hi, hbound⟩ := he
  have ht := hs
  rw [heq, ae_withDensity_iff hw.ennreal_ofReal] at ht
  have hw' : τ = (volume.restrict (cube b)).withDensity (fun y => ENNReal.ofReal (w y)) := by
    rw [← restrict_withDensity cube_measurable, ← heq, Measure.restrict_eq_self_of_ae_mem hs]
  refine Limit.variationalBound_of_density hw hw0 hw' hi.restrict ?_
  rw [← integral_indicator cube_measurable]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hbound
  filter_upwards [ht] with y hy
  by_cases h : y ∈ cube b
  · rw [indicator_of_mem h]
  · have hz := ENNReal.ofReal_eq_zero.mp (not_ne_iff.mp (mt hy h))
    simp [h, le_antisymm hz (hw0 y)]

lemma Geometry.normalized.to_dual (h : G.normalized l U M σ)
    (hk : 1 ≤ K)
    (he : ∀ g, Reweight σ g (K * U) →
        entropyLE ((σ.withDensity (fun x => ENNReal.ofReal (g x))).map Prod.snd)
          (C * (1 + M / l^2) * cost σ g (K * U))) :
    Dual.EntropyBound σ (volume.restrict (cube b)) Prod.snd
      (1 + C * (1 + M / l^2)) (K * U) := by
  let _ := h.finite
  have hu := h.params.1.trans_le h.params.2.1
  apply Dual.EntropyBound.of_map measurable_snd
  rintro g hg h0 ⟨B, hb⟩ hmass hprob hint φ hφ hbound _
  let _ := hprob
  have hi : Integrable g σ := .of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact hb x)
  have hw : Reweight σ g (K * U) := ⟨hg, h0, hi, hmass, hint⟩
  have hs : ∀ᵐ y ∂(σ.withDensity (fun x => ENNReal.ofReal (g x))).map Prod.snd, y ∈ cube b := by
    apply (ae_map_iff (p := fun y => y ∈ cube b) measurable_snd.aemeasurable cube_measurable).mpr
    rw [ae_withDensity_iff hg.ennreal_ofReal]
    exact h.projected.mono fun x hx _ => hx
  let _ : IsProbabilityMeasure ((σ.withDensity (fun x => ENNReal.ofReal (g x))).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hvar := (he g hw).to_tests hs φ hφ hbound
  refine hvar.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans (cost_lower hw h.mass.2 hu hk))

lemma Geometry.normalized.power_of_lp (h : G.normalized l U M σ)
    {ε θ : ℝ} (hε : 0 < ε) (ht : 0 < θ) (hθ : θ ≤ 1 - 1 / (1 + ε)) (hC : 1 ≤ C)
    (hw : lpBound (σ.map Prod.snd) ε (C * U)) :
    powerBound (σ.map Prod.snd) θ (C * U) := by
  have hu := h.params.1.trans_le h.params.2.1
  have hcu : U ≤ C * U := by nlinarith
  intro F hF
  rcases le_total (volume F) 1 with hsmall | hlarge
  · obtain ⟨w, ⟨hm, hp, hd⟩, hn⟩ := hw
    have hfin := hsmall.trans_lt ENNReal.one_lt_top
    have he := LpPower.measure_le_of_density (show 1 < 1 + ε by linarith)
      (hu.le.trans hcu) hm hp hd hn hF hfin
    have hnonneg : 0 ≤ 1 - 1 / (1 + ε) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    rw [ENNReal.ofReal_mul (hu.le.trans hcu),
        ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hnonneg, ofReal_measureReal hfin.ne] at he
    exact he.trans (mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge hsmall hθ) _)
  · rw [Measure.map_apply measurable_snd hF]
    have hbound := ((measure_mono (subset_univ (Prod.snd ⁻¹' F))).trans h.mass.2).trans
      (ENNReal.ofReal_le_ofReal hcu)
    exact hbound.trans (le_mul_of_one_le_right' (ENNReal.one_le_rpow hlarge ht))

lemma gain_arithmetic (hc : 0 < C) {x : ℝ} (hx : 1 ≤ x) :
    (1 + C * x) / (1 + C * x - 1) = 1 + (1/C) / x ∧
      (1/(1+C)) / x ≤ 1 - 1 / (1 + (1/C) / x) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  constructor
  · rw [add_sub_cancel_left]
    field_simp
    ring
  · have he : 1 - 1 / (1 + (1 / C) / x) = 1 / (1 + C * x) := by
      field_simp
      ring
    rw [he]
    field_simp
    linarith

/-- Theorem 1.1 follows from the full entropy estimate of Theorem 1.3. -/
theorem Geometry.Entropy.main (he : G.Entropy) : G.Main := by
  obtain ⟨K, C, hK, hC, he⟩ := he
  have hk := zero_lt_one.trans_le hK
  have hbig : 1 ≤ Real.exp 1 * K :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr zero_le_one) hK
  refine ⟨1/C, 1/(1+C), Real.exp 1 * K, by positivity, by positivity, by positivity, ?_⟩
  intro l U M σ h
  have hu := h.params.1.trans_le h.params.2.1
  have hM := h.params.2.2
  have hx : 1 ≤ 1 + M / l^2 := le_add_of_nonneg_right (by positivity)
  have hL : 1 < 1 + C * (1 + M / l^2) := lt_add_of_pos_right _ (by positivity)
  let _ := h.finite
  obtain ⟨w, hw, hw0, hwμ, hnorm, _⟩ :=
    (h.to_dual hK (he l U M σ h)).density_of_restrict cube_measurable measurable_snd hL
      (mul_pos hk hu)
  obtain ⟨heq, hle⟩ := gain_arithmetic hC hx
  rw [heq, ← mul_assoc] at hnorm
  have hLp : lpBound (σ.map Prod.snd) (1/C/(1 + M/l^2)) (Real.exp 1 * K * U) :=
    ⟨w, ⟨hw, hw0, hwμ⟩, hnorm⟩
  exact ⟨hLp, h.power_of_lp (by positivity) (by positivity) hle hbig hLp⟩

end Vertical
