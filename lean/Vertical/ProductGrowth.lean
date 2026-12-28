-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.ProductGeometry
public import Vertical.Obstruction

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open scoped Classical
namespace Product
variable {d b : ℕ} (G : Geometry d b)

def lower : ℝ := (8:ℝ)⁻¹ ^ alpha G * ((2:ℝ)⁻¹ ^ Fintype.card (Axis G)) *
    ((2 * (d + 2 : ℝ))⁻¹) ^ G.dim

def big : ℝ := (18 * (2:ℝ)^alpha G) * upper G

lemma lower_pos : 0 < lower G := by unfold lower; positivity
lemma big_pos : 0 < big G := by unfold big upper; positivity

lemma upper_growth {N : ℕ} (hN : 2 ≤ N) {p : Point d b}
    (hp : p ∈ (law G N).support) {R : ℝ} (hr : 0 < R) :
    law G N (G.ball p R) ≤ ENNReal.ofReal (big G * R ^ G.dim) := by
  obtain ⟨x, _, rfl⟩ := support_subset G hN hp
  let _ := Stopped.probability hN (alpha G)
  let _ : IsProbabilityMeasure (flat G) := flat_probability G
  let _ : SFinite (flat G) := by unfold flat; infer_instance
  rw [law, Measure.map_apply (embed_continuous G).measurable (G.ball_isOpen _ _).measurableSet]
  refine (measure_mono (preimage_subset G x R)).trans ?_
  rw [rect, base, Measure.prod_prod (ν := flat G) (μ := Stopped.mu (alpha G) N)]
  refine (mul_le_mul' (Stopped.box_upper_all (alpha_ge G) hN hr x.1) (tile_upper G x.2 hr)).trans ?_
  rw [Stopped.growth, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    big, dim_eq, Real.rpow_add hr]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma tile_lower {y : Free G} (hy : y ∈ unit G) {R : ℝ} (hr : 0 < R) (hR : R ≤ 1) :
    ENNReal.ofReal ((2:ℝ)⁻¹ ^ Fintype.card (Axis G) * R ^ exponent G) ≤ flat G (tile G y R) := by
  let w : Free G := fun i => 2⁻¹ * R ^ wt G i
  let z : Free G := fun i => max 0 (y i - w i)
  have hw (i) : 0 < w i ∧ w i < R ^ wt G i ∧ w i ≤ 1 := by
    have h := Real.rpow_pos_of_pos hr (wt G i)
    have h' := Real.rpow_le_one hr.le hR (zero_le_one.trans (weight_ge G i))
    unfold w
    constructor
    · positivity
    constructor <;> linarith
  have hsub : Icc z (z+w) ⊆ tile G y R ∩ unit G := by
    rintro x ⟨hl,hu⟩
    have hz (i) : z i ≤ y i := max_le (hy.1 i) (sub_le_self _ (hw i).1.le)
    have hxi (i) : x i ≤ z i + w i := hu i
    refine ⟨fun i => abs_lt.mpr ?_, fun i => (le_max_left _ _).trans (hl i), fun i => ?_⟩
    · have hxi' : y i - w i ≤ x i := (le_max_right _ _).trans (hl i)
      constructor <;> linarith [(hw i).2.1, hz i, hxi i]
    · have hzi : z i ≤ 1 - w i := max_le (sub_nonneg.mpr (hw i).2.2)
        (sub_le_sub_right (show y i ≤ 1 from hy.2 i) _)
      change x i ≤ 1
      linarith [hxi i]
  have hvol : volume (Icc z (z+w)) = ENNReal.ofReal (2⁻¹ ^ Fintype.card (Axis G) * R ^ exponent G) := by
    have he : volume (Icc z (z+w)) = ENNReal.ofReal (∏ i, w i) := by
      rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hw i).1.le)]
      simp only [Pi.add_apply, add_sub_cancel_left]
    rw [he]
    unfold w
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_sum_of_pos hr]
    rfl
  rw [flat, Measure.restrict_apply (tile_open G _ _).measurableSet, ← hvol]
  exact measure_mono hsub

lemma radius_upper {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hD : G.belowDiameter (law G N) R) :
    R < 2 * (d + 2 : ℝ) := by
  obtain ⟨p,hp,q,hq,h⟩ := hD
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := support_subset G hN hp
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := support_subset G hN hq
  have hdiff {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : |v-u| < 2 := by
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have htwo (a : ℝ) (ha : 1 ≤ a) : 2 ≤ (2:ℝ)^a := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  have h1 := Stopped.support_unit _ _ hx
  have h2 := Stopped.support_unit _ _ hy
  have hyx : y ∈ rect G x 2 :=
    ⟨⟨hdiff h1.1 h2.1, (hdiff h1.2 h2.2).trans_le (htwo _ (alpha_ge G))⟩,
      fun i => (hdiff ⟨hx'.1 i,hx'.2 i⟩ ⟨hy'.1 i,hy'.2 i⟩).trans_le (htwo _ (weight_ge G i))⟩
  obtain ⟨hs,ht⟩ := ball_of_rect G (by norm_num : (0:ℝ) < 2) hyx
  by_contra! hR
  rcases h with h | ⟨i,hi⟩
  · linarith
  · exact (ht i).not_ge ((Real.rpow_le_rpow (by norm_num) (by linarith : (2:ℝ) ≤ R)
      (zero_le_one.trans (G.ge i))).trans hi.le)

lemma lower_growth {N : ℕ} (hN : 2 ≤ N) {p : Point d b}
    (hp : p ∈ (law G N).support) {R : ℝ} (hr : 0 < R) (hD : G.belowDiameter (law G N) R) :
    ENNReal.ofReal (lower G * R ^ G.dim) ≤ law G N (G.ball p R) := by
  obtain ⟨x, ⟨hx,hy⟩, rfl⟩ := support_subset G hN hp
  let _ := Stopped.probability hN (alpha G)
  let _ : IsProbabilityMeasure (flat G) := flat_probability G
  let _ : SFinite (flat G) := by unfold flat; infer_instance
  let r := (2 * (d + 2 : ℝ))⁻¹ * R
  have hpos : 0 < r := by unfold r; positivity
  have hsmall : r ≤ 1 := by
    unfold r
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * (d + 2 : ℝ)), mul_one]
    exact (radius_upper G hN hD).le
  have hs : rect G x r ⊆ embed G ⁻¹' G.ball (embed G x) R := by
    intro y hm
    obtain ⟨hsp,ht⟩ := ball_of_rect G hpos hm
    have hr' : (d + 2 : ℝ)*r < R := by unfold r; field_simp; linarith
    have hle : r ≤ R := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpos.le]
    exact ⟨hsp.trans hr', fun i => (ht i).trans_le
      (Real.rpow_le_rpow hpos.le hle (zero_le_one.trans (G.ge i)))⟩
  rw [law, Measure.map_apply (embed_continuous G).measurable (G.ball_isOpen _ _).measurableSet]
  refine le_trans ?_ (measure_mono (μ := base G N) hs)
  rw [base, rect, Measure.prod_prod (ν := flat G) (μ := Stopped.mu (alpha G) N)]
  refine le_trans ?_ (mul_le_mul' (Stopped.box_lower (alpha_ge G) hN hpos hsmall hx)
    (tile_lower G hy hpos hsmall))
  rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul, Real.mul_rpow (by norm_num) hpos.le]
  have hscl : r ^ alpha G * r ^ exponent G =
      ((2 * (d + 2 : ℝ))⁻¹) ^ G.dim * R ^ G.dim := by
    rw [← Real.rpow_add hpos, ← dim_eq]
    exact Real.mul_rpow (by positivity) hr.le
  apply ENNReal.ofReal_le_ofReal
  unfold lower
  rw [mul_assoc _ _ (R ^ G.dim), ← hscl]
  exact le_of_eq (by ring)

end Product
end Vertical
