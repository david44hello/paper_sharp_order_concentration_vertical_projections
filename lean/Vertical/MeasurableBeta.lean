-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.BoxCost

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.MeasurableBeta

/-! # Joint measurability of vertical Jones numbers

Represent an affine plane by an offset and the orthogonal projection onto its
direction. This parameter space is separable. At a fixed ball the squared
residual integral varies continuously on the ambient space of parameters.
Thus the infimum can be tested on a countable dense family. For each fixed
parameter the moving ball enters the integral via a measurable indicator.
-/

variable {d b : ℕ} (G : Geometry d b) (μ : Measure (Point d b))

/-- The incidence relation for the actual anisotropic balls, including their
dependence on the radius. -/
theorem measurableSet_ball :
    MeasurableSet {z : (Point d b × ℝ) × Point d b | z.2 ∈ G.ball z.1.1 z.1.2} := by
  change MeasurableSet {z : (Point d b × ℝ) × Point d b |
    ‖z.2.1 - z.1.1.1‖ < z.1.2 ∧
    ∀ i, |z.2.2 i - z.1.1.2 i| < z.1.2 ^ G.weight i}
  simp only [ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (measurableSet_lt ?_ ?_)
    (MeasurableSet.iInter fun i => measurableSet_lt ?_ ?_) <;> fun_prop

private theorem measurable_setLIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {s : X → Set Y} {f : X × Y → ℝ≥0∞}
    (hs : MeasurableSet {z : X × Y | z.2 ∈ s z.1}) (hf : Measurable f) :
    Measurable fun x => ∫⁻ y in s x, f (x, y) ∂ν := by
  have he : (fun x => ∫⁻ y in s x, f (x, y) ∂ν) =
      fun x => ∫⁻ y, {z : X × Y | z.2 ∈ s z.1}.indicator f (x, y) ∂ν := by
    funext x
    have hm : MeasurableSet (s x) := measurable_prodMk_left hs
    rw [← lintegral_indicator hm]
    rfl
  rw [he]
  exact (hf.indicator hs).lintegral_prod_right'

/-- Offsets and operators in the full finite-dimensional ambient space. -/
private abbrev Param (d : ℕ) := Space d × (Space d →L[ℝ] Space d)

private def residualSq (w : Param d) (q : Point d b) : ℝ :=
  ‖q.1 - w.1 - w.2 (q.1 - w.1)‖ ^ 2

private theorem continuous_residualSq :
    Continuous (Function.uncurry (residualSq (d := d) (b := b))) := by
  unfold Function.uncurry residualSq
  fun_prop

private theorem continuous_residualSq_right (w : Param d) :
    Continuous (residualSq (b := b) w) := by
  unfold residualSq
  fun_prop

private def residualCost (ν : Measure (Point d b)) (Q : Set (Point d b)) (w : Param d) :
    ℝ≥0∞ := ∫⁻ q in Q, ENNReal.ofReal (residualSq w q) ∂ν

private theorem residualCost_projection (Q : Set (Point d b)) (a : Space d)
    (V : Submodule ℝ (Space d)) :
    residualCost μ Q (a, V.starProjection) = Geometry.planeCost μ Q a V := by
  refine lintegral_congr fun q => ?_
  rw [← V.dist_starProjection_eq_infDist, dist_eq_norm]
  rfl

variable [IsLocallyFiniteMeasure μ]

private theorem continuous_residualCost {Q : Set (Point d b)} (hQ : Bornology.IsBounded Q) :
    Continuous (residualCost μ Q) := by
  have hc := hQ.isCompact_closure
  have he : residualCost μ Q =
      fun w => ENNReal.ofReal (∫ q in Q, residualSq w q ∂μ) := by
    funext w
    have hcont : Continuous (residualSq (b := b) w) :=
      continuous_residualSq_right w
    have hi : IntegrableOn (residualSq w) Q μ :=
      (hcont.continuousOn.integrableOn_compact hc).mono_set subset_closure
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun q => sq_nonneg _)).symm
  have h := continuous_parametric_integral_of_continuous (μ := μ.restrict Q)
    (f := residualSq (d := d) (b := b)) continuous_residualSq hc
  rw [Measure.restrict_restrict hc.measurableSet, inter_eq_self_of_subset_right subset_closure] at h
  rw [he]
  exact ENNReal.continuous_ofReal.comp h

private theorem bounded_ball (p : Point d b) (r : ℝ) : Bornology.IsBounded (G.ball p r) := by
  rcases le_or_gt 0 r with hr | hr
  · exact BoxCost.ball_bounded G p hr
  · have hempty : G.ball p r = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      (not_lt_of_ge (hr.le.trans (norm_nonneg _))) hq.1
    rw [hempty]
    exact Bornology.isBounded_empty

private theorem measurable_residualCost (w : Param d) :
    Measurable fun z : Point d b × ℝ => residualCost μ (G.ball z.1 z.2) w := by
  have hc : Continuous (residualSq (b := b) w) :=
    continuous_residualSq_right w
  exact measurable_setLIntegral μ (s := fun z : Point d b × ℝ => G.ball z.1 z.2)
    (f := fun z => ENNReal.ofReal (residualSq w z.2)) (measurableSet_ball G)
    (hc.measurable.comp measurable_snd).ennreal_ofReal

/-- Only the orthogonal projections of rank `G.k` are used, with arbitrary offsets. -/
private abbrev Planes (G : Geometry d b) :=
  {w : Param d // ∃ V : Submodule ℝ (Space d),
    Module.finrank ℝ V = G.k ∧ w.2 = V.starProjection}

private def normalizedCost (w : Planes G) (z : Point d b × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.2 ^ (-G.dim - 2)) * residualCost μ (G.ball z.1 z.2) w.val

omit [IsLocallyFiniteMeasure μ] in
private theorem betaSq_eq_iInf :
    (fun z : Point d b × ℝ => G.betaSq μ z.1 z.2) = ⨅ w, normalizedCost G μ w := by
  funext z
  rw [iInf_apply, Geometry.betaSq]
  apply le_antisymm
  · refine le_iInf ?_
    rintro ⟨⟨a, T⟩, V, hV, he⟩
    change T = V.starProjection at he
    subst T
    refine iInf_le_of_le a (iInf_le_of_le V (iInf_le_of_le hV ?_))
    simp only [normalizedCost, residualCost_projection, le_refl]
  · refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
    refine iInf_le_of_le (⟨(a, V.starProjection), V, hV, rfl⟩ : Planes G) ?_
    simp only [normalizedCost, residualCost_projection, le_refl]

/-- Joint Borel measurability, including on the positive-radius domain. -/
theorem measurable_betaSq :
    Measurable fun z : Point d b × ℝ => G.betaSq μ z.1 z.2 := by
  rw [betaSq_eq_iInf]
  apply measurable_iInf_of_upperSemicontinuous
  · intro w
    exact (measurable_snd.pow_const (-G.dim - 2)).ennreal_ofReal.mul
      (measurable_residualCost G μ w.val)
  · intro z
    have h : Continuous (fun w : Planes G => residualCost μ (G.ball z.1 z.2) w.val) :=
      (continuous_residualCost μ (bounded_ball G z.1 z.2)).comp continuous_subtypeVal
    exact ((ENNReal.continuous_const_mul
      (ENNReal.ofReal_ne_top (r := z.2 ^ (-G.dim - 2)))).comp h).upperSemicontinuous

/-- The integrand with respect to ordinary Lebesgue measure in the radius. -/
theorem measurable_weighted_betaSq :
    Measurable fun z : Point d b × ℝ => G.betaSq μ z.1 z.2 * ENNReal.ofReal z.2⁻¹ :=
  (measurable_betaSq G μ).mul measurable_snd.inv.ennreal_ofReal

private theorem measurable_setLIntegral_Ioo {X : Type*} [MeasurableSpace X]
    {f : X × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : X × ℝ => ∫⁻ r in Ioo (0 : ℝ) z.2, f (z.1, r) := by
  refine measurable_setLIntegral volume (s := fun z : X × ℝ => Ioo (0 : ℝ) z.2)
    (f := fun t => f (t.1.1, t.2)) ?_ ?_
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  · exact hf.comp (measurable_fst.fst.prodMk measurable_snd)

/-- Joint measurability in the center and the upper limit of the radial integral. -/
theorem measurable_radialIntegral :
    Measurable fun z : Point d b × ℝ => ∫⁻ r in Ioo (0 : ℝ) z.2,
      G.betaSq μ z.1 r * ENNReal.ofReal r⁻¹ :=
  measurable_setLIntegral_Ioo (measurable_weighted_betaSq G μ)

/-- With the upper limit fixed, the inner integral is a measurable function of the point. -/
theorem measurable_radialIntegral_const (R : ℝ) :
    Measurable fun q => ∫⁻ r in Ioo (0 : ℝ) R,
      G.betaSq μ q r * ENNReal.ofReal r⁻¹ :=
  (measurable_radialIntegral G μ).comp (measurable_prodMk_right (y := R))

/-- Joint measurability of the full nested integral as defined in `Geometry`. -/
theorem measurable_squareIntegral :
    Measurable fun z : Point d b × ℝ => G.squareIntegral μ z.1 z.2 := by
  exact measurable_setLIntegral μ (s := fun z : Point d b × ℝ => G.ball z.1 z.2)
    (f := fun t => ∫⁻ r in Ioo (0 : ℝ) t.1.2, G.betaSq μ t.2 r * ENNReal.ofReal r⁻¹)
    (measurableSet_ball G) ((measurable_radialIntegral G μ).comp
      (measurable_snd.prodMk measurable_fst.snd))

/-! ## The usual product measure with radial factor `dr/r` -/

/-- Finiteness on each ball needs only local finiteness of the measure. -/
theorem betaSq_lt_top (p : Point d b) (r : ℝ) : G.betaSq μ p r < ∞ := by
  rw [← BoxCost.boxCost_ball]
  exact (BoxCost.boxCost_le_of_subset_ball (G := G) (p := p) (R := r) (Subset.rfl)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bounded_ball G p r).measure_lt_top))

/-- The measure `dr/r` on the open interval from zero to `R`. -/
def radialMeasure (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).withDensity (fun r => ENNReal.ofReal r⁻¹)

instance (R : ℝ) : SFinite (radialMeasure R) := by
  unfold radialMeasure
  infer_instance

theorem radialIntegral_eq (q : Point d b) (R : ℝ) :
    (∫⁻ r in Ioo (0 : ℝ) R, G.betaSq μ q r * ENNReal.ofReal r⁻¹) =
    ∫⁻ r, G.betaSq μ q r ∂radialMeasure R := by
  have hm : Measurable (G.betaSq μ q) :=
    Measurable.of_uncurry_left (f := G.betaSq μ) (measurable_betaSq G μ)
  have hw : Measurable (fun r : ℝ => ENNReal.ofReal r⁻¹) := by fun_prop
  rw [radialMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hm]
  exact lintegral_congr fun r => mul_comm _ _

/-- Measurability also holds for the real-valued radial integral. -/
theorem measurable_radialIntegral_real :
    Measurable fun z : Point d b × ℝ =>
      ∫ r, (G.betaSq μ z.1 r).toReal ∂radialMeasure z.2 := by
  have he : (fun z : Point d b × ℝ => ∫ r, (G.betaSq μ z.1 r).toReal ∂radialMeasure z.2) =
      fun z => (∫⁻ r in Ioo (0 : ℝ) z.2, G.betaSq μ z.1 r * ENNReal.ofReal r⁻¹).toReal := by
    funext z
    rw [radialIntegral_eq]
    have hm : Measurable (G.betaSq μ z.1) :=
      Measurable.of_uncurry_left (f := G.betaSq μ) (measurable_betaSq G μ)
    exact integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun r => betaSq_lt_top G μ z.1 r)
  rw [he]
  exact (measurable_radialIntegral G μ).ennreal_toReal

/-- Tonelli's identity holds with no square bound or growth hypothesis. -/
theorem squareIntegral_eq_prod (p : Point d b) (R : ℝ) :
    G.squareIntegral μ p R = ∫⁻ z, G.betaSq μ z.1 z.2
      ∂(μ.restrict (G.ball p R)).prod (radialMeasure R) := by
  rw [lintegral_prod _ (measurable_betaSq G μ).aemeasurable]
  exact lintegral_congr fun q => radialIntegral_eq G μ q R

/-- A finite square bound is exactly the usual iterated real integral bound
together with integrability. Keeping integrability in the statement rules out
the zero value assigned to a divergent Bochner integral. -/
theorem squareIntegral_le_iff (p : Point d b) (R : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    G.squareIntegral μ p R ≤ ENNReal.ofReal C ↔
      Integrable (fun z : Point d b × ℝ => (G.betaSq μ z.1 z.2).toReal)
        ((μ.restrict (G.ball p R)).prod (radialMeasure R)) ∧
      (∫ q in G.ball p R, ∫ r, (G.betaSq μ q r).toReal ∂radialMeasure R ∂μ) ≤ C := by
  let ν := (μ.restrict (G.ball p R)).prod (radialMeasure R)
  have hm := (measurable_betaSq G μ).aemeasurable (μ := ν)
  have hf : ∀ᵐ z ∂ν, G.betaSq μ z.1 z.2 < ∞ :=
    Filter.Eventually.of_forall fun z => betaSq_lt_top G μ z.1 z.2
  have hi := integrable_toReal_iff hm (hf.mono fun _ h => h.ne)
  rw [squareIntegral_eq_prod]
  constructor
  · intro h
    have hI := hi.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    refine ⟨hI, ?_⟩
    rw [← integral_prod _ hI, integral_toReal hm hf]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)
  · rintro ⟨hI, h⟩
    rw [← integral_prod _ hI, integral_toReal hm hf] at h
    exact (ENNReal.ofReal_toReal (hi.mp hI)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

/-- The square condition in `Geometry.Admissible`, in the usual real formulation. -/
theorem square_bound_iff {M : ℝ} (hM : 0 ≤ M) :
    (∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      G.squareIntegral μ p R ≤ ENNReal.ofReal (M * R ^ G.dim)) ↔
    (∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      Integrable (fun z : Point d b × ℝ => (G.betaSq μ z.1 z.2).toReal)
        ((μ.restrict (G.ball p R)).prod (radialMeasure R)) ∧
      (∫ q in G.ball p R, ∫ r, (G.betaSq μ q r).toReal ∂radialMeasure R ∂μ) ≤
        M * R ^ G.dim) := by
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun R =>
    forall_congr' fun hR => squareIntegral_le_iff G μ p R
      (mul_nonneg hM (Real.rpow_nonneg hR.le _))

end Vertical.MeasurableBeta
