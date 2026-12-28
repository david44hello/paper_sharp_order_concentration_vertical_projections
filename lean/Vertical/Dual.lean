-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Vertical.Dual

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Variational entropy inequality for bounded probability reweightings and bounded measurable tests.
The application uses a finite source measure restricted to a ball. -/
def EntropyBound (μ : Measure X) (σ : Measure Y) (π : X → Y) (L K : ℝ) : Prop :=
  ∀ g : X → ℝ, Measurable g → 0 ≤ g → (∃ B : ℝ, ∀ x, g x ≤ B) →
    (∫ x, g x ∂μ) = 1 →
    ∀ φ : Y → ℝ, Measurable φ → (∃ B : ℝ, ∀ y, |φ y| ≤ B) →
      (∫ x, g x * φ (π x) ∂μ) ≤
        L * (1 + ∫ x, g x * Real.log (K * g x) ∂μ) +
          Real.log (∫ y, Real.exp (φ y) ∂σ)

/-- The dual inequality on bounded nonnegative tests. -/
def TestBound (ρ σ : Measure Y) (L K : ℝ) : Prop :=
  ∀ f : Y → ℝ, Measurable f → 0 ≤ f → (∃ B : ℝ, ∀ y, f y ≤ B) →
    (∫ y, f y ∂ρ) ≤ K * (∫ y, f y ^ L ∂σ) ^ (1 / L)

variable {μ : Measure X} {ρ σ : Measure Y} {π : X → Y} {L K : ℝ}

private lemma integrable_bounded [IsFiniteMeasure ρ] {f : Y → ℝ}
    (hf : Measurable f) (hf0 : 0 ≤ f) {B : ℝ} (hb : ∀ y, f y ≤ B) :
    Integrable f ρ := by
  refine Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
  exact hb y

section Duality

variable [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

/-- Indicators of measurable null sets suffice for absolute continuity. -/
theorem TestBound.absolutelyContinuous (h : TestBound ρ σ L K) (hL : 0 < L) : ρ ≪ σ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  let f : Y → ℝ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  have hf0 : 0 ≤ f := by
    intro y
    by_cases hy : y ∈ s <;> simp [f, hy]
  have hb : ∀ y, f y ≤ 1 := by
    intro y
    by_cases hy : y ∈ s <;> simp [f, hy]
  have heq : (fun y => f y ^ L) = f := by
    funext y
    by_cases hy : y ∈ s <;> simp [f, hy, Real.zero_rpow hL.ne']
  have hi := h f hf hf0 ⟨1, hb⟩
  rw [heq] at hi
  unfold f at hi
  rw [integral_indicator_one hs, integral_indicator_one hs,
    (measureReal_eq_zero_iff (measure_ne_top σ s)).2 hs0,
    Real.zero_rpow (one_div_pos.mpr hL).ne', mul_zero] at hi
  exact (measureReal_eq_zero_iff (measure_ne_top ρ s)).1 (le_antisymm hi measureReal_nonneg)

private lemma cancel_moment {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (hK : 0 ≤ K)
    (hexp : p⁻¹ + 1 / L = 1) (h : A ≤ K * A ^ (1 / L)) : A ^ p⁻¹ ≤ K := by
  rcases hA.eq_or_lt with rfl | ha
  · rwa [Real.zero_rpow (inv_pos.mpr hp).ne']
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha (1 / L))
  rwa [← Real.rpow_add ha, hexp, Real.rpow_one]

/-- Test against the power of a bounded minorant of the real RN derivative.
All products here are integrable before any moments of the derivative are known. -/
private lemma norm_minorant (h : TestBound ρ σ L K) (hac : ρ ≪ σ)
    (hL : 1 < L) (hK : 0 ≤ K) {u : Y → ℝ} (hu : Measurable u) (hu0 : 0 ≤ u)
    {B : ℝ} (hub : ∀ y, u y ≤ B) (huw : ∀ y, u y ≤ (ρ.rnDeriv σ y).toReal) :
    eLpNorm u (ENNReal.ofReal (L / (L - 1))) σ ≤ ENNReal.ofReal K := by
  let p := L / (L - 1)
  have hL0 : 0 < L := by linarith
  have hd : 0 < L - 1 := by linarith
  have hp1 : 1 < p := (one_lt_div hd).2 (by linarith)
  have hp : 0 < p := by linarith
  have hq : 0 ≤ p - 1 := by linarith
  have hmul : (p - 1) * L = p := by
    dsimp [p]
    field_simp
    ring
  have hexp : p⁻¹ + 1 / L = 1 := by
    dsimp [p]
    field_simp
    ring
  let f : Y → ℝ := fun y => u y ^ (p - 1)
  have hf : Measurable f := hu.pow_const _
  have hf0 : 0 ≤ f := fun y => Real.rpow_nonneg (hu0 y) _
  have hfb : ∀ y, f y ≤ B ^ (p - 1) :=
    fun y => Real.rpow_le_rpow (hu0 y) (hub y) hq
  have hfi : Integrable f ρ := integrable_bounded hf hf0 hfb
  have hui : Integrable (fun y => u y ^ p) σ :=
    integrable_bounded (hu.pow_const p) (fun y => Real.rpow_nonneg (hu0 y) _)
      (fun y => Real.rpow_le_rpow (hu0 y) (hub y) hp.le)
  have hpow : (fun y => f y ^ L) = (fun y => u y ^ p) := by
    funext y
    rw [show f y = u y ^ (p - 1) from rfl, ← Real.rpow_mul (hu0 y), hmul]
  have hmoment : (∫ y, u y ^ p ∂σ) ≤ K * (∫ y, u y ^ p ∂σ) ^ (1 / L) := by
    calc
      _ ≤ ∫ y, (ρ.rnDeriv σ y).toReal * f y ∂σ := by
        refine integral_mono hui ((integrable_toReal_rnDeriv_mul_iff hac).2 hfi) ?_
        intro y
        change u y ^ p ≤ (ρ.rnDeriv σ y).toReal * f y
        calc
          u y ^ p = u y * f y := by
            have he := Real.rpow_add_of_nonneg (hu0 y) (show (0 : ℝ) ≤ 1 by norm_num) hq
            rw [show (1 : ℝ) + (p - 1) = p by ring, Real.rpow_one] at he
            exact he
          _ ≤ _ := mul_le_mul_of_nonneg_right (huw y) (hf0 y)
      _ = ∫ y, f y ∂ρ := integral_toReal_rnDeriv_mul hac
      _ ≤ _ := by simpa only [hpow] using h f hf hf0 ⟨_, hfb⟩
  have hum : MemLp u (ENNReal.ofReal p) σ :=
    memLp_of_bounded (ae_of_all _ fun y => ⟨hu0 y, hub y⟩) hu.aestronglyMeasurable _
  rw [hum.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hu0 _)]
  exact ENNReal.ofReal_le_ofReal (cancel_moment
    (integral_nonneg fun y => Real.rpow_nonneg (hu0 y) _) hp hK hexp hmoment)

/-- Fatou's lemma applied to bounded truncations of the derivative. -/
theorem TestBound.norm_rnDeriv (h : TestBound ρ σ L K) (hL : 1 < L) (hK : 0 ≤ K) :
    eLpNorm (fun y => (ρ.rnDeriv σ y).toReal) (ENNReal.ofReal (L / (L - 1))) σ ≤
      ENNReal.ofReal K := by
  have hac := h.absolutelyContinuous (by linarith)
  let w : Y → ℝ := fun y => (ρ.rnDeriv σ y).toReal
  let u : ℕ → Y → ℝ := fun n y => min (w y) (n : ℝ)
  have hw : Measurable w := (Measure.measurable_rnDeriv ρ σ).ennreal_toReal
  have hu (n : ℕ) : Measurable (u n) := hw.min measurable_const
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := u) (g := w)
    (Eventually.of_forall fun n => ?_) (fun n => (hu n).aestronglyMeasurable)
    hw.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  · exact norm_minorant h hac hL hK (hu n)
      (fun y => le_min ENNReal.toReal_nonneg (Nat.cast_nonneg n))
      (fun y => min_le_right _ (n : ℝ)) (fun y => min_le_left _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (w y))]
      with n hn using (min_eq_left hn).symm

/-- Duality for finite measures, including the precise density identity. -/
theorem TestBound.density (h : TestBound ρ σ L K) (hL : 1 < L) (hK : 0 ≤ K) :
    ∃ w : Y → ℝ, Measurable w ∧ 0 ≤ w ∧
      ρ = σ.withDensity (fun y => ENNReal.ofReal (w y)) ∧
      eLpNorm w (ENNReal.ofReal (L / (L - 1))) σ ≤ ENNReal.ofReal K := by
  have hac := h.absolutelyContinuous (by linarith)
  refine ⟨fun y => (ρ.rnDeriv σ y).toReal, (Measure.measurable_rnDeriv ρ σ).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, h.norm_rnDeriv hL hK⟩
  refine (Measure.withDensity_rnDeriv_eq ρ σ hac).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_lt_top ρ σ] with y hy using (ENNReal.ofReal_toReal hy.ne).symm

end Duality

section Tilt

variable [IsFiniteMeasure μ] [IsFiniteMeasure σ]

omit [IsFiniteMeasure σ] in
/-- Bounded nonnegative reweightings have finite entropy, including at zeros of g. -/
theorem integrable_entropy (K : ℝ) {g : X → ℝ} (hg : Measurable g) (hg0 : 0 ≤ g)
    (hb : ∃ B : ℝ, ∀ x, g x ≤ B) :
    Integrable (fun x => g x * Real.log (K * g x)) μ := by
  obtain ⟨B, hb⟩ := hb
  have hc : Continuous (fun t : ℝ => t * Real.log (K * t)) := by
    by_cases hK : K = 0
    · simp [hK, continuous_const]
    have he : (fun t : ℝ => t * Real.log (K * t)) =
        (fun t : ℝ => (K * t * Real.log (K * t)) / K) := by
      funext t
      rw [mul_assoc, mul_div_cancel_left₀ _ hK]
    rw [he]
    exact (Real.continuous_mul_log.comp (continuous_const.mul continuous_id')).div_const K
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := B)).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (hc.measurable.comp hg).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (g x) ⟨hg0 x, hb x⟩)

/-- Convert the variational inequality for the projected probability measure
into the source integral form. The probability and integrability side conditions
are supplied here. -/
theorem EntropyBound.of_map (hπ : Measurable π)
    (h : ∀ g : X → ℝ, Measurable g → 0 ≤ g → (∃ B : ℝ, ∀ x, g x ≤ B) →
      (∫ x, g x ∂μ) = 1 →
      IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) →
      Integrable (fun x => g x * Real.log (K * g x)) μ →
      ∀ φ : Y → ℝ, Measurable φ → (∃ B : ℝ, ∀ y, |φ y| ≤ B) →
      Integrable (fun y => Real.exp (φ y)) σ →
      (∫ y, φ y ∂(μ.withDensity fun x => ENNReal.ofReal (g x)).map π) ≤
        L * (1 + ∫ x, g x * Real.log (K * g x) ∂μ) +
          Real.log (∫ y, Real.exp (φ y) ∂σ)) :
    EntropyBound μ σ π L K := by
  rintro g hg hg0 ⟨B, hB⟩ hg1 φ hφ ⟨D, hD⟩
  have hp : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_bounded hg hg0 hB) (ae_of_all _ hg0),
      hg1, ENNReal.ofReal_one]
  have hi : Integrable (fun y => Real.exp (φ y)) σ :=
    integrable_bounded hφ.exp (fun _ => (Real.exp_pos _).le) (B := Real.exp D)
      (fun y => Real.exp_le_exp.mpr ((le_abs_self _).trans (hD y)))
  have hvar := h g hg hg0 ⟨B, hB⟩ hg1 hp (integrable_entropy K hg hg0 ⟨B, hB⟩)
    φ hφ ⟨D, hD⟩ hi
  rw [integral_map hπ.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hvar
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)] using hvar

omit [IsFiniteMeasure σ] in
/-- A nonzero source forces the reference measure to be nonzero. This also
deals with the convention that the real logarithm at zero is zero. -/
theorem EntropyBound.target_ne_zero (h : EntropyBound μ σ π L K) (hμ : μ ≠ 0) :
    σ ≠ 0 := by
  let : NeZero μ := ⟨hμ⟩
  let g : X → ℝ := fun _ => (μ.real Set.univ)⁻¹
  have hg : (∫ x, g x ∂μ) = 1 := by
    rw [show g = (fun _ => (μ.real Set.univ)⁻¹) from rfl, integral_const,
      smul_eq_mul, mul_inv_cancel₀ measureReal_univ_ne_zero]
  let c := L * (1 + ∫ x, g x * Real.log (K * g x) ∂μ)
  have hi := h g measurable_const (fun _ => inv_nonneg.mpr measureReal_nonneg)
    ⟨_, fun _ => le_rfl⟩ hg (fun _ => c + 1) measurable_const ⟨_, fun _ => le_rfl⟩
  intro hs
  rw [integral_mul_const, hg, one_mul, hs, integral_zero_measure, Real.log_zero, add_zero] at hi
  exact (lt_add_one c).not_ge hi

private lemma integrable_exp_div (hπ : Measurable π) (hL : 0 < L)
    {φ : Y → ℝ} (hφ : Measurable φ) {B : ℝ} (hb : ∀ y, |φ y| ≤ B) :
    Integrable (fun x => Real.exp (φ (π x) / L)) μ :=
  integrable_bounded ((hφ.comp hπ).div_const L).exp (fun _ => (Real.exp_pos _).le)
    (B := Real.exp (B / L)) (fun x =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_trans (le_abs_self _) (hb (π x))) hL.le))

/-- Exponential tilt by a bounded measurable test on the target. -/
theorem EntropyBound.exp_tilt (h : EntropyBound μ σ π L K)
    (hπ : Measurable π) (hL : 0 < L) (hK : 0 < K)
    {φ : Y → ℝ} (hφ : Measurable φ) (hb : ∃ B : ℝ, ∀ y, |φ y| ≤ B) :
    (∫ x, Real.exp (φ (π x) / L) ∂μ) ≤
      Real.exp 1 * K * (∫ y, Real.exp (φ y) ∂σ) ^ (1 / L) := by
  by_cases hμ : μ = 0
  · rw [hμ, integral_zero_measure]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hK.le)
      (Real.rpow_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) _)
  let : NeZero μ := ⟨hμ⟩
  let : NeZero σ := ⟨h.target_ne_zero hμ⟩
  obtain ⟨B, hb⟩ := hb
  let Z := ∫ x, Real.exp (φ (π x) / L) ∂μ
  let T := ∫ y, Real.exp (φ y) ∂σ
  have hz : 0 < Z := integral_exp_pos (integrable_exp_div hπ hL hφ hb)
  have ht : 0 < T := integral_exp_pos (integrable_bounded hφ.exp
    (fun _ => (Real.exp_pos _).le) (B := Real.exp B)
    (fun y => Real.exp_le_exp.mpr ((le_abs_self _).trans (hb y))))
  let g : X → ℝ := fun x => Real.exp (φ (π x) / L) / Z
  have hg : Measurable g := ((hφ.comp hπ).div_const L).exp.div_const Z
  have hg0 : 0 ≤ g := fun _ => div_nonneg (Real.exp_pos _).le hz.le
  have hgb : ∀ x, g x ≤ Real.exp (B / L) / Z := fun x =>
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (hb (π x))) hL.le)) hz.le
  have hg1 : (∫ x, g x ∂μ) = 1 := by
    unfold g
    rw [integral_div]
    exact div_self hz.ne'
  have hgi : Integrable g μ := integrable_bounded hg hg0 hgb
  have hgiφ : Integrable (fun x => g x * φ (π x)) μ :=
    hgi.mul_bdd (hφ.comp hπ).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb (π x))
  have hlog : (∫ x, g x * Real.log (K * g x) ∂μ) =
      Real.log K - Real.log Z + (∫ x, g x * φ (π x) ∂μ) / L := by
    have he : (fun x => g x * Real.log (K * g x)) =
        (fun x => g x * (Real.log K - Real.log Z) + g x * φ (π x) / L) := by
      funext x
      have he' : Real.log (K * g x) = Real.log K + (φ (π x) / L - Real.log Z) := by
        unfold g
        rw [Real.log_mul hK.ne' (div_pos (Real.exp_pos _) hz).ne',
          Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]
      rw [he']
      ring
    rw [he, integral_add (hgi.mul_const _) (hgiφ.div_const L),
      integral_mul_const, hg1, one_mul, integral_div]
  have hi := h g hg hg0 ⟨_, hgb⟩ hg1 φ hφ ⟨B, hb⟩
  rw [hlog, mul_add L, mul_add L, mul_div_cancel₀ _ hL.ne'] at hi
  have hzt : Real.log Z ≤ 1 + Real.log K + Real.log T * (1 / L) := by
    rw [mul_one_div, ← sub_le_iff_le_add']
    apply (le_div_iff₀ hL).2
    unfold T
    linarith
  change Z ≤ Real.exp 1 * K * T ^ (1 / L)
  rw [Real.rpow_def_of_pos ht, ← Real.exp_log hK, ← Real.exp_add, ← Real.exp_add]
  exact (Real.log_le_iff_le_exp hz).mp hzt

/-- Regularize the power of the test, so the entire approximation error is
the integral of a constant. No lower bound on the test is needed. -/
private lemma regularized_test (h : EntropyBound μ σ π L K)
    (hπ : Measurable π) (hL : 0 < L) (hK : 0 < K)
    {f : Y → ℝ} (hf : Measurable f) (hf0 : 0 ≤ f) {B : ℝ} (hb : ∀ y, f y ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, f (π x) ∂μ) ≤
      Real.exp 1 * K * ((∫ y, f y ^ L ∂σ) + σ.real Set.univ * δ) ^ (1 / L) := by
  let φ := fun y => Real.log (f y ^ L + δ)
  have hφ : Measurable φ := ((hf.pow_const L).add_const δ).log
  have hpos (y : Y) : 0 < f y ^ L + δ :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (hf0 y) _) hδ
  have hφb : ∀ y, |φ y| ≤ max (-Real.log δ) (Real.log (B ^ L + δ)) := by
    intro y
    apply abs_le.mpr
    constructor
    · exact (neg_le.mp (le_max_left _ _)).trans
        (Real.log_le_log hδ (le_add_of_nonneg_left (Real.rpow_nonneg (hf0 y) _)))
    · exact (Real.log_le_log (hpos y)
        (add_le_add_left (Real.rpow_le_rpow (hf0 y) (hb y) hL.le) δ)).trans (le_max_right _ _)
  have hcomp (y : Y) : f y ≤ Real.exp (φ y / L) := by
    calc
      f y = (f y ^ L) ^ L⁻¹ := (Real.rpow_rpow_inv (hf0 y) hL.ne').symm
      _ ≤ (f y ^ L + δ) ^ L⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hf0 y) _)
          (le_add_of_nonneg_right hδ.le) (inv_nonneg.mpr hL.le)
      _ = _ := by rw [Real.rpow_def_of_pos (hpos y), div_eq_mul_inv]
  have hfi : Integrable (fun y => f y ^ L) σ :=
    integrable_bounded (hf.pow_const L) (fun y => Real.rpow_nonneg (hf0 y) _)
      (fun y => Real.rpow_le_rpow (hf0 y) (hb y) hL.le)
  have he : (∫ y, Real.exp (φ y) ∂σ) = (∫ y, f y ^ L ∂σ) + σ.real Set.univ * δ := by
    simp_rw [φ, Real.exp_log (hpos _)]
    rw [integral_add hfi (integrable_const δ), integral_const, smul_eq_mul]
  rw [← he]
  refine le_trans ?_ (h.exp_tilt hπ hL hK hφ ⟨_, hφb⟩)
  exact integral_mono (integrable_bounded (hf.comp hπ) (fun x => hf0 (π x)) (fun x => hb (π x)))
    (integrable_exp_div hπ hL hφ hφb) (fun x => hcomp (π x))

/-- The exponential tilt estimate extended to all bounded nonnegative tests. -/
theorem EntropyBound.integral_le (h : EntropyBound μ σ π L K)
    (hπ : Measurable π) (hL : 0 < L) (hK : 0 < K)
    {f : Y → ℝ} (hf : Measurable f) (hf0 : 0 ≤ f) (hb : ∃ B : ℝ, ∀ y, f y ≤ B) :
    (∫ x, f (π x) ∂μ) ≤ Real.exp 1 * K * (∫ y, f y ^ L ∂σ) ^ (1 / L) := by
  obtain ⟨B, hb⟩ := hb
  let A := ∫ y, f y ^ L ∂σ
  have hlim : Tendsto (fun δ : ℝ => A + σ.real Set.univ * δ) (𝓝[>] 0) (𝓝 A) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.const_mul (σ.real Set.univ)).const_add A
  apply ge_of_tendsto ((hlim.rpow_const (.inr (one_div_pos.mpr hL).le)).const_mul (Real.exp 1 * K))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact regularized_test h hπ hL hK hf hf0 hb hδ

/-- The pushforward acts boundedly on the test space. -/
theorem EntropyBound.testBound (h : EntropyBound μ σ π L K)
    (hπ : Measurable π) (hL : 0 < L) (hK : 0 < K) :
    TestBound (μ.map π) σ L (Real.exp 1 * K) := by
  intro f hf hf0 hb
  rw [integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  exact h.integral_le hπ hL hK hf hf0 hb

/-- Full strong density bound at the conjugate exponent, for finite source and target. -/
theorem EntropyBound.density (h : EntropyBound μ σ π L K)
    (hπ : Measurable π) (hL : 1 < L) (hK : 0 < K) :
    ∃ w : Y → ℝ, Measurable w ∧ 0 ≤ w ∧
      μ.map π = σ.withDensity (fun y => ENNReal.ofReal (w y)) ∧
      eLpNorm w (ENNReal.ofReal (L / (L - 1))) σ ≤ ENNReal.ofReal (Real.exp 1 * K) :=
  (h.testBound hπ (by linarith) hK).density hL (mul_pos (Real.exp_pos _) hK).le

end Tilt

/-- For a finite restriction of an ambient measure, extend the density by zero
and retain the same norm on the whole target. -/
theorem EntropyBound.density_of_restrict [IsFiniteMeasure μ] {s : Set Y}
    [IsFiniteMeasure (σ.restrict s)] (h : EntropyBound μ (σ.restrict s) π L K)
    (hs : MeasurableSet s) (hπ : Measurable π) (hL : 1 < L) (hK : 0 < K) :
    ∃ w : Y → ℝ, Measurable w ∧ 0 ≤ w ∧
      μ.map π = σ.withDensity (fun y => ENNReal.ofReal (w y)) ∧
      eLpNorm w (ENNReal.ofReal (L / (L - 1))) σ ≤ ENNReal.ofReal (Real.exp 1 * K) ∧
      (∀ y ∉ s, w y = 0) := by
  obtain ⟨w, hw, hw0, he, hn⟩ := h.density hπ hL hK
  refine ⟨s.indicator w, hw.indicator hs, ?_, ?_, ?_, fun y hy => Set.indicator_of_notMem hy _⟩
  · intro y
    by_cases hy : y ∈ s
    · simpa [hy] using hw0 y
    · simp [hy]
  · have hd : (fun y => ENNReal.ofReal (s.indicator w y)) =
        s.indicator (fun y => ENNReal.ofReal (w y)) := by
      funext y
      by_cases hy : y ∈ s <;> simp [hy]
    rw [hd, withDensity_indicator hs, he]
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

end Vertical.Dual
