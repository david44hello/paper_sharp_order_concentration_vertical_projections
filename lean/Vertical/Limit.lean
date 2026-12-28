-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Vertical.Limit

/-!
# Entropy relative to a finite reference measure

The variational bound uses the reference measure as given, with no division
by its mass. The density is real-valued, with the convention `0 * log 0 = 0`.
-/

variable {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {C : ℝ}

/-- The log-partition inequality for all bounded measurable real tests. -/
def VariationalBound (μ σ : Measure X) (C : ℝ) : Prop :=
  ∀ φ : X → ℝ, Measurable φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    (∫ x, φ x ∂μ) ≤ C + Real.log (∫ x, Real.exp (φ x) ∂σ)

/-- A probability density with finite entropy at most `C` relative to `σ`. -/
def HasEntropyLE (μ σ : Measure X) (C : ℝ) : Prop :=
  ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x) ∧
    μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
    Integrable w σ ∧ (∫ x, w x ∂σ) = 1 ∧
    Integrable (fun x ↦ w x * Real.log (w x)) σ ∧
    (∫ x, w x * Real.log (w x) ∂σ) ≤ C

private lemma test_integrable [IsFiniteMeasure μ] {φ : X → ℝ} (hm : Measurable φ)
    {M : ℝ} (hb : ∀ x, |φ x| ≤ M) : Integrable φ μ :=
  .of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hb x)

private lemma exp_test_integrable [IsFiniteMeasure σ] {φ : X → ℝ} (hm : Measurable φ)
    {M : ℝ} (hb : ∀ x, |φ x| ≤ M) : Integrable (fun x ↦ Real.exp (φ x)) σ :=
  .of_bound hm.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x)))

private lemma density_integral {w g : X → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) (hg : Integrable g μ) :
    Integrable (fun x ↦ w x * g x) σ ∧ (∫ x, w x * g x ∂σ) = ∫ x, g x ∂μ := by
  have hfin : ∀ᵐ x ∂σ, ENNReal.ofReal (w x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hμ] at hg ⊢
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hfin] at hg
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul] at hg ⊢
  exact ⟨hg, trivial⟩

/-- Young's inequality for the exponential, including zero density. -/
theorem entropy_young {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    r * t ≤ r * Real.log r + Real.exp t - r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simpa using (Real.exp_pos t).le
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - Real.log r)) h.le
  rw [Real.exp_sub, Real.exp_log h, mul_div_cancel₀ _ h.ne'] at h'
  linarith

section Probability

variable [IsProbabilityMeasure μ]

private lemma density_mass {w : X → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) :
    Integrable w σ ∧ (∫ x, w x ∂σ) = 1 := by
  simpa using density_integral hw h0 hμ (integrable_const (1 : ℝ))

/-- Apply Young's inequality after subtracting the log of the partition function. -/
theorem variationalBound_of_density [IsFiniteMeasure σ] [NeZero σ] {w : X → ℝ}
    (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hi : Integrable (fun x ↦ w x * Real.log (w x)) σ)
    (hC : (∫ x, w x * Real.log (w x) ∂σ) ≤ C) :
    VariationalBound μ σ C := by
  intro φ hm hb
  obtain ⟨M, hM⟩ := hb
  obtain ⟨hwi, hmass⟩ := density_mass hw h0 hμ
  obtain ⟨hφi, hφeq⟩ := density_integral hw h0 hμ (test_integrable hm hM)
  let Z := ∫ x, Real.exp (φ x) ∂σ
  have hei : Integrable (fun x ↦ Real.exp (φ x)) σ := exp_test_integrable hm hM
  have hZ : 0 < Z := integral_exp_pos hei
  have hlog := hwi.mul_const (Real.log Z)
  have hexp := hei.div_const Z
  rw [← hφeq]
  calc
    _ ≤ ∫ x, w x * Real.log (w x) + w x * Real.log Z + Real.exp (φ x) / Z - w x ∂σ := by
      refine integral_mono hφi (((hi.fun_add hlog).fun_add hexp).sub hwi) fun x ↦ ?_
      have h := entropy_young (h0 x) (φ x - Real.log Z)
      rw [Real.exp_sub, Real.exp_log hZ] at h
      linarith
    _ ≤ C + Real.log Z := by
      rw [integral_sub ((hi.fun_add hlog).fun_add hexp) hwi, integral_add (hi.fun_add hlog) hexp,
        integral_add hi hlog, integral_mul_const, integral_div, hmass]
      change (∫ x, w x * Real.log (w x) ∂σ) + 1 * Real.log Z + Z / Z - 1 ≤ _
      rw [div_self hZ.ne']
      linarith

theorem HasEntropyLE.variationalBound [IsFiniteMeasure σ] [NeZero σ] (h : HasEntropyLE μ σ C) :
    VariationalBound μ σ C := by
  obtain ⟨_, hw, h0, hμ, _, _, hi, hC⟩ := h
  exact variationalBound_of_density hw h0 hμ hi hC

/-- Multiples of the indicator of a reference-null set force it to be μ-null. -/
theorem VariationalBound.absolutelyContinuous (h : VariationalBound μ σ C) : μ ≪ σ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hσs
  by_contra hμs
  have hp : 0 < μ.real s := ENNReal.toReal_pos hμs (measure_ne_top μ s)
  let t := (C + Real.log (σ.real Set.univ) + 1) / μ.real s
  have ht := h (s.indicator (fun _ ↦ t)) (measurable_const.indicator hs)
    ⟨|t|, fun x ↦ by
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx]⟩
  have he : (∫ x, Real.exp (s.indicator (fun _ ↦ t) x) ∂σ) = σ.real Set.univ := by
    have ha : ∀ᵐ x ∂σ, x ∉ s := by simpa [ae_iff] using hσs
    calc
      _ = ∫ _ : X, (1 : ℝ) ∂σ := by
        apply integral_congr_ae
        filter_upwards [ha] with x hx
        simp [hx]
      _ = _ := by simp
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, he] at ht
  dsimp only [t] at ht
  rw [mul_div_cancel₀ _ hp.ne'] at ht
  linarith

end Probability

/-- Fatou for a pointwise limit of nonnegative functions with a uniform integral bound.
The finite bound also proves integrability before we take a real-valued integral. -/
private lemma bounded_fatou {f : ℕ → X → ℝ} {g : X → ℝ} {B : ℝ}
    (hi : ∀ n, Integrable (f n) σ) (h0 : ∀ n x, 0 ≤ f n x)
    (hb : ∀ n, (∫ x, f n x ∂σ) ≤ B)
    (hl : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g σ ∧ (∫ x, g x ∂σ) ≤ B := by
  have hg : AEStronglyMeasurable g σ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hi n).aestronglyMeasurable) (ae_of_all _ hl)
  have hgn : 0 ≤ᵐ[σ] g := ae_of_all _ fun x ↦ ge_of_tendsto' (hl x) (fun n ↦ h0 n x)
  have hB : 0 ≤ B := (integral_nonneg (μ := σ) (h0 0)).trans (hb 0)
  have hle : (∫⁻ x, ENNReal.ofReal (g x) ∂σ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop ∂σ :=
        lintegral_congr fun x ↦ (ENNReal.tendsto_ofReal (hl x)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂σ) atTop :=
        lintegral_liminf_le' fun n ↦ (hi n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨⟨hg, (hasFiniteIntegral_iff_ofReal hgn).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hgn hg]
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Clip the density before taking the log, so even at zero the test is `-n`. -/
private def clipLog (n : ℕ) (r : ℝ) : ℝ :=
  Real.log (max (Real.exp (-(n : ℝ))) (min (Real.exp n) r))

private lemma exp_clipLog (n : ℕ) (r : ℝ) :
    Real.exp (clipLog n r) = max (Real.exp (-(n : ℝ))) (min (Real.exp n) r) :=
  Real.exp_log ((Real.exp_pos _).trans_le (le_max_left _ _))

private lemma clipLog_bound (n : ℕ) (r : ℝ) : |clipLog n r| ≤ n := by
  rw [abs_le, ← Real.exp_le_exp, ← Real.exp_le_exp (x := clipLog n r), exp_clipLog]
  exact ⟨le_max_left _ _, max_le (Real.exp_le_exp.mpr (neg_le_self (by positivity)))
    (min_le_left _ _)⟩

private lemma clipLog_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ r * clipLog n r - Real.exp (clipLog n r) + 1 := by
  have h := Real.self_sub_one_le_mul_log (Real.exp_pos (clipLog n r)).le
  rw [Real.log_exp] at h
  suffices 0 ≤ (r - Real.exp (clipLog n r)) * clipLog n r by linarith
  rcases le_total r (Real.exp (-(n : ℝ))) with hlo | hlo
  · have he : clipLog n r = -(n : ℝ) := by
      rw [clipLog, max_eq_left ((min_le_right _ _).trans hlo), Real.log_exp]
    rw [he]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) (by simp)
  rcases le_total r (Real.exp n) with hhi | hhi
  · rw [exp_clipLog, min_eq_right hhi, max_eq_right hlo, sub_self, zero_mul]
  · have he : clipLog n r = n := by
      rw [clipLog, min_eq_left hhi, max_eq_right (Real.exp_le_exp.mpr (neg_le_self
        (by positivity))), Real.log_exp]
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hhi) (by positivity)

private lemma clipLog_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n ↦ r * clipLog n r - Real.exp (clipLog n r) + 1)
      atTop (𝓝 (r * Real.log r - r + 1)) := by
  rcases hr.eq_or_lt with h | hp
  · subst r
    have he (n : ℕ) : Real.exp (clipLog n 0) = Real.exp (-(n : ℝ)) := by
      rw [exp_clipLog, min_eq_right (Real.exp_pos _).le, max_eq_left (Real.exp_pos _).le]
    have ht : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simp only [zero_mul, he]
    exact (tendsto_const_nhds.sub ht).add tendsto_const_nhds
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |Real.log r|)]
      with n hn
    obtain ⟨hl, hu⟩ := abs_le.mp hn
    have he : clipLog n r = Real.log r := by
      rw [clipLog, min_eq_right ((Real.log_le_iff_le_exp hp).mp hu),
        max_eq_right ((Real.le_log_iff_exp_le hp).mp hl)]
    rw [he, Real.exp_log hp]

section Characterization

variable [IsProbabilityMeasure μ] [IsFiniteMeasure σ] [NeZero σ]

/-- Replace the log partition function by its tangent bound at one. The shift by
one in the integrand costs exactly the total reference mass. -/
private lemma VariationalBound.integral_bound (h : VariationalBound μ σ C)
    {w : X → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    {φ : X → ℝ} (hm : Measurable φ) {M : ℝ} (hb : ∀ x, |φ x| ≤ M) :
    Integrable (fun x ↦ w x * φ x - Real.exp (φ x) + 1) σ ∧
    (∫ x, w x * φ x - Real.exp (φ x) + 1 ∂σ) ≤ C - 1 + σ.real Set.univ := by
  obtain ⟨hφi, hφeq⟩ := density_integral hw h0 hμ (test_integrable hm hb)
  have he : Integrable (fun x ↦ Real.exp (φ x)) σ := exp_test_integrable hm hb
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos he)
  have ht := h φ hm ⟨M, hb⟩
  refine ⟨(hφi.sub' he).fun_add (integrable_const _), ?_⟩
  rw [integral_add (hφi.sub' he) (integrable_const _), integral_sub hφi he,
    hφeq, integral_const, smul_eq_mul, mul_one]
  linarith

/-- The bound holds for any given nonnegative measurable version of the density.
In particular no integrability of the entropy is assumed. -/
theorem VariationalBound.entropy_of_density (h : VariationalBound μ σ C)
    {w : X → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) :
    Integrable (fun x ↦ w x * Real.log (w x)) σ ∧
    (∫ x, w x * Real.log (w x) ∂σ) ≤ C := by
  let φ (n : ℕ) (x : X) := clipLog n (w x)
  have hm (n : ℕ) : Measurable (φ n) := by
    unfold φ clipLog
    fun_prop
  let f (n : ℕ) (x : X) := w x * φ n x - Real.exp (φ n x) + 1
  have hf (n : ℕ) : Integrable (f n) σ ∧ (∫ x, f n x ∂σ) ≤ C - 1 + σ.real Set.univ :=
    h.integral_bound hw h0 hμ (hm n) (fun x ↦ clipLog_bound n (w x))
  have hl (x : X) : Tendsto (fun n ↦ f n x) atTop (𝓝 (w x * Real.log (w x) - w x + 1)) :=
    clipLog_limit (h0 x)
  obtain ⟨hi, hle⟩ := bounded_fatou (f := f) (g := fun x ↦ w x * Real.log (w x) - w x + 1)
    (fun n ↦ (hf n).1) (fun n x ↦ clipLog_nonneg n (w x)) (fun n ↦ (hf n).2) hl
  obtain ⟨hwi, hmass⟩ := density_mass hw h0 hμ
  have hent : Integrable (fun x ↦ w x * Real.log (w x)) σ := by
    simpa only [add_sub_cancel_right, sub_add_cancel] using
      (hi.sub' (integrable_const (1 : ℝ))).fun_add hwi
  refine ⟨hent, ?_⟩
  rw [integral_add (hent.sub' hwi) (integrable_const _), integral_sub hent hwi,
    hmass, integral_const, smul_eq_mul, mul_one] at hle
  linarith

/-- The variational inequality rules out singular mass. The real version of the
Radon–Nikodym derivative then supplies the required density. -/
theorem VariationalBound.hasEntropyLE (h : VariationalBound μ σ C) :
    HasEntropyLE μ σ C := by
  let w (x : X) := (μ.rnDeriv σ x).toReal
  have hw : Measurable w := (Measure.measurable_rnDeriv μ σ).ennreal_toReal
  have h0 : ∀ x, 0 ≤ w x := fun _ ↦ ENNReal.toReal_nonneg
  have hμ : μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    calc
      μ = σ.withDensity (μ.rnDeriv σ) :=
        (Measure.withDensity_rnDeriv_eq μ σ h.absolutelyContinuous).symm
      _ = _ := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top μ σ] with x hx
        exact (ENNReal.ofReal_toReal hx.ne).symm
  obtain ⟨hwi, hmass⟩ := density_mass hw h0 hμ
  exact ⟨w, hw, h0, hμ, hwi, hmass, h.entropy_of_density hw h0 hμ⟩

/-- Variational characterization of the finite entropy bound for a probability
relative to any finite nonzero measure on an arbitrary measurable space. -/
theorem variationalBound_iff_hasEntropyLE :
    VariationalBound μ σ C ↔ HasEntropyLE μ σ C :=
  ⟨VariationalBound.hasEntropyLE, HasEntropyLE.variationalBound⟩

/-- Equivalent difference form for use with a supremum of test values. -/
theorem sub_log_integral_le_iff_hasEntropyLE :
    (∀ φ : X → ℝ, Measurable φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∫ x, φ x ∂μ) - Real.log (∫ x, Real.exp (φ x) ∂σ) ≤ C) ↔
    HasEntropyLE μ σ C := by
  simp only [← variationalBound_iff_hasEntropyLE, VariationalBound, sub_le_iff_le_add]

end Characterization

/-- On a measurable set of finite positive measure, the tests against the restricted
reference measure characterize a density on the whole space, zero outside the set.
For Lebesgue measure on a box this gives the ambient Lebesgue density directly. -/
theorem variationalBound_restrict_iff_exists_density [IsProbabilityMeasure μ] {s : Set X}
    (hs : MeasurableSet s) (hs₀ : σ s ≠ 0) (hsfin : σ s ≠ ∞) :
    VariationalBound μ (σ.restrict s) C ↔
      ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, x ∉ s → w x = 0) ∧
        μ = σ.withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
        Integrable w σ ∧ (∫ x, w x ∂σ) = 1 ∧
        Integrable (fun x ↦ w x * Real.log (w x)) σ ∧
        (∫ x, w x * Real.log (w x) ∂σ) ≤ C := by
  let : IsFiniteMeasure (σ.restrict s) := isFiniteMeasure_restrict.mpr hsfin
  let : NeZero (σ.restrict s) := ⟨mt Measure.restrict_eq_zero.mp hs₀⟩
  rw [variationalBound_iff_hasEntropyLE]
  constructor
  · rintro ⟨w, hw, h0, hμ, hwi, hmass, hi, hC⟩
    have he : (fun x ↦ s.indicator w x * Real.log (s.indicator w x)) =
        s.indicator (fun x ↦ w x * Real.log (w x)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    refine ⟨s.indicator w, hw.indicator hs, ?_, fun _ hx ↦ Set.indicator_of_notMem hx _,
      ?_, (integrable_indicator_iff hs).mpr hwi, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ s <;> simp [hx, h0]
    · rw [hμ, ← withDensity_indicator hs]
      congr 1
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    · rwa [integral_indicator hs]
    · rw [he]
      exact (integrable_indicator_iff hs).mpr hi
    · rw [he, integral_indicator hs]
      exact hC
  · rintro ⟨w, hw, h0, hsupp, hμ, _, _, hi, hC⟩
    have hμs : μ = (σ.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
      rw [hμ, ← withDensity_indicator hs]
      congr 1
      funext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hsupp x hx]
    obtain ⟨hwi, hmass⟩ := density_mass hw h0 hμs
    refine ⟨w, hw, h0, hμs, hwi, hmass, hi.restrict, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [hsupp x hx])]
    exact hC

end Vertical.Limit
