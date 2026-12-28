-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Vertical.Definitions
public import Vertical.Normalize
public import Vertical.Limit

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Vertical.SmoothLimit

/-!
# Removing additive noise in the entropy bound

A quadratic penalty vanishing on the unit cube makes the exponential of
each test integrable on the ambient space. Its expectation under the noisy
law is controlled by the second moment of the noise. We also send the test
to minus infinity off the cube, leaving exactly the restricted volume in
the partition function.
-/

variable {b : ℕ} {μ σ : Measure (Target b)} {C : ℝ}

private lemma integrable_test [IsFiniteMeasure μ] {f : Target b → ℝ}
    (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  .of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hb x)

private lemma exp_bound {t M : ℝ} (h : |t| ≤ M) : ‖Real.exp t‖ ≤ Real.exp M := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)

/-- Continuous approximation with a common pointwise bound. We first
approximate in L¹, then take an a.e. convergent subsequence and clip. -/
theorem exists_continuous_approx (σ : Measure (Target b)) [IsFiniteMeasure σ]
    {f : Target b → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    ∃ g : ℕ → Target b → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, |g n x| ≤ M) ∧
      ∀ᵐ x ∂σ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  have hi : MemLp f 1 σ := memLp_one_iff_integrable.mpr (integrable_test hm hb)
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose u hu _ using fun n ↦ hi.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (hε n).1.ne'
  have ht : Tendsto (fun n ↦ eLpNorm ((u n : Target b → ℝ) - f) 1 σ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) fun n ↦ ?_
    rw [eLpNorm_sub_comm]
    exact hu n
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun n ↦ (u n : Target b → ℝ)) one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨fun n x ↦ max (-M) (min M (u (s n) x)), fun n ↦ by fun_prop, ?_, ?_⟩
  · have hM := (abs_nonneg _).trans (hb 0)
    intro n x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  · filter_upwards [hs] with x hx
    have h := (tendsto_const_nhds (x := -M)).max
      ((tendsto_const_nhds (x := M)).min hx)
    rwa [min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1] at h

/-- Tests continuous on the ambient space suffice. Using the sum measure
makes the same sequence work in the expectation and in the partition function. -/
theorem variationalBound_of_continuous [IsFiniteMeasure μ] [IsFiniteMeasure σ] [NeZero σ]
    (h : ∀ f : Target b → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      (∫ x, f x ∂μ) ≤ C + Real.log (∫ x, Real.exp (f x) ∂σ)) :
    Limit.VariationalBound μ σ C := by
  rintro f hm ⟨M, hb⟩
  obtain ⟨g, hc, hg, ha⟩ := exists_continuous_approx (μ + σ) hm hb
  obtain ⟨hμ, hσ⟩ := ae_add_measure_iff.mp ha
  have h₁ : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hc n).aestronglyMeasurable) (integrable_const _) ?_ hμ
    exact fun n ↦ ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hg n x
  have h₂ : Tendsto (fun n ↦ ∫ x, Real.exp (g n x) ∂σ) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp M)
      (fun n ↦ (hc n).rexp.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ exp_bound (hg n x)) ?_
    filter_upwards [hσ] with x hx
    exact Real.continuous_exp.continuousAt.tendsto.comp hx
  have hi : Integrable (fun x ↦ Real.exp (f x)) σ :=
    .of_bound hm.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x ↦ exp_bound (hb x))
  exact le_of_tendsto_of_tendsto' h₁ (tendsto_const_nhds.add
    (h₂.log (integral_exp_pos hi).ne')) (fun n ↦ h _ (hc n) ⟨M, hg n⟩)

/-- The Young inequality argument also works for unbounded tests against
Lebesgue measure if both relevant integrals exist. -/
theorem integral_le_of_entropyLE [IsProbabilityMeasure μ] (h : entropyLE μ C)
    {f : Target b → ℝ} (hi : Integrable f μ)
    (he : Integrable (fun y ↦ Real.exp (f y)) volume) :
    (∫ y, f y ∂μ) ≤ C + Real.log (∫ y, Real.exp (f y)) := by
  obtain ⟨w, ⟨hw, h0, hμ⟩, hwlog, hC⟩ := h
  have hwf (g : Target b → ℝ) (hg : Integrable g μ) :
      Integrable (fun y ↦ w y * g y) volume ∧
      (∫ y, w y * g y) = ∫ y, g y ∂μ := by
    have hfin : ∀ᵐ y ∂volume, ENNReal.ofReal (w y) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [hμ] at hg ⊢
    rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hfin] at hg
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul] at hg ⊢
    exact ⟨hg, trivial⟩
  have hmass : Integrable w volume ∧ (∫ y, w y) = 1 := by
    simpa using hwf _ (integrable_const (1 : ℝ))
  obtain ⟨hwi, hw1⟩ := hmass
  obtain ⟨hfi, hfe⟩ := hwf f hi
  let Z := ∫ y, Real.exp (f y)
  have hZ : 0 < Z := integral_exp_pos he
  have hl := hwi.mul_const (Real.log Z)
  have hd := he.div_const Z
  rw [← hfe]
  calc
    _ ≤ ∫ y, w y * Real.log (w y) + w y * Real.log Z + Real.exp (f y) / Z - w y := by
      refine integral_mono hfi (((hwlog.fun_add hl).fun_add hd).sub hwi) fun y ↦ ?_
      have hy := Limit.entropy_young (h0 y) (f y - Real.log Z)
      rw [Real.exp_sub, Real.exp_log hZ] at hy
      linarith
    _ ≤ C + Real.log Z := by
      rw [integral_sub ((hwlog.fun_add hl).fun_add hd) hwi, integral_add (hwlog.fun_add hl) hd,
        integral_add hwlog hl, integral_mul_const, integral_div, hw1]
      change (∫ y, w y * Real.log (w y)) + 1 * Real.log Z + Z / Z - 1 ≤ _
      rw [div_self hZ.ne']
      linarith

section Tests

open scoped Classical

/-- The positive part keeps the penalty zero on the cube. The second term
ensures Gaussian decay at infinity, even in the sup norm model of the target. -/
private def penalty (y : Target b) : ℝ :=
  max 0 ((∑ i, y i ^ 2) - 2 * b)

private lemma penalty_nonneg (y : Target b) : 0 ≤ penalty y := le_max_left _ _

private lemma penalty_measurable : Measurable (penalty (b := b)) := by
  unfold penalty
  fun_prop

private lemma penalty_le {x : Target b} (hx : x ∈ cube b) (v : Target b) :
    penalty (x + v) ≤ 2 * b * ‖v‖ ^ 2 := by
  rw [cube, Metric.mem_ball, dist_zero_right] at hx
  refine max_le (by positivity) (sub_le_iff_le_add.mpr ?_)
  calc
    _ ≤ ∑ _i : Fin b, (2 * ‖v‖ ^ 2 + 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h : ‖x i‖ ≤ 1 := (norm_le_pi_norm x i).trans hx.le
      have hx2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      have hv2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      rw [Real.norm_eq_abs, sq_abs] at hx2 hv2
      rw [Pi.add_apply]
      nlinarith [sq_nonneg (x i - v i)]
    _ = _ := by simp; ring

private lemma penalty_zero {x : Target b} (hx : x ∈ cube b) : penalty x = 0 := by
  exact le_antisymm (by simpa using penalty_le hx 0) (penalty_nonneg _)

private lemma integrable_exp_neg_penalty :
    Integrable (fun y : Target b ↦ Real.exp (-penalty y)) volume := by
  have hg : Integrable (fun y : Target b ↦ ∏ i, Real.exp (-1 * y i ^ 2)) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin b ↦ volume)
      (f := fun _ : Fin b ↦ fun t : ℝ ↦ Real.exp (-1 * t ^ 2))
      (fun _ ↦ integrable_exp_neg_mul_sq one_pos)
  refine (hg.const_mul (Real.exp (2 * b))).mono'
    penalty_measurable.neg.exp.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp]
  simp only [neg_one_mul, Finset.sum_neg_distrib]
  have h : (∑ i, y i ^ 2) - 2 * b ≤ penalty y := le_max_right _ _
  linarith

/-- This bounded part need only be continuous at points of the open cube. -/
private def cut (f : Target b → ℝ) (k : ℕ) : Target b → ℝ :=
  (cube b).piecewise f (fun _ ↦ -(k : ℝ))

private lemma cut_measurable {f : Target b → ℝ} (hm : Measurable f) (k : ℕ) :
    Measurable (cut f k) :=
  Measurable.piecewise cube_measurable hm measurable_const

private lemma cut_bound {f : Target b → ℝ} {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (k : ℕ) (y : Target b) : |cut f k y| ≤ max M k := by
  by_cases hy : y ∈ cube b
  · simpa only [cut, piecewise_eq_of_mem _ _ _ hy] using (hb y).trans (le_max_left M (k : ℝ))
  · simp [cut, hy]

private def test (f : Target b → ℝ) (k : ℕ) (y : Target b) : ℝ :=
  cut f k y - penalty y

private lemma test_measurable {f : Target b → ℝ} (hm : Measurable f) (k : ℕ) :
    Measurable (test f k) := (cut_measurable hm k).sub penalty_measurable

private lemma integrable_exp_test {f : Target b → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (k : ℕ) :
    Integrable (fun y ↦ Real.exp (test f k y)) volume := by
  refine (integrable_exp_neg_penalty.const_mul (Real.exp (max M (k : ℝ)))).mono'
    (test_measurable hm k).exp.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp,
    test, sub_eq_add_neg]
  exact add_le_add_left ((le_abs_self _).trans (cut_bound hb k y)) _

/-- The exterior term in the partition function is an integrable fixed tail
multiplied by exp(-k). No assumption on the boundary mass of volume is needed. -/
private lemma partition_limit {f : Target b → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun k ↦ ∫ y, Real.exp (test f k y)) atTop
      (𝓝 (∫ y in cube b, Real.exp (f y))) := by
  let A := ∫ y in (cube b)ᶜ, Real.exp (-penalty y)
  have ht : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := ∫ y in cube b, Real.exp (f y))).add (ht.mul_const A)
  rw [zero_mul, add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [← integral_add_compl cube_measurable (integrable_exp_test hm hb k)]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun cube_measurable
    intro y hy
    simp [test, cut, hy, penalty_zero hy]
  · dsimp only [A]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun cube_measurable.compl
    intro y hy
    simp [test, cut, show y ∉ cube b from hy, sub_eq_add_neg, Real.exp_add]

end Tests

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω] {ζ : Measure Ω} [IsProbabilityMeasure ζ]
  {X : Ω → Target b} {N : ℕ → Ω → Target b}

omit [IsProbabilityMeasure ζ] in
private lemma penalty_estimate (hX : Measurable X) (hs : ∀ᵐ z ∂ζ, X z ∈ cube b)
    {V : Ω → Target b} (hV : Measurable V) (hi : Integrable (fun z ↦ ‖V z‖ ^ 2) ζ) :
    Integrable (fun z ↦ penalty (X z + V z)) ζ ∧
      (∫ z, penalty (X z + V z) ∂ζ) ≤ 2 * b * ∫ z, ‖V z‖ ^ 2 ∂ζ := by
  have hg := hi.const_mul (2 * (b : ℝ))
  have hp : ∀ᵐ z ∂ζ, penalty (X z + V z) ≤ 2 * b * ‖V z‖ ^ 2 :=
    hs.mono fun z hz ↦ penalty_le hz (V z)
  have ht : Integrable (fun z ↦ penalty (X z + V z)) ζ := by
    refine hg.mono' (penalty_measurable.comp (hX.add hV)).aestronglyMeasurable ?_
    filter_upwards [hp] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (penalty_nonneg _)] using hz
  refine ⟨ht, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae ht hg hp

private lemma test_limit (hX : Measurable X) (hs : ∀ᵐ z ∂ζ, X z ∈ cube b)
    (hm : ∀ n, Measurable (N n)) (ha : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ N n z) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z ↦ ‖N n z‖ ^ 2) ζ)
    (h₂ : Tendsto (fun n ↦ ∫ z, ‖N n z‖ ^ 2 ∂ζ) atTop (𝓝 0))
    {f : Target b → ℝ} (hc : Continuous f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) (k : ℕ) :
    (∀ n, Integrable (test f k) (ζ.map (fun z ↦ X z + N n z))) ∧
      Tendsto (fun n ↦ ∫ z, test f k (X z + N n z) ∂ζ) atTop (𝓝 (∫ z, f (X z) ∂ζ)) := by
  have hp (n : ℕ) := penalty_estimate hX hs (hm n) (hi n)
  have hcut (n : ℕ) : Integrable (fun z ↦ cut f k (X z + N n z)) ζ := by
    refine .of_bound ((cut_measurable hc.measurable k).comp (hX.add (hm n))).aestronglyMeasurable
      (max M (k : ℝ)) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact cut_bound hb _ _
  constructor
  · intro n
    rw [integrable_map_measure (f := fun z ↦ X z + N n z)
      (test_measurable hc.measurable k).aestronglyMeasurable
      (hX.add (hm n)).aemeasurable]
    exact (hcut n).sub' (hp n).1
  have hl : Tendsto (fun n ↦ ∫ z, cut f k (X z + N n z) ∂ζ) atTop
      (𝓝 (∫ z, f (X z) ∂ζ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M (k : ℝ))
      (fun n ↦ (hcut n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun z ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact cut_bound hb _ _
    · filter_upwards [hs, ha] with z hz hz'
      have ht : Tendsto (fun n ↦ X z + N n z) atTop (𝓝 (X z)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := X z)).add hz'
      refine ((hc.tendsto _).comp ht).congr' ?_
      filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hz)] with n hn
      simp [cut, show X z + N n z ∈ cube b from hn]
  have hzero : Tendsto (fun n ↦ ∫ z, penalty (X z + N n z) ∂ζ) atTop (𝓝 0) := by
    have hu := h₂.const_mul (2 * (b : ℝ))
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n ↦ integral_nonneg fun z ↦ penalty_nonneg _) (fun n ↦ (hp n).2)
  have h := hl.sub hzero
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (integral_sub (hcut n) (hp n).1).symm

/-- A liminf form of the variational bound. The perturbations can depend on
the original sample. For each positive slack the entropy estimate need only
hold for arbitrarily large indices. -/
theorem variationalBound_of_coupling (hX : Measurable X) (hs : ∀ᵐ z ∂ζ, X z ∈ cube b)
    (hm : ∀ n, Measurable (N n)) (ha : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ N n z) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z ↦ ‖N n z‖ ^ 2) ζ)
    (h₂ : Tendsto (fun n ↦ ∫ z, ‖N n z‖ ^ 2 ∂ζ) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      entropyLE (ζ.map (fun z ↦ X z + N n z)) (C + ε)) :
    Limit.VariationalBound (ζ.map X) (volume.restrict (cube b)) C := by
  apply variationalBound_of_continuous
  rintro f hc ⟨M, hb⟩
  rw [integral_map hX.aemeasurable hc.aestronglyMeasurable]
  have he : Integrable (fun y ↦ Real.exp (f y)) (volume.restrict (cube b)) :=
    .of_bound hc.measurable.exp.aestronglyMeasurable (Real.exp M)
      (ae_of_all _ fun y ↦ exp_bound (hb y))
  have hl := (partition_limit hc.measurable hb).log (integral_exp_pos he).ne'
  refine ge_of_tendsto' ((tendsto_const_nhds (x := C)).add hl) fun k ↦ ?_
  obtain ⟨hit, ht⟩ := test_limit hX hs hm ha hi h₂ hc hb k
  refine le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto_of_frequently ht ?_
  refine (h ε hε).mono fun n hn ↦ ?_
  have hle := integral_le_of_entropyLE hn (hit n) (integrable_exp_test hc.measurable hb k)
  rw [integral_map (φ := fun z ↦ X z + N n z) (hX.add (hm n)).aemeasurable
    (test_measurable hc.measurable k).aestronglyMeasurable, add_right_comm C ε] at hle
  exact hle

end Coupling

/-- Recover the ambient Lebesgue density from the bound with restricted
volume. The density given by the restriction theorem vanishes off the cube. -/
theorem entropyLE_of_variationalBound [IsProbabilityMeasure μ]
    (h : Limit.VariationalBound μ (volume.restrict (cube b)) C) : entropyLE μ C := by
  have hpos : volume (cube b) ≠ 0 := fun hz ↦
    NeZero.ne (volume.restrict (cube b)) (Measure.restrict_eq_zero.mpr hz)
  have hfin : volume (cube b) ≠ ∞ := isFiniteMeasure_restrict.mp inferInstance
  obtain ⟨w, hm, h0, -, hμ, -, -, hi, hC⟩ :=
    (Limit.variationalBound_restrict_iff_exists_density cube_measurable hpos hfin).mp h
  exact ⟨w, ⟨hm, h0, hμ⟩, hi, hC⟩

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {ζ : Measure Ω} [IsProbabilityMeasure ζ]
  {N : ℕ → Ω → Target b}

private lemma frequently_entropy {τ : ℕ → Measure (Target b)} (h : ∀ n, entropyLE (τ n) C)
    (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, entropyLE (τ n) (C + ε) := by
  refine Frequently.of_forall fun n ↦ ?_
  obtain ⟨w, hw, hi, hC⟩ := h n
  exact ⟨w, hw, hi, hC.trans (le_add_of_nonneg_right hε.le)⟩

/-- The entropy bound survives noise tending to zero almost surely and in
mean square on any common probability space. Independence is unnecessary. -/
theorem entropyLE_of_coupling {X : Ω → Target b} (hX : Measurable X)
    (hs : ∀ᵐ z ∂ζ, X z ∈ cube b)
    (hm : ∀ n, Measurable (N n)) (ha : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ N n z) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z ↦ ‖N n z‖ ^ 2) ζ)
    (h₂ : Tendsto (fun n ↦ ∫ z, ‖N n z‖ ^ 2 ∂ζ) atTop (𝓝 0))
    (h : ∀ n, entropyLE (ζ.map (fun z ↦ X z + N n z)) C) :
    entropyLE (ζ.map X) C :=
  entropyLE_of_variationalBound
    (variationalBound_of_coupling hX hs hm ha hi h₂ (frequently_entropy h))

variable [IsProbabilityMeasure μ]

/-- Independent noise on a second probability space. The conclusion is the
ambient variational inequality for every bounded measurable test, relative
to Lebesgue measure on the unit cube without normalization. -/
theorem variationalBound_of_add_noise (hs : ∀ᵐ x ∂μ, x ∈ cube b)
    (hm : Measurable (Function.uncurry N))
    (ha : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ N n z) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z ↦ ‖N n z‖ ^ 2) ζ)
    (h₂ : Tendsto (fun n ↦ ∫ z, ‖N n z‖ ^ 2 ∂ζ) atTop (𝓝 0))
    (h : ∀ n, entropyLE ((μ.prod ζ).map (fun p ↦ p.1 + N n p.2)) C) :
    Limit.VariationalBound μ (volume.restrict (cube b)) C := by
  have hm' (n : ℕ) : Measurable (fun p : Target b × Ω ↦ N n p.2) :=
    (hm.of_uncurry_left (x := n)).comp measurable_snd
  have h₂' : Tendsto (fun n ↦ ∫ p, ‖N n p.2‖ ^ 2 ∂μ.prod ζ) atTop (𝓝 0) := by
    refine h₂.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [integral_fun_snd (fun z ↦ ‖N n z‖ ^ 2), probReal_univ, one_smul]
  have hv := variationalBound_of_coupling (ζ := μ.prod ζ) measurable_fst
    (Measure.quasiMeasurePreserving_fst.ae hs) hm'
    (Measure.quasiMeasurePreserving_snd.ae ha) (fun n ↦ (hi n).comp_snd μ)
    h₂' (frequently_entropy h)
  simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hv

/-- Remove additive noise without changing the entropy constant. -/
theorem entropyLE_of_add_noise (hs : ∀ᵐ x ∂μ, x ∈ cube b)
    (hm : Measurable (Function.uncurry N))
    (ha : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ N n z) atTop (𝓝 0))
    (hi : ∀ n, Integrable (fun z ↦ ‖N n z‖ ^ 2) ζ)
    (h₂ : Tendsto (fun n ↦ ∫ z, ‖N n z‖ ^ 2 ∂ζ) atTop (𝓝 0))
    (h : ∀ n, entropyLE ((μ.prod ζ).map (fun p ↦ p.1 + N n p.2)) C) :
    entropyLE μ C :=
  entropyLE_of_variationalBound (variationalBound_of_add_noise hs hm ha hi h₂ h)

end Noise

section ScaledNoise

open ProbabilityTheory

variable [IsProbabilityMeasure μ]

/-- For the diagonal scaling in Theorem 1.3 a single square-integrable
random vector suffices. For 0 < r < 1 each diagonal coefficient is at
most r because its exponent is at least one. -/
theorem entropyLE_of_scaled_noise {Ω : Type*} [MeasurableSpace Ω] {ζ : Measure Ω}
    [IsProbabilityMeasure ζ] {Z : Ω → Target b} {a : Fin b → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ cube b) (ha : ∀ i, 1 ≤ a i) (hm : Measurable Z)
    (hi : Integrable (fun z ↦ ‖Z z‖ ^ 2) ζ)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      entropyLE ((μ.prod ζ).map (fun p ↦ p.1 + (fun i ↦ r ^ a i * Z p.2 i))) C) :
    entropyLE μ C := by
  obtain ⟨r, -, hr, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let N (n : ℕ) (z : Ω) : Target b := fun i ↦ r n ^ a i * Z z i
  have hN (n : ℕ) : Measurable (N n) := by
    unfold N
    fun_prop
  have hnorm (n : ℕ) (z : Ω) : ‖N n z‖ ≤ r n * ‖Z z‖ := by
    have hr0 := (hr n).1.le
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr0 (norm_nonneg _))).mpr fun i ↦ ?_
    dsimp only [N]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0 _)]
    exact mul_le_mul (Real.rpow_le_self_of_le_one hr0 (hr n).2.le (ha i))
      (norm_le_pi_norm (Z z) i) (norm_nonneg _) hr0
  have ht (z : Ω) : Tendsto (fun n ↦ N n z) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ hnorm n z)
    simpa only [zero_mul] using hlim.mul_const ‖Z z‖
  have hbd (n : ℕ) : ∀ᵐ z ∂ζ, ‖‖N n z‖ ^ 2‖ ≤ ‖Z z‖ ^ 2 := by
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hnorm n z).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hr n).2.le)) _
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z ↦ ‖N n z‖ ^ 2) ζ :=
    ((hN n).norm.pow_const 2).aestronglyMeasurable
  refine entropyLE_of_add_noise (N := N) hs (measurable_from_prod_countable_right hN)
    (ae_of_all _ ht) (fun n ↦ hi.mono' (hmeas n) (hbd n)) ?_
    (fun n ↦ h (r n) (hr n).1 (hr n).2)
  have hh : ∀ᵐ z ∂ζ, Tendsto (fun n ↦ ‖N n z‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    ae_of_all _ fun z ↦ by simpa using (ht z).norm.pow 2
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) _ hmeas hi hbd hh

/-- Specialization to independent standard real Gaussians. The moment
condition follows coordinatewise from the Gaussian moment theorem. -/
theorem entropyLE_of_gaussian_noise {a : Fin b → ℝ} (hs : ∀ᵐ x ∂μ, x ∈ cube b)
    (ha : ∀ i, 1 ≤ a i)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      entropyLE ((μ.prod (Measure.pi (fun _ : Fin b ↦ gaussianReal 0 1))).map
        (fun p ↦ p.1 + (fun i ↦ r ^ a i * p.2 i))) C) :
    entropyLE μ C := by
  let ν := fun _ : Fin b ↦ gaussianReal 0 1
  have hL : MemLp (id : Target b → Target b) 2 (Measure.pi ν) := by
    refine memLp_pi_iff.mpr fun i ↦ ?_
    have hl : MemLp id 2 (ν i) := memLp_id_gaussianReal' 2 (by simp)
    exact hl.comp_measurePreserving (measurePreserving_eval ν i)
  exact entropyLE_of_scaled_noise hs ha measurable_id
    ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL) h

end ScaledNoise

open ProbabilityTheory in
/-- Apply the limit passage directly to a reweighted normalized source.
Here the smoothed law is written on the original source times the Gaussian
space. Normalization and reweighting supply both support and unit mass. -/
theorem entropyLE_of_reweighted_gaussian {d : ℕ} {G : Geometry d b}
    {τ : Measure (Point d b)} {l U M K : ℝ} {g : Point d b → ℝ}
    (hτ : G.normalized l U M τ) (hg : Reweight τ g K)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      entropyLE (((τ.withDensity (fun p ↦ ENNReal.ofReal (g p))).prod
        (Measure.pi (fun _ : Fin b ↦ gaussianReal 0 1))).map
        (fun p ↦ p.1.2 + (fun i ↦ r ^ G.weight i * p.2 i))) C) :
    entropyLE ((τ.withDensity (fun p ↦ ENNReal.ofReal (g p))).map Prod.snd) C := by
  let ν := τ.withDensity (fun p ↦ ENNReal.ofReal (g p))
  have : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg), hg.mass,
      ENNReal.ofReal_one]
  have hs : ∀ᵐ y ∂ν.map Prod.snd, y ∈ cube b := by
    refine (ae_map_iff (p := fun y ↦ y ∈ cube b) measurable_snd.aemeasurable cube_measurable).mpr ?_
    exact (withDensity_absolutelyContinuous τ (fun p ↦ ENNReal.ofReal (g p))).ae_le hτ.projected
  refine entropyLE_of_gaussian_noise hs G.ge fun r hr hr' ↦ ?_
  let γ := Measure.pi (fun _ : Fin b ↦ gaussianReal 0 1)
  have hp : (ν.map Prod.snd).prod γ = (ν.prod γ).map (Prod.map Prod.snd id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν γ measurable_snd measurable_id
  have hf : Measurable (fun p : Target b × Target b ↦
      p.1 + (fun i ↦ r ^ G.weight i * p.2 i)) := by fun_prop
  rw [hp, Measure.map_map hf (by fun_prop)]
  exact h r hr hr'

end Vertical.SmoothLimit
