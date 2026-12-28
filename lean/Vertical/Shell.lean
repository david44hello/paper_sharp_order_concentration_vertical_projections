-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

/-!
# The Gaussian gain on a shell

Work in standardized coordinates, so that `dist` is the noise distance. There
are `n` draws besides the distinguished sample. The reference measure for
the observation absorbs the Gaussian normalizing constant.

* `gain` treats the abstract kernel with a supplied observation tail.
* `gaussian_gain` proves the bound on a finite-dimensional real inner product
  space, with Gaussian normalization and tail proved here.
* `gaussian_gain_clipped` specializes this to a clipped distance.

The joint variables are the observation and a vector of posterior draws.
Use `n = k + 1` for a total of `k + 2` samples. `U` is the portion of `Q`
used for observations. The geometric inputs in standardized coordinates
are `Metric.ball z m ⊆ Q` for `z ∈ U`, `J ⊆ Q` and diameter of `J` at most one.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Vertical.Shell

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Gaussian likelihood with its constant factor suppressed. -/
def weight (p z : X) : ℝ := exp (-(dist p z) ^ 2 / 2)

@[fun_prop]
lemma measurable_weight : Measurable (fun x : X × X => weight x.1 x.2) := by
  unfold weight
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma weight_pos (p z : X) : 0 < weight p z := exp_pos _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma weight_le_one (p z : X) : weight p z ≤ 1 := by
  rw [weight, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

variable (ν : Measure X) [IsProbabilityMeasure ν]

lemma integrable_weight (z : X) : Integrable (fun p => weight p z) ν := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (measurable_weight.comp measurable_prodMk_right).aestronglyMeasurable
  · simpa [Real.norm_eq_abs, abs_of_pos (weight_pos p z)] using weight_le_one p z

/-- Observation density relative to the reference measure. -/
def evidence (z : X) : ℝ := ∫ p, weight p z ∂ν

lemma evidence_pos (z : X) : 0 < evidence ν z :=
  integral_exp_pos (f := fun p => -(dist p z) ^ 2 / 2) (integrable_weight ν z)

@[fun_prop]
lemma measurable_evidence : Measurable (evidence ν) :=
  measurable_weight.stronglyMeasurable.integral_prod_left'.measurable

/-- The posterior kernel given by the normalized Gaussian weights. -/
def posterior : Kernel X X where
  toFun z := ν.tilted fun p => -(dist p z) ^ 2 / 2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ ?_
    intro s hs
    simp_rw [tilted_apply_eq_ofReal_integral' _ hs, integral_div]
    have h : Measurable fun z => ∫ p in s, weight p z ∂ν :=
      measurable_weight.stronglyMeasurable.integral_prod_left'.measurable
    exact (h.div (measurable_evidence ν)).ennreal_ofReal

instance posterior_markov : IsMarkovKernel (posterior ν) :=
  ⟨fun z => isProbabilityMeasure_tilted (f := fun p => -(dist p z) ^ 2 / 2)
    (integrable_weight ν z)⟩

lemma posterior_real (z : X) (s : Set X) :
    (posterior ν z).real s = (∫ p in s, weight p z ∂ν) / evidence ν z := by
  change (ν.tilted (fun p => -(dist p z) ^ 2 / 2)).real s = _
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div, ENNReal.toReal_ofReal]
  · rfl
  exact div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (evidence_pos ν z).le

variable {J Q U : Set X} {m : ℝ} {p z : X}

/-- Restrict the Bayes denominator to the small box around the input. -/
theorem evidence_lower (hJ : MeasurableSet J) (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1)
    (hp : p ∈ J) (hnear : dist p z < m / 4) :
    exp (-((m / 4 + 1) ^ 2) / 2) * ν.real J ≤ evidence ν z := by
  refine le_trans (setIntegral_ge_of_const_le_real hJ (measure_ne_top ν J) ?_
    (integrable_weight ν z).integrableOn)
    (setIntegral_le_integral (integrable_weight ν z)
      (ae_of_all _ fun q => (weight_pos q z).le))
  intro q hq
  apply exp_le_exp.mpr
  have hqz : dist q z ≤ m / 4 + 1 := by
    linarith [dist_triangle q p z, hd q hq p hp]
  linarith [pow_le_pow_left₀ dist_nonneg hqz 2]

/-- A far sample localized to the larger box. -/
def far (Q : Set X) (m : ℝ) (z : X) : Set X := Q ∩ {q | m - 1 ≤ dist q z}

lemma measurableSet_far (hQ : MeasurableSet Q) :
    MeasurableSet (far Q m z) :=
  hQ.inter (measurableSet_le measurable_const (by fun_prop))

lemma numerator_upper (hQ : MeasurableSet Q) (hm : 1 ≤ m) (z : X) :
    (∫ q in far Q m z, weight q z ∂ν) ≤ exp (-((m - 1) ^ 2) / 2) * ν.real Q := by
  calc
    _ ≤ ∫ _q in far Q m z, exp (-((m - 1) ^ 2) / 2) ∂ν := by
      refine setIntegral_mono_on (integrable_weight ν z).integrableOn
        (integrable_const _).integrableOn (measurableSet_far hQ) ?_
      intro q hq
      apply exp_le_exp.mpr
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr hm) hq.2 2]
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos _).le

/-- The probability of one far draw, retaining the exact exponential ratio. -/
theorem posterior_far_le (hJ : MeasurableSet J) (hQ : MeasurableSet Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hp : p ∈ J) (hm : 1 ≤ m) (hnear : dist p z < m / 4) :
    (posterior ν z).real (far Q m z) ≤
      exp (-((m - 1) ^ 2) / 2) * ν.real Q / (exp (-((m / 4 + 1) ^ 2) / 2) * ν.real J) := by
  rw [posterior_real]
  exact div_le_div₀ (by positivity) (numerator_upper ν hQ hm z) (by positivity)
    (evidence_lower ν hJ hd hp hnear)

/-- For m ≥ 4 the exponent difference gains at least 5 m² / 32. -/
theorem exp_ratio_le (hm : 4 ≤ m) :
    exp (-((m - 1) ^ 2) / 2) / exp (-((m / 4 + 1) ^ 2) / 2) ≤
      exp (-(5 / 32) * m ^ 2) := by
  rw [← exp_sub, exp_le_exp]
  nlinarith

/-- Finite conditionally independent repetitions of any Markov kernel. -/
def iid {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel Y Z) [IsMarkovKernel K] (n : ℕ) : Kernel Y (Fin n → Z) where
  toFun z := Measure.pi fun _ : Fin n => K z
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ ?_
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (generateFrom_pi (ι := Fin n) (α := fun _ => Z)).symm isPiSystem_pi with
    | empty => simp
    | basic s hs =>
      obtain ⟨t, ht, rfl⟩ := hs
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_fun_prod _ fun i _ => K.measurable_coe (ht i (mem_univ _))
    | compl s hs ih =>
      simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    | iUnion s hd hs ih =>
      simp_rw [measure_iUnion hd hs]
      exact Measurable.tsum ih

instance iid_markov {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel Y Z) [IsMarkovKernel K] (n : ℕ) : IsMarkovKernel (iid K n) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => K z))

/-- The actual shell, with `p` singled out. `U` is the allowed observation region. -/
def shell (n : ℕ) (U : Set X) (m : ℝ) (p z : X) : Set (Fin n → X) :=
  {y | z ∈ U ∧ dist p z < m ∧ (∀ i, dist (y i) z < m) ∧
    (m - 1 ≤ dist p z ∨ ∃ i, m - 1 ≤ dist (y i) z)}

variable (n : ℕ)

lemma measurable_shell (hU : MeasurableSet U) (m : ℝ) :
    MeasurableSet {w : (X × X) × (Fin n → X) | w.2 ∈ shell n U m w.1.1 w.1.2} := by
  change MeasurableSet {w : (X × X) × (Fin n → X) | w.1.2 ∈ U ∧ dist w.1.1 w.1.2 < m ∧
    (∀ i, dist (w.2 i) w.1.2 < m) ∧
    (m - 1 ≤ dist w.1.1 w.1.2 ∨ ∃ i, m - 1 ≤ dist (w.2 i) w.1.2)}
  simp only [ofPred_and, ofPred_or, ofPred_forall, ofPred_exists]
  refine (hU.preimage measurable_fst.snd).inter (.inter ?_ (.inter (.iInter fun i : Fin n => ?_)
    (.union ?_ (.iUnion fun i : Fin n => ?_))))
  · apply measurableSet_lt <;> fun_prop
  · apply measurableSet_lt <;> fun_prop
  · apply measurableSet_le <;> fun_prop
  · apply measurableSet_le <;> fun_prop

/-- Conditional probability of the shell after fixing the distinguished input and observation. -/
def hit (U : Set X) (m : ℝ) (p z : X) : ℝ :=
  (iid (posterior ν) n z).real (shell n U m p z)

lemma measurable_hit (hU : MeasurableSet U) (m : ℝ) :
    Measurable (Function.uncurry (hit ν n U m)) := by
  let K : Kernel (X × X) (Fin n → X) := (iid (posterior ν) n).comap Prod.snd measurable_snd
  exact (Kernel.measurable_kernel_prodMk_left (κ := K) (measurable_shell n hU m)).ennreal_toReal

lemma hit_nonneg (U : Set X) (m : ℝ) (p z : X) : 0 ≤ hit ν n U m p z :=
  measureReal_nonneg

lemma hit_le_one (U : Set X) (m : ℝ) (p z : X) : hit ν n U m p z ≤ 1 :=
  measureReal_le_one

/-- In the near case the shell forces a different coordinate to be far. -/
theorem hit_le_union (hQ : MeasurableSet Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q) (hm : 4 ≤ m) (hnear : dist p z < m / 4) :
    hit ν n U m p z ≤ n * (posterior ν z).real (far Q m z) := by
  let A := fun i : Fin n => (Function.eval i : (Fin n → X) → X) ⁻¹' far Q m z
  have hs : shell n U m p z ⊆ ⋃ i, A i := by
    rintro y ⟨hz, -, hy, h | ⟨i, hi⟩⟩
    · linarith
    · exact mem_iUnion.mpr ⟨i, hloc z hz (Metric.mem_ball.mpr (hy i)), hi⟩
  have heval (i : Fin n) : (iid (posterior ν) n z).real (A i) =
      (posterior ν z).real (far Q m z) :=
    congrArg ENNReal.toReal ((measurePreserving_eval
      (fun _ : Fin n => posterior ν z) i).measure_preimage
      (measurableSet_far hQ).nullMeasurableSet)
  refine le_trans (measureReal_mono (μ := iid (posterior ν) n z) hs)
    ((measureReal_iUnion_fintype_le A).trans ?_)
  simp [heval]

theorem hit_near_le (hJ : MeasurableSet J) (hQ : MeasurableSet Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hp : p ∈ J) (hm : 4 ≤ m) (hnear : dist p z < m / 4) :
    hit ν n U m p z ≤ n * (exp (-(5 / 32) * m ^ 2) * (ν.real Q / ν.real J)) := by
  refine (hit_le_union ν n hQ hloc hm hnear).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (posterior_far_le ν hJ hQ hd hpos hp (by linarith) hnear).trans ?_
  rw [mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_right (exp_ratio_le hm) (by positivity)

/-- Forward kernel with reference measure `ρ`. Under `Normalized ρ` it is a probability kernel. -/
def observation (ρ : Measure X) [SFinite ρ] : Kernel X X where
  toFun p := ρ.withDensity (fun z => ENNReal.ofReal (weight p z))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ ?_
    intro s hs
    simp_rw [withDensity_apply _ hs]
    exact measurable_weight.ennreal_ofReal.lintegral_prod_right'

variable (ρ : Measure X) [SFinite ρ]

/-- Unit integral of the likelihood in the observation variable. -/
def Normalized : Prop := ∀ p, (∫ z, weight p z ∂ρ) = 1

omit [BorelSpace X] [SecondCountableTopology X] [SFinite ρ] in
lemma integrable_forward (hρ : Normalized ρ) (p : X) : Integrable (weight p) ρ :=
  Integrable.of_integral_ne_zero (by rw [show (∫ z, weight p z ∂ρ) = 1 from hρ p]; norm_num)

lemma observation_markov (hρ : Normalized ρ) : IsMarkovKernel (observation ρ) := by
  constructor
  intro p
  constructor
  change ρ.withDensity (fun z => ENNReal.ofReal (weight p z)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_forward ρ hρ p)
      (ae_of_all _ fun z => (weight_pos p z).le), hρ p, ENNReal.ofReal_one]

lemma integral_observation (p : X) (f : X → ℝ) :
    (∫ z, f z ∂observation ρ p) = ∫ z, weight p z * f z ∂ρ := by
  change (∫ z, f z ∂ρ.withDensity (fun z => ENNReal.ofReal (weight p z))) = _
  have hw : Measurable (weight p) := measurable_weight.comp measurable_prodMk_left
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (weight_pos _ _).le, smul_eq_mul]

/-- The observation marginal under the prior. -/
def marginal : Measure X := ρ.withDensity (fun z => ENNReal.ofReal (evidence ν z))

omit [SFinite ρ] in
lemma integral_marginal (f : X → ℝ) :
    (∫ z, f z ∂marginal ν ρ) = ∫ z, evidence ν z * f z ∂ρ := by
  rw [marginal, integral_withDensity_eq_integral_toReal_smul
    (measurable_evidence ν).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (evidence_pos ν _).le, smul_eq_mul]

/-- Integrate the near and far cases in the observation. -/
theorem hit_integral_split (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hJ : MeasurableSet J) (hQ : MeasurableSet Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hp : p ∈ J) (hm : 4 ≤ m) :
    (∫ z, hit ν n U m p z ∂observation ρ p) ≤
      (observation ρ p).real {z | m / 4 ≤ dist p z} +
        n * (exp (-(5 / 32) * m ^ 2) * (ν.real Q / ν.real J)) := by
  let := observation_markov ρ hρ
  let T := {z | m / 4 ≤ dist p z}
  have ht : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
  let c := (n : ℝ) * (exp (-(5 / 32) * m ^ 2) * (ν.real Q / ν.real J))
  have hi : Integrable (hit ν n U m p) (observation ρ p) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((measurable_hit ν n hU m).comp measurable_prodMk_left).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hit_nonneg ν n U m p z)]
      exact hit_le_one ν n U m p z
  have hiT : Integrable (T.indicator (1 : X → ℝ)) (observation ρ p) :=
    (integrable_const (1 : ℝ)).indicator ht
  calc
    _ ≤ ∫ z, T.indicator (1 : X → ℝ) z + c ∂observation ρ p := by
      refine integral_mono hi (hiT.add (integrable_const c)) ?_
      intro z
      by_cases hz : z ∈ T
      · simp only [indicator_of_mem hz, Pi.one_apply]
        exact (hit_le_one ν n U m p z).trans (le_add_of_nonneg_right (by unfold c; positivity))
      · simp only [indicator_of_notMem hz, zero_add]
        exact hit_near_le ν n hJ hQ hloc hd hpos hp hm (lt_of_not_ge hz)
    _ = _ := by
      rw [integral_add hiT (integrable_const c), integral_indicator_one ht, integral_const]
      simp [c, T]

/-- Rate and prefactor in the gain, given a tail bound with constants `A` and `b`. -/
def rate (b : ℝ) := min b (5 / 32)

def prefactor (n : ℕ) (A : ℝ) := max (A + n) (exp (5 / 2))

lemma rate_pos {b : ℝ} (hb : 0 < b) : 0 < rate b := lt_min hb (by norm_num)

lemma prefactor_pos (A : ℝ) : 0 < prefactor n A :=
  (exp_pos _).trans_le (le_max_right _ _)

def gainFactor (n : ℕ) (A b m : ℝ) (q j : ℝ) : ℝ :=
  min 1 (prefactor n A * exp (-rate b * m ^ 2) * q / j)

lemma small_shell_le {q j : ℝ} (hj : 0 < j) (hjq : j ≤ q) (A b : ℝ)
    (hm : 0 ≤ m) (hm' : m ≤ 4) :
    1 ≤ prefactor n A * exp (-rate b * m ^ 2) * q / j := by
  have he : 1 ≤ exp (5 / 2) * exp (-rate b * m ^ 2) := by
    rw [← exp_add, one_le_exp_iff]
    have hb : rate b ≤ 5 / 32 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg m)]
  rw [mul_div_assoc]
  exact one_le_mul_of_one_le_of_one_le
    (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
    ((one_le_div hj).mpr hjq)

lemma large_shell_le {q j A b : ℝ} (hj : 0 < j) (hjq : j ≤ q) (hA : 0 ≤ A) (m : ℝ) :
    A * exp (-b * m ^ 2) + n * (exp (-(5 / 32) * m ^ 2) * (q / j)) ≤
      prefactor n A * exp (-rate b * m ^ 2) * q / j := by
  have h₁ : exp (-b * m ^ 2) ≤ exp (-rate b * m ^ 2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have h₂ : exp (-(5 / 32) * m ^ 2) ≤ exp (-rate b * m ^ 2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))
  have hq : 1 ≤ q / j := (one_le_div hj).mpr hjq
  calc
    _ ≤ A * (exp (-rate b * m ^ 2) * (q / j)) + n * (exp (-rate b * m ^ 2) * (q / j)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (h₁.trans ?_) hA) ?_
      · exact le_mul_of_one_le_right (exp_pos _).le hq
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h₂ (by linarith)) (by positivity)
    _ ≤ _ := by
      rw [← add_mul, mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

variable {A b : ℝ}

/-- Pointwise gain for the conditional experiment given the distinguished input. -/
theorem hit_integral_le (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hJ : MeasurableSet J) (hQ : MeasurableSet Q) (hJQ : J ⊆ Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hp : p ∈ J) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (htail : (observation ρ p).real {z | m / 4 ≤ dist p z} ≤ A * exp (-b * m ^ 2)) :
    (∫ z, hit ν n U m p z ∂observation ρ p) ≤
      gainFactor n A b m (ν.real Q) (ν.real J) := by
  let := observation_markov ρ hρ
  have h1 : (∫ z, hit ν n U m p z ∂observation ρ p) ≤ 1 := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => hit_nonneg ν n U m p z)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun z => hit_le_one ν n U m p z)) ?_
    simp
  refine le_min h1 ?_
  rcases le_total m 4 with hs | hl
  · exact h1.trans (small_shell_le n hpos (measureReal_mono hJQ) A b hm hs)
  exact (hit_integral_split ν n ρ hρ hU hJ hQ hloc hd hpos hp hl).trans
    ((add_le_add_left htail _).trans (large_shell_le n hpos (measureReal_mono hJQ) hA m))

/-- The gain integrated in the forward sampling order. -/
theorem gain_forward (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hJ : MeasurableSet J) (hQ : MeasurableSet Q) (hJQ : J ⊆ Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hm : 0 ≤ m) (hA : 0 ≤ A)
    (htail : ∀ p ∈ J, (observation ρ p).real {z | m / 4 ≤ dist p z} ≤ A * exp (-b * m ^ 2))
    {ψ : X → ℝ} (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    (∫ p in J, ψ p ^ 2 * (∫ z, hit ν n U m p z ∂observation ρ p) ∂ν) ≤
      gainFactor n A b m (ν.real Q) (ν.real J) * ∫ p in J, ψ p ^ 2 ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (sq_nonneg _)
    (integral_nonneg fun z => hit_nonneg ν n U m p z)) (hψ.const_mul _) ?_
  filter_upwards [ae_restrict_mem hJ] with p hp
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hit_integral_le ν n ρ hρ hU hJ hQ hJQ hloc hd hpos hp hm hA (htail p hp)) (sq_nonneg _)

open scoped ProbabilityTheory

/-- The density used for observations really is the distribution of the output of the channel. -/
theorem marginal_eq_comp : marginal ν ρ = observation ρ ∘ₘ ν := by
  ext s hs
  rw [marginal, withDensity_apply _ hs, Measure.bind_apply hs (observation ρ).aemeasurable]
  have he (z : X) : ENNReal.ofReal (evidence ν z) =
      ∫⁻ p, ENNReal.ofReal (weight p z) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_weight ν z)
      (ae_of_all _ fun p => (weight_pos p z).le)
  have ho (p : X) : observation ρ p s = ∫⁻ z in s, ENNReal.ofReal (weight p z) ∂ρ :=
    withDensity_apply _ hs
  simp_rw [he, ho]
  exact (lintegral_lintegral_swap (f := fun p z => ENNReal.ofReal (weight p z))
    measurable_weight.ennreal_ofReal.aemeasurable).symm

lemma marginal_probability (hρ : Normalized ρ) : IsProbabilityMeasure (marginal ν ρ) := by
  let := observation_markov ρ hρ
  rw [marginal_eq_comp]
  infer_instance

/-- Cancellation of the normalizing integral in Bayes' formula. -/
lemma evidence_mul_posterior (z : X) (J : Set X) (f : X → ℝ) :
    evidence ν z * (∫ p in J, f p ∂posterior ν z) = ∫ p in J, weight p z * f p ∂ν := by
  change evidence ν z * (∫ p in J, f p ∂ν.tilted (fun p => -(dist p z) ^ 2 / 2)) = _
  rw [setIntegral_tilted, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change evidence ν z * (weight p z / evidence ν z * f p) = _
  rw [← mul_assoc, mul_div_cancel₀ _ (evidence_pos ν z).ne']

omit [IsProbabilityMeasure ν] in
/-- Absolute integrability required for changing the order of sampling. -/
lemma integrable_weighted (hρ : Normalized ρ) {ψ : X → ℝ}
    (hψm : Measurable ψ) (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    Integrable (fun x : X × X => ψ x.1 ^ 2 * weight x.1 x.2) ((ν.restrict J).prod ρ) := by
  have hm : Measurable (fun x : X × X => ψ x.1 ^ 2 * weight x.1 x.2) :=
    ((hψm.comp measurable_fst).pow_const (2 : ℕ)).mul measurable_weight
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun p => ?_, ?_⟩
  · exact (integrable_forward ρ hρ p).const_mul (ψ p ^ 2)
  · have he (p : X) : (∫ z, ‖ψ p ^ 2 * weight p z‖ ∂ρ) = ψ p ^ 2 := by
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ψ p)),
        abs_of_pos (weight_pos p _), integral_const_mul, hρ p, mul_one]
    simpa only [he] using (show Integrable (fun p => ψ p ^ 2) (ν.restrict J) from hψ)

/-- Swap between sampling an observation and then the distinguished posterior
draw, and sampling an input and its noisy observation. The bounded measurable
factor can depend on both. -/
theorem bayes_swap (hρ : Normalized ρ) {ψ : X → ℝ}
    (hψm : Measurable ψ) (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν)
    {F : X → X → ℝ} (hF : Measurable (Function.uncurry F)) (hb : ∀ p z, ‖F p z‖ ≤ 1) :
    (∫ z, ∫ p in J, ψ p ^ 2 * F p z ∂posterior ν z ∂marginal ν ρ) =
      ∫ p in J, ψ p ^ 2 * (∫ z, F p z ∂observation ρ p) ∂ν := by
  have hi : Integrable (Function.uncurry (fun p z => ψ p ^ 2 * weight p z * F p z))
      ((ν.restrict J).prod ρ) :=
    (integrable_weighted ν ρ hρ hψm hψ).mul_bdd hF.aestronglyMeasurable
      (ae_of_all _ fun x => hb x.1 x.2)
  rw [integral_marginal]
  calc
    _ = ∫ z, ∫ p in J, ψ p ^ 2 * weight p z * F p z ∂ν ∂ρ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [evidence_mul_posterior]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      ring
    _ = ∫ p in J, ∫ z, ψ p ^ 2 * weight p z * F p z ∂ρ ∂ν :=
      (integral_integral_swap hi).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [integral_observation, mul_assoc, integral_const_mul]

/-- Gain for the posterior expectation with a distinguished sample. -/
theorem gain_posterior (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hJ : MeasurableSet J) (hQ : MeasurableSet Q) (hJQ : J ⊆ Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hm : 0 ≤ m) (hA : 0 ≤ A)
    (htail : ∀ p ∈ J, (observation ρ p).real {z | m / 4 ≤ dist p z} ≤ A * exp (-b * m ^ 2))
    {ψ : X → ℝ} (hψm : Measurable ψ) (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    (∫ z, ∫ p in J, ψ p ^ 2 * hit ν n U m p z ∂posterior ν z ∂marginal ν ρ) ≤
      gainFactor n A b m (ν.real Q) (ν.real J) * ∫ p in J, ψ p ^ 2 ∂ν := by
  rw [bayes_swap ν ρ hρ hψm hψ (measurable_hit ν n hU m)]
  · exact gain_forward ν n ρ hρ hU hJ hQ hJQ hloc hd hpos hm hA htail hψ
  intro p z
  rw [Real.norm_eq_abs, abs_of_nonneg (hit_nonneg ν n U m p z)]
  exact hit_le_one ν n U m p z

/-- Joint law of the observation and all `n+1` conditionally iid draws. -/
def joint := marginal ν ρ ⊗ₘ iid (posterior ν) (n + 1)

lemma joint_probability (hρ : Normalized ρ) : IsProbabilityMeasure (joint ν n ρ) := by
  let := marginal_probability ν ρ hρ
  unfold joint
  infer_instance

variable {n : ℕ} (i : Fin (n + 1))

/-- Every coordinate of the posterior sample has the original law. -/
theorem sample_preserving (hρ : Normalized ρ) :
    MeasurePreserving (fun x : X × (Fin (n + 1) → X) => x.2 i) (joint ν n ρ) ν := by
  let := marginal_probability ν ρ hρ
  let := joint_probability ν n ρ hρ
  have hme : Measurable (fun x : X × (Fin (n + 1) → X) => x.2 i) := by fun_prop
  refine ⟨hme, ?_⟩
  ext s hs
  rw [Measure.map_apply hme hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let B := (fun x : X × (Fin (n + 1) → X) => x.2 i) ⁻¹' s
  change (joint ν n ρ).real B = ν.real s
  have hB : MeasurableSet B := hme hs
  have hi : Integrable (B.indicator (1 : X × (Fin (n + 1) → X) → ℝ)) (joint ν n ρ) :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [← integral_indicator_one hB, joint, Measure.integral_compProd (μ := marginal ν ρ) hi]
  have hBayes := bayes_swap ν ρ hρ (ψ := fun _ => 1) (J := s) measurable_const
    (integrable_const _).integrableOn (F := fun _ _ => 1) measurable_const (by simp)
  let := observation_markov ρ hρ
  calc
    _ = ∫ z, ∫ _p in s, (1 : ℝ) ^ 2 * 1 ∂posterior ν z ∂marginal ν ρ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      let C := (Function.eval i : (Fin (n + 1) → X) → X) ⁻¹' s
      have hC : MeasurableSet C := measurable_pi_apply i hs
      have he : (iid (posterior ν) (n + 1) z).real C = (posterior ν z).real s :=
        congrArg ENNReal.toReal ((measurePreserving_eval
          (fun _ : Fin (n + 1) => posterior ν z) i).measure_preimage hs.nullMeasurableSet)
      change (∫ y, C.indicator (1 : (Fin (n + 1) → X) → ℝ) y
          ∂iid (posterior ν) (n + 1) z) = _
      rw [integral_indicator_one hC, he]
      simp
    _ = _ := hBayes.trans (by simp)

/-- The shell in all coordinates, localized to `U` and to sample `i` lying in `J`. -/
def event (U J : Set X) (m : ℝ) : Set (X × (Fin (n + 1) → X)) :=
  {x | x.1 ∈ U ∧ x.2 i ∈ J ∧ (∀ j, dist (x.2 j) x.1 < m) ∧
    ∃ j, m - 1 ≤ dist (x.2 j) x.1}

lemma measurable_event (hU : MeasurableSet U) (hJ : MeasurableSet J) (m : ℝ) :
    MeasurableSet (event i U J m) := by
  unfold event
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  refine (hU.preimage measurable_fst).inter (.inter ?_ (.inter
    (.iInter fun j : Fin (n + 1) => ?_) (.iUnion fun j : Fin (n + 1) => ?_)))
  · exact hJ.preimage (show Measurable (fun x : X × (Fin (n + 1) → X) => x.2 i) by fun_prop)
  · apply measurableSet_lt <;> fun_prop
  · apply measurableSet_le <;> fun_prop

lemma integrable_posterior (hJ : MeasurableSet J) {ψ : X → ℝ}
    (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) (z : X) :
    Integrable (J.indicator (fun p => ψ p ^ 2)) (posterior ν z) := by
  apply (integrable_tilted_iff (f := fun p => -(dist p z) ^ 2 / 2) (integrable_weight ν z) _).mpr
  refine ((integrable_indicator_iff hJ).mpr hψ).bdd_mul (f := fun p => weight p z)
    (integrable_weight ν z).aestronglyMeasurable (c := 1) ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
    exact weight_le_one p z

/-- Split any one coordinate from the iid sample, leaving the exact conditional
shell probability over the other coordinates. -/
lemma split_sample (hU : MeasurableSet U) (hJ : MeasurableSet J)
    {ψ : X → ℝ} (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) (z : X) :
    (∫ y, (event i U J m).indicator (fun x => ψ (x.2 i) ^ 2) (z, y)
        ∂iid (posterior ν) (n + 1) z) =
      ∫ p in J, ψ p ^ 2 * hit ν n U m p z ∂posterior ν z := by
  let S := {a : X × (Fin n → X) | a.2 ∈ shell n U m a.1 z}
  have hS : MeasurableSet S :=
    (measurable_shell n hU m).preimage
      (show Measurable (fun a : X × (Fin n → X) => ((a.1, z), a.2)) by fun_prop)
  let f := S.indicator (fun a => J.indicator (fun p => ψ p ^ 2) a.1)
  have hf : Integrable f ((posterior ν z).prod (iid (posterior ν) n z)) :=
    ((integrable_posterior ν hJ hψ z).comp_fst _).indicator hS
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
  calc
    _ = ∫ y, f (e y) ∂iid (posterior ν) (n + 1) z := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (event i U J m).indicator (fun x => ψ (x.2 i) ^ 2) (z, y) =
        f (y i, fun j => y (i.succAbove j))
      classical
      simp only [event, f, S, shell, indicator, mem_ofPred_eq, i.forall_iff_succAbove,
        i.exists_iff_succAbove]
      split_ifs <;> first | rfl | tauto
    _ = ∫ a, f a ∂(posterior ν z).prod (iid (posterior ν) n z) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => posterior ν z) i).integral_comp' f
    _ = _ := by
      rw [integral_prod f hf, ← integral_indicator hJ]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hs : MeasurableSet (shell n U m p z) := hS.preimage measurable_prodMk_left
      change (∫ y, (shell n U m p z).indicator (fun _ => J.indicator (fun q => ψ q ^ 2) p) y
        ∂iid (posterior ν) n z) = J.indicator (fun q => ψ q ^ 2 * hit ν n U m q z) p
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]
      by_cases hp : p ∈ J <;> simp [hp, hit]

/-- Integrability on the localized event only requires square integrability on `J`. -/
lemma integrable_event (hρ : Normalized ρ) (hU : MeasurableSet U) (hJ : MeasurableSet J)
    {ψ : X → ℝ} (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    Integrable ((event i U J m).indicator (fun x => ψ (x.2 i) ^ 2)) (joint ν n ρ) := by
  have hi := (integrable_indicator_iff hJ).mpr hψ
  have hj := ((sample_preserving ν ρ i hρ).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine (hj.indicator (measurable_event i hU hJ m)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ event i U J m
  · simp [hx, hx.2.1]
  · simp [hx]

/-- Exact reduction from the joint expectation to the posterior calculation. -/
theorem joint_integral_eq (hρ : Normalized ρ) (hU : MeasurableSet U) (hJ : MeasurableSet J)
    {ψ : X → ℝ} (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    (∫ x in event i U J m, ψ (x.2 i) ^ 2 ∂joint ν n ρ) =
      ∫ z, ∫ p in J, ψ p ^ 2 * hit ν n U m p z ∂posterior ν z ∂marginal ν ρ := by
  let := marginal_probability ν ρ hρ
  have hi := integrable_event ν ρ i (m := m) hρ hU hJ hψ
  rw [← integral_indicator (measurable_event i hU hJ m), joint,
    Measure.integral_compProd (μ := marginal ν ρ) hi]
  exact integral_congr_ae (ae_of_all _ fun z => split_sample ν i hU hJ hψ z)

/-- Section 4, equation (4.5), for an abstract standardized distance and a
Gaussian channel with a tail estimate at threshold `m/4`. Here `U` denotes
the allowed observation region and `n` counts the other samples. -/
theorem gain (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hJ : MeasurableSet J) (hQ : MeasurableSet Q) (hJQ : J ⊆ Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hpos : 0 < ν.real J)
    (hm : 0 ≤ m) (hA : 0 ≤ A)
    (htail : ∀ p ∈ J, (observation ρ p).real {z | m / 4 ≤ dist p z} ≤ A * exp (-b * m ^ 2))
    {ψ : X → ℝ} (hψm : Measurable ψ) (hψ : IntegrableOn (fun p => ψ p ^ 2) J ν) :
    (∫ x in event i U J m, ψ (x.2 i) ^ 2 ∂joint ν n ρ) ≤
      min 1 (prefactor n A * exp (-rate b * m ^ 2) * ν.real Q / ν.real J) *
        ∫ p in J, ψ p ^ 2 ∂ν := by
  rw [joint_integral_eq ν ρ i hρ hU hJ hψ]
  exact gain_posterior ν n ρ hρ hU hJ hQ hJQ hloc hd hpos hm hA htail hψm hψ

section Euclidean

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Volume scaled by the standard Gaussian normalizing constant. -/
def reference : Measure V :=
  ENNReal.ofReal (((2 * π) ^ (Module.finrank ℝ V / 2 : ℝ))⁻¹) • volume

instance reference_sfinite : SFinite (reference V) := by
  unfold reference
  infer_instance

variable {V}

/-- Integrating a translated quadratic exponential against the reference measure. -/
lemma integral_gaussian {a : ℝ} (ha : 0 < a) (p : V) :
    (∫ z, exp (-a * dist p z ^ 2) ∂reference V) =
      (1 / (2 * a)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
  rw [reference, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [dist_eq_norm]
  rw [integral_sub_left_eq_self (fun v : V => exp (-a * ‖v‖ ^ 2)) volume p,
    GaussianFourier.integral_rexp_neg_mul_sq_norm ha, mul_comm, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem reference_normalized : Normalized (reference V) := by
  intro p
  have he (z : V) : weight p z = exp (-(1 / 2) * dist p z ^ 2) := by
    unfold weight
    congr 1
    ring
  simp_rw [he]
  rw [integral_gaussian (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Tail of the standardized Gaussian via a second Gaussian with doubled variance. -/
theorem gaussian_tail (p : V) (hm : 0 ≤ m) :
    (observation (reference V) p).real {z | m / 4 ≤ dist p z} ≤
      (2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) * exp (-(1 / 64) * m ^ 2) := by
  let T := {z | m / 4 ≤ dist p z}
  have ht : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
  have he : (∫ z, exp (-(1 / 4) * dist p z ^ 2) ∂reference V) =
      (2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) := by
    rw [integral_gaussian (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have hi : Integrable (fun z => exp (-(1 / 4) * dist p z ^ 2)) (reference V) :=
    Integrable.of_integral_ne_zero (he ▸ by positivity)
  rw [← integral_indicator_one ht, integral_observation, ← he, ← integral_mul_const]
  refine integral_mono_of_nonneg ?_ (hi.mul_const _) ?_
  · refine ae_of_all _ fun z => mul_nonneg (weight_pos p z).le ?_
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ T
  · simp only [indicator_of_mem hz, Pi.one_apply, mul_one, weight, ← exp_add, exp_le_exp]
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m / 4)
      (show m / 4 ≤ dist p z from hz) 2]
  · simp only [indicator_of_notMem hz, mul_zero]
    positivity

variable (μ : Measure V) [IsProbabilityMeasure μ] {J Q U : Set V}

/-- The standardized Gaussian version of (4.5). The rate is `1/64` and the
prefactor depends only on the dimension and number of samples. A null box
gives zero on both sides, with the usual Lean convention for division. -/
theorem gaussian_gain (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (hQ : MeasurableSet Q) (hJQ : J ⊆ Q) (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hm : 0 ≤ m)
    {ψ : V → ℝ} (hψm : Measurable ψ) (hψ : IntegrableOn (fun p => ψ p ^ 2) J μ) :
    (∫ x in event i U J m, ψ (x.2 i) ^ 2 ∂joint μ n (reference V)) ≤
      min 1 (max ((2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) + n) (exp (5 / 2)) *
        exp (-(1 / 64) * m ^ 2) * μ.real Q / μ.real J) * ∫ p in J, ψ p ^ 2 ∂μ := by
  rcases (measureReal_nonneg (μ := μ) (s := J)).eq_or_lt with hj | hj
  · have h0 : μ J = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hj.symm
    have hpre := (sample_preserving μ (reference V) i reference_normalized).measure_preimage
      hJ.nullMeasurableSet
    have hev : joint μ n (reference V) (event i U J m) = 0 :=
      measure_mono_null (fun _ hx => hx.2.1) (hpre.trans h0)
    rw [setIntegral_measure_zero _ hev, setIntegral_measure_zero _ h0, mul_zero]
  have hrate : rate (1 / 64) = 1 / 64 := min_eq_left (by norm_num)
  simpa only [hrate, prefactor] using
    gain μ (reference V) i reference_normalized hU hJ hQ hJQ hloc hd hj hm
      (A := (2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ)) (b := 1 / 64) (by positivity)
      (fun p _ => gaussian_tail p hm) hψm hψ

/-- The test function for the small-deviation branch. `spatial` can also undo
the spatial standardization before evaluating the distance to `P`. -/
def clippedDistance {Y : Type*} [PseudoMetricSpace Y] (spatial : V → Y) (P : Set Y)
    (L η : ℝ) (p : V) : ℝ := min (Metric.infDist (spatial p) P / L) η

/-- Application to the clipped distance, requiring no separate measurability
or integrability assumption on the test function. -/
theorem gaussian_gain_clipped (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (hQ : MeasurableSet Q) (hJQ : J ⊆ Q) (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (hd : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ 1) (hm : 0 ≤ m)
    {Y : Type*} [PseudoMetricSpace Y] {spatial : V → Y} (hs : Continuous spatial)
    (P : Set Y) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (∫ x in event i U J m, clippedDistance spatial P L η (x.2 i) ^ 2
        ∂joint μ n (reference V)) ≤
      min 1 (max ((2 : ℝ) ^ (Module.finrank ℝ V / 2 : ℝ) + n) (exp (5 / 2)) *
        exp (-(1 / 64) * m ^ 2) * μ.real Q / μ.real J) *
        ∫ p in J, clippedDistance spatial P L η p ^ 2 ∂μ := by
  have hc : Continuous (clippedDistance spatial P L η) :=
    (((Metric.continuous_infDist_pt P).comp hs).div_const L).min continuous_const
  apply gaussian_gain i μ hU hJ hQ hJQ hloc hd hm hc.measurable
  refine (integrable_const (η ^ 2)).mono' (hc.pow 2).measurable.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (clippedDistance spatial P L η p))]
  exact pow_le_pow_left₀ (le_min (div_nonneg Metric.infDist_nonneg hL.le) hη) (min_le_right _ _) _

end Euclidean

end Vertical.Shell
