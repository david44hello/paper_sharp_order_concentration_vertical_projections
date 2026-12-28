-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Shell

@[expose] public section

noncomputable section

/-!
# Localization and summation of Gaussian shells

Each pair consisting of a posterior draw and the observation has the forward
law. This allows the union bound to keep the prior mass of the localization
set. The unrestricted shells partition the entire joint sample space.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory Function

namespace Vertical.Tail

open Vertical.Shell

section PairLaw

/-- Compute the probability of an event by integrating its section probabilities. -/
lemma real_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ]
    {S : Set (A × B)} (hS : MeasurableSet S) :
    (μ ⊗ₘ κ).real S = ∫ a, (κ a).real (Prod.mk a ⁻¹' S) ∂μ := by
  have hi : Integrable (S.indicator (1 : A × B → ℝ)) (μ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, Measure.integral_compProd hi]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_indicator_one (μ := κ a) (hS.preimage measurable_prodMk_left)

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν]
  (ρ : Measure X) [SFinite ρ] {n : ℕ} (i : Fin (n + 1))

/-- Pairing any one of the posterior draws with the observation recovers
the law of the original input followed by the observation kernel. -/
theorem sample_observation_preserving (hρ : Normalized ρ) :
    MeasurePreserving (fun x : X × (Fin (n + 1) → X) => (x.2 i, x.1))
      (joint ν n ρ) (ν ⊗ₘ observation ρ) := by
  let := marginal_probability ν ρ hρ
  let := joint_probability ν n ρ hρ
  let := observation_markov ρ hρ
  let g := fun x : X × (Fin (n + 1) → X) => (x.2 i, x.1)
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨hg, ?_⟩
  ext S hS
  rw [Measure.map_apply hg hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (joint ν n ρ).real (g ⁻¹' S) = (ν ⊗ₘ observation ρ).real S
  rw [joint, real_compProd _ _ (hS.preimage hg), real_compProd _ _ hS]
  let F := fun p z : X => S.indicator (1 : X × X → ℝ) (p, z)
  have hF : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have hb (p z : X) : ‖F p z‖ ≤ 1 := by
    by_cases h : (p, z) ∈ S <;> simp [F, h]
  have he := bayes_swap ν ρ hρ (ψ := fun _ => 1) (J := univ) measurable_const
    (integrable_const _).integrableOn hF hb
  simp only [one_pow, one_mul, setIntegral_univ] at he
  calc
    _ = ∫ z, ∫ p, F p z ∂posterior ν z ∂marginal ν ρ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      let T := (fun p : X => (p, z)) ⁻¹' S
      have hT : MeasurableSet T := hS.preimage measurable_prodMk_right
      have hev := (measurePreserving_eval (fun _ : Fin (n + 1) => posterior ν z) i).measure_preimage
        hT.nullMeasurableSet
      exact (congrArg ENNReal.toReal hev).trans (integral_indicator_one hT).symm
    _ = ∫ p, ∫ z, F p z ∂observation ρ p ∂ν := he
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact integral_indicator_one (μ := observation ρ p) (hS.preimage measurable_prodMk_left)

variable {U Q : Set X} {m a : ℝ}

lemma measurableSet_forward_far (hU : MeasurableSet U) (hQ : MeasurableSet Q) (m : ℝ) :
    MeasurableSet {x : X × X | x.2 ∈ U ∧ x.1 ∈ Q ∧ m - 1 ≤ dist x.1 x.2} := by
  simp only [ofPred_and]
  refine (hU.preimage measurable_snd).inter ((hQ.preimage measurable_fst).inter ?_)
  apply measurableSet_le <;> fun_prop

/-- Restrict the input to the box before taking the forward tail bound. -/
theorem forward_far_le (hρ : Normalized ρ) (hU : MeasurableSet U) (hQ : MeasurableSet Q)
    (ht : ∀ p ∈ Q, (observation ρ p).real {z | m - 1 ≤ dist p z} ≤ a) :
    (ν ⊗ₘ observation ρ).real {x | x.2 ∈ U ∧ x.1 ∈ Q ∧ m - 1 ≤ dist x.1 x.2} ≤
      a * ν.real Q := by
  let := observation_markov ρ hρ
  let S := {x : X × X | x.2 ∈ U ∧ x.1 ∈ Q ∧ m - 1 ≤ dist x.1 x.2}
  have hS : MeasurableSet S := measurableSet_forward_far hU hQ m
  rw [real_compProd ν _ hS]
  calc
    _ ≤ ∫ p, Q.indicator (fun _ => a) p ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
        ((integrable_const a).indicator hQ) (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ Q
      · rw [indicator_of_mem hp]
        have hsub : Prod.mk p ⁻¹' S ⊆ {z | m - 1 ≤ dist p z} := fun _ hx => hx.2.2
        exact (measureReal_mono hsub).trans (ht p hp)
      · have hempty : Prod.mk p ⁻¹' S = ∅ := by ext; simp [S, hp]
        simp [hempty, hp]
    _ = _ := by rw [integral_indicator_const _ hQ, smul_eq_mul, mul_comm]

/-- On the localized shell, some coordinate is in the box and has noise
at least `m - 1`. Independence of the coordinates is unnecessary here. -/
theorem event_le_of_observation_tail (hρ : Normalized ρ) (hU : MeasurableSet U)
    (hQ : MeasurableSet Q) (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q)
    (ht : ∀ p ∈ Q, (observation ρ p).real {z | m - 1 ≤ dist p z} ≤ a) :
    (joint ν n ρ).real (event i U univ m) ≤ (n + 1 : ℝ) * (a * ν.real Q) := by
  let := joint_probability ν n ρ hρ
  let S := {x : X × X | x.2 ∈ U ∧ x.1 ∈ Q ∧ m - 1 ≤ dist x.1 x.2}
  have hS : MeasurableSet S := measurableSet_forward_far hU hQ m
  let A := fun j : Fin (n + 1) =>
    (fun x : X × (Fin (n + 1) → X) => (x.2 j, x.1)) ⁻¹' S
  have hsub : event i U univ m ⊆ ⋃ j, A j := by
    rintro x ⟨hz, -, hall, j, hj⟩
    exact mem_iUnion.mpr ⟨j, hz, hloc _ hz (Metric.mem_ball.mpr (hall j)), hj⟩
  have hA (j : Fin (n + 1)) : (joint ν n ρ).real (A j) ≤ a * ν.real Q := by
    have he := (sample_observation_preserving ν ρ j hρ).measure_preimage hS.nullMeasurableSet
    exact (congrArg ENNReal.toReal he).le.trans (forward_far_le ν ρ hρ hU hQ ht)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  exact (Finset.sum_le_sum (fun j _ => hA j)).trans (by simp)

end PairLaw

/-- The dimensional constant for a single draw. The second term covers
the shells where the lower endpoint is smaller than `m / 4`. -/
def tailFactor (d : ℕ) : ℝ := max ((2 : ℝ) ^ (d / 2 : ℝ)) (exp (1 / 16))

/-- The constant in the localization estimate for `n + 1` samples. -/
def tailConstant (n d : ℕ) : ℝ := (n + 1 : ℝ) * tailFactor d

theorem tailConstant_pos (n d : ℕ) : 0 < tailConstant n d := by
  unfold tailConstant tailFactor
  positivity

section Gaussian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ}

/-- Tail bound at the actual lower endpoint of a shell, including `m = 1`. -/
lemma gaussian_tail_sub_one (p : V) (hm : 1 ≤ m) :
    (observation (reference V) p).real {z | m - 1 ≤ dist p z} ≤
      tailFactor (Module.finrank ℝ V) * exp (-(1 / 64) * m ^ 2) := by
  let := observation_markov (reference V) reference_normalized
  rcases le_or_gt 2 m with h | h
  · have hsub : {z | m - 1 ≤ dist p z} ⊆ {z | m / 4 ≤ dist p z} :=
      fun _ hz => le_trans (by linarith : m / 4 ≤ m - 1) hz
    exact (measureReal_mono hsub).trans ((gaussian_tail p (by linarith : 0 ≤ m)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
  · refine measureReal_le_one.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
    rw [← exp_add, one_le_exp_iff]
    nlinarith

variable (ν : Measure V) [IsProbabilityMeasure ν] {n : ℕ} (i : Fin (n + 1)) {U Q : Set V}

/-- Section 4, (4.3). The localization is in standardized
coordinates. The bound also holds when the box has zero input mass. -/
theorem gaussian_event_le (hU : MeasurableSet U) (hQ : MeasurableSet Q)
    (hloc : ∀ z ∈ U, Metric.ball z m ⊆ Q) (hm : 1 ≤ m) :
    (joint ν n (reference V)).real (event i U univ m) ≤
      tailConstant n (Module.finrank ℝ V) * exp (-(1 / 64) * m ^ 2) * ν.real Q := by
  simpa only [tailConstant, mul_assoc] using
    event_le_of_observation_tail ν (reference V) i reference_normalized hU hQ hloc
      (fun p _ => gaussian_tail_sub_one p hm)

/-- The global shell probability, with no localization. -/
theorem gaussian_event_univ_le (hm : 1 ≤ m) :
    (joint ν n (reference V)).real (event i univ univ m) ≤
      tailConstant n (Module.finrank ℝ V) * exp (-(1 / 64) * m ^ 2) := by
  simpa only [probReal_univ, mul_one] using
    gaussian_event_le ν i MeasurableSet.univ MeasurableSet.univ (fun _ _ => subset_univ _) hm

end Gaussian

section Partition

variable {X : Type*} [PseudoMetricSpace X] (n : ℕ)

/-- A shell with a smaller index excludes the lower endpoint of each
later shell. This is a pointwise disjointness statement. -/
theorem pairwise_disjoint_event :
    Pairwise (Disjoint on fun j : ℕ =>
      event (X := X) (0 : Fin (n + 1)) univ univ ((j : ℝ) + 1)) := by
  refine (pairwise_disjoint_on _).2 ?_
  intro j k hjk
  refine disjoint_left.mpr ?_
  rintro x ⟨-, -, hall, -⟩ ⟨-, -, -, i, hi⟩
  have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
  linarith [hall i]

/-- The floor of the largest distance gives the unique shell index.
There is always a maximizing coordinate, even for `n = 0`. -/
theorem iUnion_event :
    (⋃ j : ℕ, event (X := X) (0 : Fin (n + 1)) univ univ ((j : ℝ) + 1)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  let d := fun i : Fin (n + 1) => dist (x.2 i) x.1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine mem_iUnion.mpr ⟨⌊d i⌋₊, mem_univ _, mem_univ _, fun k => ?_, i, ?_⟩
  · exact (hi k (Finset.mem_univ _)).trans_lt (Nat.lt_floor_add_one _)
  · rw [add_sub_cancel_right]
    exact Nat.floor_le (show 0 ≤ d i from dist_nonneg)

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (ν : Measure X) [IsProbabilityMeasure ν] (ρ : Measure X)
  {W : X × (Fin (n + 1) → X) → ℝ}

/-- The shell integrals sum to the total integral for the joint law.
The real-valued result works for signed integrable weights as well. -/
theorem hasSum_integral_event (hW : Integrable W (joint ν n ρ)) :
    HasSum (fun j : ℕ => ∫ x in event 0 univ univ ((j : ℝ) + 1), W x ∂joint ν n ρ)
      (∫ x, W x ∂joint ν n ρ) := by
  have hs := hasSum_integral_iUnion
    (fun j : ℕ => measurable_event (X := X) (0 : Fin (n + 1))
      MeasurableSet.univ MeasurableSet.univ ((j : ℝ) + 1))
    (pairwise_disjoint_event n) hW.integrableOn
  rwa [iUnion_event, setIntegral_univ] at hs

theorem summable_integral_event (hW : Integrable W (joint ν n ρ)) :
    Summable (fun j : ℕ => ∫ x in event 0 univ univ ((j : ℝ) + 1), W x ∂joint ν n ρ) :=
  (hasSum_integral_event n ν ρ hW).summable

theorem integral_eq_tsum_event (hW : Integrable W (joint ν n ρ)) :
    (∫ x, W x ∂joint ν n ρ) =
      ∑' j : ℕ, ∫ x in event 0 univ univ ((j : ℝ) + 1), W x ∂joint ν n ρ :=
  (hasSum_integral_event n ν ρ hW).tsum_eq.symm

/-- Nonnegative weights can also be summed in the extended nonnegative reals. -/
theorem ofReal_integral_eq_tsum_event (h₀ : ∀ x, 0 ≤ W x) (hW : Integrable W (joint ν n ρ)) :
    ENNReal.ofReal (∫ x, W x ∂joint ν n ρ) =
      ∑' j : ℕ, ENNReal.ofReal (∫ x in event 0 univ univ ((j : ℝ) + 1), W x ∂joint ν n ρ) := by
  rw [integral_eq_tsum_event n ν ρ hW]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg h₀)
    (summable_integral_event n ν ρ hW)

/-- Extended nonnegative weights need no finiteness assumption. -/
theorem lintegral_eq_tsum_event (F : X × (Fin (n + 1) → X) → ℝ≥0∞) :
    (∫⁻ x, F x ∂joint ν n ρ) =
      ∑' j : ℕ, ∫⁻ x in event 0 univ univ ((j : ℝ) + 1), F x ∂joint ν n ρ := by
  have hs := lintegral_iUnion (μ := joint ν n ρ)
    (fun j : ℕ => measurable_event (X := X) (0 : Fin (n + 1))
      MeasurableSet.univ MeasurableSet.univ ((j : ℝ) + 1))
    (pairwise_disjoint_event n) F
  rwa [iUnion_event, setLIntegral_univ] at hs

end Partition

end Vertical.Tail
