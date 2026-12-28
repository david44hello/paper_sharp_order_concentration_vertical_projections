-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.SmallBoxBase

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical.SmallBox
open GridGeometry Standardize

variable {d b : ℕ} {G : Geometry d b} {μ ν : Measure (Point d b)}
  {g ψ : Point d b → ℝ} {l U M r m e C : ℝ} {h s : ℕ}
  {t j : Shift d b} {a c : Index d b} {S J Q : Set (Point d b)}
  {center : Space d} {V : Submodule ℝ (Space d)}

theorem error_nonneg : 0 ≤ error G j μ g s S :=
  tsum_nonneg fun k => mul_nonneg (LocalRoot.dyadic_nonneg k)
    (integral_nonneg fun _ => Mart.increment_nonneg)

variable [IsLocallyFiniteMeasure μ]

theorem integral_avg (hg : Integrable g μ) (G : Geometry d b) (j : Shift d b) (k : ℕ) :
    (∫ p, Mart.avg G j μ g k p ∂μ) = ∫ p, g p ∂μ := by
  have h₁ := hasSum_integral_iUnion (measurableSet_box G j k) (pairwise_disjoint G j k)
    (Mart.integrable_avg j G hg k).integrableOn
  have h₂ := hasSum_integral_iUnion (measurableSet_box G j k) (pairwise_disjoint G j k)
    hg.integrableOn
  simp only [box_cover, setIntegral_univ, Mart.setIntegral_avg] at h₁ h₂
  exact h₁.unique h₂

theorem increment_bound (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (G : Geometry d b) (j : Shift d b) (k : ℕ) (S : Set (Point d b)) :
    (∫ p in S, Mart.increment G j μ g k p ∂μ) ≤ 2 * ∫ p, g p ∂μ := by
  have h₁ := Mart.integrable_avg j G hg (k+1)
  have h₂ := Mart.integrable_avg j G hg k
  calc
    _ ≤ ∫ p, Mart.increment G j μ g k p ∂μ :=
      setIntegral_le_integral (Mart.integrable_increment j G hg k)
        (Filter.Eventually.of_forall fun _ => Mart.increment_nonneg)
    _ ≤ ∫ p, Mart.avg G j μ g (k+1) p + Mart.avg G j μ g k p ∂μ := by
      refine integral_mono (Mart.integrable_increment j G hg k) (h₁.add h₂) fun p => ?_
      dsimp only [Mart.increment]
      nlinarith only [Real.sq_sqrt (Mart.avg_nonneg (G := G) (j := j) (h := k + 1)
        (μ := μ) (x := p) hg₀), Real.sq_sqrt (Mart.avg_nonneg (G := G) (j := j)
        (h := k) (μ := μ) (x := p) hg₀),
        mul_nonneg (Real.sqrt_nonneg (Mart.avg G j μ g (k+1) p))
          (Real.sqrt_nonneg (Mart.avg G j μ g k p))]
    _ = _ := by rw [integral_add h₁ h₂, integral_avg hg, integral_avg hg, two_mul]

theorem summable_error (hg : Integrable g μ) (hg₀ : 0 ≤ g) (G : Geometry d b)
    (j : Shift d b) (s : ℕ) (S : Set (Point d b)) :
    Summable (fun k : ℕ => LocalRoot.dyadic k *
      ∫ p in S, Mart.increment G j μ g (s + k) p ∂μ) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (LocalRoot.dyadic_nonneg k)
    (integral_nonneg fun _ => Mart.increment_nonneg)) ?_
    (LocalRoot.hasSum_dyadic.summable.mul_right (2 * ∫ p, g p ∂μ))
  intro k
  exact mul_le_mul_of_nonneg_left (increment_bound hg hg₀ G j (s+k) S)
    (LocalRoot.dyadic_nonneg k)

omit [IsLocallyFiniteMeasure μ] in
theorem sum_boxes_le {F : Finset (Index d b)} (hF : ∀ c ∈ F, box G j s c ⊆ Q)
    {f : Point d b → ℝ} (hi : IntegrableOn f Q μ) (hn : 0 ≤ f) :
    (∑ c ∈ F, ∫ p in box G j s c, f p ∂μ) ≤ ∫ p in Q, f p ∂μ := by
  rw [← integral_biUnion_finset F (fun i _ => measurableSet_box G j s i)
    ((pairwise_disjoint G j s).set_pairwise (F : Set (Index d b)))
    (fun c hc => hi.mono_set (hF c hc))]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall (show (⋃ c ∈ F, box G j s c) ⊆ Q from
      iUnion₂_subset hF))

theorem sum_error_le (hg : Integrable g μ) (hg₀ : 0 ≤ g) {F : Finset (Index d b)}
    (hF : ∀ c ∈ F, box G j s c ⊆ Q) :
    (∑ c ∈ F, error G j μ g s (box G j s c)) ≤ error G j μ g s Q := by
  have hs := fun c (_ : c ∈ F) => summable_error hg hg₀ G j s (box G j s c)
  unfold error
  rw [← Summable.tsum_finsetSum hs]
  refine Summable.tsum_le_tsum ?_ (summable_sum hs) (summable_error hg hg₀ G j s Q)
  intro k
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_boxes_le hF
    (Mart.integrable_increment j G hg (s+k)).integrableOn (fun _ => Mart.increment_nonneg))
    (LocalRoot.dyadic_nonneg k)

end Vertical.SmallBox
end
end
