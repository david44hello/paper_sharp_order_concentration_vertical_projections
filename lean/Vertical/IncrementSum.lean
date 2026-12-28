-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Mart
public import Vertical.SmallBoxBase
public import Vertical.WeightedPackingBase

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Vertical.IncrementSum
open GridGeometry LocalRoot

variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)}
    {g : Point d b → ℝ} {j : Shift d b} {s : ℕ} {S T : Set (Point d b)}
    {l U M K : ℝ}

/-- Sum the whole-space increment errors over the translated grids. -/
def total (G : Geometry d b) (μ : Measure (Point d b)) (g : Point d b → ℝ) (s : ℕ) : ℝ :=
  ∑ j : Shift d b, SmallBox.error G j μ g s Set.univ

/-- The number of grids times the sum of the dyadic weights. -/
def C (_G : Geometry d b) : ℝ :=
  (Fintype.card (Shift d b) : ℝ) * (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹

theorem weightSum_pos : 0 < (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹ :=
  inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))

theorem C_pos (G : Geometry d b) : 0 < C G := by
  unfold C
  rw [card_shift]
  exact mul_pos (by positivity) weightSum_pos

theorem error_nonneg : 0 ≤ SmallBox.error G j μ g s S :=
  tsum_nonneg fun k => mul_nonneg (dyadic_nonneg k)
    (integral_nonneg fun _ => Mart.increment_nonneg)

theorem total_nonneg : 0 ≤ total G μ g s :=
  Finset.sum_nonneg fun _ _ => error_nonneg

theorem error_univ_eq (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (s : ℕ) :
    SmallBox.error G j μ g s univ = ∑' k, dyadic k * Mart.D G j μ g (s + k) := by
  simp only [SmallBox.error, setIntegral_univ, Mart.D]

/-! ### Summation over the starting generation -/

/-- Each pair of starting generation and offset selects a distinct term of the
product of the weight series and the increment series. -/
theorem error_univ_bounds (hD : Summable (Mart.D G j μ g)) :
    Summable (fun s => SmallBox.error G j μ g s univ) ∧
    (∑' s, SmallBox.error G j μ g s univ) ≤
      (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹ * ∑' n, Mart.D G j μ g n := by
  let e : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 + p.2)
  have he : Function.Injective e := by
    rintro ⟨s, k⟩ ⟨t, m⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; omega) h.1
  have hp := hasSum_dyadic.summable.mul_of_nonneg hD dyadic_nonneg
    (fun _ => Mart.D_nonneg)
  have hsk := hp.comp_injective he
  simp only [error_univ_eq]
  refine ⟨hsk.prod, ?_⟩
  calc
    _ = ∑' p : ℕ × ℕ, dyadic (e p).1 * Mart.D G j μ g (e p).2 := hsk.tsum_prod.symm
    _ ≤ ∑' p : ℕ × ℕ, dyadic p.1 * Mart.D G j μ g p.2 :=
      hsk.tsum_le_tsum_of_inj e he
        (fun p _ => mul_nonneg (dyadic_nonneg p.1) Mart.D_nonneg) (fun _ => le_rfl) hp
    _ = _ := by rw [← hasSum_dyadic.summable.tsum_mul_tsum hD hp, hasSum_dyadic.tsum_eq]

/-- Sum over grids with any common upper bound on the series of increments. -/
theorem bounds_of_D {B : ℝ} (hD : ∀ j, Summable (Mart.D G j μ g))
    (hB : ∀ j, (∑' n, Mart.D G j μ g n) ≤ B) :
    Summable (total G μ g) ∧ (∑' s, total G μ g s) ≤ C G * B := by
  have ht : HasSum (total G μ g)
      (∑ j : Shift d b, ∑' s, SmallBox.error G j μ g s univ) :=
    hasSum_sum fun j _ => (error_univ_bounds (hD j)).1.hasSum
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  calc
    _ ≤ ∑ _j : Shift d b, (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹ * B :=
      Finset.sum_le_sum fun j _ => (error_univ_bounds (hD j)).2.trans
        (mul_le_mul_of_nonneg_left (hB j) weightSum_pos.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, mul_assoc]

section Admissible

variable (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0)
include hμ hD hk hg hs

/-- The increment part of the martingale estimate only uses the entropy term
in the cost. The additive unit is unnecessary here. -/
theorem bounds :
    Summable (total G μ g) ∧
    (∑' s, total G μ g s) ≤ C G * (cost μ g (K * U) - 1) := by
  let := hμ.locallyFinite
  refine bounds_of_D (fun j => (Mart.martingale_admissible j hμ hD hk hg hs).1) ?_
  intro j
  rw [cost, add_sub_cancel_left]
  exact (Mart.input_of_admissible j hμ hD hk hg hs).tsum_D_le

theorem summable_total : Summable (total G μ g) :=
  (bounds hμ hD hk hg hs).1

theorem tsum_total_le :
    (∑' s, total G μ g s) ≤ C G * cost μ g (K * U) :=
  (bounds hμ hD hk hg hs).2.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (C_pos G).le)

end Admissible

/-! ### Additivity at a fixed generation -/

section Local

variable [IsLocallyFiniteMeasure μ]

/-- The error series at a fixed starting generation converges even for a signed
integrable function. Use the averages of its absolute value at both levels. -/
theorem D_le (G : Geometry d b) (j : Shift d b) (hg : Integrable g μ) (n : ℕ) :
    Mart.D G j μ g n ≤ 2 * ∫ x, |g x| ∂μ := by
  let v := fun x => |g x|
  have hv : Integrable v μ := hg.abs
  have hsqrt (m : ℕ) (x : Point d b) :
      (Real.sqrt (Mart.avg G j μ g m x)) ^ 2 ≤ Mart.avg G j μ v m x := by
    rcases le_total 0 (Mart.avg G j μ g m x) with h | h
    · rw [Real.sq_sqrt h]
      exact div_le_div_of_nonneg_right
        (integral_mono hg.integrableOn hv.integrableOn (fun _ => le_abs_self _))
        measureReal_nonneg
    · rw [Real.sqrt_eq_zero_of_nonpos h, zero_pow (by decide : 2 ≠ 0)]
      exact Mart.avg_nonneg (fun _ => abs_nonneg _)
  have ha := Mart.integrable_avg j G hv (n + 1)
  have hb := Mart.integrable_avg j G hv n
  refine le_trans (integral_mono (Mart.integrable_increment j G hg n) (ha.add hb) ?_) ?_
  · intro x
    rw [Pi.add_apply, Mart.increment]
    nlinarith only [hsqrt (n + 1) x, hsqrt n x,
      mul_nonneg (Real.sqrt_nonneg (Mart.avg G j μ g (n + 1) x))
        (Real.sqrt_nonneg (Mart.avg G j μ g n x))]
  · simp only [Pi.add_apply]
    rw [integral_add ha hb, Mart.integral_avg G j hv, Mart.integral_avg G j hv, two_mul]

theorem summable_error_terms (G : Geometry d b) (j : Shift d b) (hg : Integrable g μ)
    (s : ℕ) (S : Set (Point d b)) :
    Summable fun k => dyadic k * ∫ x in S, Mart.increment G j μ g (s + k) x ∂μ := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (dyadic_nonneg k)
    (integral_nonneg fun _ => Mart.increment_nonneg)) ?_
    (hasSum_dyadic.summable.mul_right (2 * ∫ x, |g x| ∂μ))
  intro k
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral (Mart.integrable_increment j G hg (s + k))
      (.of_forall fun _ => Mart.increment_nonneg)).trans (D_le G j hg (s + k)))
    (dyadic_nonneg k)

theorem error_mono (hg : Integrable g μ) (hST : S ⊆ T) :
    SmallBox.error G j μ g s S ≤ SmallBox.error G j μ g s T := by
  refine (summable_error_terms G j hg s S).tsum_le_tsum (fun k => ?_)
    (summable_error_terms G j hg s T)
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (Mart.integrable_increment j G hg (s + k)).integrableOn
      (.of_forall fun _ => Mart.increment_nonneg) (.of_forall fun _ => @hST _))
    (dyadic_nonneg k)

/-- For disjoint measurable sets the error of the union is the sum of the
errors, with convergence of both the set and offset sums. -/
theorem hasSum_error_iUnion {ι : Type*} [Countable ι] {A : ι → Set (Point d b)}
    (G : Geometry d b) (j : Shift d b) (hg : Integrable g μ) (s : ℕ)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i m => Disjoint (A i) (A m)) :
    HasSum (fun i => SmallBox.error G j μ g s (A i))
      (SmallBox.error G j μ g s (⋃ i, A i)) := by
  let F : ℕ × ι → ℝ := fun p =>
    dyadic p.1 * ∫ x in A p.2, Mart.increment G j μ g (s + p.1) x ∂μ
  have hrow (k : ℕ) : HasSum (fun i => F (k, i))
      (dyadic k * ∫ x in ⋃ i, A i, Mart.increment G j μ g (s + k) x ∂μ) :=
    (hasSum_integral_iUnion hm hd
      (Mart.integrable_increment j G hg (s + k)).integrableOn).mul_left _
  have hp : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => mul_nonneg (dyadic_nonneg p.1)
      (integral_nonneg fun _ => Mart.increment_nonneg))).mpr ⟨fun k => (hrow k).summable, ?_⟩
    exact (summable_error_terms G j hg s (⋃ i, A i)).congr fun k => (hrow k).tsum_eq.symm
  have he : SmallBox.error G j μ g s (⋃ i, A i) = ∑' p, F p :=
    (hp.hasSum.prod_fiberwise hrow).tsum_eq
  rw [he]
  exact ((Equiv.prodComm ι ℕ).hasSum_iff.mpr hp.hasSum).prod_fiberwise
    fun i => (summable_error_terms G j hg s (A i)).hasSum

/-- The grid and generation of the partition are independent of those used
for the increments. -/
theorem hasSum_error_boxes (G : Geometry d b) (hg : Integrable g μ)
    (j j' : Shift d b) (h s : ℕ) :
    HasSum (fun a => SmallBox.error G j' μ g s (box G j h a))
      (SmallBox.error G j' μ g s univ) := by
  simpa only [box_cover] using hasSum_error_iUnion G j' hg s
    (measurableSet_box G j h) (pairwise_disjoint G j h)

theorem sum_boxes_le (G : Geometry d b) (hg : Integrable g μ)
    (h s : ℕ) (A : Shift d b → Finset (Index d b)) :
    (∑ j : Shift d b, ∑ a ∈ A j, ∑ j' : Shift d b,
        SmallBox.error G j' μ g s (box G j h a)) ≤
      (Fintype.card (Shift d b) : ℝ) * total G μ g s := by
  calc
    _ ≤ ∑ _j : Shift d b, total G μ g s := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j' _ =>
        sum_le_hasSum (A j) (fun _ _ => error_nonneg) (hasSum_error_boxes G hg j j' h s)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Local

/-- The eligible outer boxes cost at most one copy of the total per outer grid. -/
theorem sum_eligible_le (hμ : G.Admissible μ l U M) (hg : Reweight μ g K) (h s : ℕ) :
    (∑ j : Shift d b, ∑ a ∈ WeightedPacking.eligible G μ j h, ∑ j' : Shift d b,
        SmallBox.error G j' μ g s (box G j h a)) ≤
      (Fintype.card (Shift d b) : ℝ) * total G μ g s := by
  let := hμ.locallyFinite
  exact sum_boxes_le G hg.integrable h s (fun j => WeightedPacking.eligible G μ j h)

/-- The outer generation may vary with the starting generation of the increments. -/
theorem eligible_bounds (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) (h : ℕ → ℕ) :
    let E := fun s => ∑ j : Shift d b, ∑ a ∈ WeightedPacking.eligible G μ j (h s),
      ∑ j' : Shift d b, SmallBox.error G j' μ g s (box G j (h s) a)
    Summable E ∧ (∑' s, E s) ≤
      (Fintype.card (Shift d b) : ℝ) * (C G * (cost μ g (K * U) - 1)) := by
  intro E
  have hE : 0 ≤ E := fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => error_nonneg
  obtain ⟨ht, hb⟩ := bounds hμ hD hk hg hs
  have ht' := ht.mul_left (Fintype.card (Shift d b) : ℝ)
  have he : Summable E :=
    Summable.of_nonneg_of_le hE (fun s => sum_eligible_le hμ hg (h s) s) ht'
  refine ⟨he, (he.tsum_le_tsum (fun s => sum_eligible_le hμ hg (h s) s) ht').trans ?_⟩
  rw [ht.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Vertical.IncrementSum
