-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Vertical.DetMoment
public import Vertical.Spectrum

@[expose] public section
noncomputable section

namespace Vertical.SimplexId

open MeasureTheory Matrix

variable {d k : ℕ} {X : Type*} [MeasurableSpace X]

/-- The covariance of the coordinates of `x`. Any spatial scaling is included in `x`. -/
def covariance (μ : Measure X) (x : X → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    (∫ a, x a i * x a j ∂μ) - (∫ a, x a i ∂μ) * (∫ a, x a j ∂μ)

/-- Select `n` spatial coordinates in increasing order, then append a one. -/
def row {n : ℕ} (J : ↥((Finset.univ : Finset (Fin d)).powersetCard n))
    (v : Fin d → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i => v (J.val.orderEmbOfFin (Finset.mem_powersetCard.mp J.property).2 i)) 1

/-- Sum of squared augmented coordinate determinants on the `k+2` sample points. -/
def W (k : ℕ) (v : Fin (k + 2) → Fin d → ℝ) : ℝ :=
  ∑ J : ↥((Finset.univ : Finset (Fin d)).powersetCard (k + 1)),
    (Matrix.of fun i => row J (v i)).det ^ 2

theorem W_nonneg (k : ℕ) (v : Fin (k + 2) → Fin d → ℝ) : 0 ≤ W k v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop]
theorem continuous_W (k : ℕ) : Continuous (W (d := d) k) := by
  unfold W
  refine continuous_finsetSum _ fun J _ => Continuous.pow (Continuous.matrix_det ?_) _
  refine continuous_matrix fun i j => ?_
  cases j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, row, Fin.snoc_last]; exact continuous_const
  | cast j =>
    simp only [Matrix.of_apply, row, Fin.snoc_castSucc]
    exact (continuous_apply _).comp (continuous_apply _)

@[fun_prop]
theorem measurable_W (k : ℕ) : Measurable (W (d := d) k) :=
  (continuous_W k).measurable

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}

/-- Sum of the order-`m` principal minors. -/
def principalSum (C : Matrix ι ι ℝ) (m : ℕ) : ℝ :=
  ∑ J ∈ Finset.univ.powersetCard m,
    (C.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).det

/-- Compute the same characteristic coefficient from principal minors and from roots.
The ordering on the right is the decreasing ordering used in the excess estimate. -/
theorem principalSum_eq (hC : C.IsHermitian) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    principalSum C m =
      ∑ J ∈ Finset.univ.powersetCard m, ∏ i ∈ J, hC.eigenvalues₀ i := by
  have hroots : C.charpoly.roots.card = C.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hC.splits_charpoly
  have hcoef := Polynomial.coeff_eq_esymm_roots_of_card hroots
    (show Fintype.card ι - m ≤ C.charpoly.natDegree by
      rw [C.charpoly_natDegree_eq_dim]; exact Nat.sub_le _ _)
  rw [C.charpoly_coeff_eq_sum_minors m hm, C.charpoly_monic.leadingCoeff,
    one_mul, C.charpoly_natDegree_eq_dim, Nat.sub_sub_self hm,
    hC.roots_charpoly_eq_eigenvalues₀, Finset.esymm_map_val] at hcoef
  exact mul_left_cancel₀ (by simp : (-1 : ℝ) ^ m ≠ 0) hcoef

theorem trace_pow_eq (hC : C.IsHermitian) (p : ℕ) :
    (C ^ p).trace = ∑ i, hC.eigenvalues₀ i ^ p := by
  conv_lhs =>
    rw [hC.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private theorem range_prod_eq (d m : ℕ) (f : ℕ → ℝ) :
    (∑ J ∈ (Finset.range d).powersetCard m, ∏ i ∈ J, f i) =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard m, ∏ i ∈ J, f i.val := by
  have h : Finset.range d = Finset.univ.map (Fin.valEmbedding (n := d)) := by
    ext i
    simp
  rw [h, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_map _ _ _

/-- Spectral excess controlled by principal minors, including degree one when `k = 0`. -/
theorem excess_le_principalSum_of_lt (hC : C.PosSemidef) (hk : k < Fintype.card ι) :
    max (2 * C.trace - (C ^ 2).trace - (k : ℝ)) 0 ≤
      2 * (2 * (Fintype.card ι : ℝ)) ^ k * principalSum C (k + 1) := by
  let lam : ℕ → ℝ := fun i =>
    if h : i < Fintype.card ι then hC.1.eigenvalues₀ ⟨i, h⟩ else 0
  have hfin (i : Fin (Fintype.card ι)) : lam i.val = hC.1.eigenvalues₀ i := by
    simp [lam, i.isLt]
  have hpos (i : ℕ) : 0 ≤ lam i := by
    dsimp only [lam]
    split
    · rename_i hi
      let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
      have hi' : 0 ≤ hC.1.eigenvalues₀ (e.symm (e ⟨i, hi⟩)) :=
        hC.eigenvalues_nonneg (e ⟨i, hi⟩)
      rwa [Equiv.symm_apply_apply] at hi'
    · exact le_rfl
  have hmono : Antitone lam := by
    intro i j hij
    by_cases hj : j < Fintype.card ι
    · rw [show lam j = _ from hfin ⟨j, hj⟩,
        show lam i = _ from hfin ⟨i, lt_of_le_of_lt hij hj⟩]
      exact hC.1.eigenvalues₀_antitone hij
    · rw [show lam j = 0 by simp [lam, hj]]
      exact hpos i
  have h := Spectrum.excess_bound _ _ hk lam hpos hmono
  rw [range_prod_eq, ← Fin.sum_univ_eq_sum_range] at h
  simp only [hfin, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have htr := trace_pow_eq hC.1 1
  simp only [pow_one] at htr
  rw [htr, trace_pow_eq hC.1 2, principalSum_eq hC.1 hk]
  exact h

/-- The excess vanishes also in the complementary range `card ι ≤ k`. -/
theorem excess_le_principalSum (hC : C.PosSemidef) (k : ℕ) :
    max (2 * C.trace - (C ^ 2).trace - (k : ℝ)) 0 ≤
      2 * (2 * (Fintype.card ι : ℝ)) ^ k * principalSum C (k + 1) := by
  by_cases hk : k < Fintype.card ι
  · exact excess_le_principalSum_of_lt hC hk
  have htr := trace_pow_eq hC.1 1
  simp only [pow_one] at htr
  have hle : 2 * C.trace - (C ^ 2).trace ≤ (k : ℝ) := by
    rw [htr, trace_pow_eq hC.1 2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (b := ∑ _i : Fin (Fintype.card ι), (1 : ℝ)) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (hC.1.eigenvalues₀ i - 1)]
    · simpa using (show (Fintype.card ι : ℝ) ≤ (k : ℝ) by exact_mod_cast le_of_not_gt hk)
  have hemp : (Finset.univ : Finset ι).powersetCard (k+1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; omega)
  simp [principalSum, hemp, sub_nonpos.mpr hle]

end Spectral

section Geometry

/-- Rows of edge vectors based at sample zero. -/
def differences {n : ℕ} (v : Fin (n + 1) → Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j => v i.succ j - v 0 j

/-- Move the base point to the last row, then take the Schur complement
of the last entry. Squaring removes the sign of the row permutation. -/
theorem det_snoc_sq {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) :
    (Matrix.of fun i => (Fin.snoc (v i) 1 : Fin (n + 1) → ℝ)).det ^ 2 =
      (differences v).det ^ 2 := by
  let M := Matrix.of fun i => (Fin.snoc (v i) 1 : Fin (n + 1) → ℝ)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let A := Matrix.of fun i : Fin n => v i.succ
  let b := Matrix.of fun (_ : Fin n) (_ : Fin 1) => (1 : ℝ)
  let c := Matrix.of fun (_ : Fin 1) => v 0
  have hl (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have hr (i : Fin 1) : e (Sum.inr i) = Fin.last n := by fin_cases i; rfl
  have hrot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have hM : M.submatrix (e.trans (finRotate _)) e = Matrix.fromBlocks A b c 1 := by
    ext i j
    cases i <;> cases j <;> simp [M, A, b, c, hl, hr, hrot, Fin.fin_one_eq_zero]
  have hdiff : A - b * c = differences v := by
    ext i j
    simp [A, b, c, differences, Matrix.mul_apply]
  change M.det ^ 2 = _
  rw [← sq_abs, ← Matrix.abs_det_submatrix_equiv_equiv (e.trans (finRotate _)) e M,
    hM, Matrix.det_fromBlocks_one₂₂, hdiff, sq_abs]

/-- Swapping the factors in a rectangular product preserves the sums of
principal minors of each order, by comparing coefficients of det(1 + X M). -/
theorem principalSum_mul_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) :
    principalSum (A * B) r = principalSum (B * A) r := by
  unfold principalSum
  rw [← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Matrix.map_mul, Matrix.map_mul,
    ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

theorem principalSum_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    principalSum A n = A.det := by
  have ht : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [principalSum, ht, Finset.sum_singleton]
  let e : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self e A

/-- Each augmented coordinate determinant squared is the corresponding
principal minor of the product of the transposed edge matrix with itself. -/
theorem minor_sq_eq {n : ℕ} (v : Fin (n + 1) → Fin d → ℝ)
    (J : ↥((Finset.univ : Finset (Fin d)).powersetCard n)) :
    (Matrix.of fun i => row J (v i)).det ^ 2 =
      (((differences v).transpose * differences v).submatrix
        (Subtype.val : J.val → Fin d) Subtype.val).det := by
  let e := (J.val.orderIsoOfFin (Finset.mem_powersetCard.mp J.property).2).toEquiv
  let w : Fin (n + 1) → Fin n → ℝ := fun i j => v i (e j).val
  refine (det_snoc_sq w).trans ?_
  rw [← Matrix.det_submatrix_equiv_self e]
  change _ = ((differences w).transpose * differences w).det
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

/-- The squared volume of the edge parallelotope, in Gram determinant form.
This includes the dimension-deficient case. -/
theorem W_eq_det_gram (k : ℕ) (v : Fin (k + 2) → Fin d → ℝ) :
    W k v = (differences v * (differences v).transpose).det := by
  rw [← principalSum_top, principalSum_mul_comm]
  unfold W principalSum
  conv_rhs => rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun J _ => minor_sq_eq (n := k + 1) v J

end Geometry

section Moment

variable {μ : Measure X} [IsProbabilityMeasure μ] {x : X → Fin d → ℝ}

/-- Measurable, a.e. bounded coordinates suffice for all the moment hypotheses. -/
theorem memLp_coords (hx : Measurable x) (hb : ∃ B : ℝ, ∀ᵐ a ∂μ, ∀ i, |x a i| ≤ B)
    (i : Fin d) : MemLp (fun a => x a i) 2 μ := by
  obtain ⟨B, hB⟩ := hb
  exact MemLp.of_bound ((measurable_pi_iff.mp hx) i).aestronglyMeasurable B
    (hB.mono fun a ha => by simpa only [Real.norm_eq_abs] using ha i)

/-- Agreement with the centered definition of covariance. -/
theorem covariance_eq (hx : ∀ i, MemLp (fun a => x a i) 2 μ) :
    covariance μ x = Matrix.of fun i j =>
      ProbabilityTheory.covariance (fun a => x a i) (fun a => x a j) μ := by
  ext i j
  exact (ProbabilityTheory.covariance_eq_sub (hx i) (hx j)).symm

theorem covariance_posSemidef (hx : ∀ i, MemLp (fun a => x a i) 2 μ) :
    (covariance μ x).PosSemidef := by
  rw [covariance_eq hx]
  exact ProbabilityTheory.posSemidef_covariance hx

/-- Reindex the last coordinate as a singleton block. The constant entry has
second moment one, so the Schur complement subtracts the outer product of the means. -/
theorem det_augmented_moment (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X → Fin d → ℝ) :
    (Matrix.of fun i j : Fin (d + 1) =>
      ∫ a, (Fin.snoc (x a) 1 : Fin (d + 1) → ℝ) i * (Fin.snoc (x a) 1 : Fin (d + 1) → ℝ) j ∂μ).det =
      (covariance μ x).det := by
  let e : Fin d ⊕ Fin 1 ≃ Fin (d + 1) := finSumFinEquiv
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ∫ a, x a i * x a j ∂μ
  let b : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => ∫ a, x a i ∂μ
  let M := Matrix.of fun i j : Fin (d + 1) =>
    ∫ a, (Fin.snoc (x a) 1 : Fin (d + 1) → ℝ) i * (Fin.snoc (x a) 1 : Fin (d + 1) → ℝ) j ∂μ
  have hl (i : Fin d) : e (Sum.inl i) = i.castSucc := rfl
  have hr (i : Fin 1) : e (Sum.inr i) = Fin.last d := by
    fin_cases i
    rfl
  have hM : M.submatrix e e = Matrix.fromBlocks A b b.transpose 1 := by
    ext i j
    cases i <;> cases j <;> simp [M, A, b, hl, hr, Fin.fin_one_eq_zero]
  have hcov : A - b * b.transpose = covariance μ x := by
    ext i j
    simp [covariance, A, b, Matrix.mul_apply]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self e M, hM, Matrix.det_fromBlocks_one₂₂, hcov]

/-- Each selected row has integrable pairwise products, even for the constant column. -/
private theorem row_memLp {n : ℕ} (hx : ∀ i, MemLp (fun a => x a i) 2 μ)
    (J : ↥((Finset.univ : Finset (Fin d)).powersetCard n)) (i : Fin (n + 1)) :
    MemLp (fun a => row J (x a) i) 2 μ := by
  cases i using Fin.lastCases with
  | last => simpa only [row, Fin.snoc_last] using (memLp_const (μ := μ) (p := 2) (1 : ℝ))
  | cast i =>
    simp only [row, Fin.snoc_castSucc]
    exact hx _

/-- A single coordinate minor of the augmented samples. -/
theorem integral_minor_sq {n : ℕ} (hx : ∀ i, MemLp (fun a => x a i) 2 μ)
    (J : ↥((Finset.univ : Finset (Fin d)).powersetCard n)) :
    (∫ ω : Fin (n + 1) → X, (Matrix.of fun i => row J (x (ω i))).det ^ 2
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
      ((n + 1).factorial : ℝ) *
        ((covariance μ x).submatrix (Subtype.val : J.val → Fin d) Subtype.val).det := by
  let y := fun i a => row J (x a) i
  have h := DetMoment.integral_det_sq_of_integrable μ y
    (fun i j => (row_memLp hx J i).integrable_mul (row_memLp hx J j))
  simp only [Real.rpow_two, Fintype.card_fin] at h
  refine h.trans (congrArg (fun z : ℝ => ((n + 1).factorial : ℝ) * z) ?_)
  let e := (J.val.orderIsoOfFin (Finset.mem_powersetCard.mp J.property).2).toEquiv
  exact (det_augmented_moment μ (fun a i => x a (e i).val)).trans
    (Matrix.det_submatrix_equiv_self e
      ((covariance μ x).submatrix (Subtype.val : J.val → Fin d) Subtype.val))

/-- Integrability of each determinant square follows by expanding in pairs of
permutations. Within each product, the two entries per row share one sample. -/
theorem integrable_minor_sq {n : ℕ} (hx : ∀ i, MemLp (fun a => x a i) 2 μ)
    (J : ↥((Finset.univ : Finset (Fin d)).powersetCard n)) :
    Integrable (fun ω : Fin (n + 1) → X => (Matrix.of fun i => row J (x (ω i))).det ^ 2)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  simp_rw [← Real.rpow_two, DetMoment.det_sq_expansion, Matrix.of_apply]
  refine integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => ?_))
  let f (i : Fin (n + 1)) (a : X) := row J (x a) (σ i) * row J (x a) (τ i)
  exact (Integrable.fintype_prod (μ := fun _ : Fin (n + 1) => μ) (f := f)
    (fun i => (row_memLp hx J (σ i)).integrable_mul (row_memLp hx J (τ i)))).const_mul _

theorem integrable_W_of_memLp (k : ℕ) (hx : ∀ i, MemLp (fun a => x a i) 2 μ) :
    Integrable (fun ω : Fin (k + 2) → X => W k (x ∘ ω))
      (Measure.pi (fun _ : Fin (k + 2) => μ)) := by
  unfold W
  exact integrable_finsetSum _ (fun J _ => integrable_minor_sq hx J)

/-- The iid determinant identity only needs finite coordinate second moments. -/
theorem integral_W_of_memLp (k : ℕ) (hx : ∀ i, MemLp (fun a => x a i) 2 μ) :
    (∫ ω : Fin (k + 2) → X, W k (x ∘ ω) ∂(Measure.pi (fun _ : Fin (k + 2) => μ))) =
      ((k + 2).factorial : ℝ) * principalSum (covariance μ x) (k + 1) := by
  unfold W principalSum
  refine (integral_finsetSum Finset.univ
    (fun J _ => integrable_minor_sq (n := k + 1) hx J)).trans ?_
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun J _ => integral_minor_sq (n := k + 1) hx J

theorem integrable_W (k : ℕ) (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ a ∂μ, ∀ i, |x a i| ≤ B) :
    Integrable (fun ω : Fin (k + 2) → X => W k (x ∘ ω))
      (Measure.pi (fun _ : Fin (k + 2) => μ)) :=
  integrable_W_of_memLp k (memLp_coords hx hb)

/-- The iid determinant identity for an a.e. bounded observable. -/
theorem integral_W (k : ℕ) (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ a ∂μ, ∀ i, |x a i| ≤ B) :
    (∫ ω : Fin (k + 2) → X, W k (x ∘ ω) ∂(Measure.pi (fun _ : Fin (k + 2) => μ))) =
      ((k + 2).factorial : ℝ) * principalSum (covariance μ x) (k + 1) :=
  integral_W_of_memLp k (memLp_coords hx hb)

/-- The trace estimate in terms of the expected Gram determinant of the edges. -/
theorem excess_le_integral_W_of_memLp (k : ℕ) (hx : ∀ i, MemLp (fun a => x a i) 2 μ) :
    max (2 * (covariance μ x).trace - (covariance μ x ^ 2).trace - (k : ℝ)) 0 ≤
      (2 * (2 * (d : ℝ)) ^ k / ((k + 2).factorial : ℝ)) *
        ∫ ω : Fin (k + 2) → X, W k (x ∘ ω) ∂(Measure.pi (fun _ : Fin (k + 2) => μ)) := by
  rw [integral_W_of_memLp k hx, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  simpa only [Fintype.card_fin] using excess_le_principalSum (covariance_posSemidef hx) k

/-- Lemma 2.2 for one probability law. Apply to the conditional law with scaling in `x`. -/
theorem excess_le_integral_W (k : ℕ) (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ a ∂μ, ∀ i, |x a i| ≤ B) :
    max (2 * (covariance μ x).trace - (covariance μ x ^ 2).trace - (k : ℝ)) 0 ≤
      (2 * (2 * (d : ℝ)) ^ k / ((k + 2).factorial : ℝ)) *
        ∫ ω : Fin (k + 2) → X, W k (x ∘ ω) ∂(Measure.pi (fun _ : Fin (k + 2) => μ)) :=
  excess_le_integral_W_of_memLp k (memLp_coords hx hb)

end Moment

section Conditional

open ProbabilityTheory (Kernel IsMarkovKernel)

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
  {κ : Kernel Z X} [IsMarkovKernel κ] {x : X → Fin d → ℝ}

/-- Entry bound uniform in the probability law. -/
theorem abs_covariance_le {μ : Measure X} [IsProbabilityMeasure μ] {B : ℝ}
    (hb : ∀ᵐ a ∂μ, ∀ i, |x a i| ≤ B) (i j : Fin d) :
    |covariance μ x i j| ≤ 2 * |B| ^ 2 := by
  have hmean (l : Fin d) : |∫ a, x a l ∂μ| ≤ |B| := by
    simpa using norm_integral_le_of_norm_le_const (f := fun a => x a l)
      (hb.mono fun a ha => by rw [Real.norm_eq_abs]; exact (ha l).trans (le_abs_self B))
  have hprod : |∫ a, x a i * x a j ∂μ| ≤ |B| * |B| := by
    have h : ∀ᵐ a ∂μ, ‖x a i * x a j‖ ≤ |B| * |B| := by
      filter_upwards [hb] with a ha
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((ha i).trans (le_abs_self B)) ((ha j).trans (le_abs_self B))
        (abs_nonneg _) (abs_nonneg _)
    simpa using norm_integral_le_of_norm_le_const h
  rw [covariance, Matrix.of_apply, two_mul, sq]
  refine (abs_sub _ _).trans (add_le_add hprod ?_)
  rw [abs_mul]
  exact mul_le_mul (hmean i) (hmean j) (abs_nonneg _) (abs_nonneg _)

/-- A common a.e. bound puts the conditional covariance matrices in one compact box. -/
theorem integrable_covariance_eval (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ z ∂ν, ∀ᵐ a ∂κ z, ∀ i, |x a i| ≤ B)
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun z => F (covariance (κ z) x)) ν := by
  have hmeas : Measurable (fun z i j => covariance (κ z) x i j) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hcoord (l : Fin d) := measurable_pi_iff.mp hx l
    have hmean (l : Fin d) := ((hcoord l).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable
    exact (((hcoord i).mul (hcoord j)).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable.sub ((hmean i).mul (hmean j))
  have hc : Continuous (fun A : Fin d → Fin d → ℝ => F (Matrix.of A)) := hF
  obtain ⟨B, hB⟩ := hb
  let R := 2 * |B| ^ 2
  have hbox : IsCompact ((Set.Icc (-R) R).matrix : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    isCompact_Icc.matrix
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound (hc.measurable.comp hmeas).aestronglyMeasurable M ?_
  filter_upwards [hB] with z hz
  exact hM (covariance (κ z) x) (fun i j => abs_le.mp (abs_covariance_le hz i j))

/-- The outer expectation of the iid integral is finite. -/
theorem integrable_integral_W (k : ℕ) (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ z ∂ν, ∀ᵐ a ∂κ z, ∀ i, |x a i| ≤ B) :
    Integrable (fun z => ∫ ω : Fin (k + 2) → X, W k (x ∘ ω)
      ∂(Measure.pi (fun _ : Fin (k + 2) => κ z))) ν := by
  have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => principalSum A (k + 1)) := by
    unfold principalSum
    exact continuous_finsetSum _ fun _ _ => (continuous_id.matrix_submatrix _ _).matrix_det
  refine ((integrable_covariance_eval hx hb hc).const_mul ((k + 2).factorial : ℝ)).congr ?_
  obtain ⟨B, hB⟩ := hb
  filter_upwards [hB] with z hz
  exact (integral_W k hx ⟨B, hz⟩).symm

/-- Lemma 2.2 integrated in `z` against a finite measure `ν`.
For each `z`, the samples are independent with common law `κ z`. -/
theorem integral_excess_le_integral_W (k : ℕ) (hx : Measurable x)
    (hb : ∃ B : ℝ, ∀ᵐ z ∂ν, ∀ᵐ a ∂κ z, ∀ i, |x a i| ≤ B) :
    (∫ z, max (2 * (covariance (κ z) x).trace -
      (covariance (κ z) x ^ 2).trace - (k : ℝ)) 0 ∂ν) ≤
      (2 * (2 * (d : ℝ)) ^ k / ((k + 2).factorial : ℝ)) *
        ∫ z, ∫ ω : Fin (k + 2) → X, W k (x ∘ ω)
          ∂(Measure.pi (fun _ : Fin (k + 2) => κ z)) ∂ν := by
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ =>
      max (2 * A.trace - (A ^ 2).trace - (k : ℝ)) 0) := by
    simp only [sq]
    fun_prop
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_covariance_eval hx hb hcont)
    ((integrable_integral_W k hx hb).const_mul _) ?_
  obtain ⟨B, hB⟩ := hb
  filter_upwards [hB] with z hz
  exact excess_le_integral_W k hx ⟨B, hz⟩

end Conditional

end Vertical.SimplexId
end
end
