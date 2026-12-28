-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports

@[expose] public section
noncomputable section
namespace Vertical.DetMoment

open MeasureTheory Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- The Leibniz expansion with the row index fixed in each factor. -/
theorem det_by_rows (A : Matrix ι ι ℝ) :
    A.det = ∑ σ : Perm ι, ε σ * ∏ i, A i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    Matrix.det_apply' (Matrix.transpose A)

/-- Expand the square and group the two entries belonging to each row. -/
theorem det_sq_expansion (A : Matrix ι ι ℝ) :
    A.det ^ (2 : ℝ) =
      ∑ σ : Perm ι, ∑ τ : Perm ι,
        (ε σ * ε τ) * ∏ i, A i (σ i) * A i (τ i) := by
  rw [Real.rpow_two, pow_two, det_by_rows A, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- For fixed `σ`, reindex the determinant expansion by `τ * σ⁻¹`.
The change of variable in the product is `i ↦ σ i`. -/
theorem signed_sum_fixed (M : Matrix ι ι ℝ) (σ : Perm ι) :
    (∑ τ : Perm ι, (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) =
      M.det := by
  rw [det_by_rows M]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
  have hs : ε σ * ε τ = ε (τ * σ⁻¹) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      Units.val_mul, Int.cast_mul, mul_comm]
  have hp : (∏ i, M (σ i) (τ i)) =
      ∏ i, M i ((τ * σ⁻¹) i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  simp only [Equiv.coe_mulRight, hs, hp]

/-- The deterministic combinatorial identity. Each outer permutation
contributes one copy of the determinant. -/
theorem signed_double_sum (M : Matrix ι ι ℝ) :
    (∑ σ : Perm ι, ∑ τ : Perm ι,
      (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) =
        ((Fintype.card ι).factorial : ℝ) * M.det := by
  calc
    _ = ∑ _σ : Perm ι, M.det :=
      Finset.sum_congr rfl fun σ _ => signed_sum_fixed M σ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        nsmul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared determinant identity under the integrability assumption
on the pairwise coordinate products. The row law may be any sigma-finite
measure for which these products are integrable. -/
theorem integral_det_sq_of_integrable
    (μ : Measure Ω) [SigmaFinite μ]
    (x : ι → Ω → ℝ)
    (hx : ∀ i j, Integrable (fun a => x i a * x j a) μ) :
    (∫ ω : ι → Ω,
      (Matrix.of fun i j => x j (ω i)).det ^ (2 : ℝ)
        ∂(Measure.pi (fun _ : ι => μ))) =
      ((Fintype.card ι).factorial : ℝ) *
        (Matrix.of fun i j => ∫ a, x i a * x j a ∂μ).det := by
  let ν : Measure (ι → Ω) := Measure.pi (fun _ : ι => μ)
  let M : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ a, x i a * x j a ∂μ
  let f (σ τ : Perm ι) (i : ι) (a : Ω) : ℝ :=
    x (σ i) a * x (τ i) a
  let g (σ τ : Perm ι) (ω : ι → Ω) : ℝ :=
    (ε σ * ε τ) * ∏ i, f σ τ i (ω i)

  have hg (σ τ : Perm ι) : Integrable (g σ τ) ν := by
    exact (Integrable.fintype_prod
      (μ := fun _ : ι => μ) (f := f σ τ)
      (fun i => hx (σ i) (τ i))).const_mul (ε σ * ε τ)

  have hsum (σ : Perm ι) :
      Integrable (fun ω => ∑ τ : Perm ι, g σ τ ω) ν := by
    exact integrable_finsetSum Finset.univ (f := g σ)
      (fun τ _ => hg σ τ)

  have hprod (σ τ : Perm ι) :
      (∫ ω, g σ τ ω ∂ν) =
        (ε σ * ε τ) * ∏ i, M (σ i) (τ i) := by
    dsimp only [g]
    rw [integral_const_mul]
    refine congrArg (fun z : ℝ => (ε σ * ε τ) * z) ?_
    exact integral_fintype_prod_eq_prod
      (E := fun _ : ι => Ω) (μ := fun _ : ι => μ) (f σ τ)

  calc
    _ = ∫ ω, ∑ σ : Perm ι, ∑ τ : Perm ι, g σ τ ω ∂ν := by
      refine integral_congr_ae (ae_of_all ν fun ω => ?_)
      simpa only [g, f, Matrix.of_apply] using
        det_sq_expansion (Matrix.of fun i j => x j (ω i))
    _ = ∑ σ : Perm ι, ∫ ω, ∑ τ : Perm ι, g σ τ ω ∂ν :=
      integral_finsetSum Finset.univ
        (f := fun σ ω => ∑ τ : Perm ι, g σ τ ω)
        (fun σ _ => hsum σ)
    _ = ∑ σ : Perm ι, ∑ τ : Perm ι,
          (ε σ * ε τ) * ∏ i, M (σ i) (τ i) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum Finset.univ (f := g σ)
        (fun τ _ => hg σ τ)]
      exact Finset.sum_congr rfl fun τ _ => hprod σ τ
    _ = ((Fintype.card ι).factorial : ℝ) * M.det :=
      signed_double_sum M

omit [Fintype ι] [DecidableEq ι] in
/-- Bounded measurable coordinates have integrable pairwise products
under a finite measure. Each coordinate may have its own bound. -/
theorem integrable_coordinate_products
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (x : ι → Ω → ℝ)
    (hx : ∀ i, Measurable (x i))
    (hb : ∀ i, ∃ C : ℝ, ∀ a, |x i a| ≤ C)
    (i j : ι) :
    Integrable (fun a => x i a * x j a) μ := by
  obtain ⟨C, hC⟩ := hb i
  obtain ⟨D, hD⟩ := hb j
  have hm : Measurable (fun a => x i a * x j a) :=
    (hx i).mul (hx j)
  refine Integrable.of_bound hm.aestronglyMeasurable (C * D) ?_
  refine ae_of_all μ fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC a) (hD a) (abs_nonneg _)
    ((abs_nonneg _).trans (hC a))

/-- The determinant second moment for independent identically distributed
rows with bounded measurable coordinates on an arbitrary probability space.

The sample `ω i` supplies row `i`, and `x j` is its `j`th coordinate.
The identity includes the empty matrix and permits constant coordinates,
in particular the appended column of ones in Lemma 2.2. -/
theorem integral_det_sq {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Ω → ℝ)
    (hx : ∀ i, Measurable (x i))
    (hb : ∀ i, ∃ C : ℝ, ∀ a, |x i a| ≤ C) :
    (∫ ω : Fin n → Ω,
      (Matrix.of fun i j => x j (ω i)).det ^ (2 : ℝ)
        ∂(Measure.pi (fun _ : Fin n => μ))) =
      (n.factorial : ℝ) *
        (Matrix.of fun i j => ∫ a, x i a * x j a ∂μ).det := by
  simpa only [Fintype.card_fin] using
    integral_det_sq_of_integrable μ x
      (integrable_coordinate_products μ x hx hb)

end Vertical.DetMoment
end
end
