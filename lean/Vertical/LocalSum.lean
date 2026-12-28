-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
@[expose] public section
noncomputable section
namespace Vertical.LocalSum

theorem weighted_local (u D : ℕ → ℝ) (B η q : ℝ) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hq : 0 < q) (h1 : q < 1) (hD : ∀ i, 0 ≤ D i)
    (hu : 0 ≤ u 0) (hstep : ∀ i, |u (i+1) - u i| ≤ B * Real.sqrt η * q^i * Real.sqrt (D i))
    (n : ℕ) :
    (u n)^2 ≤ 2 * (u 0)^2 + 2 * B^2 * η * (1-q)⁻¹ *
      ∑ i ∈ Finset.range n, q^i * D i := by
  let S : ℝ := ∑ i ∈ Finset.range n, |u (i + 1) - u i|
  let T : ℝ := ∑ i ∈ Finset.range n, q ^ i * Real.sqrt (D i)
  let W : ℝ := ∑ i ∈ Finset.range n, q ^ i * D i
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (u (i + 1) - u i))
  have hun_abs : |u n| ≤ u 0 + S := by
    calc
      |u n| = |u 0 + ∑ i ∈ Finset.range n, (u (i + 1) - u i)| :=
        congrArg (fun x : ℝ => |x|) (Finset.eq_sum_range_sub u n)
      _ ≤ |u 0| + |∑ i ∈ Finset.range n, (u (i + 1) - u i)| :=
        abs_add_le (u 0) (∑ i ∈ Finset.range n, (u (i + 1) - u i))
      _ = u 0 + |∑ i ∈ Finset.range n, (u (i + 1) - u i)| :=
        congrArg (fun x : ℝ => x + |∑ i ∈ Finset.range n, (u (i + 1) - u i)|) (abs_of_nonneg hu)
      _ ≤ u 0 + S :=
        add_le_add le_rfl
          (Finset.abs_sum_le_sum_abs (fun i => u (i + 1) - u i) (Finset.range n))
  have hun_sq : (u n) ^ 2 ≤ (u 0 + S) ^ 2 := by
    calc
      (u n) ^ 2 = |u n| ^ 2 := (sq_abs (u n)).symm
      _ ≤ (u 0 + S) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg (u n)) (add_nonneg hu hS_nonneg)).mpr hun_abs
  have h_two_sq : (u 0 + S) ^ 2 ≤ 2 * (u 0) ^ 2 + 2 * S ^ 2 := by
    calc
      (u 0 + S) ^ 2 = (u 0 + S) ^ 2 + 0 := (add_zero ((u 0 + S) ^ 2)).symm
      _ ≤ (u 0 + S) ^ 2 + (u 0 - S) ^ 2 := add_le_add le_rfl (sq_nonneg (u 0 - S))
      _ = 2 * (u 0) ^ 2 + 2 * S ^ 2 := by ring
  have hS_le : S ≤ B * Real.sqrt η * T := by
    calc
      S ≤ ∑ i ∈ Finset.range n, (B * Real.sqrt η) * (q ^ i * Real.sqrt (D i)) :=
        Finset.sum_le_sum (fun i _ => by
          calc
            |u (i + 1) - u i| ≤ B * Real.sqrt η * q ^ i * Real.sqrt (D i) := hstep i
            _ = (B * Real.sqrt η) * (q ^ i * Real.sqrt (D i)) :=
              mul_assoc (B * Real.sqrt η) (q ^ i) (Real.sqrt (D i)))
      _ = B * Real.sqrt η * T :=
        (Finset.mul_sum (Finset.range n) (fun i => q ^ i * Real.sqrt (D i))
          (B * Real.sqrt η)).symm
  have hS_sq : S ^ 2 ≤ B ^ 2 * η * T ^ 2 := by
    calc
      S ^ 2 ≤ (B * Real.sqrt η * T) ^ 2 :=
        (sq_le_sq₀ hS_nonneg (le_trans hS_nonneg hS_le)).mpr hS_le
      _ = B ^ 2 * (Real.sqrt η) ^ 2 * T ^ 2 := by ring
      _ = B ^ 2 * η * T ^ 2 :=
        congrArg (fun x : ℝ => B ^ 2 * x * T ^ 2) (Real.sq_sqrt hη)
  have hT_sq : T ^ 2 ≤ (∑ i ∈ Finset.range n, q ^ i) * W := by
    have h_fg : T = ∑ i ∈ Finset.range n,
        Real.sqrt (q ^ i) * (Real.sqrt (q ^ i) * Real.sqrt (D i)) :=
      Finset.sum_congr rfl (fun i _ => by
        calc
          q ^ i * Real.sqrt (D i) =
              (Real.sqrt (q ^ i) * Real.sqrt (q ^ i)) * Real.sqrt (D i) :=
            congrArg (fun x : ℝ => x * Real.sqrt (D i))
              (Real.mul_self_sqrt (pow_nonneg hq.le i)).symm
          _ = Real.sqrt (q ^ i) * (Real.sqrt (q ^ i) * Real.sqrt (D i)) :=
            mul_assoc (Real.sqrt (q ^ i)) (Real.sqrt (q ^ i)) (Real.sqrt (D i)))
    have h_f2 : (∑ i ∈ Finset.range n, (Real.sqrt (q ^ i)) ^ 2) =
        ∑ i ∈ Finset.range n, q ^ i :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (pow_nonneg hq.le i))
    have h_g2 : (∑ i ∈ Finset.range n, (Real.sqrt (q ^ i) * Real.sqrt (D i)) ^ 2) = W :=
      Finset.sum_congr rfl (fun i _ => by
        calc
          (Real.sqrt (q ^ i) * Real.sqrt (D i)) ^ 2 =
              (Real.sqrt (q ^ i)) ^ 2 * (Real.sqrt (D i)) ^ 2 :=
            mul_pow (Real.sqrt (q ^ i)) (Real.sqrt (D i)) 2
          _ = q ^ i * (Real.sqrt (D i)) ^ 2 :=
            congrArg (fun x : ℝ => x * (Real.sqrt (D i)) ^ 2)
              (Real.sq_sqrt (pow_nonneg hq.le i))
          _ = q ^ i * D i :=
            congrArg (fun x : ℝ => q ^ i * x) (Real.sq_sqrt (hD i)))
    calc
      T ^ 2 = (∑ i ∈ Finset.range n,
            Real.sqrt (q ^ i) * (Real.sqrt (q ^ i) * Real.sqrt (D i))) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) h_fg
      _ ≤ (∑ i ∈ Finset.range n, (Real.sqrt (q ^ i)) ^ 2) *
            ∑ i ∈ Finset.range n, (Real.sqrt (q ^ i) * Real.sqrt (D i)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
          (fun i => Real.sqrt (q ^ i))
          (fun i => Real.sqrt (q ^ i) * Real.sqrt (D i))
      _ = (∑ i ∈ Finset.range n, q ^ i) *
            ∑ i ∈ Finset.range n, (Real.sqrt (q ^ i) * Real.sqrt (D i)) ^ 2 :=
        congrArg
          (fun x : ℝ => x * ∑ i ∈ Finset.range n, (Real.sqrt (q ^ i) * Real.sqrt (D i)) ^ 2)
          h_f2
      _ = (∑ i ∈ Finset.range n, q ^ i) * W :=
        congrArg (fun x : ℝ => (∑ i ∈ Finset.range n, q ^ i) * x) h_g2
  have h1q_pos : 0 < 1 - q := sub_pos.mpr h1
  have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
  have h1q_inv_nonneg : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr h1q_pos.le
  have h_geom_mul : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) ≤ 1 := by
    calc
      (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := geom_sum_mul_neg q n
      _ ≤ (1 : ℝ) - 0 := sub_le_sub_left (pow_nonneg hq.le n) (1 : ℝ)
      _ = 1 := sub_zero (1 : ℝ)
  have h_geom : (∑ i ∈ Finset.range n, q ^ i) ≤ (1 - q)⁻¹ := by
    calc
      (∑ i ∈ Finset.range n, q ^ i) = (∑ i ∈ Finset.range n, q ^ i) * (1 : ℝ) :=
        (mul_one (∑ i ∈ Finset.range n, q ^ i)).symm
      _ = (∑ i ∈ Finset.range n, q ^ i) * ((1 - q) * (1 - q)⁻¹) :=
        congrArg (fun x : ℝ => (∑ i ∈ Finset.range n, q ^ i) * x)
          (mul_inv_cancel₀ h1q_ne).symm
      _ = (∑ i ∈ Finset.range n, q ^ i) * (1 - q) * (1 - q)⁻¹ :=
        (mul_assoc (∑ i ∈ Finset.range n, q ^ i) (1 - q) (1 - q)⁻¹).symm
      _ ≤ (1 : ℝ) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_right h_geom_mul h1q_inv_nonneg
      _ = (1 - q)⁻¹ := one_mul (1 - q)⁻¹
  have hW_nonneg : 0 ≤ W :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hq.le i) (hD i))
  have hT_le : T ^ 2 ≤ (1 - q)⁻¹ * W :=
    le_trans hT_sq (mul_le_mul_of_nonneg_right h_geom hW_nonneg)
  have hB2η_nonneg : 0 ≤ B ^ 2 * η :=
    mul_nonneg (pow_nonneg hB 2) hη
  have hS_bound : S ^ 2 ≤ B ^ 2 * η * ((1 - q)⁻¹ * W) :=
    le_trans hS_sq (mul_le_mul_of_nonneg_left hT_le hB2η_nonneg)
  calc
    (u n) ^ 2 ≤ (u 0 + S) ^ 2 := hun_sq
    _ ≤ 2 * (u 0) ^ 2 + 2 * S ^ 2 := h_two_sq
    _ ≤ 2 * (u 0) ^ 2 + 2 * (B ^ 2 * η * ((1 - q)⁻¹ * W)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_bound (zero_le_two : (0 : ℝ) ≤ 2))
    _ = 2 * (u 0) ^ 2 + 2 * B ^ 2 * η * (1 - q)⁻¹ * W := by ring

end Vertical.LocalSum
