-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.SimplexId

@[expose] public section
noncomputable section

namespace Vertical.Volume

open SimplexId

variable {d b k n : ℕ}

/-- Choices of spatial coordinates for the minors of order `n`. -/
abbrev Coordinates (d n : ℕ) :=
  ↥((Finset.univ : Finset (Fin d)).powersetCard n)

/-- Coordinate restriction, in the same order as `SimplexId.row`. -/
def restrictCoords (J : Coordinates d n) : Space d →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (J.val.orderEmbOfFin (Finset.mem_powersetCard.mp J.property).2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The selected determinant is alternating in the whole edge vectors. -/
def minor (J : Coordinates d n) : Space d [⋀^Fin n]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating.compLinearMap (restrictCoords J) with
    cont := by
      change Continuous (fun x : Fin n → Space d =>
        (Matrix.of fun i => restrictCoords J (x i)).det)
      exact Continuous.matrix_det (continuous_matrix fun i j =>
        ((continuous_apply j).comp (restrictCoords J).continuous_of_finiteDimensional).comp
          (continuous_apply i)) }

/-- The vector of all maximal coordinate minors of an edge family. -/
def minors (d n : ℕ) : Space d [⋀^Fin n]→L[ℝ] EuclideanSpace ℝ (Coordinates d n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Coordinates d n => ℝ)).symm.toContinuousLinearMap
    |>.compContinuousAlternatingMap (ContinuousAlternatingMap.pi fun J => minor J)

theorem minors_apply (x : Fin n → Space d) (J : Coordinates d n) :
    minors d n x J = (Matrix.of fun i => restrictCoords J (x i)).det := rfl

/-- The edges in units of `r`, based at the zeroth vertex. -/
def edges (y : Fin (n + 1) → Space d) (r : ℝ) (i : Fin n) : Space d :=
  r⁻¹ • (y i.succ - y 0)

/-- Subtract the base row in each augmented determinant. -/
theorem W_eq_norm_minors_sq (y : Fin (k + 2) → Space d) (r : ℝ) :
    W k (fun i j => y i j / r) = ‖minors d (k + 1) (edges y r)‖ ^ 2 := by
  rw [W, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun J _ => ?_
  let v : Fin (k + 2) → Fin (k + 1) → ℝ := fun i j => restrictCoords J (y i) j / r
  refine (det_snoc_sq v).trans ?_
  rw [minors_apply]
  congr 2
  ext i j
  simp [differences, v, edges, div_eq_inv_mul, mul_sub]

/-- Projection onto a space of dimension at most `k` kills every order-`k+1` minor. -/
theorem minors_project_eq_zero (V : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V ≤ k)
    (x : Fin (k + 1) → Space d) :
    minors d (k + 1) (fun i => V.starProjection (x i)) = 0 := by
  let v : Fin (k + 1) → V := fun i => V.orthogonalProjectionOnto (x i)
  have hdep : ¬LinearIndependent ℝ v := by
    intro h
    have hcard := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  exact ((minors d (k + 1)).toAlternatingMap.compLinearMap V.subtype).map_linearDependent v hdep

variable {r m L : ℝ}

theorem norm_edges_le (y : Fin (n + 1) → Space d) (hr : 0 < r) (hm : 0 ≤ m)
    (hy : ∀ i j, ‖y i - y j‖ ≤ 2 * m * r) :
    ‖edges y r‖ ≤ 2 * m := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [edges, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_le_iff₀' hr]
  exact hy i.succ 0

/-- Distance to the parallel linear space of the projected edges. Both endpoints
contribute, and converting from units of `L` to units of `r` costs at most `64*m`. -/
theorem norm_edges_sub_project_le (y : Fin (n + 1) → Space d)
    (a : Space d) (V : Submodule ℝ (Space d)) (hr : 0 < r) (hm : 0 ≤ m)
    (hL : 0 < L) (hLr : L ≤ 64 * m * r) :
    ‖edges y r - (fun i => V.starProjection (edges y r i))‖ ≤
      128 * m * Real.sqrt (∑ i, (Metric.infDist (y i - a) (V : Set (Space d)) / L) ^ 2) := by
  let S := ∑ i, (Metric.infDist (y i - a) (V : Set (Space d)) / L) ^ 2
  have hdist (i : Fin (n + 1)) :
      ‖(y i - a) - V.starProjection (y i - a)‖ ≤ 64 * m * r * Real.sqrt S := by
    rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
    refine le_trans (b := L * Real.sqrt S) ?_
      (mul_le_mul_of_nonneg_right hLr (Real.sqrt_nonneg _))
    apply (div_le_iff₀' hL).mp
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i =>
      (Metric.infDist (y i - a) (V : Set (Space d)) / L) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, edges, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr,
    ← sub_sub_sub_cancel_right (y i.succ) (y 0) a, map_sub, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (hdist i.succ) (hdist 0)).trans ?_)
  change _ ≤ r * (128 * m * Real.sqrt S)
  exact le_of_eq (by ring)

/-- A common positive constant for the two estimates, depending only on `d,k`. -/
def volumeConstant (d k : ℕ) : ℝ :=
  1 + (‖minors d (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * 2 ^ k * 128) ^ 2

theorem volumeConstant_pos (d k : ℕ) : 0 < volumeConstant d k := by
  unfold volumeConstant
  positivity

/-- Telescope the alternating map between the true edges and a comparison
family with vanishing minors. The family norm is the maximum of the edge norms. -/
private theorem minors_sq_le {x z : Fin (k + 1) → Space d} {S : ℝ}
    (hm : 0 ≤ m) (hS : 0 ≤ S) (hx : ‖x‖ ≤ 2 * m) (hz : ‖z‖ ≤ 2 * m)
    (hz0 : minors d (k + 1) z = 0) (hdist : ‖x - z‖ ≤ 128 * m * Real.sqrt S) :
    ‖minors d (k + 1) x‖ ^ 2 ≤ volumeConstant d k * m ^ (2 * k + 2) * S := by
  have h := (minors d (k + 1)).norm_image_sub_le x z
  rw [hz0, sub_zero, Fintype.card_fin, Nat.add_sub_cancel] at h
  let A := ‖minors d (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * 2 ^ k * 128
  have h' : ‖minors d (k + 1) x‖ ≤ A * m ^ (k + 1) * Real.sqrt S := by
    refine h.trans ?_
    calc
      _ ≤ ‖minors d (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * (2 * m) ^ k *
          (128 * m * Real.sqrt S) := by
        have hmax := max_le hx hz
        gcongr
      _ = A * m ^ (k + 1) * Real.sqrt S := by
        dsimp only [A]
        rw [mul_pow, pow_succ m k]
        ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
  rw [mul_pow, Real.sq_sqrt hS, mul_pow, ← pow_mul,
    show (k + 1) * 2 = 2 * k + 2 by omega]
  have hA : A ^ 2 ≤ volumeConstant d k := le_add_of_nonneg_left zero_le_one
  gcongr

/-- The affine-plane estimate holds even when the comparison space has
dimension less than `k`, and does not require a lower scale comparison. -/
theorem W_le_plane_of_finrank_le (y : Fin (k + 2) → Space d)
    (a : Space d) (V : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V ≤ k)
    (hr : 0 < r) (hm : 0 ≤ m) (hy : ∀ i j, ‖y i - y j‖ ≤ 2 * m * r)
    (hL : 0 < L) (hLr : L ≤ 64 * m * r) :
    W k (fun i j => y i j / r) ≤ volumeConstant d k * m ^ (2 * k + 2) *
      ∑ i, (Metric.infDist (y i - a) (V : Set (Space d)) / L) ^ 2 := by
  rw [W_eq_norm_minors_sq]
  have hx := norm_edges_le y hr hm hy
  refine minors_sq_le hm (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx ?_
    (minors_project_eq_zero V hV (edges y r))
    (norm_edges_sub_project_le y a V hr hm hL hLr)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (V.norm_starProjection_apply_le _).trans ((norm_le_pi_norm (edges y r) i).trans hx)

/-- The diameter estimate uses the zero family as the comparison. -/
theorem W_le_of_diameter (y : Fin (k + 2) → Space d)
    (hr : 0 < r) (hm : 0 ≤ m) (hy : ∀ i j, ‖y i - y j‖ ≤ 2 * m * r) :
    W k (fun i j => y i j / r) ≤ volumeConstant d k * m ^ (2 * k + 2) := by
  rw [W_eq_norm_minors_sq]
  have hx := norm_edges_le y hr hm hy
  have hz : minors d (k + 1) 0 = 0 := (minors d (k + 1)).toAlternatingMap.map_zero
  have hdist : ‖edges y r - 0‖ ≤ 128 * m * Real.sqrt 1 := by
    rw [sub_zero, Real.sqrt_one, mul_one]
    exact hx.trans (mul_le_mul_of_nonneg_right (by norm_num) hm)
  simpa only [mul_one] using
    minors_sq_le hm zero_le_one hx (by rw [norm_zero]; positivity) hz hdist

/-- Section 4, (4.4), for the affine `G.k`-plane through `a` parallel to `V`.
In particular this includes a singleton plane when `G.k = 0`. -/
theorem W_le_plane (G : Geometry d b) (y : Fin (G.k + 2) → Space d)
    (a : Space d) (V : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V = G.k)
    (hr : 0 < r) (hm : 1 ≤ m) (hy : ∀ i j, ‖y i - y j‖ ≤ 2 * m * r)
    (hL : 0 < L) (hLr : L ≤ 64 * m * r) :
    W G.k (fun i j => y i j / r) ≤ volumeConstant d G.k * m ^ (2 * G.k + 2) *
      ∑ i, (Metric.infDist (y i - a) (V : Set (Space d)) / L) ^ 2 :=
  W_le_plane_of_finrank_le y a V hV.le hr (zero_le_one.trans hm) hy hL hLr

/-- Section 4's bound independent of any comparison plane or side length. -/
theorem W_le (G : Geometry d b) (y : Fin (G.k + 2) → Space d)
    (hr : 0 < r) (hm : 1 ≤ m) (hy : ∀ i j, ‖y i - y j‖ ≤ 2 * m * r) :
    W G.k (fun i j => y i j / r) ≤ volumeConstant d G.k * m ^ (2 * G.k + 2) :=
  W_le_of_diameter y hr (zero_le_one.trans hm) hy

end Vertical.Volume
end
end
