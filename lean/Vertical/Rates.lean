-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Series
public import Vertical.Volume
public import Vertical.Tail
public import Vertical.Plane
public import Vertical.StandardizeBase
public import Vertical.Products

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Rates
open GridGeometry Standardize
variable {d b : ℕ} (G : Geometry d b)

/-- The secondary threshold is small enough for the loss in the large-error estimate. -/
def rate : ℝ := 1 / (128 * G.dim)
def cutoff (m : ℝ) := Real.exp (-rate G * m^2)
def power : ℝ := (↑(2*G.k+2) : ℝ) + G.dim
def profile (m : ℝ) := m ^ power G * cutoff G m
def tail : ℝ := Tail.tailConstant (G.k+1) (Module.finrank ℝ (E d b))
def simplex : ℝ := 2 * (2 * (d:ℝ))^G.k / ((G.k+2).factorial : ℝ)
def costFactor (C : ℝ) :=
  Volume.volumeConstant d G.k * ((G.k : ℝ) + 2) *
    ((Plane.lowerConstant G (K d))⁻¹ * tail G + C)
def allowance (C : ℝ) :=
  simplex G * (Volume.volumeConstant d G.k * tail G + costFactor G C *
    (Fintype.card (Shift d b) : ℝ)) * (32 * Real.exp ((power G + 2)^2 / (4*rate G)))

lemma rate_pos : 0 < rate G := by
  have hs := zero_lt_one.trans_le (Product.dim_ge_one G)
  unfold rate; positivity

lemma rate_le : rate G ≤ (1/64)/2 := by
  have hd := Product.dim_ge_one G
  unfold rate
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma rate_mul : rate G * G.dim ≤ (1/64)/2 := by
  have hs := zero_lt_one.trans_le (Product.dim_ge_one G)
  unfold rate
  field_simp
  norm_num

lemma simplex_pos : 0 < simplex G := by
  have hd : 0 < d := Nat.zero_lt_of_lt G.lt
  unfold simplex
  positivity

lemma tail_pos : 0 < tail G := Tail.tailConstant_pos _ _
lemma cutoff_pos (m) : 0 < cutoff G m := Real.exp_pos _
lemma profile_pos {m : ℝ} (hm : 1 ≤ m) : 0 < profile G m :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hm) _) (cutoff_pos G m)

lemma factor_pos {C : ℝ} (hC : 0 ≤ C) : 0 < costFactor G C := by
  have hv := Volume.volumeConstant_pos d G.k
  have hl := Plane.lowerConstant_pos G (K_pos d).le
  have ht := tail_pos G
  unfold costFactor
  positivity

lemma allowance_pos {C : ℝ} (hC : 0 ≤ C) : 0 < allowance G C := by
  have hs := simplex_pos G
  have hv := Volume.volumeConstant_pos d G.k
  have ht := tail_pos G
  have hc := factor_pos G hC
  unfold allowance
  positivity

variable {m C X Y : ℝ}

lemma half_decay : Real.exp (-(1/64) * m^2 / 2) ≤ cutoff G m := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (rate_le G) (sq_nonneg m)]

lemma decay : Real.exp (-(1/64) * m^2) ≤ cutoff G m := by
  apply le_trans _ (half_decay G)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg m]

lemma profile_eq (hm : 1 ≤ m) :
    profile G m = m ^ (2*G.k+2) * m ^ G.dim * cutoff G m := by
  unfold profile power
  rw [Real.rpow_add (zero_lt_one.trans_le hm), Real.rpow_natCast]

lemma large_rate (hm : 1 ≤ m) (hC : 0 ≤ C) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) * ((G.k:ℝ) + 2) *
      (Plane.lowerConstant G (K d))⁻¹ * tail G * Real.exp (-(1 / 64) * m ^ 2 / 2) * X ≤
      costFactor G C * profile G m * (X + Y) := by
  have hv := Volume.volumeConstant_pos d G.k
  have hl := Plane.lowerConstant_pos G (K_pos d).le
  have ht := tail_pos G
  have hms := Real.one_le_rpow hm (zero_le_one.trans (Product.dim_ge_one G))
  have hm' := zero_lt_one.trans_le hm
  rw [profile_eq G hm]
  unfold costFactor
  calc
    _ = (Volume.volumeConstant d G.k * ((G.k:ℝ)+2) *
        ((Plane.lowerConstant G (K d))⁻¹ * tail G)) *
        (m^(2*G.k+2) * 1 * Real.exp (-(1/64)*m^2/2)) * X := by ring
    _ ≤ _ := by
      have he := half_decay G (m := m)
      have hpos := cutoff_pos G m
      gcongr
      · exact le_add_of_nonneg_right hC
      · exact le_add_of_nonneg_right hy

lemma small_rate (hm : 1 ≤ m) (hC : 0 ≤ C) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Volume.volumeConstant d G.k * m ^ (2 * G.k + 2) * ((G.k:ℝ) + 2) *
      (C * (m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * X + cutoff G m * Y)) ≤
      costFactor G C * profile G m * (X+Y) := by
  have hv := Volume.volumeConstant_pos d G.k
  have hl := Plane.lowerConstant_pos G (K_pos d).le
  have ht := tail_pos G
  have hms := Real.one_le_rpow hm (zero_le_one.trans (Product.dim_ge_one G))
  have hm' := zero_lt_one.trans_le hm
  have he := cutoff_pos G m
  have he' := decay G (m := m)
  have hd : m ^ G.dim * Real.exp (-(1 / 64) * m ^ 2) * X + cutoff G m * Y ≤
      m ^ G.dim * cutoff G m * (X+Y) := by
    rw [mul_add]
    exact add_le_add (by gcongr)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left he.le hms) hy)
  rw [profile_eq G hm]
  unfold costFactor
  calc
    _ ≤ Volume.volumeConstant d G.k * m ^ (2*G.k+2) * ((G.k:ℝ)+2) *
        (((Plane.lowerConstant G (K d))⁻¹ * tail G + C) *
          (m^G.dim * cutoff G m * (X+Y))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (le_add_of_nonneg_left (by positivity)) hd (by positivity) (by positivity)
    _ = _ := by ring

lemma price (hC : 0 ≤ C) (n : ℕ) :
    simplex G * (Volume.volumeConstant d G.k * tail G + costFactor G C *
      (Fintype.card (Shift d b) : ℝ)) * profile G (n+1) ≤ Bands.price (allowance G C) n := by
  have hs := simplex_pos G
  have hv := Volume.volumeConstant_pos d G.k
  have ht := tail_pos G
  have hc := factor_pos G hC
  have hp : 0 ≤ power G := add_nonneg (by positivity) (zero_le_one.trans (Product.dim_ge_one G))
  refine le_trans (mul_le_mul_of_nonneg_left (Bands.absorb hp (rate_pos G) n) (by positivity)) ?_
  unfold allowance Bands.price
  exact le_of_eq (by ring)

lemma coarse_price (hC : 0 ≤ C) (n : ℕ) :
    simplex G * (Volume.volumeConstant d G.k * ((n:ℝ)+1) ^ (2*G.k+2) *
      tail G * Real.exp (-(1/64) * ((n:ℝ)+1)^2)) ≤ Bands.price (allowance G C) n := by
  have hs := simplex_pos G
  have hv := Volume.volumeConstant_pos d G.k
  have ht := tail_pos G
  have hc := factor_pos G hC
  have hm : 1 ≤ (n:ℝ)+1 := by simp
  have hp := profile_pos G hm
  have hms := Real.one_le_rpow hm (zero_le_one.trans (Product.dim_ge_one G))
  refine le_trans ?_ (price G hC n)
  calc
    _ = simplex G * (Volume.volumeConstant d G.k * tail G) *
        (((n:ℝ)+1)^(2*G.k+2) * 1 * Real.exp (-(1/64) * ((n:ℝ)+1)^2)) := by ring
    _ ≤ simplex G * (Volume.volumeConstant d G.k * tail G) * profile G (n+1) := by
      rw [profile_eq G hm]
      have hcut := cutoff_pos G ((n:ℝ)+1)
      have he := decay G (m := (n:ℝ)+1)
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hs.le) hp.le

lemma fine_price (hC : 0 ≤ C) (n : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    simplex G * (costFactor G C * profile G (n+1) *
      (X + (Fintype.card (Shift d b) : ℝ) * Y)) ≤ Bands.price (allowance G C) n * (X+Y) := by
  have hs := simplex_pos G
  have hv := Volume.volumeConstant_pos d G.k
  have ht := tail_pos G
  have hc := factor_pos G hC
  have hp := profile_pos G (by simp : (1:ℝ) ≤ (n:ℝ)+1)
  have hcard : 1 ≤ (Fintype.card (Shift d b) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Shift d b))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price G hC n) (add_nonneg hx hy))
  have he := le_mul_of_one_le_left hx hcard
  calc
    _ ≤ simplex G * (costFactor G C * profile G (n+1) *
        ((Fintype.card (Shift d b) : ℝ) * X + (Fintype.card (Shift d b) : ℝ) * Y)) := by
      gcongr
    _ = simplex G * (costFactor G C * (Fintype.card (Shift d b) : ℝ)) *
        profile G (n+1) * (X+Y) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hx hy)
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs.le

end Rates
end Vertical
