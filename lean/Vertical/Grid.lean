-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

namespace Vertical.Grid

/-!
# Translated dyadic grids

The grid construction in Section 3 of the manuscript.

The shifts are fixed across generations. At each generation, one of the
three shifts gives a margin of at least one third, hence at least one
fourth. The parent index is given by integer Euclidean division.

The product results allow arbitrary coordinate exponents, including the
weighted generations of the manuscript.
-/

/-! ## Arithmetic of the three shifts -/

/-- Powers of two have residue one or two modulo three. -/
theorem two_pow_mod_three (n : ℕ) :
    (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Multiplication by `2^n` permutes the three residue classes.
The integer `k` can have either sign. -/
theorem third_decomposition (n : ℕ) (k : ℤ) :
    ∃ (j : Fin 3) (z : ℤ),
      k = (2 : ℤ) ^ n * (j.val : ℤ) + 3 * z := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin 3,
      ((2 : ℤ) ^ n % 3 * ((j.val : ℤ) % 3)) % 3 = k % 3 := by
    rcases two_pow_mod_three n with hn | hn <;>
      rcases hk with hr | hr | hr <;>
      rw [hn, hr] <;> decide
  refine ⟨j, ?_⟩
  rw [← Int.modEq_iff_add_fac, Int.ModEq, Int.mul_emod]
  exact hj

/-! ## The one-dimensional margin -/

/-- The coordinate measured in units of the grid side length. -/
def scaled (j : Fin 3) (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (n : ℝ) * (x - (j.val : ℝ) / 3)

/-- A stronger one-third margin.

For `y = 2^n x` and `k = ⌊3y⌋`, choose the shift and index so that
`k - 1 = 2^n j + 3z`. The resulting translated cell has center
`(2k + 1)/6` in the scaled coordinate before translation.
-/
theorem shifted_grid_thirds (x : ℝ) (n : ℕ) :
    ∃ (j : Fin 3) (z : ℤ),
      (z : ℝ) + 1 / 3 ≤ scaled j n x ∧
      scaled j n x < (z : ℝ) + 2 / 3 := by
  let y : ℝ := (2 : ℝ) ^ (n : ℝ) * x
  obtain ⟨j, z, hz⟩ := third_decomposition n (⌊3 * y⌋ - 1)
  have hr :
      (⌊3 * y⌋ : ℝ) - 1 =
        (2 : ℝ) ^ (n : ℝ) * (j.val : ℝ) + 3 * (z : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Real.rpow_natCast]
      using congrArg (fun a : ℤ => (a : ℝ)) hz
  have hs :
      scaled j n x =
        y - (2 : ℝ) ^ (n : ℝ) * (j.val : ℝ) / 3 := by
    dsimp [scaled, y]
    ring
  refine ⟨j, z, ?_⟩
  rw [hs]
  constructor
  · linarith only [hr, Int.floor_le (3 * y)]
  · linarith only [hr, Int.lt_floor_add_one (3 * y)]

/-- Every real coordinate lies in the middle half of some translated
dyadic interval at every prescribed nonnegative exponent. -/
theorem shifted_grid_margin (x : ℝ) (n : ℕ) :
    ∃ (j : Fin 3) (z : ℤ),
      (z : ℝ) + 1 / 4 ≤
        (2 : ℝ) ^ (n : ℝ) * (x - (j.val : ℝ) / 3) ∧
      (2 : ℝ) ^ (n : ℝ) * (x - (j.val : ℝ) / 3) ≤
        (z : ℝ) + 3 / 4 := by
  obtain ⟨j, z, hl, hu⟩ := shifted_grid_thirds x n
  unfold scaled at hl hu
  refine ⟨j, z, ?_, ?_⟩
  · linarith only [hl]
  · linarith only [hu]

/-! ## Physical intervals and their middle halves -/

/-- Physical position of a real-valued grid coordinate. -/
def gridPoint (j : Fin 3) (n : ℕ) (u : ℝ) : ℝ :=
  (j.val : ℝ) / 3 + u * (2 : ℝ) ^ (-(n : ℝ))

theorem gridPoint_le_iff {j : Fin 3} {n : ℕ} {u x : ℝ} :
    gridPoint j n u ≤ x ↔ u ≤ scaled j n x := by
  have hp : 0 < (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [gridPoint, scaled, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← div_eq_mul_inv, ← le_sub_iff_add_le', div_le_iff₀' hp]

theorem le_gridPoint_iff {j : Fin 3} {n : ℕ} {u x : ℝ} :
    x ≤ gridPoint j n u ↔ scaled j n x ≤ u := by
  have hp : 0 < (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [gridPoint, scaled, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀' hp]

/-- A half-open translated interval with side length `2^(-n)`. -/
def interval (j : Fin 3) (n : ℕ) (z : ℤ) : Set ℝ :=
  Set.Ico (gridPoint j n (z : ℝ))
    (gridPoint j n ((z : ℝ) + 1))

/-- The closed portion with margins at least one fourth of the side. -/
def middleHalf (j : Fin 3) (n : ℕ) (z : ℤ) : Set ℝ :=
  Set.Icc (gridPoint j n ((z : ℝ) + 1 / 4))
    (gridPoint j n ((z : ℝ) + 3 / 4))

/-- The half-open convention makes the floor the unique cell index. -/
theorem mem_interval_iff {j : Fin 3} {n : ℕ} {z : ℤ} {x : ℝ} :
    x ∈ interval j n z ↔ ⌊scaled j n x⌋ = z := by
  rw [interval, Set.mem_Ico, gridPoint_le_iff, ← not_le,
    gridPoint_le_iff, not_le, Int.floor_eq_iff]

theorem mem_middleHalf_iff {j : Fin 3} {n : ℕ} {z : ℤ} {x : ℝ} :
    x ∈ middleHalf j n z ↔
      (z : ℝ) + 1 / 4 ≤ scaled j n x ∧
      scaled j n x ≤ (z : ℝ) + 3 / 4 := by
  rw [middleHalf, Set.mem_Icc, gridPoint_le_iff, le_gridPoint_iff]

theorem middleHalf_subset_interval {j : Fin 3} {n : ℕ} {z : ℤ} :
    middleHalf j n z ⊆ interval j n z := by
  intro x hx
  obtain ⟨hl, hu⟩ := mem_middleHalf_iff.mp hx
  rw [mem_interval_iff, Int.floor_eq_iff]
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem exists_middleHalf (x : ℝ) (n : ℕ) :
    ∃ (j : Fin 3) (z : ℤ), x ∈ middleHalf j n z := by
  obtain ⟨j, z, h⟩ := shifted_grid_margin x n
  exact ⟨j, z, mem_middleHalf_iff.mpr h⟩

/-- Each fixed translated grid partitions the real line at each level. -/
theorem existsUnique_interval (j : Fin 3) (n : ℕ) (x : ℝ) :
    ∃! z : ℤ, x ∈ interval j n z := by
  refine ⟨⌊scaled j n x⌋, mem_interval_iff.mpr rfl, ?_⟩
  intro z hz
  exact (mem_interval_iff.mp hz).symm

/-! ## Nesting within a fixed translated grid -/

/-- Passing from exponent `m` to exponent `n ≤ m` divides the cell
index by `2^(m-n)` using Euclidean division, also for negative indices. -/
theorem floor_parent (j : Fin 3) {n m : ℕ} (h : n ≤ m) (x : ℝ) :
    ⌊scaled j m x⌋ / (2 : ℤ) ^ (m - n) = ⌊scaled j n x⌋ := by
  have hmul :
      scaled j m x =
        (((2 : ℤ) ^ (m - n) : ℤ) : ℝ) * scaled j n x := by
    simp only [scaled, Real.rpow_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [hmul]
  exact Int.cast_mul_floor_div_cancel_of_pos
    (n := (2 : ℤ) ^ (m - n)) (by positivity) (scaled j n x)

/-- Explicit containment of every fine interval in its parent. -/
theorem interval_subset_parent (j : Fin 3) {n m : ℕ} (h : n ≤ m)
    (w : ℤ) :
    interval j m w ⊆
      interval j n (w / (2 : ℤ) ^ (m - n)) := by
  intro x hx
  rw [mem_interval_iff, ← floor_parent j h x, mem_interval_iff.mp hx]

/-- Intersecting intervals in the same grid are nested in the direction
specified by their exponents. -/
theorem interval_nested {j : Fin 3} {n m : ℕ} {z w : ℤ}
    (h : n ≤ m)
    (hmeet : (interval j m w ∩ interval j n z).Nonempty) :
    interval j m w ⊆ interval j n z := by
  obtain ⟨x, hw, hz⟩ := hmeet
  have hp := interval_subset_parent j h w
  have he : z = w / (2 : ℤ) ^ (m - n) :=
    (mem_interval_iff.mp hz).symm.trans (mem_interval_iff.mp (hp hw))
  rw [he]
  exact hp

/-! ## Independent coordinate choices and product boxes

These results hold for every index type. In particular, for finite `ι`
the shift functions `ι → Fin 3` form the finite family of grids.
-/

variable {ι : Type*}

/-- The product box with independently prescribed coordinate exponents. -/
def box (j : ι → Fin 3) (n : ι → ℕ) (z : ι → ℤ) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ interval (j i) (n i) (z i)}

/-- The portion of the product box with quarter-side margins in every
coordinate. -/
def middleBox (j : ι → Fin 3) (n : ι → ℕ) (z : ι → ℤ) :
    Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ middleHalf (j i) (n i) (z i)}

theorem middleBox_subset_box {j : ι → Fin 3} {n : ι → ℕ} {z : ι → ℤ} :
    middleBox j n z ⊆ box j n z := by
  intro x hx i
  exact middleHalf_subset_interval (hx i)

/-- Simultaneous quarter-side margins for arbitrary coordinate exponents. -/
theorem shifted_grid_margin_pi (x : ι → ℝ) (n : ι → ℕ) :
    ∃ (j : ι → Fin 3) (z : ι → ℤ), ∀ i,
      (z i : ℝ) + 1 / 4 ≤
        (2 : ℝ) ^ (n i : ℝ) * (x i - ((j i).val : ℝ) / 3) ∧
      (2 : ℝ) ^ (n i : ℝ) * (x i - ((j i).val : ℝ) / 3) ≤
        (z i : ℝ) + 3 / 4 := by
  choose j z hj using fun i : ι => shifted_grid_margin (x i) (n i)
  exact ⟨j, z, hj⟩

/-- Every point belongs to the middle portion of some product box. -/
theorem exists_middleBox (x : ι → ℝ) (n : ι → ℕ) :
    ∃ (j : ι → Fin 3) (z : ι → ℤ),
      x ∈ middleBox j n z ∧ x ∈ box j n z := by
  obtain ⟨j, z, hj⟩ := shifted_grid_margin_pi x n
  have hm : x ∈ middleBox j n z := by
    intro i
    exact mem_middleHalf_iff.mpr (hj i)
  exact ⟨j, z, hm, middleBox_subset_box hm⟩

/-- The parent box is obtained by coordinatewise Euclidean division. -/
theorem box_subset_parent (j : ι → Fin 3) {n m : ι → ℕ}
    (h : n ≤ m) (w : ι → ℤ) :
    box j m w ⊆
      box j n (fun i => w i / (2 : ℤ) ^ (m i - n i)) := by
  intro x hx i
  exact interval_subset_parent (j i) (h i) (w i) (hx i)

/-- Intersecting boxes in one grid are nested whenever the exponents
are ordered coordinatewise. -/
theorem box_nested {j : ι → Fin 3} {n m : ι → ℕ} {z w : ι → ℤ}
    (h : n ≤ m)
    (hmeet : (box j m w ∩ box j n z).Nonempty) :
    box j m w ⊆ box j n z := by
  obtain ⟨x, hw, hz⟩ := hmeet
  intro y hy i
  have hi :
      (interval (j i) (m i) (w i) ∩
        interval (j i) (n i) (z i)).Nonempty :=
    ⟨x i, hw i, hz i⟩
  exact interval_nested (h i) hi (hy i)

/-! ## Weighted generations

Assign weight one to spatial coordinates and weight `α i` to projected
coordinates. The resulting side lengths are `2^(-⌊α i * h⌋₊)`.
-/

/-- Coordinate exponents at generation `h`. -/
def generation (α : ι → ℝ) (h : ℕ) (i : ι) : ℕ :=
  ⌊α i * (h : ℝ)⌋₊

theorem generation_mono {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    Monotone (generation α) := by
  intro h k hhk i
  have hle : (h : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hhk
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hle (hα i))

/-- Quarter-side covering at every weighted generation. -/
theorem weighted_grid_margin (α : ι → ℝ) (h : ℕ) (x : ι → ℝ) :
    ∃ (j : ι → Fin 3) (z : ι → ℤ),
      x ∈ middleBox j (generation α h) z ∧
      x ∈ box j (generation α h) z :=
  exists_middleBox x (generation α h)

/-- Nesting across arbitrary weighted generations of a fixed grid. -/
theorem weighted_box_nested {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    {h k : ℕ} (hhk : h ≤ k)
    {j : ι → Fin 3} {z w : ι → ℤ}
    (hmeet :
      (box j (generation α k) w ∩ box j (generation α h) z).Nonempty) :
    box j (generation α k) w ⊆ box j (generation α h) z :=
  box_nested (generation_mono hα hhk) hmeet

end Vertical.Grid

end
