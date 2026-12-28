-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Vertical.Definitions
public import Vertical.Grid

@[expose] public section
noncomputable section

open Set

namespace Vertical.GridGeometry

/-! Weighted translated grids on the space of spatial and projected points. -/

abbrev Axis (d b : ℕ) := Fin d ⊕ Fin b
abbrev Shift (d b : ℕ) := Axis d b → Fin 3
abbrev Index (d b : ℕ) := Axis d b → ℤ

variable {d b : ℕ} (G : Geometry d b)

/-- Joining the two components of a point without changing their coordinates. -/
def coord (p : Point d b) : Axis d b → ℝ :=
  Sum.elim (fun i => p.1 i) p.2

def alpha : Axis d b → ℝ := Sum.elim (fun _ => 1) G.weight

theorem one_le_alpha (i : Axis d b) : 1 ≤ alpha G i := by
  cases i with
  | inl _ => exact le_rfl
  | inr i => exact G.ge i

theorem alpha_nonneg (i : Axis d b) : 0 ≤ alpha G i :=
  zero_le_one.trans (one_le_alpha G i)

def L (h : ℕ) : ℝ := (1 / 2 : ℝ) ^ h

theorem L_pos (h : ℕ) : 0 < L h := by unfold L; positivity

def level (h : ℕ) := Grid.generation (alpha G) h

def side (h : ℕ) (i : Axis d b) : ℝ := (2 : ℝ) ^ (-(level G h i : ℝ))

/-- Half-open cells at generation h in the translated grid j. -/
def box (j : Shift d b) (h : ℕ) (a : Index d b) : Set (Point d b) :=
  coord ⁻¹' Grid.box j (level G h) a

/-- The closed portion with quarter-side margins, denoted by Q° in the paper. -/
def quarter (j : Shift d b) (h : ℕ) (a : Index d b) : Set (Point d b) :=
  coord ⁻¹' Grid.middleBox j (level G h) a

def eighthInterval (j : Fin 3) (n : ℕ) (a : ℤ) : Set ℝ :=
  Icc (Grid.gridPoint j n ((a : ℝ) + 1 / 8)) (Grid.gridPoint j n ((a : ℝ) + 7 / 8))

/-- The closed portion with eighth-side margins, denoted by Q* in the paper. -/
def eighth (j : Shift d b) (h : ℕ) (a : Index d b) : Set (Point d b) :=
  {p | ∀ i, coord p i ∈ eighthInterval (j i) (level G h i) (a i)}

/-! ### Fixed grids and the finite family of shifts -/

theorem card_shift : Fintype.card (Shift d b) = 3 ^ (d + b) := by
  simp [Shift, Axis]

theorem exists_quarter (h : ℕ) (p : Point d b) :
    ∃ (j : Shift d b) (a : Index d b), p ∈ quarter G j h a :=
  let ⟨j, a, hp, _⟩ := Grid.weighted_grid_margin (alpha G) h (coord p)
  ⟨j, a, hp⟩

theorem quarter_cover (h : ℕ) :
    (⋃ j : Shift d b, ⋃ a : Index d b, quarter G j h a) = univ := by
  apply eq_univ_of_forall
  intro p
  simpa only [mem_iUnion] using exists_quarter G h p

/-- The index of the unique half-open cell containing p in the chosen grid. -/
def cellIndex (j : Shift d b) (h : ℕ) (p : Point d b) : Index d b :=
  fun i => ⌊Grid.scaled (j i) (level G h i) (coord p i)⌋

theorem mem_box_iff {j : Shift d b} {h : ℕ} {p : Point d b} {a : Index d b} :
    p ∈ box G j h a ↔ cellIndex G j h p = a := by
  constructor
  · intro hp
    exact funext fun i => Grid.mem_interval_iff.mp (hp i)
  · intro he i
    exact Grid.mem_interval_iff.mpr (congrFun he i)

theorem existsUnique_box (j : Shift d b) (h : ℕ) (p : Point d b) :
    ∃! a : Index d b, p ∈ box G j h a := by
  refine ⟨cellIndex G j h p, (mem_box_iff G).mpr rfl, fun _ ha => ?_⟩
  exact ((mem_box_iff G).mp ha).symm

theorem box_cover (j : Shift d b) (h : ℕ) :
    (⋃ a : Index d b, box G j h a) = univ := by
  exact eq_univ_of_forall fun p => mem_iUnion.mpr (existsUnique_box G j h p).exists

theorem pairwise_disjoint (j : Shift d b) (h : ℕ) :
    Pairwise (fun a a' => Disjoint (box G j h a) (box G j h a')) := by
  intro a a' hne
  exact disjoint_left.mpr fun _ ha ha' =>
    hne (((mem_box_iff G).mp ha).symm.trans ((mem_box_iff G).mp ha'))

/-- Coarsen the index from generation k to generation h. -/
def parent (h k : ℕ) (a : Index d b) : Index d b :=
  fun i => a i / (2 : ℤ) ^ (level G k i - level G h i)

theorem box_subset_parent (j : Shift d b) {h k : ℕ} (hhk : h ≤ k) (a : Index d b) :
    box G j k a ⊆ box G j h (parent G h k a) :=
  preimage_mono (Grid.box_subset_parent j (Grid.generation_mono (alpha_nonneg G) hhk) a)

theorem box_nested {j : Shift d b} {h k : ℕ} {a c : Index d b} (hhk : h ≤ k)
    (hmeet : (box G j k c ∩ box G j h a).Nonempty) :
    box G j k c ⊆ box G j h a := by
  obtain ⟨p, hc, ha⟩ := hmeet
  exact preimage_mono (Grid.weighted_box_nested (alpha_nonneg G) hhk ⟨coord p, hc, ha⟩)

/-! ### Borel sets on the given product space -/

theorem continuous_coord (i : Axis d b) : Continuous fun p : Point d b => coord p i := by
  cases i <;> simp only [coord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem measurableSet_box (j : Shift d b) (h : ℕ) (a : Index d b) :
    MeasurableSet (box G j h a) := by
  change MeasurableSet {p : Point d b | ∀ i, coord p i ∈ Grid.interval (j i) (level G h i) (a i)}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (continuous_coord i).measurable

theorem isClosed_quarter (j : Shift d b) (h : ℕ) (a : Index d b) :
    IsClosed (quarter G j h a) := by
  change IsClosed {p : Point d b | ∀ i, coord p i ∈ Grid.middleHalf (j i) (level G h i) (a i)}
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_coord i)

theorem isClosed_eighth (j : Shift d b) (h : ℕ) (a : Index d b) :
    IsClosed (eighth G j h a) := by
  rw [eighth, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_coord i)

theorem measurableSet_quarter (j : Shift d b) (h : ℕ) (a : Index d b) :
    MeasurableSet (quarter G j h a) := (isClosed_quarter G j h a).measurableSet

theorem measurableSet_eighth (j : Shift d b) (h : ℕ) (a : Index d b) :
    MeasurableSet (eighth G j h a) := (isClosed_eighth G j h a).measurableSet

theorem measurable_cellIndex (j : Shift d b) (h : ℕ) :
    Measurable (cellIndex G j h) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul ((continuous_coord i).measurable.sub measurable_const)).floor

/-! ### Dyadic lengths and weighted side estimates -/

@[simp] theorem L_zero : L 0 = 1 := by simp [L]

theorem L_succ (h : ℕ) : L (h + 1) = L h / 2 := by
  rw [L, L, pow_succ]
  ring

theorem L_strictAnti : StrictAnti L :=
  pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

theorem L_le_one (h : ℕ) : L h ≤ 1 := L_zero ▸ L_strictAnti.antitone (Nat.zero_le h)

/-- In particular, take x = 32 m r in the choice of generation for a shell. -/
theorem existsUnique_L {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ∃! h : ℕ, x ≤ L h ∧ L h < 2 * x := by
  obtain ⟨h, hlt, hle⟩ := exists_nat_pow_near_of_lt_one hx h1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change L (h + 1) < x at hlt
  change x ≤ L h at hle
  refine ⟨h, ⟨hle, ?_⟩, ?_⟩
  · rw [L_succ] at hlt
    linarith
  · rintro k ⟨hk, hk'⟩
    rcases lt_trichotomy k h with hkh | he | hhk
    · have ht := L_strictAnti.antitone (Nat.succ_le_of_lt hkh)
      rw [L_succ] at ht
      linarith
    · exact he
    · exact False.elim ((hlt.trans_le hk).not_ge
        (L_strictAnti.antitone (Nat.succ_le_of_lt hhk)))

theorem L_rpow (h : ℕ) (u : ℝ) : L h ^ u = (2 : ℝ) ^ (-(u * h)) := by
  rw [mul_comm u, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), L, one_div_pow, one_div,
    Real.inv_rpow (by positivity)]

@[simp] theorem level_space (h : ℕ) (i : Fin d) : level G h (.inl i) = h := by
  simp [level, Grid.generation, alpha]

@[simp] theorem level_time (h : ℕ) (i : Fin b) :
    level G h (.inr i) = ⌊G.weight i * h⌋₊ := rfl

@[simp] theorem side_space (h : ℕ) (i : Fin d) : side G h (.inl i) = L h := by
  simp [side, L, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem side_pos (h : ℕ) (i : Axis d b) : 0 < side G h i :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem rpow_le_side (h : ℕ) (i : Axis d b) : L h ^ alpha G i ≤ side G h i := by
  rw [L_rpow, side]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (Nat.floor_le (mul_nonneg (alpha_nonneg G i) (Nat.cast_nonneg h))))

theorem side_lt_two_mul_rpow (h : ℕ) (i : Axis d b) :
    side G h i < 2 * L h ^ alpha G i := by
  rw [L_rpow, side]
  calc
    _ < (2 : ℝ) ^ (1 + -(alpha G i * h)) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      change -(⌊alpha G i * h⌋₊ : ℝ) < _
      linarith only [Nat.lt_floor_add_one (alpha G i * h)]
    _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

theorem side_time_bounds (h : ℕ) (i : Fin b) :
    L h ^ G.weight i ≤ side G h (.inr i) ∧ side G h (.inr i) < 2 * L h ^ G.weight i :=
  ⟨rpow_le_side G h (.inr i), side_lt_two_mul_rpow G h (.inr i)⟩

/-! ### Margins in physical coordinates -/

def lower (j : Shift d b) (h : ℕ) (a : Index d b) (i : Axis d b) : ℝ :=
  Grid.gridPoint (j i) (level G h i) (a i)

theorem gridPoint_add (j : Shift d b) (h : ℕ) (a : Index d b) (i : Axis d b) (u : ℝ) :
    Grid.gridPoint (j i) (level G h i) ((a i : ℝ) + u) =
      lower G j h a i + u * side G h i := by
  simp only [lower, side, Grid.gridPoint, add_mul, add_assoc]

variable {G} {j : Shift d b} {h : ℕ} {a : Index d b} {p q z : Point d b}

theorem mem_box_bounds :
    p ∈ box G j h a ↔ ∀ i, lower G j h a i ≤ coord p i ∧
      coord p i < lower G j h a i + side G h i := by
  change (∀ i, coord p i ∈ Grid.interval (j i) (level G h i) (a i)) ↔ _
  exact forall_congr' fun i => by
    rw [Grid.interval, mem_Ico, gridPoint_add, one_mul]
    rfl

theorem mem_quarter_bounds :
    p ∈ quarter G j h a ↔ ∀ i, lower G j h a i + 1 / 4 * side G h i ≤ coord p i ∧
      coord p i ≤ lower G j h a i + 3 / 4 * side G h i := by
  change (∀ i, coord p i ∈ Grid.middleHalf (j i) (level G h i) (a i)) ↔ _
  exact forall_congr' fun i => by
    rw [Grid.middleHalf, mem_Icc, gridPoint_add, gridPoint_add]

theorem mem_eighth_bounds :
    p ∈ eighth G j h a ↔ ∀ i, lower G j h a i + 1 / 8 * side G h i ≤ coord p i ∧
      coord p i ≤ lower G j h a i + 7 / 8 * side G h i := by
  rw [eighth, mem_ofPred_eq]
  exact forall_congr' fun i => by
    rw [eighthInterval, mem_Icc, gridPoint_add, gridPoint_add]

theorem mem_eighth_of_coord_le (hz : z ∈ quarter G j h a)
    (hq : ∀ i, |coord q i - coord z i| ≤ side G h i / 8) : q ∈ eighth G j h a := by
  apply mem_eighth_bounds.mpr
  intro i
  obtain ⟨hl, hu⟩ := mem_quarter_bounds.mp hz i
  obtain ⟨hl', hu'⟩ := abs_le.mp (hq i)
  constructor <;> linarith only [hl, hu, hl', hu']

theorem mem_box_of_coord_lt (hz : z ∈ eighth G j h a)
    (hq : ∀ i, |coord q i - coord z i| < side G h i / 8) : q ∈ box G j h a := by
  apply mem_box_bounds.mpr
  intro i
  obtain ⟨hl, hu⟩ := mem_eighth_bounds.mp hz i
  obtain ⟨hl', hu'⟩ := abs_lt.mp (hq i)
  constructor <;> linarith only [hl, hu, hl', hu']

theorem quarter_subset_eighth : quarter G j h a ⊆ eighth G j h a := by
  intro z hz
  apply mem_eighth_of_coord_le hz
  intro i
  rw [sub_self, abs_zero]
  exact div_nonneg (side_pos G h i).le (by norm_num)

theorem eighth_subset_box : eighth G j h a ⊆ box G j h a := by
  intro z hz
  apply mem_box_of_coord_lt hz
  intro i
  rw [sub_self, abs_zero]
  exact div_pos (side_pos G h i) (by norm_num)

theorem quarter_subset_box : quarter G j h a ⊆ box G j h a :=
  quarter_subset_eighth.trans eighth_subset_box

/-- Even for negative cell indices the physical midpoint realizes all margins. -/
theorem quarter_nonempty (G : Geometry d b) (j : Shift d b) (h : ℕ) (a : Index d b) :
    (quarter G j h a).Nonempty := by
  let x (i : Axis d b) := lower G j h a i + side G h i / 2
  let p : Point d b := (WithLp.toLp 2 (fun i => x (.inl i)), fun i => x (.inr i))
  have he (i : Axis d b) : coord p i = x i := by cases i <;> rfl
  refine ⟨p, mem_quarter_bounds.mpr fun i => ?_⟩
  rw [he]
  dsimp only [x]
  constructor <;> linarith only [side_pos G h i]

theorem box_nonempty (G : Geometry d b) (j : Shift d b) (h : ℕ) (a : Index d b) :
    (box G j h a).Nonempty :=
  (quarter_nonempty G j h a).mono quarter_subset_box

theorem coord_sub_lt_side (hp : p ∈ box G j h a) (hq : q ∈ box G j h a) (i : Axis d b) :
    |coord p i - coord q i| < side G h i := by
  obtain ⟨pl, pu⟩ := mem_box_bounds.mp hp i
  obtain ⟨ql, qu⟩ := mem_box_bounds.mp hq i
  exact abs_lt.mpr ⟨by linarith only [pl, qu], by linarith only [pu, ql]⟩

/-! ### Inscribed balls in the metric of Geometry -/

theorem coord_sub_lt_of_mem_ball {R : ℝ} (hp : p ∈ G.ball q R) (i : Axis d b) :
    |coord p i - coord q i| < R ^ alpha G i := by
  cases i with
  | inl i =>
    change |p.1 i - q.1 i| < R ^ (1 : ℝ)
    rw [Real.rpow_one, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (p.1 - q.1) i).trans_lt hp.1
  | inr i => exact hp.2 i

theorem rpow_eighth_le (G : Geometry d b) (h : ℕ) (i : Axis d b) :
    (L h / 8) ^ alpha G i ≤ side G h i / 8 := by
  rw [Real.div_rpow (L_pos h).le (by norm_num)]
  exact div_le_div₀ (side_pos G h i).le (rpow_le_side G h i)
    (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (one_le_alpha G i))

theorem ball_subset_eighth (hq : q ∈ quarter G j h a) :
    G.ball q (L h / 8) ⊆ eighth G j h a := by
  intro p hp
  exact mem_eighth_of_coord_le hq fun i =>
    (coord_sub_lt_of_mem_ball hp i).le.trans (rpow_eighth_le G h i)

theorem ball_subset_box (hq : q ∈ eighth G j h a) :
    G.ball q (L h / 8) ⊆ box G j h a := by
  intro p hp
  exact mem_box_of_coord_lt hq fun i =>
    (coord_sub_lt_of_mem_ball hp i).trans_le (rpow_eighth_le G h i)

/-! ### A uniform circumscribed ball centered at any point of the box -/

/-- A convenient dimension-only enlargement that also absorbs the factor two
from rounding the time exponents. -/
def K (d : ℕ) : ℝ := d + 2

theorem two_le_K (d : ℕ) : 2 ≤ K d := le_add_of_nonneg_left (Nat.cast_nonneg d)

theorem K_pos (d : ℕ) : 0 < K d := lt_of_lt_of_le (by norm_num) (two_le_K d)

theorem norm_lt_K_mul {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, |x i| ≤ R) :
    ‖x‖ < K (Fintype.card ι) * R := by
  have hK : (Fintype.card ι : ℝ) < K (Fintype.card ι) ^ 2 := by
    unfold K
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  apply (sq_lt_sq₀ (norm_nonneg _) (mul_pos (K_pos _) hR).le).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hR))
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => ‖x i‖ ^ 2) (R ^ 2)
      (fun i _ => by
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hR.le).mpr (hx i))

theorem space_sub_lt (hp : p ∈ box G j h a) (hq : q ∈ box G j h a) :
    ‖p.1 - q.1‖ < K d * L h := by
  have he : ∀ i, |(p.1 - q.1) i| ≤ L h := by
    intro i
    have hi := coord_sub_lt_side hp hq (.inl i)
    rw [side_space] at hi
    exact hi.le
  simpa only [Fintype.card_fin] using norm_lt_K_mul (L_pos h) he

theorem side_le_rpow_mul (G : Geometry d b) (h : ℕ) (i : Axis d b) {C : ℝ}
    (hC : 2 ≤ C) : side G h i ≤ (C * L h) ^ alpha G i := by
  have h1 : 1 ≤ C := le_trans (by norm_num) hC
  rw [Real.mul_rpow (zero_le_one.trans h1) (L_pos h).le]
  exact (side_lt_two_mul_rpow G h i).le.trans
    (mul_le_mul_of_nonneg_right (hC.trans (Real.self_le_rpow_of_one_le h1 (one_le_alpha G i)))
      (Real.rpow_pos_of_pos (L_pos h) _).le)

theorem box_subset_ball_of_le (hq : q ∈ box G j h a) {R : ℝ} (hR : K d * L h ≤ R) :
    box G j h a ⊆ G.ball q R := by
  intro p hp
  refine ⟨(space_sub_lt hp hq).trans_le hR, fun i => ?_⟩
  exact (coord_sub_lt_side hp hq (.inr i)).trans_le
    ((side_le_rpow_mul G h (.inr i) (two_le_K d)).trans
      (Real.rpow_le_rpow (mul_pos (K_pos d) (L_pos h)).le hR (alpha_nonneg G (.inr i))))

theorem box_subset_ball (hq : q ∈ box G j h a) :
    box G j h a ⊆ G.ball q (K d * L h) :=
  box_subset_ball_of_le hq le_rfl

/-- The smaller grid may have an entirely different translation. -/
theorem box_subset_of_meets_eighth {j' : Shift d b} {k : ℕ} {c : Index d b}
    (hmeet : (box G j' k c ∩ eighth G j h a).Nonempty)
    (hsize : K d * L k ≤ L h / 8) : box G j' k c ⊆ box G j h a := by
  obtain ⟨_, hp, hq⟩ := hmeet
  exact (box_subset_ball_of_le hp hsize).trans (ball_subset_box hq)

/-! ### Standardized Euclidean distance and shell localization -/

/-- Differences divided by the coordinate scales of the Gaussian observation. -/
def standardized (G : Geometry d b) (r : ℝ) (p q : Point d b) :
    EuclideanSpace ℝ (Axis d b) :=
  WithLp.toLp 2 fun i => (coord p i - coord q i) / r ^ alpha G i

def standardDist (G : Geometry d b) (r : ℝ) (p q : Point d b) : ℝ :=
  ‖standardized G r p q‖

theorem standardDist_nonneg (G : Geometry d b) (r : ℝ) (p q : Point d b) :
    0 ≤ standardDist G r p q := norm_nonneg _

variable {r m : ℝ}

/-- Equality with the squared length in the shell decomposition. -/
theorem standardDist_sq (G : Geometry d b) (hr : 0 < r) (p q : Point d b) :
    standardDist G r p q ^ 2 = ‖p.1 - q.1‖ ^ 2 / r ^ 2 +
      ∑ i, |p.2 i - q.2 i| ^ 2 / r ^ (2 * G.weight i) := by
  have hpow (i : Fin b) : r ^ (2 * G.weight i) = (r ^ G.weight i) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hr.le, Real.rpow_two]
  simp only [standardDist, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    standardized, coord, alpha, Sum.elim_inl, Sum.elim_inr,
    Real.rpow_one, Real.norm_eq_abs, sq_abs, div_pow, Finset.sum_div, hpow,
    PiLp.sub_apply]

theorem space_div_le_standardDist (G : Geometry d b) (hr : 0 < r) (p q : Point d b) :
    ‖p.1 - q.1‖ / r ≤ standardDist G r p q := by
  apply (sq_le_sq₀ (div_nonneg (norm_nonneg _) hr.le) (standardDist_nonneg G r p q)).mp
  rw [div_pow, standardDist_sq G hr]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

theorem coord_div_le_standardDist (G : Geometry d b) (hr : 0 < r) (p q : Point d b)
    (i : Axis d b) : |coord p i - coord q i| / r ^ alpha G i ≤ standardDist G r p q := by
  have hi := PiLp.norm_apply_le (standardized G r p q) i
  change ‖(coord p i - coord q i) / r ^ alpha G i‖ ≤ _ at hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr _)] at hi
  exact hi

/-- For a shell number m ≥ 1, the linear factor m on each projected
difference can be absorbed by the power of the metric radius. -/
theorem mem_ball_of_standardDist_lt (hr : 0 < r) (hm : 1 ≤ m)
    (hp : standardDist G r p q < m) : p ∈ G.ball q (m * r) := by
  refine ⟨(div_lt_iff₀ hr).mp ((space_div_le_standardDist G hr p q).trans_lt hp), ?_⟩
  intro i
  have hi : |p.2 i - q.2 i| / r ^ G.weight i < m :=
    (coord_div_le_standardDist G hr p q (.inr i)).trans_lt hp
  have hpow := Real.rpow_pos_of_pos hr (G.weight i)
  rw [Real.mul_rpow (zero_le_one.trans hm) hr.le]
  exact ((div_lt_iff₀ hpow).mp hi).trans_le
    (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hm (G.ge i)) hpow.le)

theorem mem_eighth_of_standardDist_lt (hz : z ∈ quarter G j h a)
    (hr : 0 < r) (hm : 1 ≤ m) (hsize : 32 * m * r ≤ L h)
    (hq : standardDist G r q z < m) : q ∈ eighth G j h a := by
  apply ball_subset_eighth hz
  have hb := mem_ball_of_standardDist_lt hr hm hq
  have hs : m * r ≤ L h / 8 := by linarith only [hsize, L_pos h]
  exact ⟨hb.1.trans_le hs, fun i => (hb.2 i).trans_le
    (Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hm) hr.le) hs (alpha_nonneg G (.inr i)))⟩

/-- One choice of generation and cell works simultaneously for every sample
whose standardized distance from the observation z is below m. -/
theorem shell_cover (G : Geometry d b) (z : Point d b) (hr : 0 < r) (hm : 1 ≤ m)
    (hsmall : 32 * m * r ≤ 1) :
    ∃ (h : ℕ) (j : Shift d b) (a : Index d b),
      (32 * m * r ≤ L h ∧ L h < 64 * m * r) ∧ z ∈ quarter G j h a ∧
      {q | standardDist G r q z < m} ⊆ eighth G j h a := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  obtain ⟨h, ⟨hl, hu⟩, _⟩ := existsUnique_L (by positivity) hsmall
  obtain ⟨j, a, hz⟩ := exists_quarter G h z
  refine ⟨h, j, a, ⟨hl, ?_⟩, hz, fun _ hq => mem_eighth_of_standardDist_lt hz hr hm hl hq⟩
  linarith only [hu]

/-! ### Local finiteness at every fixed generation -/

/-- In a fixed grid only finitely many boxes meet a given ball. -/
theorem finite_boxes_meeting_ball (G : Geometry d b) (j : Shift d b) (h : ℕ)
    (p : Point d b) (R : ℝ) :
    {a : Index d b | (box G j h a ∩ G.ball p R).Nonempty}.Finite := by
  let f (i : Axis d b) (u : ℝ) := ⌊Grid.scaled (j i) (level G h i) u⌋
  have hf (i : Axis d b) : Monotone (f i) := by
    intro x y hxy
    exact Int.floor_mono (mul_le_mul_of_nonneg_left (sub_le_sub hxy le_rfl)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le)
  let lo : Index d b := fun i => f i (coord p i - R ^ alpha G i)
  let hi : Index d b := fun i => f i (coord p i + R ^ alpha G i)
  refine (finite_Icc lo hi).subset ?_
  rintro a ⟨q, hq, hball⟩
  rw [← (mem_box_iff G).mp hq]
  have hbounds (i : Axis d b) := abs_lt.mp (coord_sub_lt_of_mem_ball hball i)
  constructor
  · intro i
    exact hf i (by linarith only [(hbounds i).1] : coord p i - R ^ alpha G i ≤ coord q i)
  · intro i
    exact hf i (by linarith only [(hbounds i).2] : coord q i ≤ coord p i + R ^ alpha G i)

/-- The finite family of grids gives an actual finite cover on any ball. -/
theorem finite_quarter_cover_ball (G : Geometry d b) (h : ℕ) (p : Point d b) (R : ℝ) :
    ∃ s : Finset (Shift d b × Index d b),
      G.ball p R ⊆ ⋃ u ∈ s, quarter G u.1 h u.2 := by
  let s := ⋃ j : Shift d b,
    Prod.mk j '' {a : Index d b | (box G j h a ∩ G.ball p R).Nonempty}
  have hs : s.Finite := finite_iUnion fun j => (finite_boxes_meeting_ball G j h p R).image _
  refine ⟨hs.toFinset, ?_⟩
  intro q hq
  obtain ⟨j, a, ha⟩ := exists_quarter G h q
  refine mem_iUnion₂.mpr ⟨(j, a), hs.mem_toFinset.mpr ?_, ha⟩
  exact mem_iUnion.mpr ⟨j, a, ⟨q, quarter_subset_box ha, hq⟩, rfl⟩

/-- The parent formula also computes the coarse cell of a given point. -/
theorem parent_cellIndex (G : Geometry d b) (j : Shift d b) {h k : ℕ} (hhk : h ≤ k)
    (p : Point d b) : parent G h k (cellIndex G j k p) = cellIndex G j h p :=
  ((mem_box_iff G).mp (box_subset_parent G j hhk _ ((mem_box_iff G).mpr rfl))).symm

theorem finite_descendants (G : Geometry d b) {h k : ℕ} (hhk : h ≤ k)
    (a : Index d b) : {c : Index d b | parent G h k c = a}.Finite := by
  let j : Shift d b := fun _ => 0
  obtain ⟨p, hp⟩ := box_nonempty G j h a
  refine (finite_boxes_meeting_ball G j k p (K d * L h)).subset ?_
  intro c hc
  obtain ⟨q, hq⟩ := box_nonempty G j k c
  refine ⟨q, hq, box_subset_ball hp ?_⟩
  change parent G h k c = a at hc
  rw [← hc]
  exact box_subset_parent G j hhk c hq

/-- A finite disjoint refinement using the explicit parent indices. -/
theorem box_eq_iUnion_descendants (G : Geometry d b) (j : Shift d b) {h k : ℕ}
    (hhk : h ≤ k) (a : Index d b) :
    box G j h a = ⋃ c ∈ (finite_descendants G hhk a).toFinset, box G j k c := by
  ext p
  have hs := finite_descendants G hhk a
  rw [mem_iUnion₂]
  constructor
  · intro hp
    refine ⟨cellIndex G j k p, hs.mem_toFinset.mpr ?_, (mem_box_iff G).mpr rfl⟩
    exact (parent_cellIndex G j hhk p).trans ((mem_box_iff G).mp hp)
  · rintro ⟨c, hc, hp⟩
    have he : parent G h k c = a := hs.mem_toFinset.mp hc
    rw [← he]
    exact box_subset_parent G j hhk c hp

/-! ### A finer grid at the observation scale -/

theorem standardDist_lt_of_box (hp : p ∈ box G j h a) (hq : q ∈ box G j h a)
    (hsize : L h ≤ r) :
    standardDist G r p q < K (d + b) * (2 * (L h / r)) := by
  have hr := (L_pos h).trans_le hsize
  have hratio := div_pos (L_pos h) hr
  have hcoord (i : Axis d b) : |standardized G r p q i| ≤ 2 * (L h / r) := by
    change |(coord p i - coord q i) / r ^ alpha G i| ≤ _
    have hpow := Real.rpow_pos_of_pos hr (alpha G i)
    rw [abs_div, abs_of_pos hpow]
    calc
      _ ≤ (2 * L h ^ alpha G i) / r ^ alpha G i :=
        div_le_div_of_nonneg_right
          ((coord_sub_lt_side hp hq i).trans (side_lt_two_mul_rpow G h i)).le hpow.le
      _ = 2 * (L h / r) ^ alpha G i := by
        rw [Real.div_rpow (L_pos h).le hr.le, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one hratio.le ((div_le_one hr).mpr hsize)
          (one_le_alpha G i)) (by norm_num)
  simpa only [standardDist, Axis, Fintype.card_sum, Fintype.card_fin] using
    norm_lt_K_mul (by positivity) hcoord

theorem standardDist_lt_one_of_box (hp : p ∈ box G j h a) (hq : q ∈ box G j h a)
    (hsize : 2 * K (d + b) * L h ≤ r) : standardDist G r p q < 1 := by
  have hle : L h ≤ r := by
    have h1 : 1 ≤ 2 * K (d + b) := by linarith [two_le_K (d + b)]
    exact (le_mul_of_one_le_left (L_pos h).le h1).trans hsize
  apply (standardDist_lt_of_box hp hq hle).trans_le
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_one ((L_pos h).trans_le hle)]
  linarith only [hsize]

/-- A single generation with side comparable to r works for all translated
grids and all samples. The geometric constant in the lower bound is
1 / (4 K(d + b)). -/
theorem secondary_cover (G : Geometry d b) {h : ℕ} (hr : 0 < r) (hm : 1 ≤ m)
    (hsize : 32 * m * r ≤ L h) :
    ∃ k : ℕ, r / (4 * K (d + b)) ≤ L k ∧ L k < 2 * (r / (4 * K (d + b))) ∧
      ∀ p : Point d b, ∃ (j' : Shift d b) (c : Index d b), p ∈ eighth G j' k c ∧
        (∀ u ∈ box G j' k c, ∀ v ∈ box G j' k c, standardDist G r u v < 1) ∧
        ∀ (j : Shift d b) (a : Index d b), (box G j' k c ∩ eighth G j h a).Nonempty →
          box G j' k c ⊆ box G j h a := by
  have hK := two_le_K (d + b)
  have hd : 0 < 4 * K (d + b) := by linarith
  have hs : 32 * r ≤ L h := by
    linarith only [hsize, mul_le_mul_of_nonneg_right hm hr.le]
  have ht : r / (4 * K (d + b)) ≤ 1 := by
    rw [div_le_one hd]
    linarith only [hs, L_le_one h, hK]
  obtain ⟨k, ⟨hl, hu⟩, _⟩ := existsUnique_L (div_pos hr hd) ht
  have hk : 2 * K (d + b) * L k ≤ r := by
    rw [← mul_div_assoc, lt_div_iff₀ hd] at hu
    linarith only [hu]
  have hfit : K d * L k ≤ L h / 8 := by
    have hh : K d ≤ K (d + b) := by simp [K]
    linarith only [hk, hs, hr, mul_le_mul_of_nonneg_right hh (L_pos k).le]
  refine ⟨k, hl, hu, fun p => ?_⟩
  obtain ⟨j', c, hp⟩ := exists_quarter G k p
  exact ⟨j', c, quarter_subset_eighth hp, fun _ pu _ pv => standardDist_lt_one_of_box pu pv hk,
    fun _ _ hmeet => box_subset_of_meets_eighth hmeet hfit⟩

-- Build checks

end Vertical.GridGeometry
end
