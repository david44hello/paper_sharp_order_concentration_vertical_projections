-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.GridGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
  (g : Point d b → ℝ)

/-- Real average on one cell, zero for a null cell. -/
def boxAvg (h : ℕ) (a : Index d b) : ℝ :=
  (∫ x in box G j h a, g x ∂μ) / μ.real (box G j h a)

def avg (h : ℕ) (x : Point d b) : ℝ :=
  boxAvg G j μ g h (cellIndex G j h x)

def increment (h : ℕ) (x : Point d b) : ℝ :=
  (Real.sqrt (avg G j μ g (h+1) x) - Real.sqrt (avg G j μ g h x)) ^ 2

def D (h : ℕ) : ℝ := ∫ x, increment G j μ g h x ∂μ

def maximal (x : Point d b) : ℝ≥0∞ :=
  ⨆ h : ℕ, ENNReal.ofReal (avg G j μ g h x)

def roots : Finset (Index d b) :=
  (finite_boxes_meeting_ball G j 0 0 1).toFinset

def region : Set (Point d b) := ⋃ a ∈ roots G j, box G j 0 a

variable {G j μ g} {h k : ℕ} {a : Index d b} {x : Point d b}

theorem avg_eq (hx : x ∈ box G j h a) :
    avg G j μ g h x = boxAvg G j μ g h a := by
  rw [avg, (mem_box_iff G).mp hx]

theorem avg_nonneg (hg : 0 ≤ g) : 0 ≤ avg G j μ g h x :=
  div_nonneg (integral_nonneg hg) measureReal_nonneg

theorem measurable_avg (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (h : ℕ) : Measurable (avg G j μ g h) :=
  (measurable_of_countable (boxAvg G j μ g h)).comp (measurable_cellIndex G j h)

theorem measurable_increment (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (h : ℕ) : Measurable (increment G j μ g h) :=
  (((measurable_avg G j μ g (h+1)).sqrt).sub (measurable_avg G j μ g h).sqrt).pow_const 2

theorem increment_nonneg : 0 ≤ increment G j μ g h x := sq_nonneg _

theorem D_nonneg : 0 ≤ D G j μ g h :=
  integral_nonneg fun _ => increment_nonneg

theorem measure_box_lt_top (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    [IsLocallyFiniteMeasure μ] (h : ℕ) (a : Index d b) : μ (box G j h a) < ⊤ := by
  obtain ⟨p, hp⟩ := box_nonempty G j h a
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall p (K d)).measure_lt_top
  intro q hq
  rw [Metric.mem_closedBall, Prod.dist_eq]
  refine max_le ?_ ((dist_pi_le_iff (K_pos d).le).mpr fun i => ?_)
  · rw [dist_eq_norm]
    exact (space_sub_lt hq hp).le.trans (mul_le_of_le_one_right (K_pos d).le (L_le_one h))
  · rw [Real.dist_eq]
    refine (coord_sub_lt_side hq hp (.inr i)).le.trans ?_
    refine (side_lt_two_mul_rpow G h (.inr i)).le.trans (le_trans ?_ (two_le_K d))
    exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one (L_pos h).le (L_le_one h) (alpha_nonneg G _))

variable [IsLocallyFiniteMeasure μ]

theorem setIntegral_avg (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    [IsLocallyFiniteMeasure μ] (g : Point d b → ℝ) (h : ℕ) (a : Index d b) :
    (∫ x in box G j h a, avg G j μ g h x ∂μ) = ∫ x in box G j h a, g x ∂μ := by
  have he : EqOn (avg G j μ g h) (fun _ => boxAvg G j μ g h a) (box G j h a) :=
    fun _ hx => avg_eq hx
  rw [setIntegral_congr_fun (measurableSet_box G j h a) he, setIntegral_const,
    smul_eq_mul, boxAvg]
  by_cases hz : μ (box G j h a) = 0
  · simp [measureReal_def, hz, Measure.restrict_eq_zero.mpr hz]
  · exact mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.mpr
      ⟨hz, (measure_box_lt_top G j μ h a).ne⟩)

theorem integrable_avg (j : Shift d b) (G : Geometry d b) (hg : Integrable g μ) (h : ℕ) :
    Integrable (avg G j μ g h) μ := by
  have hi (a : Index d b) : IntegrableOn (avg G j μ g h) (box G j h a) μ := by
    have he : EqOn (avg G j μ g h) (fun _ => boxAvg G j μ g h a) (box G j h a) :=
      fun _ hx => avg_eq hx
    rw [integrableOn_congr_fun he (measurableSet_box G j h a)]
    exact integrableOn_const (measure_box_lt_top G j μ h a).ne
  rw [← integrableOn_univ, ← box_cover G j h]
  refine integrableOn_iUnion_of_summable_integral_norm hi ?_
  have hs := (hasSum_integral_iUnion (measurableSet_box G j h)
    (pairwise_disjoint G j h) hg.norm.integrableOn).summable
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hs
  intro a
  have he : EqOn (fun x => ‖avg G j μ g h x‖) (fun _ => ‖boxAvg G j μ g h a‖)
      (box G j h a) := fun _ hx => congrArg norm (avg_eq hx)
  have he' : EqOn (avg G j μ g h) (fun _ => boxAvg G j μ g h a) (box G j h a) :=
    fun _ hx => avg_eq hx
  refine le_trans ?_ (norm_integral_le_integral_norm (μ := μ.restrict (box G j h a)) g)
  rw [← setIntegral_avg G j μ g h a, setIntegral_congr_fun (measurableSet_box G j h a) he,
    setIntegral_congr_fun (measurableSet_box G j h a) he', setIntegral_const, setIntegral_const,
    norm_smul, Real.norm_of_nonneg measureReal_nonneg, smul_eq_mul]

theorem integral_avg_box (hg : Integrable g μ) (hhk : h ≤ k) (a : Index d b) :
    (∫ x in box G j h a, avg G j μ g k x ∂μ) = ∫ x in box G j h a, g x ∂μ := by
  have hd := fun (s : Finset (Index d b)) =>
    (pairwise_disjoint G j k).set_pairwise (s : Set (Index d b))
  rw [box_eq_iUnion_descendants G j hhk a,
    integral_biUnion_finset _ (fun i _ => measurableSet_box G j k i) (hd _)
      (fun _ _ => (integrable_avg j G hg k).integrableOn),
    integral_biUnion_finset _ (fun i _ => measurableSet_box G j k i) (hd _)
      (fun _ _ => hg.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => setIntegral_avg G j μ g k i

theorem integrable_increment (j : Shift d b) (G : Geometry d b) (hg : Integrable g μ) (h : ℕ) :
    Integrable (increment G j μ g h) μ := by
  refine ((integrable_avg j G hg (h+1)).abs.add (integrable_avg j G hg h).abs).mono'
    (measurable_increment G j μ g h).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg increment_nonneg]
  change (_ - _) ^ 2 ≤ |avg G j μ g (h+1) x| + |avg G j μ g h x|
  have hb (z : ℝ) : (Real.sqrt z)^2 ≤ |z| := by
    rcases le_total 0 z with hz | hz
    · rw [Real.sq_sqrt hz, abs_of_nonneg hz]
    · rw [Real.sqrt_eq_zero_of_nonpos hz, zero_pow (by decide : 2 ≠ 0)]
      exact abs_nonneg z
  nlinarith only [hb (avg G j μ g (h+1) x), hb (avg G j μ g h x),
    mul_nonneg (Real.sqrt_nonneg (avg G j μ g (h+1) x))
      (Real.sqrt_nonneg (avg G j μ g h x))]

end Vertical.Mart
