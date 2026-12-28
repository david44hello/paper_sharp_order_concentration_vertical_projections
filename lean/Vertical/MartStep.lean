-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {h k : ℕ} {a : Index d b} {x : Point d b}
  {r : Finset (Index d b)} {K : ℝ}

/-- A finite union of roots, with no restriction on the measure off this set. -/
def forest (G : Geometry d b) (j : Shift d b) (r : Finset (Index d b)) : Set (Point d b) :=
  ⋃ a ∈ r, box G j 0 a

theorem mem_forest : x ∈ forest G j r ↔ cellIndex G j 0 x ∈ r := by
  simp [forest, mem_box_iff]

theorem measurableSet_forest (G : Geometry d b) (j : Shift d b) (r : Finset (Index d b)) :
    MeasurableSet (forest G j r) :=
  r.measurableSet_biUnion fun a _ => measurableSet_box G j 0 a

theorem ball_subset_region (G : Geometry d b) (j : Shift d b) :
    G.ball 0 1 ⊆ region G j := by
  intro x hx
  apply (mem_forest (r := roots G j)).mpr
  exact (finite_boxes_meeting_ball G j 0 0 1).mem_toFinset.mpr
    ⟨x, (mem_box_iff G).mpr rfl, hx⟩

theorem measurableSet_region (G : Geometry d b) (j : Shift d b) :
    MeasurableSet (region G j) := measurableSet_forest G j _

theorem same_coarser {y : Point d b} (hhk : h ≤ k)
    (hxy : cellIndex G j k x = cellIndex G j k y) :
    cellIndex G j h x = cellIndex G j h y := by
  rw [← parent_cellIndex G j hhk x, ← parent_cellIndex G j hhk y, hxy]

theorem avg_zero_off (hs : g =ᵐ[μ] (forest G j r).indicator g)
    (hx : x ∉ forest G j r) (h : ℕ) : avg G j μ g h x = 0 := by
  have he : g =ᵐ[μ.restrict (box G j h (cellIndex G j h x))] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_box G j h _)]
    filter_upwards [hs] with y hy hy'
    have hy0 : y ∉ forest G j r := by
      rwa [mem_forest, same_coarser (Nat.zero_le _) ((mem_box_iff G).mp hy'), ← mem_forest]
    exact hy.trans (indicator_of_notMem hy0 g)
  rw [avg, boxAvg, integral_congr_ae he]
  simp

/-- Finite-valued test functions constant on the cells at level h. -/
structure Step (G : Geometry d b) (j : Shift d b) (h : ℕ) (f : Point d b → ℝ) : Prop where
  meas : Measurable f
  same : ∀ ⦃x y⦄, cellIndex G j h x = cellIndex G j h y → f x = f y
  fin : (range f).Finite

variable {f : Point d b → ℝ}

theorem step_of_zero_off (hf : Measurable f)
    (he : ∀ ⦃x y⦄, cellIndex G j h x = cellIndex G j h y → f x = f y)
    (hz : ∀ x ∉ forest G j r, f x = 0) : Step G j h f := by
  refine ⟨hf, he, ?_⟩
  choose p hp using fun a => box_nonempty G j h a
  let t := ⋃ a ∈ r, {c | parent G 0 h c = a}
  have ht : t.Finite := r.finite_toSet.biUnion fun a _ => finite_descendants G (Nat.zero_le h) a
  refine ((ht.image (fun a => f (p a))).insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ forest G j r
  · refine Or.inr ⟨cellIndex G j h x, ?_, he ((mem_box_iff G).mp (hp _))⟩
    exact mem_iUnion₂.mpr ⟨cellIndex G j 0 x, mem_forest.mp hx,
      parent_cellIndex G j (Nat.zero_le h) x⟩
  · exact Or.inl (hz x hx)

theorem step_avg (hs : g =ᵐ[μ] (forest G j r).indicator g) (h : ℕ) :
    Step G j h (avg G j μ g h) :=
  step_of_zero_off (measurable_avg G j μ g h) (fun _ _ he => congrArg (boxAvg G j μ g h) he)
    (fun _ hx => avg_zero_off hs hx h)

theorem Step.refine (hf : Step G j h f) (hhk : h ≤ k) : Step G j k f :=
  ⟨hf.meas, fun _ _ he => hf.same (same_coarser hhk he), hf.fin⟩

theorem Step.log_mul (hf : Step G j h f) (K : ℝ) :
    Step G j h (fun x => Real.log (K * f x)) := by
  refine ⟨(measurable_const.mul hf.meas).log, fun _ _ he => by rw [hf.same he], ?_⟩
  exact (hf.fin.image (fun y => Real.log (K * y))).subset fun _ ⟨x, hx⟩ =>
    ⟨f x, mem_range_self x, hx⟩

theorem Step.integrable_mul (hf : Step G j h f) (hg : Integrable g μ) :
    Integrable (fun x => g x * f x) μ := by
  obtain ⟨C,hC⟩ := (hf.fin.image norm).bddAbove
  exact hg.mul_bdd hf.meas.aestronglyMeasurable
    (.of_forall fun x => hC ⟨f x, mem_range_self x, rfl⟩)

variable [IsLocallyFiniteMeasure μ]

theorem integral_avg (G : Geometry d b) (j : Shift d b) (hg : Integrable g μ) (h : ℕ) :
    (∫ x, avg G j μ g h x ∂μ) = ∫ x, g x ∂μ := by
  have hint (u : Point d b → ℝ) (hu : Integrable u μ) :
      (∫ x, u x ∂μ) = ∑' a, ∫ x in box G j h a, u x ∂μ := by
    simpa only [box_cover, setIntegral_univ] using integral_iUnion (measurableSet_box G j h)
      (pairwise_disjoint G j h) hu.integrableOn
  rw [hint _ (integrable_avg j G hg h), hint _ hg]
  exact tsum_congr (setIntegral_avg G j μ g h)

/-- Integration by cells, also for a test at an earlier generation. -/
theorem Step.integral_avg_mul (hf : Step G j h f) (hg : Integrable g μ) (hhk : h ≤ k) :
    (∫ x, avg G j μ g k x * f x ∂μ) = ∫ x, g x * f x ∂μ := by
  choose p hp using fun a => box_nonempty G j h a
  have hint (u : Point d b → ℝ) (hu : Integrable u μ) :
      (∫ x, u x * f x ∂μ) = ∑' a, (∫ x in box G j h a, u x ∂μ) * f (p a) := by
    have ht := integral_iUnion (measurableSet_box G j h) (pairwise_disjoint G j h)
      (hf.integrable_mul hu).integrableOn
    rw [box_cover, setIntegral_univ] at ht
    rw [ht]
    refine tsum_congr fun a => ?_
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (measurableSet_box G j h a) fun x hx => ?_
    rw [hf.same (((mem_box_iff G).mp hx).trans ((mem_box_iff G).mp (hp a)).symm)]
  rw [hint _ (integrable_avg j G hg k), hint _ hg]
  exact tsum_congr fun a => by rw [integral_avg_box hg hhk]

/-- On a zero-average cell a nonnegative density vanishes almost everywhere. -/
theorem ae_zero_of_avg_zero (G : Geometry d b) (j : Shift d b)
    (hg : Integrable g μ) (hn : 0 ≤ g) (h : ℕ) :
    ∀ᵐ x ∂μ, avg G j μ g h x = 0 → g x = 0 := by
  have hae (a : Index d b) :
      ∀ᵐ x ∂μ, x ∈ box G j h a → avg G j μ g h x = 0 → g x = 0 := by
    rw [← ae_restrict_iff' (measurableSet_box G j h a)]
    by_cases hz : boxAvg G j μ g h a = 0
    · have hi : (∫ x in box G j h a, g x ∂μ) = 0 := by
        rw [← setIntegral_avg G j μ g h a]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => (avg_eq hx).trans hz
      filter_upwards [(integral_eq_zero_iff_of_nonneg hn hg.integrableOn).mp hi] with x hx
      exact fun _ => hx
    · filter_upwards [ae_restrict_mem (measurableSet_box G j h a)] with x hx
      exact fun he => (hz ((avg_eq hx).symm.trans he)).elim
  filter_upwards [ae_all_iff.mpr hae] with x hx
  exact hx _ ((mem_box_iff G).mpr rfl)

theorem avg_avg (G : Geometry d b) (j : Shift d b) (hg : Integrable g μ) (hhk : h ≤ k) :
    avg G j μ (avg G j μ g k) h = avg G j μ g h := by
  funext x
  rw [avg, boxAvg, integral_avg_box hg hhk]; rfl

end Vertical.Mart
