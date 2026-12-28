-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartBase
public import Vertical.LocalRoot

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Vertical.Local
open GridGeometry Mart LocalRoot

/-! ## A lower step function on the actual grid -/

variable {d b : ℕ} {G : Geometry d b} {s : Shift d b} {h : ℕ} {a : Index d b}
  {ψ g : Point d b → ℝ} {η : ℝ}

/-- Lipschitz bound only for pairs in the box, expressed using the anisotropic balls. -/
def BoxLip (G : Geometry d b) (s : Shift d b) (h : ℕ) (a : Index d b)
    (ψ : Point d b → ℝ) : Prop :=
  ∀ x ∈ box G s h a, ∀ y ∈ box G s h a, ∀ R : ℝ, 0 < R →
    x ∈ G.ball y R → |ψ x - ψ y| ≤ R / L h

/-- Use all points in the cell, regardless of its mass. -/
def cellInf (G : Geometry d b) (s : Shift d b) (k : ℕ) (ψ : Point d b → ℝ)
    (x : Point d b) : ℝ :=
  sInf (ψ '' box G s k (cellIndex G s k x))

theorem measurable_cellInf (G : Geometry d b) (s : Shift d b) (k : ℕ) (ψ : Point d b → ℝ) :
    Measurable (cellInf G s k ψ) :=
  (measurable_of_countable (fun c => sInf (ψ '' box G s k c))).comp
    (measurable_cellIndex G s k)

theorem cellInf_bounds
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) (j : ℕ) {x : Point d b} (hx : x ∈ box G s h a) :
    0 ≤ cellInf G s (h+j) ψ x ∧ cellInf G s (h+j) ψ x ≤ ψ x ∧
      ψ x - cellInf G s (h+j) ψ x ≤ min η (K d * L j) := by
  let J := box G s (h+j) (cellIndex G s (h+j) x)
  have hxJ : x ∈ J := (mem_box_iff G).mpr rfl
  have hsub : J ⊆ box G s h a := box_nested G (Nat.le_add_right h j) ⟨x, hxJ, hx⟩
  have hmem : ψ x ∈ ψ '' J := mem_image_of_mem ψ hxJ
  have hlow : 0 ∈ lowerBounds (ψ '' J) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hb y (hsub hy)).1
  have hz : 0 ≤ sInf (ψ '' J) := le_csInf ⟨_, hmem⟩ hlow
  refine ⟨hz, csInf_le ⟨_, hlow⟩ hmem, le_min
    ((sub_le_self _ hz).trans (hb x hx).2) ?_⟩
  rw [sub_le_comm]
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [sub_le_comm]
  have he : K d * L (h+j) / L h = K d * L j := by
    rw [div_eq_iff (L_pos h).ne', show L (h+j) = L h * L j from pow_add _ _ _]
    ring
  exact (le_abs_self _).trans ((hlip x hx y (hsub hy) _
    (mul_pos (K_pos d) (L_pos (h+j))) (box_subset_ball hy hxJ)).trans_eq he)

variable {μ : Measure (Point d b)} [IsLocallyFiniteMeasure μ]

private theorem tendsto_L : Tendsto L atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

omit [IsLocallyFiniteMeasure μ] in
/-- Even if ψ is arbitrary off the parent box, its restriction is measurable
for integration, since the lower step functions approximate it there. -/
theorem BoxLip.aestronglyMeasurable (hlip : BoxLip G s h a ψ)
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η) :
    AEStronglyMeasurable ψ (μ.restrict (box G s h a)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun j : ℕ => cellInf G s (h+j) ψ)
    (fun j => (measurable_cellInf G s (h+j) ψ).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_box G s h a)] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun j => K d * L j) (fun _ => norm_nonneg _) ?_ ?_
  · intro j
    have hc := cellInf_bounds hb hlip j hx
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc.2.1)]
    exact hc.2.2.trans (min_le_right _ _)
  · simpa only [mul_zero] using tendsto_L.const_mul (K d)

/-- Integrate any function of the generation-k index against a finer average.
The identity on every descendant uses the original density g. -/
theorem integral_cells_avg (hg : Integrable g μ) {k m : ℕ}
    (hhk : h ≤ k) (hkm : k ≤ m) (w : Index d b → ℝ) :
    (∫ x in box G s h a, w (cellIndex G s k x) * avg G s μ g m x ∂μ) =
      ∫ x in box G s h a, w (cellIndex G s k x) * g x ∂μ := by
  have he (f : Point d b → ℝ) (c : Index d b) :
      EqOn (fun x => w (cellIndex G s k x) * f x)
        (fun x => w c * f x) (box G s k c) := by
    intro x hx
    simp only [(mem_box_iff G).mp hx]
  have hi (f : Point d b → ℝ) (hf : Integrable f μ) (c : Index d b) :
      IntegrableOn (fun x => w (cellIndex G s k x) * f x) (box G s k c) μ := by
    rw [integrableOn_congr_fun (he f c) (measurableSet_box G s k c)]
    exact (hf.const_mul _).integrableOn
  have hd := fun (t : Finset (Index d b)) =>
    (pairwise_disjoint G s k).set_pairwise (t : Set (Index d b))
  rw [box_eq_iUnion_descendants G s hhk a,
    integral_biUnion_finset _ (fun c _ => measurableSet_box G s k c) (hd _)
      (fun c _ => hi _ (integrable_avg s G hg m) c),
    integral_biUnion_finset _ (fun c _ => measurableSet_box G s k c) (hd _)
      (fun c _ => hi _ hg c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [setIntegral_congr_fun (measurableSet_box G s k c) (he (avg G s μ g m) c),
    setIntegral_congr_fun (measurableSet_box G s k c) (he g c),
    integral_const_mul, integral_const_mul, integral_avg_box hg hkm c]

theorem integral_cellInf_sq_avg (hg : Integrable g μ) {k m : ℕ}
    (hhk : h ≤ k) (hkm : k ≤ m) :
    (∫ x in box G s h a, cellInf G s k ψ x ^ 2 * avg G s μ g m x ∂μ) =
      ∫ x in box G s h a, cellInf G s k ψ x ^ 2 * g x ∂μ :=
  integral_cells_avg hg hhk hkm (fun c => sInf (ψ '' box G s k c) ^ 2)

/-! ## The square roots of box averages on a fixed parent -/

def rootAvg (G : Geometry d b) (s : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (k : ℕ) (x : Point d b) : ℝ :=
  Real.sqrt (avg G s μ g k x)

theorem memLp_rootAvg (hg : Integrable g μ) (hg₀ : 0 ≤ g) (k : ℕ) :
    MemLp (rootAvg G s μ g k) 2 (μ.restrict (box G s h a)) := by
  refine (memLp_two_iff_integrable_sq
    (measurable_avg G s μ g k).sqrt.aestronglyMeasurable).mpr ?_
  simp only [Real.sq_sqrt (avg_nonneg hg₀)]
  exact (integrable_avg s G hg k).restrict

omit [IsLocallyFiniteMeasure μ] in
theorem energy_rootAvg (hg₀ : 0 ≤ g) (k : ℕ) :
    energy (μ.restrict (box G s h a)) ψ (rootAvg G s μ g k) =
      ∫ x in box G s h a, ψ x ^ 2 * avg G s μ g k x ∂μ := by
  simp only [energy, rootAvg, Real.rpow_two, Real.sq_sqrt (avg_nonneg hg₀)]

omit [IsLocallyFiniteMeasure μ] in
theorem jump_rootAvg (k : ℕ) :
    jump (μ.restrict (box G s h a)) (rootAvg G s μ g (k+1)) (rootAvg G s μ g k) =
      ∫ x in box G s h a, increment G s μ g k x ∂μ := by
  simp only [jump, rootAvg, increment, Real.rpow_two]

omit [IsLocallyFiniteMeasure μ] in
theorem energy_initial (hg₀ : 0 ≤ g) :
    energy (μ.restrict (box G s h a)) ψ (rootAvg G s μ g h) =
      boxAvg G s μ g h a * (∫ x in box G s h a, ψ x ^ 2 ∂μ) := by
  rw [energy_rootAvg hg₀, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_box G s h a) ?_
  intro x hx
  exact (mul_comm _ _).trans (congrArg (· * ψ x ^ 2) (avg_eq hx))

omit [IsLocallyFiniteMeasure μ] in
private theorem eta_nonneg (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η) :
    0 ≤ η := by
  obtain ⟨x, hx⟩ := box_nonempty G s h a
  exact (hb x hx).1.trans (hb x hx).2

/-- The lower weight is constant on each parent of the step. Both weighted
integrals therefore equal the same integral against g, including null cells. -/
theorem step_rootAvg (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) (j : ℕ) :
    Step (μ.restrict (box G s h a)) ψ (rootAvg G s μ g (h+j+1))
      (rootAvg G s μ g (h+j)) (min η (K d * L j)) := by
  have hψ := hlip.aestronglyMeasurable (μ := μ) hb
  let : IsFiniteMeasure (μ.restrict (box G s h a)) :=
    isFiniteMeasure_restrict.mpr (measure_box_lt_top G s μ h a).ne
  have hQ := ae_restrict_mem (μ := μ) (measurableSet_box G s h a)
  refine ⟨memLp_rootAvg hg hg₀ _, memLp_rootAvg hg hg₀ _, MemLp.of_bound hψ η ?_,
    le_min (eta_nonneg hb) (mul_pos (K_pos d) (L_pos j)).le, ?_⟩
  · filter_upwards [hQ] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  refine ⟨cellInf G s (h+j) ψ,
    MemLp.of_bound (measurable_cellInf G s (h+j) ψ).aestronglyMeasurable η ?_, ?_, ?_⟩
  · filter_upwards [hQ] with x hx
    have hi := cellInf_bounds hb hlip j hx
    rw [Real.norm_of_nonneg hi.1]
    exact hi.2.1.trans (hb x hx).2
  · exact hQ.mono fun _ hx => cellInf_bounds hb hlip j hx
  · rw [energy_rootAvg hg₀, energy_rootAvg hg₀,
      integral_cellInf_sq_avg hg (Nat.le_add_right h j) (Nat.le_succ _),
      integral_cellInf_sq_avg hg (Nat.le_add_right h j) le_rfl]

/-- A uniform bound from mass preservation, independent of any entropy estimate. -/
theorem integral_increment_le (hg : Integrable g μ) (hg₀ : 0 ≤ g) {k : ℕ}
    (hhk : h ≤ k) :
    (∫ x in box G s h a, increment G s μ g k x ∂μ) ≤
      2 * (∫ x in box G s h a, g x ∂μ) := by
  have hi := (integrable_avg s G hg (k+1)).restrict (s := box G s h a)
  have hi' := (integrable_avg s G hg k).restrict (s := box G s h a)
  calc
    _ ≤ ∫ x in box G s h a, avg G s μ g (k+1) x + avg G s μ g k x ∂μ := by
      refine integral_mono (integrable_increment s G hg k).restrict (hi.add hi') ?_
      intro x
      have hu : 0 ≤ avg G s μ g (k+1) x := avg_nonneg hg₀
      have hv : 0 ≤ avg G s μ g k x := avg_nonneg hg₀
      change (_ - _) ^ 2 ≤ avg G s μ g (k+1) x + avg G s μ g k x
      nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv,
        mul_nonneg (Real.sqrt_nonneg (avg G s μ g (k+1) x))
          (Real.sqrt_nonneg (avg G s μ g k x))]
    _ = _ := by
      rw [integral_add hi hi', integral_avg_box hg (hhk.trans (Nat.le_succ _)),
        integral_avg_box hg hhk, two_mul]

theorem summable_dyadic_increment (hg : Integrable g μ) (hg₀ : 0 ≤ g) :
    Summable (fun j => dyadic j * ∫ x in box G s h a, increment G s μ g (h+j) x ∂μ) := by
  refine Summable.of_nonneg_of_le (fun j =>
    mul_nonneg (dyadic_nonneg j) (integral_nonneg fun _ => increment_nonneg)) ?_
      (hasSum_dyadic.summable.mul_right (2 * ∫ x in box G s h a, g x ∂μ))
  exact fun j => mul_le_mul_of_nonneg_left
    (integral_increment_le hg hg₀ (Nat.le_add_right h j)) (dyadic_nonneg j)

/-! ## Convergence by oscillation on descendants -/

omit [IsLocallyFiniteMeasure μ] in
theorem integrableOn_weight (hg : Integrable g μ)
    (hψ : AEStronglyMeasurable ψ (μ.restrict (box G s h a)))
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η) :
    IntegrableOn (fun x => ψ x ^ 2 * g x) (box G s h a) μ := by
  refine hg.restrict.bdd_mul (c := η^2) ?_ ?_
  · simp only [sq]
    exact hψ.mul hψ
  · filter_upwards [ae_restrict_mem (measurableSet_box G s h a)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb x hx).1 (hb x hx).2 2

omit [IsLocallyFiniteMeasure μ] in
private theorem lower_error (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hψ : AEStronglyMeasurable ψ (μ.restrict (box G s h a)))
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) (j : ℕ) :
    (∫ x in box G s h a, ψ x ^ 2 * g x ∂μ) -
      (∫ x in box G s h a, cellInf G s (h+j) ψ x ^ 2 * g x ∂μ) ∈
        Icc 0 (2 * η * (K d * L j) * ∫ x in box G s h a, g x ∂μ) := by
  have hi := integrableOn_weight hg hψ hb
  have hi' := integrableOn_weight (η := η) (G := G) (s := s) (h := h) (a := a) hg
    (measurable_cellInf G s (h+j) ψ).aestronglyMeasurable (by
      intro x hx
      have hc := cellInf_bounds hb hlip j hx
      exact ⟨hc.1, hc.2.1.trans (hb x hx).2⟩)
  constructor
  · refine sub_nonneg.mpr (setIntegral_mono_on hi' hi (measurableSet_box G s h a) ?_)
    intro x hx
    have hc := cellInf_bounds hb hlip j hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hc.2.1 2) (hg₀ x)
  · rw [← integral_sub hi hi', ← integral_const_mul]
    refine integral_mono_ae (hi.sub hi') (hg.restrict.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_box G s h a)] with x hx
    have hc := cellInf_bounds hb hlip j hx
    change ψ x ^ 2 * g x - cellInf G s (h+j) ψ x ^ 2 * g x ≤
      2 * η * (K d * L j) * g x
    rw [← sub_mul, sq_sub_sq, two_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (add_le_add (hb x hx).2 (hc.2.1.trans (hb x hx).2))
      (hc.2.2.trans (min_le_right _ _)) (sub_nonneg.mpr hc.2.1)
      (add_nonneg (eta_nonneg hb) (eta_nonneg hb))) (hg₀ x)

/-- Both integrals are within the same interval above the common lower sum. -/
theorem abs_integral_avg_sub_le (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) (j : ℕ) :
    |(∫ x in box G s h a, ψ x ^ 2 * avg G s μ g (h+j) x ∂μ) -
      (∫ x in box G s h a, ψ x ^ 2 * g x ∂μ)| ≤
        2 * η * (K d * L j) * (∫ x in box G s h a, g x ∂μ) := by
  have hψ := hlip.aestronglyMeasurable (μ := μ) hb
  have hu := lower_error (integrable_avg s G hg (h+j)) (fun _ => avg_nonneg hg₀)
    hψ hb hlip j
  rw [integral_cellInf_sq_avg hg (Nat.le_add_right h j) le_rfl,
    integral_avg_box hg (Nat.le_add_right h j)] at hu
  have hv := lower_error hg hg₀ hψ hb hlip j
  exact abs_sub_le_iff.mpr ⟨by linarith only [hu.2, hv.1], by linarith only [hv.2, hu.1]⟩

theorem tendsto_integral_avg (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) :
    Tendsto (fun j => ∫ x in box G s h a, ψ x ^ 2 * avg G s μ g (h+j) x ∂μ)
      atTop (𝓝 (∫ x in box G s h a, ψ x ^ 2 * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) (abs_integral_avg_sub_le hg hg₀ hb hlip) ?_
  simpa only [mul_zero, zero_mul] using
    (((tendsto_L.const_mul (K d)).const_mul (2 * η)).mul_const (∫ x in box G s h a, g x ∂μ))

/-! ## Local comparison -/

/-- The geometric factor only needs the spatial dimension. -/
def comparisonConst (d : ℕ) : ℝ :=
  8 * K d * (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹

theorem comparisonConst_pos (d : ℕ) : 0 < comparisonConst d :=
  mul_pos (mul_pos (by norm_num) (K_pos d)) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))))

/-- Lemma 3.1 (local comparison), including parents of mass zero.
Both the bounds and the Lipschitz condition are imposed only on the parent. -/
theorem local_comparison (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hb : ∀ x ∈ box G s h a, 0 ≤ ψ x ∧ ψ x ≤ η)
    (hlip : BoxLip G s h a ψ) :
    (∫ x in box G s h a, ψ x ^ 2 * g x ∂μ) ≤
      2 * boxAvg G s μ g h a * (∫ x in box G s h a, ψ x ^ 2 ∂μ) +
        comparisonConst d * η *
          ∑' j, dyadic j * ∫ x in box G s h a, increment G s μ g (h+j) x ∂μ := by
  have hδ (j : ℕ) : min η (K d * L j) ≤ K d * (2 : ℝ) ^ (-(j : ℝ)) := by
    have he : L j = (2 : ℝ) ^ (-(j : ℝ)) := by
      simpa only [Real.rpow_one, one_mul] using L_rpow j 1
    exact (min_le_right _ _).trans_eq (congrArg (K d * ·) he)
  have hm := dyadic_telescope_limit
    (μ := μ.restrict (box G s h a)) (ψ := ψ)
    (u := fun j => rootAvg G s μ g (h+j)) (a := fun j => min η (K d * L j))
    (L := ∫ x in box G s h a, ψ x ^ 2 * g x ∂μ)
    (step_rootAvg hg hg₀ hb hlip) (eta_nonneg hb) (K_pos d).le
    (fun _ => min_le_left _ _) hδ
    (by simpa only [energy_rootAvg hg₀] using tendsto_integral_avg hg hg₀ hb hlip)
    (by simpa only [← Nat.add_assoc, jump_rootAvg] using
      summable_dyadic_increment (G := G) (s := s) (h := h) (a := a) hg hg₀)
  simp only [Nat.add_zero, ← Nat.add_assoc, jump_rootAvg, energy_initial hg₀] at hm
  refine hm.trans_eq ?_
  unfold comparisonConst
  ring

/-! ## Clipped distance to an affine plane at a larger scale -/

/-- Spatial distance to z + V in units of R, truncated at η. This uses the
same affine-plane representation as `Geometry.planeCost`. -/
def clippedPlane (z : Space d) (V : Submodule ℝ (Space d)) (R η : ℝ)
    (x : Point d b) : ℝ :=
  min (Metric.infDist (x.1 - z) (V : Set (Space d)) / R) η

variable {R : ℝ} (z : Space d) (V : Submodule ℝ (Space d))

theorem clippedPlane_bounds (hR : 0 < R) (hη : 0 ≤ η) (x : Point d b) :
    0 ≤ clippedPlane z V R η x ∧ clippedPlane z V R η x ≤ η :=
  ⟨le_min (div_nonneg Metric.infDist_nonneg hR.le) hη, min_le_right _ _⟩

theorem clippedPlane_boxLip (hR : L h ≤ R) : BoxLip G s h a (clippedPlane z V R η) := by
  intro x _ y _ r hr hxy
  have hdist : |Metric.infDist (x.1 - z) (V : Set (Space d)) -
      Metric.infDist (y.1 - z) (V : Set (Space d))| ≤ ‖x.1 - y.1‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right]
      using (Metric.lipschitz_infDist_pt (V : Set (Space d))).dist_le_mul (x.1 - z) (y.1 - z)
  have hp := (L_pos h).trans_le hR
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← sub_div, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (hdist.trans hxy.1.le) hp.le).trans
      (div_le_div_of_nonneg_left hr.le (L_pos h) hR)
  · rw [sub_self, abs_zero]
    exact (div_pos hr (L_pos h)).le

/-- Apply local comparison on the smaller box, with the plane and scale of
the larger box. The larger scale may come from any translated grid. -/
theorem local_comparison_clippedPlane (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hR : L h ≤ R) (hη : 0 ≤ η) :
    (∫ x in box G s h a, clippedPlane z V R η x ^ 2 * g x ∂μ) ≤
      2 * boxAvg G s μ g h a * (∫ x in box G s h a, clippedPlane z V R η x ^ 2 ∂μ) +
        comparisonConst d * η *
          ∑' j, dyadic j * ∫ x in box G s h a, increment G s μ g (h+j) x ∂μ :=
  local_comparison hg hg₀ (fun x _ => clippedPlane_bounds z V ((L_pos h).trans_le hR) hη x)
    (clippedPlane_boxLip z V hR)

/-- Convert the unweighted term to the plane cost, for example after summing
over smaller disjoint cells. No growth assumption is needed. -/
theorem integral_clippedPlane_sq_le_planeCost (hR : 0 < R) (hη : 0 ≤ η) :
    (∫ x in box G s h a, clippedPlane z V R η x ^ 2 ∂μ) ≤
      (Geometry.planeCost μ (box G s h a) z V).toReal / R ^ 2 := by
  let D (x : Point d b) := Metric.infDist (x.1 - z) (V : Set (Space d))
  have hc : Continuous D := (Metric.continuous_infDist_pt _).comp
    (continuous_fst.sub continuous_const)
  obtain ⟨q, hq⟩ := box_nonempty G s h a
  have hi : IntegrableOn (fun x => D x ^ 2) (box G s h a) μ := by
    refine IntegrableOn.of_bound (measure_box_lt_top G s μ h a)
      (hc.pow 2).measurable.aestronglyMeasurable ((D q + K d * L h) ^ 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_box G s h a)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd : D x ≤ D q + dist (x.1 - z) (q.1 - z) :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm, sub_sub_sub_cancel_right] at hd
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (hd.trans (add_le_add le_rfl (space_sub_lt hx hq).le)) 2
  have he : (∫ x in box G s h a, D x ^ 2 ∂μ) =
      (Geometry.planeCost μ (box G s h a) z V).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      hi.aestronglyMeasurable
  rw [← he, ← integral_div]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.div_const _) ?_
  refine .of_forall fun x => ?_
  change clippedPlane z V R η x ^ 2 ≤ D x ^ 2 / R ^ 2
  rw [← div_pow]
  exact pow_le_pow_left₀ (clippedPlane_bounds z V hR hη x).1 (min_le_left _ _) 2

end Vertical.Local
end
end
