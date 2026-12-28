-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartEntropy
public import Vertical.Normalize

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {h k : ℕ} {a : Index d b} {x : Point d b}
  {r : Finset (Index d b)} {K : ℝ}

variable {l U M C : ℝ}

/-- The root mass is the ordinary finite sum of the individual box masses. -/
theorem measure_forest (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (r : Finset (Index d b)) :
    μ (forest G j r) = ∑ a ∈ r, μ (box G j 0 a) :=
  measure_biUnion_finset ((pairwise_disjoint G j 0).set_pairwise _)
    (fun a _ => measurableSet_box G j 0 a)

theorem measure_region_lt_top (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    [IsLocallyFiniteMeasure μ] : μ (region G j) < ⊤ := by
  change μ (forest G j (roots G j)) < ⊤
  rw [measure_forest]
  exact ENNReal.sum_lt_top.mpr fun a _ => measure_box_lt_top G j μ 0 a

/-- All the required roots lie in one geometric enlargement, independent of the shift. -/
theorem region_subset_ball (G : Geometry d b) (j : Shift d b) :
    region G j ⊆ G.ball 0 (GridGeometry.K d + 1) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨y, hya, hy⟩ := (finite_boxes_meeting_ball G j 0 0 1).mem_toFinset.mp ha
  constructor
  · have hxy := space_sub_lt hxa hya
    rw [L_zero, mul_one] at hxy
    exact (norm_sub_le_norm_sub_add_norm_sub x.1 y.1 (0 : Point d b).1).trans_lt
      (add_lt_add hxy hy.1)
  · intro i
    have hxy : |x.2 i - y.2 i| < 2 := by
      have he := (coord_sub_lt_side hxa hya (.inr i)).trans
        (side_lt_two_mul_rpow G 0 (.inr i))
      rw [L_zero, Real.one_rpow, mul_one] at he
      exact he
    have hy0 := hy.2 i
    rw [Real.one_rpow] at hy0
    have ht := (abs_sub_le (x.2 i) (y.2 i) ((0 : Point d b).2 i)).trans_lt
      (add_lt_add hxy hy0)
    exact ht.trans_le ((add_le_add_left (two_le_K d) 1).trans
      (Real.self_le_rpow_of_one_le (by linarith [two_le_K d]) (G.ge i)))

/-- Choose one sufficiently fine generation for a fixed auxiliary covering. -/
theorem exists_cover_level (d : ℕ) : ∃ n, GridGeometry.K d * L n ≤ 1 := by
  have hp := GridGeometry.K_pos d
  obtain ⟨n, hn, _⟩ := exists_nat_pow_near_of_lt_one (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ (by linarith [two_le_K d]))
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  exact ⟨n+1, (mul_le_mul_of_nonneg_left hn.le hp.le).trans_eq (mul_inv_cancel₀ hp.ne')⟩

def coverLevel (d : ℕ) := (exists_cover_level d).choose

def coverCells (G : Geometry d b) : Finset (Index d b) :=
  (finite_boxes_meeting_ball G (fun _ => 0) (coverLevel d) 0
    (GridGeometry.K d + 1)).toFinset

/-- This choice need not be sharp. It depends only on the geometry. -/
def rootFactor (G : Geometry d b) : ℝ := (coverCells G).card + 1

theorem one_le_rootFactor (G : Geometry d b) : 1 ≤ rootFactor G :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem measure_region_le (G : Geometry d b) (j : Shift d b) (hu : 0 ≤ U)
    (hg : ∀ q ∈ μ.support, μ (G.ball q 1) ≤ ENNReal.ofReal U) :
    μ (region G j) ≤ ENNReal.ofReal (rootFactor G * U) := by
  let Q := box G (fun _ => 0) (coverLevel d)
  have hcov : region G j ⊆ ⋃ a ∈ coverCells G, Q a := by
    intro x hx
    have hxm := (mem_box_iff G (j := fun _ => 0) (h := coverLevel d)
      (p := x)).mpr rfl
    exact mem_iUnion₂.mpr ⟨_, (finite_boxes_meeting_ball G _ _ _ _).mem_toFinset.mpr
      ⟨x, hxm, region_subset_ball G j hx⟩, hxm⟩
  have hmass (a : Index d b) : μ (Q a) ≤ ENNReal.ofReal U := by
    rcases eq_or_ne (μ (Q a)) 0 with hz | hz
    · exact hz.le.trans bot_le
    obtain ⟨q, hq, hs⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hz)
    exact (measure_mono (box_subset_ball_of_le hq (exists_cover_level d).choose_spec)).trans
      (hg q hs)
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ Q).trans ?_)
  refine (Finset.sum_le_sum (s := coverCells G) (fun a _ => hmass a)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hu)

theorem measure_region_le_of_admissible (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) :
    μ (region G j) ≤ ENNReal.ofReal (rootFactor G * U) := by
  refine measure_region_le G j (hμ.lowerPos.le.trans hμ.ordered) fun q hq => ?_
  simpa only [Real.one_rpow, mul_one] using (hμ.growth q hq 1 one_pos hD).2

theorem pos_of_forest (hb : μ (forest G j r) ≤ ENNReal.ofReal K)
    (hs : g =ᵐ[μ] (forest G j r).indicator g) (h1 : (∫ x, g x ∂μ) = 1) : 0 < K := by
  by_contra! hn
  have hz : μ (forest G j r) = 0 :=
    nonpos_iff_eq_zero.mp (hb.trans_eq (ENNReal.ofReal_of_nonpos hn))
  rw [integral_congr_ae hs, integral_indicator (measurableSet_forest G j r),
    Measure.restrict_eq_zero.mpr hz, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- The entropy need only be integrable on the finite union. -/
theorem input_of_local (hK : 0 < K) (hb : μ (forest G j r) ≤ ENNReal.ofReal K)
    (hs : g =ᵐ[μ] (forest G j r).indicator g) (hm : Measurable g) (hn : 0 ≤ g)
    (h1 : (∫ x, g x ∂μ) = 1)
    (he : IntegrableOn (fun x => g x * Real.log (K * g x)) (forest G j r) μ) :
    Input G j μ g K r := by
  have hg := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  refine ⟨⟨hm, hn, hg, h1, ?_⟩, hK, hb, hs⟩
  refine (he.integrable_indicator (measurableSet_forest G j r)).congr ?_
  filter_upwards [hs] with x hx
  by_cases hx' : x ∈ forest G j r
  · exact indicator_of_mem hx' _
  · rw [indicator_of_notMem hx', hx.trans (indicator_of_notMem hx' g), zero_mul]

theorem input_of_ball (hg : Reweight μ g K) (hK : 0 < K)
    (hb : μ (region G j) ≤ ENNReal.ofReal K)
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    Input G j μ g K (roots G j) := by
  refine ⟨hg, hK, hb, ?_⟩
  filter_upwards [hs] with x hx
  by_cases hxr : x ∈ forest G j (roots G j)
  · exact (indicator_of_mem hxr g).symm
  · exact (hx (mt (@ball_subset_region d b G j x) hxr)).trans
      (indicator_of_notMem hxr g).symm

theorem input_of_admissible (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hC : rootFactor G ≤ C) (hg : Reweight μ g (C * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    Input G j μ g (C * U) (roots G j) := by
  have hu := hμ.lowerPos.trans_le hμ.ordered
  have hc := zero_lt_one.trans_le ((one_le_rootFactor G).trans hC)
  exact input_of_ball hg (mul_pos hc hu) ((measure_region_le_of_admissible j hμ hD).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hu.le))) hs

/-- The source in Definitions is already restricted to the ball before rescaling. -/
theorem ae_ball_of_normalized (hμ : G.normalized l U M μ) :
    ∀ᵐ x ∂μ, x ∈ G.ball 0 1 := by
  obtain ⟨ν, p, R, _, _, hR, _, rfl⟩ := hμ
  have hm : MeasurableSet {x : Point d b | ¬ x ∈ G.ball 0 1} :=
    (G.ball_isOpen 0 1).measurableSet.compl
  rw [ae_iff, Geometry.source, smul_apply, smul_eq_mul,
    Measure.map_apply (G.zoom_measurable p R) hm,
    Measure.restrict_apply (G.zoom_measurable p R hm)]
  have he : G.zoom p R ⁻¹' {x : Point d b | ¬ x ∈ G.ball 0 1} ∩ G.ball p R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply hx.1
    constructor
    · simp only [Geometry.zoom, Prod.fst_zero, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_lt_iff₀ hR).mpr (by simpa only [mul_one] using hx.2.1)
    · intro i
      simp only [Geometry.zoom, Prod.snd_zero, Pi.zero_apply, sub_zero, abs_div, Real.one_rpow,
        abs_of_pos (Real.rpow_pos_of_pos hR _)]
      exact (div_lt_one (Real.rpow_pos_of_pos hR _)).mpr (hx.2.2 i)
  rw [he, measure_empty, mul_zero]

theorem input_of_normalized (j : Shift d b) (hμ : G.normalized l U M μ)
    (hC : 1 ≤ C) (hg : Reweight μ g (C * U)) :
    Input G j μ g (C * U) (roots G j) := by
  have hu := hμ.params.1.trans_le hμ.params.2.1
  refine input_of_ball hg (mul_pos (zero_lt_one.trans_le hC) hu)
    ((measure_mono (subset_univ _)).trans (hμ.mass.2.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hu.le hC)))) ?_
  filter_upwards [ae_ball_of_normalized hμ] with x hx
  exact fun hn => (hn hx).elim

end Vertical.Mart
