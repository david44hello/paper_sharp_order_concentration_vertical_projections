-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.Packing

/-! # Packing inside one box

We index the finite family of eligible boxes by an arbitrary finset. The spatial
sets need only be disjoint within each generation. Across generations we use
disjoint half-open intervals of radii. All integrals are lower integrals, so
no product measurability or finiteness assumption on the ambient measure is needed.
-/

/-- The spatial side of a generation-`n` box. -/
def dyadicSide (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyadicSide_pos (n : ℕ) : 0 < dyadicSide n := by
  unfold dyadicSide
  positivity

theorem dyadicSide_antitone : Antitone dyadicSide := by
  intro m n h
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h

theorem twice_dyadicSide_le {m n : ℕ} (hmn : m < n) :
    2 * dyadicSide n ≤ dyadicSide m := by
  calc
    _ ≤ 2 * dyadicSide (m + 1) :=
      mul_le_mul_of_nonneg_left (dyadicSide_antitone hmn) (by norm_num)
    _ = dyadicSide m := by unfold dyadicSide; rw [pow_succ]; ring

/-- The interval for a single generation, including just its left endpoint. -/
def radii (K : ℝ) (n : ℕ) : Set ℝ :=
  Ico (K * dyadicSide n) (2 * (K * dyadicSide n))

theorem radii_disjoint {K : ℝ} (hK : 0 < K) :
    Pairwise (fun m n => Disjoint (radii K m) (radii K n)) := by
  have hsep : ∀ {m n : ℕ}, m < n → Disjoint (radii K m) (radii K n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr ?_
    intro r hrm hrn
    have h : 2 * (K * dyadicSide n) ≤ K * dyadicSide m := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (twice_dyadicSide_le hmn) hK.le
    exact (hrn.2.trans_le (h.trans hrm.1)).false
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hsep h
  · exact (hsep h).symm

theorem radii_subset {K A L : ℝ} {n : ℕ} (hK : 0 < K) (hA : 2 * K ≤ A)
    (hn : dyadicSide n ≤ L) : radii K n ⊆ Ioo 0 (A * L) := by
  intro r hr
  refine ⟨(mul_pos hK (dyadicSide_pos n)).trans_le hr.1, hr.2.trans_le ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul hA hn (dyadicSide_pos n).le (by linarith)

/-- Average the pointwise comparison over one interval. The length is `a`,
and on the interval `1/a ≤ 2/r`. -/
theorem le_radius_integral {a C : ℝ} {b : ℝ≥0∞} {f : ℝ → ℝ≥0∞} (ha : 0 < a)
    (h : ∀ r ∈ Ico a (2 * a), b ≤ ENNReal.ofReal C * f r) :
    b ≤ ENNReal.ofReal (2 * C) *
      ∫⁻ r in Ico a (2 * a), f r * ENNReal.ofReal r⁻¹ ∂volume := by
  calc
    b = ∫⁻ _ in Ico a (2 * a), b * ENNReal.ofReal a⁻¹ ∂volume := by
      rw [setLIntegral_const, Real.volume_Ico, show 2 * a - a = a by ring,
        mul_assoc, ← ENNReal.ofReal_mul' ha.le, inv_mul_cancel₀ ha.ne',
        ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ r in Ico a (2 * a),
          ENNReal.ofReal (2 * C) * (f r * ENNReal.ofReal r⁻¹) ∂volume := by
      apply setLIntegral_mono' measurableSet_Ico
      intro r hr
      have hir : a⁻¹ ≤ 2 * r⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (ha.trans_le hr.1), inv_mul_le_iff₀' ha]
        exact hr.2.le
      calc
        _ ≤ (ENNReal.ofReal C * f r) * ENNReal.ofReal (2 * r⁻¹) :=
          mul_le_mul (h r hr) (ENNReal.ofReal_le_ofReal hir) (by positivity) (by positivity)
        _ = _ := by
          simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ac_rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Finite superadditivity holds even if the summands are not measurable. -/
private theorem sum_lintegral_le (F : Finset ι) (f : ι → X → ℝ≥0∞) :
    ∑ i ∈ F, ∫⁻ q, f i q ∂μ ≤ ∫⁻ q, ∑ i ∈ F, f i q ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Sum the inner integrals at all generations using disjointness of the
radius intervals. The order of integration stays unchanged. -/
theorem sum_radius_integrals_le {G : Finset ℕ} {K R : ℝ} (U : Set X)
    (f : X → ℝ → ℝ≥0∞) (hK : 0 < K) (hR : ∀ n ∈ G, radii K n ⊆ Ioo 0 R) :
    (∑ n ∈ G, ∫⁻ q in U, ∫⁻ r in radii K n, f q r ∂volume ∂μ) ≤
      ∫⁻ q in U, ∫⁻ r in Ioo 0 R, f q r ∂volume ∂μ := by
  refine (sum_lintegral_le G (fun n q => ∫⁻ r in radii K n, f q r ∂volume)).trans ?_
  apply lintegral_mono
  intro q
  have hd : Set.PairwiseDisjoint (↑G) (radii K) :=
    fun _ _ _ _ hne => radii_disjoint hK hne
  dsimp only
  rw [← lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico) (f q)]
  exact lintegral_mono_set (iUnion₂_subset hR)

variable {K C : ℝ} {β₂ : X → ℝ → ℝ≥0∞}

/-- Integrate the interval estimate over a box. The comparison may be
restricted to any full-measure subset of the box. -/
theorem box_le {Q : Set X} {b : ℝ≥0∞} {n : ℕ} (hK : 0 < K)
    (hcomp : ∀ᵐ q ∂μ.restrict Q, ∀ r ∈ radii K n, b ≤ ENNReal.ofReal C * β₂ q r) :
    b * μ Q ≤ ENNReal.ofReal (2 * C) *
      ∫⁻ q in Q, ∫⁻ r in radii K n, β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ := by
  rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hcomp] with q hq
  exact le_radius_integral (mul_pos hK (dyadicSide_pos n)) hq

variable {F : Finset ι} {Q : ι → Set X} {b : ι → ℝ≥0∞} {U S : Set X}

/-- The single-generation estimate uses disjointness in the spatial variable. -/
theorem generation_le {n : ℕ} (hK : 0 < K)
    (hmeas : ∀ i ∈ F, MeasurableSet (Q i))
    (hsub : ∀ i ∈ F, Q i ⊆ U)
    (hdis : Set.PairwiseDisjoint (↑F) Q)
    (hcomp : ∀ i ∈ F, ∀ᵐ q ∂μ.restrict (Q i), ∀ r ∈ radii K n,
      b i ≤ ENNReal.ofReal C * β₂ q r) :
    ∑ i ∈ F, b i * μ (Q i) ≤ ENNReal.ofReal (2 * C) *
      ∫⁻ q in U, ∫⁻ r in radii K n, β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ := by
  calc
    _ ≤ ∑ i ∈ F, ENNReal.ofReal (2 * C) *
        ∫⁻ q in Q i, ∫⁻ r in radii K n, β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ :=
      Finset.sum_le_sum fun i hi => box_le hK (hcomp i hi)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdis hmeas]
      exact mul_le_mul_right (lintegral_mono_set (iUnion₂_subset hsub)) _

variable {gen : ι → ℕ}

/-- A finite family, grouped by generation. Only equal-generation boxes
are required to be disjoint. -/
theorem packing_lintegral {R : ℝ} (hK : 0 < K)
    (hmeas : ∀ i ∈ F, MeasurableSet (Q i))
    (hsub : ∀ i ∈ F, Q i ⊆ U)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → gen i = gen j → Disjoint (Q i) (Q j))
    (hR : ∀ i ∈ F, radii K (gen i) ⊆ Ioo 0 R)
    (hcomp : ∀ i ∈ F, ∀ᵐ q ∂μ.restrict (Q i), ∀ r ∈ radii K (gen i),
      b i ≤ ENNReal.ofReal C * β₂ q r) :
    ∑ i ∈ F, b i * μ (Q i) ≤ ENNReal.ofReal (2 * C) *
      ∫⁻ q in U, ∫⁻ r in Ioo 0 R, β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ := by
  have hR' : ∀ n ∈ F.image gen, radii K n ⊆ Ioo 0 R := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact hR i hi
  calc
    _ = ∑ n ∈ F.image gen, ∑ i ∈ F with gen i = n, b i * μ (Q i) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem gen) _).symm
    _ ≤ ∑ n ∈ F.image gen, ENNReal.ofReal (2 * C) *
        ∫⁻ q in U, ∫⁻ r in radii K n, β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ := by
      refine Finset.sum_le_sum fun n _ => generation_le hK ?_ ?_ ?_ ?_
      · exact fun i hi => hmeas i (Finset.mem_filter.mp hi).1
      · exact fun i hi => hsub i (Finset.mem_filter.mp hi).1
      · intro i hi j hj hne
        obtain ⟨hiF, hin⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjF, hjn⟩ := Finset.mem_filter.mp hj
        exact hdis i hiF j hjF hne (hin.trans hjn.symm)
      · intro i hi
        obtain ⟨hiF, hin⟩ := Finset.mem_filter.mp hi
        rw [← hin]
        exact hcomp i hiF
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (sum_radius_integrals_le U
        (fun q r => β₂ q r * ENNReal.ofReal r⁻¹) hK hR') _

variable {B : ι → ℝ} {A L M s c l : ℝ}

/-- Pass to real box masses without assuming finiteness of `μ` on the
ambient space or even on the containing set. -/
private theorem ofReal_sum_mass_le (μ : Measure X) (F : Finset ι)
    (Q : ι → Set X) (B : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ F, B i * μ.real (Q i)) ≤
      ∑ i ∈ F, ENNReal.ofReal (B i) * μ (Q i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ih)
    rw [ENNReal.ofReal_mul' measureReal_nonneg, measureReal_def]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _

section Bounds

variable (hK : 0 < K) (hA : 2 * K ≤ A) (hL : 0 < L) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hSU : S ⊆ U)
    (hmeas : ∀ i ∈ F, MeasurableSet (Q i))
    (hsub : ∀ i ∈ F, Q i ⊆ S)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → gen i = gen j → Disjoint (Q i) (Q j))
    (hsize : ∀ i ∈ F, dyadicSide (gen i) ≤ L)

include hK hA hL hC hM hSU hmeas hsub hdis hsize

/-- The packing estimate in terms of the side `L` of `S`. The set `U`
represents the containing ball of radius `A * L` in the square bound. -/
theorem packing_of_square_bound
    (hcomp : ∀ i ∈ F, ∀ᵐ q ∂μ.restrict (Q i), ∀ r ∈ radii K (gen i),
      ENNReal.ofReal (B i) ≤ ENNReal.ofReal C * β₂ q r)
    (hsq : (∫⁻ q in U, ∫⁻ r in Ioo 0 (A * L),
      β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ) ≤ ENNReal.ofReal (M * (A * L) ^ s)) :
    ∑ i ∈ F, B i * μ.real (Q i) ≤ (2 * C * A ^ s) * M * L ^ s := by
  have hApos : 0 < A := by linarith
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ ≤ ∑ i ∈ F, ENNReal.ofReal (B i) * μ (Q i) := ofReal_sum_mass_le μ F Q B
    _ ≤ ENNReal.ofReal (2 * C) * ∫⁻ q in U, ∫⁻ r in Ioo 0 (A * L),
        β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ :=
      packing_lintegral hK hmeas (fun i hi => (hsub i hi).trans hSU) hdis
        (fun i hi => radii_subset hK hA (hsize i hi)) hcomp
    _ ≤ ENNReal.ofReal (2 * C) * ENNReal.ofReal (M * (A * L) ^ s) :=
      mul_le_mul_right hsq _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C), Real.mul_rpow hApos.le hL.le]
      congr 1
      ring

/-- Both estimates for a finite family inside one eligible box, before
any change of measure. The positive constant `c` records the geometric
loss in the mass lower bound for the containing box. -/
theorem packing
    (hcomp : ∀ i ∈ F, ∀ᵐ q ∂μ.restrict (Q i), ∀ r ∈ radii K (gen i),
      ENNReal.ofReal (B i) ≤ ENNReal.ofReal C * β₂ q r)
    (hsq : (∫⁻ q in U, ∫⁻ r in Ioo 0 (A * L),
      β₂ q r * ENNReal.ofReal r⁻¹ ∂volume ∂μ) ≤ ENNReal.ofReal (M * (A * L) ^ s))
    (hc : 0 < c) (hl : 0 < l) (hmass : c * l * L ^ s ≤ μ.real S) :
    (∑ i ∈ F, B i * μ.real (Q i) ≤ (2 * C * A ^ s) * M * L ^ s) ∧
    (∑ i ∈ F, B i * μ.real (Q i) ≤ (2 * C * A ^ s / c) * (M / l) * μ.real S) := by
  have h := packing_of_square_bound hK hA hL hC hM hSU hmeas hsub hdis hsize hcomp hsq
  have hApos : 0 < A := by linarith
  refine ⟨h, h.trans ?_⟩
  calc
    (2 * C * A ^ s) * M * L ^ s =
        (2 * C * A ^ s / c) * (M / l) * (c * l * L ^ s) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end Bounds

/-- The pointwise version for a dyadic top box and real-valued beta.
Here `E` can be the support of the measure, or `univ` if the comparison
is known at every point of each box. -/
theorem packing_real {β : X → ℝ → ℝ} {E : Set X} {top : ℕ}
    (hK : 0 < K) (hA : 2 * K ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hSU : S ⊆ U) (hE : ∀ᵐ q ∂μ, q ∈ E)
    (hmeas : ∀ i ∈ F, MeasurableSet (Q i))
    (hsub : ∀ i ∈ F, Q i ⊆ S)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → gen i = gen j → Disjoint (Q i) (Q j))
    (hgen : ∀ i ∈ F, top ≤ gen i)
    (hcomp : ∀ i ∈ F, ∀ q ∈ Q i ∩ E, ∀ r ∈ radii K (gen i), B i ≤ C * β q r ^ 2)
    (hsq : (∫⁻ q in U, ∫⁻ r in Ioo 0 (A * dyadicSide top),
      ENNReal.ofReal (β q r ^ 2 / r) ∂volume ∂μ) ≤
        ENNReal.ofReal (M * (A * dyadicSide top) ^ s))
    (hc : 0 < c) (hl : 0 < l) (hmass : c * l * dyadicSide top ^ s ≤ μ.real S) :
    (∑ i ∈ F, B i * μ.real (Q i) ≤ (2 * C * A ^ s) * M * dyadicSide top ^ s) ∧
    (∑ i ∈ F, B i * μ.real (Q i) ≤ (2 * C * A ^ s / c) * (M / l) * μ.real S) := by
  refine packing (β₂ := fun q r => ENNReal.ofReal (β q r ^ 2))
    hK hA (dyadicSide_pos top) hC hM hSU hmeas hsub hdis
    (fun i hi => dyadicSide_antitone (hgen i hi)) ?_ ?_ hc hl hmass
  · intro i hi
    filter_upwards [ae_restrict_mem (hmeas i hi), ae_restrict_of_ae hE] with q hq hqE
    intro r hr
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hcomp i hi q ⟨hq, hqE⟩ r hr)
  · refine le_trans (le_of_eq (lintegral_congr ?_)) hsq
    intro q
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg (β q r))]

end Vertical.Packing
