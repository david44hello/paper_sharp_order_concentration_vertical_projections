-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
@[expose] public section
noncomputable section
namespace Vertical.Carleson

open MeasureTheory Filter
open scoped ENNReal

variable {ι X : Type*}

/-
Finite layer cake argument for (4.1).

In the manuscript, take w q = B q * μ.real (F q) and
r q = ν.real (F q) / μ.real (F q) on positive-mass boxes.

The common-lower-bound hypothesis makes the principal downsets of
distinct maximal nodes disjoint. Geometric disjointness is used
separately when estimating the measure of their union.

-/

/-- Every subfamily admits an antichain of maximal nodes whose
packing bounds control the total weight of the subfamily. -/
theorem exists_antichain_packing
    [PartialOrder ι] [DecidableLE ι]
    {s u : Finset ι} {w mass : ι → ℝ} {C : ℝ}
    (htree : ∀ q ∈ s, ∀ p ∈ s, ∀ z ∈ s,
      q ≤ p → q ≤ z → p ≤ z ∨ z ≤ p)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hpack : ∀ p ∈ s,
      (∑ q ∈ s with q ≤ p, w q) ≤ C * mass p)
    (hu : u ⊆ s) :
    ∃ m : Finset ι, m ⊆ u ∧
      IsAntichain (· ≤ ·) (m : Set ι) ∧
      (∑ q ∈ u, w q) ≤ C * ∑ p ∈ m, mass p := by
  classical
  let m := u.filter (fun p => Maximal (· ∈ u) p)
  let D : ι → Finset ι := fun p => s.filter (fun q => q ≤ p)
  have hmu : m ⊆ u := Finset.filter_subset _ _
  have hms : m ⊆ s := fun _ hp => hu (hmu hp)
  have hmax : ∀ p ∈ m, Maximal (· ∈ u) p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have ha : IsAntichain (· ≤ ·) (m : Set ι) := by
    intro p hp z hz hne hle
    exact hne (le_antisymm hle ((hmax p hp).2 (hmu hz) hle))
  have hcover : u ⊆ m.biUnion D := by
    intro q hq
    obtain ⟨p, hqp, hp⟩ := Finset.exists_le_maximal u hq
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp⟩,
        Finset.mem_filter.mpr ⟨hu hq, hqp⟩⟩
  have hD : Set.PairwiseDisjoint (m : Set ι) D := by
    intro p hp z hz hne
    change Disjoint (D p) (D z)
    refine Finset.disjoint_left.mpr ?_
    intro q hqp hqz
    have hp' : q ∈ s ∧ q ≤ p := Finset.mem_filter.mp hqp
    have hz' : q ∈ s ∧ q ≤ z := Finset.mem_filter.mp hqz
    rcases htree q hp'.1 p (hms hp) z (hms hz) hp'.2 hz'.2 with h | h
    · exact hne (ha.eq hp hz h)
    · exact hne (ha.eq hz hp h).symm
  refine ⟨m, hmu, ha, ?_⟩
  calc
    (∑ q ∈ u, w q) ≤ ∑ q ∈ m.biUnion D, w q := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hcover ?_
      intro q hq _
      obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
      exact hw q (Finset.mem_filter.mp hqp).1
    _ = ∑ p ∈ m, ∑ q ∈ D p, w q := Finset.sum_biUnion hD
    _ ≤ ∑ p ∈ m, C * mass p := by
      exact Finset.sum_le_sum fun p hp => hpack p (hms hp)
    _ = C * ∑ p ∈ m, mass p := (Finset.mul_sum m mass C).symm

variable [MeasurableSpace X]

/-- Integration of a finite weighted superlevel inequality.
The nonnegative Lebesgue integral permits arbitrary ambient measures. -/
theorem sum_mul_le_integral_of_superlevel
    {s : Finset ι} {w r : ι → ℝ} {C : ℝ}
    {μ : Measure X} {M : X → ℝ}
    (hC : 0 ≤ C)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hr : ∀ q ∈ s, 0 ≤ r q)
    (hM : Integrable M μ)
    (hM₀ : 0 ≤ᵐ[μ] M)
    (hlevel : ∀ t : ℝ, 0 < t →
      (∑ q ∈ s with t < r q, w q) ≤ C * (μ.real {x | t < M x})) :
    (∑ q ∈ s, w q * r q) ≤ C * ∫ x, M x ∂μ := by
  classical
  let f : ι → ℝ → ℝ≥0∞ := fun q =>
    (Set.Iio (r q)).indicator (fun _ => ENNReal.ofReal (w q))
  have hf : ∀ q ∈ s, Measurable (f q) := by
    intro q _
    exact measurable_const.indicator measurableSet_Iio
  have hwr : ∀ q ∈ s, 0 ≤ w q * r q := by
    intro q hq
    exact mul_nonneg (hw q hq) (hr q hq)
  have hsum :
      ENNReal.ofReal (∑ q ∈ s, w q * r q) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∑ q ∈ s, f q t := by
    rw [ENNReal.ofReal_sum_of_nonneg hwr, lintegral_finsetSum s hf]
    refine Finset.sum_congr rfl ?_
    intro q hq
    dsimp only [f]
    rw [ENNReal.ofReal_mul (hw q hq),
      lintegral_indicator_const measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio,
      Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (integral_nonneg_of_ae hM₀))).mp ?_
  rw [hsum, ENNReal.ofReal_mul hC,
    ofReal_integral_eq_lintegral_ofReal hM hM₀,
    lintegral_eq_lintegral_meas_lt μ hM₀ hM.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  have hw' : ∀ q ∈ s.filter (fun q => t < r q), 0 ≤ w q := by
    intro q hq
    exact hw q (Finset.mem_filter.mp hq).1
  calc
    (∑ q ∈ s, f q t) =
        ENNReal.ofReal (∑ q ∈ s with t < r q, w q) := by
      rw [ENNReal.ofReal_sum_of_nonneg hw', Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases h : t < r q <;> simp [f, h]
    _ ≤ ENNReal.ofReal (C * (μ.real {x | t < M x})) :=
      ENNReal.ofReal_le_ofReal (hlevel t ht)
    _ = ENNReal.ofReal C * μ {x | t < M x} := by
      rw [ENNReal.ofReal_mul hC,
        ofReal_measureReal (hM.measure_gt_lt_top ht).ne]

/-- Finite Carleson layer cake bound for the packing step of (4.1).

The order represents inclusion of eligible boxes. Only the common
lower bound property and disjointness of incomparable boxes are needed.
Integrability supplies a.e. measurability of the maximal function.
Its global a.e. nonnegativity accounts for the complement of the boxes.
No finite total mass or positive box mass hypothesis is required. -/
theorem finite_layer_cake
    [PartialOrder ι] [DecidableLE ι]
    {s : Finset ι} {μ : Measure X}
    {F : ι → Set X} {w r : ι → ℝ} {C : ℝ} {M : X → ℝ}
    (htree : ∀ q ∈ s, ∀ p ∈ s, ∀ z ∈ s,
      q ≤ p → q ≤ z → p ≤ z ∨ z ≤ p)
    (hF : ∀ p ∈ s, MeasurableSet (F p))
    (hdisj : ∀ p ∈ s, ∀ q ∈ s,
      ¬ p ≤ q → ¬ q ≤ p → Disjoint (F p) (F q))
    (hC : 0 ≤ C)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hpack : ∀ p ∈ s,
      (∑ q ∈ s with q ≤ p, w q) ≤ C * (μ.real (F p)))
    (hr : ∀ q ∈ s, 0 ≤ r q)
    (hM : Integrable M μ)
    (hM₀ : 0 ≤ᵐ[μ] M)
    (hdom : ∀ q ∈ s, ∀ x ∈ F q, r q ≤ M x) :
    (∑ q ∈ s, w q * r q) ≤ C * ∫ x, M x ∂μ := by
  classical
  refine sum_mul_le_integral_of_superlevel hC hw hr hM hM₀ ?_
  intro t ht
  let u := s.filter (fun q => t < r q)
  have hu : u ⊆ s := Finset.filter_subset _ _
  obtain ⟨m, hmu, ha, hbound⟩ :=
    exists_antichain_packing
      (mass := fun p => μ.real (F p)) htree hw hpack hu
  have hms : m ⊆ s := fun _ hp => hu (hmu hp)
  have hd : Set.PairwiseDisjoint (m : Set ι) F := by
    intro p hp q hq hpq
    exact hdisj p (hms hp) q (hms hq)
      (ha hp hq hpq) (ha hq hp hpq.symm)
  have hsub : ∀ p ∈ m, F p ⊆ {x | t < M x} := by
    intro p hp x hx
    have htp : t < r p := (Finset.mem_filter.mp (hmu hp)).2
    exact lt_of_lt_of_le htp (hdom p (hms hp) x hx)
  have hfinite : μ {x | t < M x} < ∞ :=
    hM.measure_gt_lt_top ht
  have hmfinite : ∀ p ∈ m, μ (F p) ≠ ∞ := by
    intro p hp
    exact (lt_of_le_of_lt (measure_mono (hsub p hp)) hfinite).ne
  have hmmeas : ∀ p ∈ m, MeasurableSet (F p) := by
    intro p hp
    exact hF p (hms hp)
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← measureReal_biUnion_finset hd hmmeas hmfinite]
  exact measureReal_mono (Set.iUnion₂_subset hsub) hfinite.ne

end Vertical.Carleson
