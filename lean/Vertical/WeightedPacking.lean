-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.WeightedPackingBase
public import Vertical.Mart
public import Vertical.Carleson

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical
namespace Vertical.WeightedPacking
open GridGeometry

/-! # Weighted packing in a translated grid

Keep the generation in the order on cells. This makes the size condition
in local packing explicit and retains multiplicities in the sum. -/

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b}
  {μ : Measure (Point d b)} {g : Point d b → ℝ} {l U M K : ℝ}

/-- Coefficient in local packing before multiplication by M/l. -/
def packingFactor (G : Geometry d b) : ℝ :=
  BoxCost.packingConstant G (GridGeometry.K d) / (1 / 8 : ℝ) ^ G.dim

theorem packingFactor_pos (G : Geometry d b) : 0 < packingFactor G := by
  have := K_pos d
  unfold packingFactor BoxCost.packingConstant
  positivity

/-- The additional factor 2 is the maximal integral bound. -/
def constant (G : Geometry d b) : ℝ := 2 * packingFactor G

theorem constant_pos (G : Geometry d b) : 0 < constant G :=
  mul_pos (by norm_num) (packingFactor_pos G)

/-- A cell in the fixed grid, with its generation. -/
structure Node (G : Geometry d b) (j : Shift d b) where
  gen : ℕ
  idx : Index d b

namespace Node

def carrier (q : Node G j) : Set (Point d b) := box G j q.gen q.idx

def weight (μ : Measure (Point d b)) (q : Node G j) : ℝ :=
  BoxCost.boxCostReal G μ q.carrier (L q.gen) * μ.real q.carrier

def rate (μ : Measure (Point d b)) (g : Point d b → ℝ) (q : Node G j) : ℝ :=
  Mart.boxAvg G j μ g q.gen q.idx

theorem weight_nonneg (μ : Measure (Point d b)) (q : Node G j) : 0 ≤ weight μ q :=
  mul_nonneg BoxCost.boxCostReal_nonneg measureReal_nonneg

theorem rate_nonneg (hg : 0 ≤ g) (μ : Measure (Point d b)) (q : Node G j) :
    0 ≤ rate μ g q :=
  div_nonneg (integral_nonneg hg) measureReal_nonneg

theorem measurable (q : Node G j) : MeasurableSet q.carrier :=
  measurableSet_box G j q.gen q.idx

theorem nonempty (q : Node G j) : q.carrier.Nonempty :=
  box_nonempty G j q.gen q.idx

theorem diameter (q : Node G j) :
    BoxCost.DiameterLE G q.carrier (GridGeometry.K d * L q.gen) := by
  intro x hx y hy
  have h := box_subset_ball hx hy
  exact ⟨h.1.le, fun i => (h.2 i).le⟩

variable {p q z : Node G j}

theorem disjoint_same_gen (hne : p ≠ q) (he : p.gen = q.gen) :
    Disjoint p.carrier q.carrier := by
  rcases p with ⟨h, a⟩
  rcases q with ⟨k, c⟩
  change h = k at he
  subst k
  exact pairwise_disjoint G j h (show a ≠ c from fun e => hne (e ▸ rfl))

/-- Descendants are smaller in the order. -/
instance : PartialOrder (Node G j) where
  le p q := q.gen ≤ p.gen ∧ p.carrier ⊆ q.carrier
  le_refl _ := ⟨le_rfl, Subset.rfl⟩
  le_trans _ _ _ hpq hqz := ⟨hqz.1.trans hpq.1, hpq.2.trans hqz.2⟩
  le_antisymm p q hpq hqp := by
    by_contra hne
    obtain ⟨x, hx⟩ := p.nonempty
    exact disjoint_left.mp (disjoint_same_gen hne (le_antisymm hqp.1 hpq.1))
      hx (hpq.2 hx)

/-- In a single translation, meeting cells are comparable. -/
theorem comparable (hx : (p.carrier ∩ q.carrier).Nonempty) : p ≤ q ∨ q ≤ p := by
  rcases le_total q.gen p.gen with h | h
  · exact Or.inl ⟨h, box_nested G h hx⟩
  · exact Or.inr ⟨h, box_nested G h (inter_comm _ _ ▸ hx)⟩

theorem common_descendant (hqp : q ≤ p) (hqz : q ≤ z) : p ≤ z ∨ z ≤ p := by
  obtain ⟨x, hx⟩ := q.nonempty
  exact comparable ⟨x, hqp.2 hx, hqz.2 hx⟩

theorem disjoint_of_incomparable (hp : ¬ p ≤ q) (hq : ¬ q ≤ p) :
    Disjoint p.carrier q.carrier :=
  disjoint_left.mpr fun x hx hy => (comparable (p := p) (q := q) ⟨x, hx, hy⟩).elim hp hq

/-- Packing on the downset of an eligible top in an arbitrary finite family. -/
theorem packing (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (s : Finset (Node G j)) (hp : p.idx ∈ eligible G μ j p.gen) :
    (∑ q ∈ s with q ≤ p, weight μ q) ≤ packingFactor G * (M / l) * μ.real p.carrier := by
  obtain ⟨x, he, hx⟩ := (mem_eligible.mp hp).2
  refine (BoxCost.packing_of_diameter (F := s.filter (· ≤ p)) (boxes := carrier)
    (gen := gen) hμ hD (K_pos d).le (L_pos p.gen) (L_le_one p.gen) hx
    (ball_subset_box he) p.diameter (fun q _ => q.measurable) ?_
    (fun _ _ _ _ => disjoint_same_gen) ?_ (fun q _ => q.diameter)).2
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.2
  · intro q hq
    exact L_strictAnti.antitone (Finset.mem_filter.mp hq).2.1

/-- Converting a box average into the mass of the reweighted measure.
This also works for a null cell, by the cell integral identity. -/
theorem mass_mul_rate [IsLocallyFiniteMeasure μ] (hg : Reweight μ g K) (q : Node G j) :
    μ.real q.carrier * rate μ g q =
      (μ.withDensity (fun x => ENNReal.ofReal (g x))).real q.carrier := by
  have he : EqOn (Mart.avg G j μ g q.gen) (fun _ => rate μ g q) q.carrier :=
    fun _ hx => Mart.avg_eq hx
  calc
    μ.real q.carrier * rate μ g q = ∫ _ in q.carrier, rate μ g q ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ = ∫ x in q.carrier, g x ∂μ := by
      rw [← setIntegral_congr_fun q.measurable he]
      exact Mart.setIntegral_avg G j μ g q.gen q.idx
    _ = _ := by
      rw [measureReal_def, withDensity_apply _ q.measurable]
      exact integral_eq_lintegral_of_nonneg_ae (.of_forall hg.nonneg)
        hg.measurable.aestronglyMeasurable

/-- Cap the genuine ENNReal maximal function at the largest rate in the family.
No value at infinity has to be discarded to obtain pointwise domination. -/
theorem exists_majorant [IsLocallyFiniteMeasure μ] {r : Finset (Index d b)}
    (I : Mart.Input G j μ g K r) (s : Finset (Node G j)) :
    ∃ f : Point d b → ℝ, Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      (∀ q ∈ s, ∀ x ∈ q.carrier, rate μ g q ≤ f x) ∧
      (∫ x, f x ∂μ) ≤ 2 * cost μ g K := by
  let cap : ℝ≥0∞ := s.sup (fun q => ENNReal.ofReal (rate μ g q))
  have hcap : cap < ⊤ :=
    (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun _ _ => ENNReal.ofReal_lt_top
  let F := fun x => min (Mart.maximal G j μ g x) cap
  have hF : Measurable F := (Mart.measurable_maximal G j μ g).min measurable_const
  have hfin (x) : F x < ⊤ := (min_le_right _ _).trans_lt hcap
  have hbound : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal (2 * cost μ g K) :=
    (lintegral_mono (show F ≤ Mart.maximal G j μ g from fun _ => min_le_left _ _)).trans
      I.lintegral_maximal_le
  refine ⟨fun x => (F x).toReal, integrable_toReal_of_lintegral_ne_top
    hF.aemeasurable (hbound.trans_lt ENNReal.ofReal_lt_top).ne,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro q hq x hx
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin x).ne).mp
      (le_min (Mart.boxAvg_le_maximal μ g hx) (Finset.le_sup (f := fun p => ENNReal.ofReal (rate μ g p)) hq))
  · rw [integral_toReal hF.aemeasurable (.of_forall hfin)]
    have hc : 0 ≤ 2 * cost μ g K := mul_nonneg (by norm_num) (zero_le_one.trans I.one_le_cost)
    simpa only [ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- The finite layer cake uses the disjoint maximal elements in each
superlevel family, with packing on the full downsets inside the family. -/
theorem weighted_sum_le (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    {r : Finset (Index d b)} (I : Mart.Input G j μ g K r) (s : Finset (Node G j))
    (hel : ∀ q ∈ s, q.idx ∈ eligible G μ j q.gen) :
    (∑ q ∈ s, BoxCost.boxCostReal G μ q.carrier (L q.gen) *
      (μ.withDensity (fun x => ENNReal.ofReal (g x))).real q.carrier) ≤
      constant G * (M / l) * cost μ g K := by
  let := hμ.locallyFinite
  obtain ⟨f, hf, hf₀, hdom, hfint⟩ := exists_majorant I s
  have hc := mul_nonneg (packingFactor_pos G).le (div_nonneg hμ.squareNonneg hμ.lowerPos.le)
  calc
    _ = ∑ q ∈ s, weight μ q * rate μ g q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [weight, mul_assoc, mass_mul_rate I.weight]
    _ ≤ packingFactor G * (M / l) * ∫ x, f x ∂μ :=
      Carleson.finite_layer_cake (F := carrier) (w := weight μ) (r := rate μ g)
        (fun _ _ _ _ _ _ => common_descendant) (fun q _ => q.measurable)
        (fun _ _ _ _ => disjoint_of_incomparable) hc (fun q _ => weight_nonneg μ q)
        (fun p hp => packing hμ hD s (hel p hp)) (fun q _ => rate_nonneg I.weight.nonneg μ q)
        hf (.of_forall hf₀) hdom
    _ ≤ packingFactor G * (M / l) * (2 * cost μ g K) :=
      mul_le_mul_of_nonneg_left hfint hc
    _ = _ := by unfold constant; ring

end Node

/-- The estimate holds for every finite set of generations, with no dependence
on the number of generations or on the translation. -/
theorem sum_charge_le (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) (t : Finset ℕ) :
    (∑ h ∈ t, charge G μ (μ.withDensity (fun x => ENNReal.ofReal (g x))) j h) ≤
      constant G * (M / l) * cost μ g (K * U) := by
  let e : (Σ _ : ℕ, Index d b) ↪ Node G j :=
    ⟨fun x => ⟨x.1, x.2⟩, by
      rintro ⟨h, a⟩ ⟨k, c⟩ he
      cases he
      rfl⟩
  let s := (t.sigma (eligible G μ j)).map e
  have hel : ∀ q ∈ s, q.idx ∈ eligible G μ j q.gen := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hq
    exact (Finset.mem_sigma.mp hx).2
  have h := Node.weighted_sum_le hμ hD (Mart.input_of_admissible j hμ hD hk hg hs) s hel
  unfold s at h
  rw [Finset.sum_map, Finset.sum_sigma] at h
  exact h

/-- Equation (4.1) in a fixed grid for the reweighted measure. -/
theorem weighted_packing (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    Summable (charge G μ (μ.withDensity (fun x => ENNReal.ofReal (g x))) j) ∧
    (∑' h, charge G μ (μ.withDensity (fun x => ENNReal.ofReal (g x))) j h) ≤
      constant G * (M / l) * cost μ g (K * U) := by
  have hfin := sum_charge_le j hμ hD hk hg hs
  have hsum := summable_of_sum_le (fun _ => charge_nonneg) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

theorem summable_charge (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    Summable (charge G μ (μ.withDensity (fun x => ENNReal.ofReal (g x))) j) :=
  (weighted_packing j hμ hD hk hg hs).1

theorem tsum_charge_le (j : Shift d b) (hμ : G.Admissible μ l U M)
    (hD : G.belowDiameter μ 1) (hk : Mart.rootFactor G ≤ K) (hg : Reweight μ g (K * U))
    (hs : ∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) :
    (∑' h, charge G μ (μ.withDensity (fun x => ENNReal.ofReal (g x))) j h) ≤
      constant G * (M / l) * cost μ g (K * U) :=
  (weighted_packing j hμ hD hk hg hs).2

/-- Uniform form, with the geometric constant chosen before the measures,
density, numeric parameters and shift. -/
theorem weighted_packing_uniform (G : Geometry d b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν : Measure (Point d b)} {g : Point d b → ℝ} {l U M K : ℝ}
      (j : Shift d b), G.Admissible μ l U M → G.belowDiameter μ 1 →
      Mart.rootFactor G ≤ K → Reweight μ g (K * U) →
      (∀ᵐ x ∂μ, x ∉ G.ball 0 1 → g x = 0) →
      ν = μ.withDensity (fun x => ENNReal.ofReal (g x)) →
      Summable (charge G μ ν j) ∧
      (∑' h, charge G μ ν j h) ≤ C * (M / l) * cost μ g (K * U) := by
  refine ⟨constant G, constant_pos G, ?_⟩
  intro μ ν g l U M K j hμ hD hk hg hs hν
  subst ν
  exact weighted_packing j hμ hD hk hg hs

end Vertical.WeightedPacking
