-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.Packing

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.BoxCost

/-! # Plane costs and packing in an eligible box

The comparison is first made in the extended nonnegative reals. On bounded boxes
local finiteness makes the conversion to real costs and masses lossless.
-/

variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)}
  {Q S : Set (Point d b)} {p q : Point d b} {L K r R l U M : ℝ}

/-- Squared spatial distance to the best affine plane, normalized at side `L`. -/
def boxCost (G : Geometry d b) (μ : Measure (Point d b)) (Q : Set (Point d b))
    (L : ℝ) : ℝ≥0∞ :=
  ⨅ (a : Space d) (V : Submodule ℝ (Space d)) (_ : Module.finrank ℝ V = G.k),
    ENNReal.ofReal (L ^ (-G.dim - 2)) * Geometry.planeCost μ Q a V

/-- Real version used for sums against real box masses. -/
def boxCostReal (G : Geometry d b) (μ : Measure (Point d b)) (Q : Set (Point d b))
    (L : ℝ) : ℝ :=
  (boxCost G μ Q L).toReal

theorem boxCostReal_nonneg : 0 ≤ boxCostReal G μ Q L :=
  ENNReal.toReal_nonneg

theorem boxCost_ball : boxCost G μ (G.ball q r) r = G.betaSq μ q r := rfl

theorem boxCost_eq_mul_iInf (hL : 0 < L) :
    boxCost G μ Q L = ENNReal.ofReal (L ^ (-G.dim - 2)) *
      ⨅ (a : Space d) (V : Submodule ℝ (Space d)) (_ : Module.finrank ℝ V = G.k),
        Geometry.planeCost μ Q a V := by
  have h : ENNReal.ofReal (L ^ (-G.dim - 2)) ≠ 0 := by positivity
  simp only [boxCost, ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]

theorem boxCost_mono (hQS : Q ⊆ S) : boxCost G μ Q L ≤ boxCost G μ S L := by
  refine iInf_mono fun a => iInf_mono fun V => iInf_mono fun _ => ?_
  exact mul_le_mul_right (lintegral_mono_set hQS) _

/-- Exact change of normalization for a fixed set. -/
theorem boxCost_rescale (hL : 0 < L) (hr : 0 < r) :
    boxCost G μ Q L = ENNReal.ofReal ((r / L) ^ (G.dim + 2)) * boxCost G μ Q r := by
  rw [boxCost_eq_mul_iInf hL, boxCost_eq_mul_iInf hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (r / L) ^ (G.dim + 2))]
  have he : -G.dim - 2 = -(G.dim + 2) := by ring
  rw [he, Real.rpow_neg hL.le, Real.rpow_neg hr.le, Real.div_rpow hr.le hL.le]
  have hpos := Real.rpow_pos_of_pos hr (G.dim + 2)
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hpos.ne', one_div]

/-- At a particular radius the exact comparison factor is `(r / L)^(s+2)`. -/
theorem boxCost_le_betaSq_ratio (hL : 0 < L) (hr : 0 < r) (hQ : Q ⊆ G.ball q r) :
    boxCost G μ Q L ≤ ENNReal.ofReal ((r / L) ^ (G.dim + 2)) * G.betaSq μ q r := by
  rw [boxCost_rescale hL hr, ← boxCost_ball]
  exact mul_le_mul_right (boxCost_mono hQ) _

theorem dim_nonneg (G : Geometry d b) : 0 ≤ G.dim := by
  unfold Geometry.dim
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => zero_le_one.trans (G.ge i))

/-- The uniform estimate also holds at the right endpoint. -/
theorem boxCost_le_betaSq (hK : 0 < K) (hL : 0 < L) (hlo : K * L ≤ r)
    (hhi : r ≤ 2 * (K * L)) (hQ : Q ⊆ G.ball q r) :
    boxCost G μ Q L ≤ ENNReal.ofReal ((2 * K) ^ (G.dim + 2)) * G.betaSq μ q r := by
  have hr := (mul_pos hK hL).trans_le hlo
  refine (boxCost_le_betaSq_ratio hL hr hQ).trans ?_
  apply mul_le_mul_left _ _
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (by positivity) _ (add_nonneg (dim_nonneg G) (by norm_num))
  rwa [div_le_iff₀ hL, mul_assoc]

/-! ## Finiteness on bounded regions -/

/-- Every anisotropic ball is bounded for the ordinary product metric. -/
theorem ball_bounded (G : Geometry d b) (p : Point d b) (hR : 0 ≤ R) :
    Bornology.IsBounded (G.ball p R) := by
  let B := ∑ i, R ^ G.weight i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Real.rpow_nonneg hR _
  refine (Metric.isBounded_closedBall (x := p) (r := R + B)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, norm_prod_le_iff]
  refine ⟨hx.1.le.trans (le_add_of_nonneg_right hB), ?_⟩
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hR hB)).mpr
  intro i
  change ‖x.2 i - p.2 i‖ ≤ R + B
  rw [Real.norm_eq_abs]
  refine (hx.2 i).le.trans (le_trans ?_ (le_add_of_nonneg_left hR))
  exact Finset.single_le_sum (f := fun j => R ^ G.weight j)
    (fun _ _ => Real.rpow_nonneg hR _) (Finset.mem_univ i)

theorem measure_lt_top (hμ : G.Admissible μ l U M) (hR : 0 ≤ R)
    (hQ : Q ⊆ G.ball p R) : μ Q < ∞ := by
  let _ := hμ.locallyFinite
  exact ((ball_bounded G p hR).subset hQ).measure_lt_top

theorem exists_direction (G : Geometry d b) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = G.k := by
  have h : Module.finrank ℝ (Space G.k) ≤ Module.finrank ℝ (Space d) := by
    simpa only [Space, finrank_euclideanSpace_fin] using G.lt.le
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f.range, (LinearMap.finrank_range_of_inj hf).trans finrank_euclideanSpace_fin⟩

/-- The translate through the center is a competitor with uniformly bounded error. -/
theorem boxCost_le_of_subset_ball (hQ : Q ⊆ G.ball p R) :
    boxCost G μ Q L ≤ ENNReal.ofReal (L ^ (-G.dim - 2)) *
      (ENNReal.ofReal (R ^ 2) * μ Q) := by
  obtain ⟨V, hV⟩ := exists_direction G
  unfold boxCost
  refine iInf_le_of_le p.1 (iInf_le_of_le V (iInf_le_of_le hV ?_))
  refine mul_le_mul_right ?_ _
  unfold Geometry.planeCost
  rw [← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
  refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
  have hd := Metric.infDist_le_dist_of_mem (x := x.1 - p.1)
    (show (0 : Space d) ∈ (V : Set (Space d)) from V.zero_mem)
  rw [dist_zero_right] at hd
  exact hd.trans (hQ hx).1.le

theorem boxCost_lt_top (hμ : G.Admissible μ l U M) (hR : 0 ≤ R)
    (hQ : Q ⊆ G.ball p R) : boxCost G μ Q L < ∞ :=
  (boxCost_le_of_subset_ball hQ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top hμ hR hQ)))

theorem ofReal_boxCostReal (hμ : G.Admissible μ l U M) (hR : 0 ≤ R)
    (hQ : Q ⊆ G.ball p R) : ENNReal.ofReal (boxCostReal G μ Q L) = boxCost G μ Q L :=
  ENNReal.ofReal_toReal (boxCost_lt_top hμ hR hQ).ne

theorem betaSq_lt_top (hμ : G.Admissible μ l U M) (hr : 0 ≤ r) :
    G.betaSq μ q r < ∞ :=
  boxCost_lt_top hμ hr (Subset.refl _)

theorem boxCostReal_le_betaSq (hμ : G.Admissible μ l U M)
    (hK : 0 < K) (hL : 0 < L) (hlo : K * L ≤ r) (hhi : r ≤ 2 * (K * L))
    (hQ : Q ⊆ G.ball q r) :
    boxCostReal G μ Q L ≤ (2 * K) ^ (G.dim + 2) * (G.betaSq μ q r).toReal := by
  have hr := (mul_pos hK hL).trans_le hlo
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (betaSq_lt_top hμ hr.le).ne)
    (boxCost_le_betaSq hK hL hlo hhi hQ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-! ## The interior support ball -/

theorem belowDiameter_mono (hr : 0 ≤ r) (hrR : r ≤ R)
    (hD : G.belowDiameter μ R) : G.belowDiameter μ r := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hD
  refine ⟨x, hx, y, hy, ?_⟩
  rcases hxy with h | ⟨i, h⟩
  · exact Or.inl (hrR.trans_lt h)
  · exact Or.inr ⟨i, (Real.rpow_le_rpow hr hrR (zero_le_one.trans (G.ge i))).trans_lt h⟩

theorem ball_mono (hr : 0 ≤ r) (hrR : r ≤ R) : G.ball p r ⊆ G.ball p R := by
  intro x hx
  exact ⟨hx.1.trans_le hrR, fun i =>
    (hx.2 i).trans_le (Real.rpow_le_rpow hr hrR (zero_le_one.trans (G.ge i)))⟩

/-- Only the inner radius needs to lie below the diameter. -/
theorem mass_lower_of_belowDiameter (hμ : G.Admissible μ l U M)
    (hL : 0 < L) (hD : G.belowDiameter μ (L / 8))
    (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q) :
    ENNReal.ofReal ((1 / 8 : ℝ) ^ G.dim * l * L ^ G.dim) ≤ μ Q := by
  have h := (hμ.growth p hp (L / 8) (by positivity) hD).1.trans (measure_mono hin)
  rw [show L / 8 = (1 / 8 : ℝ) * L by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) hL.le] at h
  rwa [mul_comm _ l, mul_assoc]

/-- Mass lower bound at every eligible normalized scale. No boundedness or
measurability assumption on the set is needed here. -/
theorem mass_lower (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hL : 0 < L) (hL1 : L ≤ 1) (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q) :
    ENNReal.ofReal ((1 / 8 : ℝ) ^ G.dim * l * L ^ G.dim) ≤ μ Q :=
  mass_lower_of_belowDiameter hμ hL
    (belowDiameter_mono (by positivity) (by linarith) hD) hp hin

theorem mass_lower_real (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hL : 0 < L) (hL1 : L ≤ 1) (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ Q)
    (hR : 0 ≤ R) (hout : Q ⊆ G.ball q R) :
    (1 / 8 : ℝ) ^ G.dim * l * L ^ G.dim ≤ μ.real Q :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_lt_top hμ hR hout).ne).mp
    (mass_lower hμ hD hL hL1 hp hin)

/-! ## Packing inside one eligible set -/

open Vertical.Packing (dyadicSide dyadicSide_pos dyadicSide_antitone radii)

/-- It suffices to have the geometric containment at the smallest radius,
and only for centers on the support. -/
theorem ae_boxCost_le_betaSq {n : ℕ} (hK : 0 < K) (hmeas : MeasurableSet Q)
    (hball : ∀ x ∈ Q ∩ μ.support, Q ⊆ G.ball x (K * dyadicSide n)) :
    ∀ᵐ x ∂μ.restrict Q, ∀ t ∈ radii K n,
      ENNReal.ofReal (boxCostReal G μ Q (dyadicSide n)) ≤
        ENNReal.ofReal ((2 * K) ^ (G.dim + 2)) * G.betaSq μ x t := by
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hs] with x hx hx'
  intro t ht
  have hL := dyadicSide_pos n
  exact ENNReal.ofReal_toReal_le.trans (boxCost_le_betaSq hK hL ht.1 ht.2.le
    ((hball x ⟨hx, hx'⟩).trans (ball_mono (mul_pos hK hL).le ht.1)))

variable {ι : Type*} {F : Finset ι} {boxes : ι → Set (Point d b)}
  {gen : ι → ℕ} {A : ℝ}

/-- Both finite packing bounds. The outer ball for the square estimate may
have any support center and need not be below the diameter. The smaller boxes
need no interior ball, only the top set does. -/
theorem packing (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : 0 < K) (hA : 2 * K ≤ A) (hL : 0 < L) (hL1 : L ≤ 1)
    (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ S)
    (hq : q ∈ μ.support) (hout : S ⊆ G.ball q (A * L))
    (hmeas : ∀ i ∈ F, MeasurableSet (boxes i))
    (hsub : ∀ i ∈ F, boxes i ⊆ S)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → gen i = gen j → Disjoint (boxes i) (boxes j))
    (hsize : ∀ i ∈ F, dyadicSide (gen i) ≤ L)
    (hball : ∀ i ∈ F, ∀ x ∈ boxes i ∩ μ.support,
      boxes i ⊆ G.ball x (K * dyadicSide (gen i))) :
    (∑ i ∈ F, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      (2 * (2 * K) ^ (G.dim + 2) * A ^ G.dim) * M * L ^ G.dim) ∧
    (∑ i ∈ F, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      (2 * (2 * K) ^ (G.dim + 2) * A ^ G.dim / (1 / 8 : ℝ) ^ G.dim) * (M / l) * μ.real S) := by
  have hAL : 0 < A * L := mul_pos (by linarith) hL
  exact Packing.packing (β₂ := G.betaSq μ) (C := (2 * K) ^ (G.dim + 2))
    hK hA hL (by positivity) hμ.squareNonneg hout hmeas hsub hdis hsize
    (fun i hi => ae_boxCost_le_betaSq hK (hmeas i hi) (hball i hi))
    (hμ.square q hq _ hAL) (by positivity) hμ.lowerPos
    (mass_lower_real hμ hD hL hL1 hp hin hAL.le hout)

/-! ## Non-strict diameter bounds

The half-open radius intervals in `Packing` include the lower endpoint.
We may first enlarge the diameter constant strictly and then pass to its
limit in the numerical bound. This avoids any boundary-null hypothesis.
-/

/-- Coordinate form of an upper bound on the anisotropic diameter. -/
def DiameterLE (G : Geometry d b) (Q : Set (Point d b)) (R : ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖y.1 - x.1‖ ≤ R ∧ ∀ i, |y.2 i - x.2 i| ≤ R ^ G.weight i

theorem DiameterLE.subset_ball (hd : DiameterLE G Q R) (hp : p ∈ Q)
    (hR : 0 ≤ R) (hr : R < r) : Q ⊆ G.ball p r := by
  intro y hy
  obtain ⟨hsp, ht⟩ := hd p hp y hy
  exact ⟨hsp.trans_lt hr, fun i =>
    (ht i).trans_lt (Real.rpow_lt_rpow hR hr (zero_lt_one.trans_le (G.ge i)))⟩

theorem center_mem_ball (G : Geometry d b) (p : Point d b) (hR : 0 < R) :
    p ∈ G.ball p R := by
  refine ⟨by simpa using hR, fun i => ?_⟩
  simpa using Real.rpow_pos_of_pos hR (G.weight i)

/-- The coefficient for an enlargement by `2 * K`. -/
def packingConstant (G : Geometry d b) (K : ℝ) : ℝ :=
  2 * (2 * K) ^ (2 * G.dim + 2)

theorem packingConstant_eq (G : Geometry d b) (hK : 0 < K) :
    packingConstant G K = 2 * (2 * K) ^ (G.dim + 2) * (2 * K) ^ G.dim := by
  rw [packingConstant, show 2 * G.dim + 2 = G.dim + 2 + G.dim by ring,
    Real.rpow_add (by positivity : 0 < 2 * K), mul_assoc]

theorem packingConstant_continuous (G : Geometry d b) :
    Continuous (packingConstant G) := by
  have h := dim_nonneg G
  exact continuous_const.mul ((continuous_const.mul continuous_id').rpow_const
    (fun _ => Or.inr (by positivity)))

private theorem le_at_endpoint {a : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t > K, a ≤ f t) : a ≤ f K := by
  have hs : Ioi K ⊆ {t | a ≤ f t} := fun t ht => h t ht
  exact closure_minimal hs (isClosed_le continuous_const hf)
    (show K ∈ closure (Ioi K) by rw [closure_Ioi]; exact le_rfl)

/-- Finite packing from diameter bounds alone, with no loss from enlarging
an open ball. The center of the inner ball also centers the square estimate. -/
theorem packing_of_diameter (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : 0 ≤ K) (hL : 0 < L) (hL1 : L ≤ 1)
    (hp : p ∈ μ.support) (hin : G.ball p (L / 8) ⊆ S) (hS : DiameterLE G S (K * L))
    (hmeas : ∀ i ∈ F, MeasurableSet (boxes i))
    (hsub : ∀ i ∈ F, boxes i ⊆ S)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → gen i = gen j → Disjoint (boxes i) (boxes j))
    (hsize : ∀ i ∈ F, dyadicSide (gen i) ≤ L)
    (hd : ∀ i ∈ F, DiameterLE G (boxes i) (K * dyadicSide (gen i))) :
    (∑ i ∈ F, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      packingConstant G K * M * L ^ G.dim) ∧
    (∑ i ∈ F, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      (packingConstant G K / (1 / 8 : ℝ) ^ G.dim) * (M / l) * μ.real S) := by
  have hpS := hin (center_mem_ball G p (by positivity : 0 < L / 8))
  have h (t : ℝ) (ht : K < t) := by
    have ht0 := hK.trans_lt ht
    have hout := hS.subset_ball hpS (mul_nonneg hK hL.le)
      (mul_lt_mul_of_pos_right (by linarith : K < 2 * t) hL)
    have hball : ∀ i ∈ F, ∀ x ∈ boxes i ∩ μ.support,
        boxes i ⊆ G.ball x (t * dyadicSide (gen i)) := by
      intro i hi x hx
      have hpos := dyadicSide_pos (gen i)
      exact (hd i hi).subset_ball hx.1 (mul_nonneg hK hpos.le)
        (mul_lt_mul_of_pos_right ht hpos)
    have he := packing hμ hD ht0 le_rfl hL hL1 hp hin hp hout hmeas hsub hdis hsize hball
    rw [← packingConstant_eq G ht0] at he
    exact he
  have hc := packingConstant_continuous G
  constructor
  · exact le_at_endpoint (f := fun t => packingConstant G t * M * L ^ G.dim)
      ((hc.mul continuous_const).mul continuous_const) (fun t ht => (h t ht).1)
  · exact le_at_endpoint
      (f := fun t => (packingConstant G t / (1 / 8 : ℝ) ^ G.dim) * (M / l) * μ.real S)
      (((hc.div_const _).mul continuous_const).mul continuous_const)
      (fun t ht => (h t ht).2)

/-- The full sum over an arbitrary family of dyadic subboxes of a dyadic top.
Only boxes in a common generation need to be disjoint. -/
theorem packing_tsum {top : ℕ} (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : 0 ≤ K) (hp : p ∈ μ.support) (hin : G.ball p (dyadicSide top / 8) ⊆ S)
    (hS : DiameterLE G S (K * dyadicSide top))
    (hmeas : ∀ i, MeasurableSet (boxes i)) (hsub : ∀ i, boxes i ⊆ S)
    (hdis : ∀ i j, i ≠ j → gen i = gen j → Disjoint (boxes i) (boxes j))
    (hgen : ∀ i, top ≤ gen i)
    (hd : ∀ i, DiameterLE G (boxes i) (K * dyadicSide (gen i))) :
    Summable (fun i => boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i)) ∧
    (∑' i, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      packingConstant G K * M * dyadicSide top ^ G.dim) ∧
    (∑' i, boxCostReal G μ (boxes i) (dyadicSide (gen i)) * μ.real (boxes i) ≤
      (packingConstant G K / (1 / 8 : ℝ) ^ G.dim) * (M / l) * μ.real S) := by
  have hL1 : dyadicSide top ≤ 1 := by
    simpa [Packing.dyadicSide] using dyadicSide_antitone (Nat.zero_le top)
  have hf (s : Finset ι) := packing_of_diameter (F := s) hμ hD hK (dyadicSide_pos top)
    hL1 hp hin hS (fun i _ => hmeas i) (fun i _ => hsub i)
    (fun i _ j _ => hdis i j) (fun i _ => dyadicSide_antitone (hgen i)) (fun i _ => hd i)
  have hs : Summable (fun i => boxCostReal G μ (boxes i) (dyadicSide (gen i)) *
      μ.real (boxes i)) :=
    summable_of_sum_le (fun _ => mul_nonneg boxCostReal_nonneg measureReal_nonneg)
      (fun s => (hf s).1)
  exact ⟨hs, hs.tsum_le_of_sum_le (fun s => (hf s).1),
    hs.tsum_le_of_sum_le (fun s => (hf s).2)⟩

/-- The same full sums in the original extended nonnegative reals. In particular
no infinite summand can disappear in passing to real costs or masses. -/
theorem packing_tsum_ennreal {top : ℕ} (hμ : G.Admissible μ l U M) (hD : G.belowDiameter μ 1)
    (hK : 0 ≤ K) (hp : p ∈ μ.support) (hin : G.ball p (dyadicSide top / 8) ⊆ S)
    (hS : DiameterLE G S (K * dyadicSide top))
    (hmeas : ∀ i, MeasurableSet (boxes i)) (hsub : ∀ i, boxes i ⊆ S)
    (hdis : ∀ i j, i ≠ j → gen i = gen j → Disjoint (boxes i) (boxes j))
    (hgen : ∀ i, top ≤ gen i)
    (hd : ∀ i, DiameterLE G (boxes i) (K * dyadicSide (gen i))) :
    (∑' i, boxCost G μ (boxes i) (dyadicSide (gen i)) * μ (boxes i) ≤
      ENNReal.ofReal (packingConstant G K * M * dyadicSide top ^ G.dim)) ∧
    (∑' i, boxCost G μ (boxes i) (dyadicSide (gen i)) * μ (boxes i) ≤
      ENNReal.ofReal ((packingConstant G K / (1 / 8 : ℝ) ^ G.dim) * (M / l)) * μ S) := by
  obtain ⟨hs, hb, hm⟩ := packing_tsum hμ hD hK hp hin hS hmeas hsub hdis hgen hd
  have hL := dyadicSide_pos top
  have hpS := hin (center_mem_ball G p (by positivity : 0 < dyadicSide top / 8))
  have hR : 0 ≤ K * dyadicSide top + 1 := by positivity
  have hout := hS.subset_ball hpS (mul_nonneg hK hL.le) (lt_add_one _)
  have heq : ENNReal.ofReal (∑' i, boxCostReal G μ (boxes i) (dyadicSide (gen i)) *
      μ.real (boxes i)) = ∑' i, boxCost G μ (boxes i) (dyadicSide (gen i)) * μ (boxes i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg boxCostReal_nonneg measureReal_nonneg) hs]
    refine tsum_congr fun i => ?_
    have hi := (hsub i).trans hout
    rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_boxCostReal hμ hR hi,
      ofReal_measureReal (measure_lt_top hμ hR hi).ne]
  rw [← heq]
  refine ⟨ENNReal.ofReal_le_ofReal hb, (ENNReal.ofReal_le_ofReal hm).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal (measure_lt_top hμ hR hout).ne]

end Vertical.BoxCost
