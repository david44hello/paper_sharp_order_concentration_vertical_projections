-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.EndpointGrowth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Endpoint

variable {d b : ℕ} {G : Geometry d b} {l U M r : ℝ} {σ : Measure (Point d b)}

open Gaussian
variable {g : Point d b → ℝ} {K : ℝ}

/-- The tangent-line inequality for x log x, with the zero case included. -/
lemma entropy_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * Real.log a + x - a ≤ x * Real.log x := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simpa using ha.le
  have h := Real.log_le_sub_one_of_pos (div_pos ha hx)
  rw [Real.log_div ha.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul (_ / _) 1, div_mul_cancel₀ _ hx.ne'] at h'
  linarith

lemma weighted_log (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log (K * x) = x * Real.log x + x * Real.log K := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx]
  rw [Real.log_mul hK.ne' hx.ne']
  ring

lemma integrable_log_weight (hK : 0 < K) (hg : Reweight σ g K) :
    Integrable (fun p => g p * Real.log (g p)) σ := by
  apply (hg.finite.sub (hg.integrable.mul_const (Real.log K))).congr
  filter_upwards with p
  simp only [Pi.sub_apply, weighted_log hK (hg.nonneg p), add_sub_cancel_right]

lemma cost_eq (hK : 0 < K) (hg : Reweight σ g K) :
    cost σ g K = 1 + (∫ p, g p * Real.log (g p) ∂σ) + Real.log K := by
  unfold cost
  simp_rw [weighted_log hK (hg.nonneg _)]
  rw [integral_add (integrable_log_weight hK hg) (hg.integrable.mul_const _),
    integral_mul_const, hg.mass, one_mul, add_assoc]

/-- Jensen for the probability obtained by normalizing the kernel at z. -/
lemma jensen_pointwise (h : G.normalized l U M σ) (hr : 0 < r)
    (hK : 0 < K) (hg : Reweight σ g K) (z : Point d b) :
    smooth G σ r g z * Real.log (smooth G σ r g z / Gaussian.density G.weight σ r z) ≤
      smooth G σ r (fun p => g p * Real.log (g p)) z := by
  have := h.finite
  let a := smooth G σ r g z / Gaussian.density G.weight σ r z
  have hf := smooth_pos G hr hg.integrable hg.nonneg (by rw [hg.mass]; exact one_pos) z
  have hF := source_density_pos h hr z
  have ha := div_pos hf hF
  have ih := smooth_input G hr hg.integrable z
  have ik : Integrable (kernel G.weight r z) σ := by
    simpa using smooth_input G hr (integrable_const (1 : ℝ) (μ := σ)) z
  have hle := integral_mono (((ih.mul_const (Real.log a)).add ih).sub (ik.const_mul a))
    (smooth_input G hr (integrable_log_weight hK hg) z) (by
      intro p
      simp only [Pi.sub_apply, Pi.add_apply]
      convert mul_le_mul_of_nonneg_right (entropy_tangent (hg.nonneg p) ha)
        (kernel_pos G.weight r z p).le using 1
      ring)
  rw [integral_sub' ((ih.mul_const (Real.log a)).add ih) (ik.const_mul a),
    integral_add' (ih.mul_const (Real.log a)) ih, integral_mul_const, integral_const_mul,
    ← density_eq_integral] at hle
  have he : a * Gaussian.density G.weight σ r z = smooth G σ r g z :=
    div_mul_cancel₀ _ hF.ne'
  rw [he] at hle
  change smooth G σ r g z * Real.log a + smooth G σ r g z - smooth G σ r g z ≤ _ at hle
  rw [add_sub_cancel_right] at hle
  exact hle

/-- Relative entropy contraction, with integrability of the relative
entropy density. This step only needs the probability and kernel bounds. -/
theorem jensen (h : G.normalized l U M σ) (hr : 0 < r)
    (hK : 0 < K) (hg : Reweight σ g K) :
    let f := Gaussian.density G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r
    let F := Gaussian.density G.weight σ r
    Integrable (fun z => f z * Real.log (f z / F z)) volume ∧
      (∫ z, f z * Real.log (f z / F z)) ≤ ∫ p, g p * Real.log (g p) ∂σ := by
  have := h.finite
  dsimp only
  rw [reweighted_density G r hg]
  have hf := (smooth_integral G hr hg.integrable hg.measurable).1
  have hF := (smooth_integral G hr (integrable_const (1 : ℝ) (μ := σ)) measurable_const).1
  rw [smooth_one] at hF
  have hj := smooth_integral G hr (integrable_log_weight hK hg)
    (hg.measurable.mul hg.measurable.log)
  have hle := jensen_pointwise h hr hK hg
  have hi : Integrable (fun z => smooth G σ r g z *
      Real.log (smooth G σ r g z / Gaussian.density G.weight σ r z)) volume := by
    refine integrable_of_le_of_le (hf.aemeasurable.mul
      (hf.aemeasurable.div hF.aemeasurable).log).aestronglyMeasurable ?_
      (Eventually.of_forall hle) (hf.sub hF) hj.1
    filter_upwards with z
    have hp := smooth_pos G hr hg.integrable hg.nonneg (by rw [hg.mass]; exact one_pos) z
    have hq := source_density_pos h hr z
    simp only [Pi.sub_apply, Real.log_div hp.ne' hq.ne']
    linarith only [entropy_tangent hp.le hq]
  exact ⟨hi, (integral_mono hi hj.1 hle).trans_eq hj.2⟩

theorem one_le_cost (h : G.normalized l U M σ) (hK : U ≤ K) (hg : Reweight σ g K) :
    1 ≤ cost σ g K := by
  have := h.finite
  have hp := (h.params.1.trans_le h.params.2.1).trans_le hK
  have hm : σ.real univ ≤ K :=
    (ENNReal.toReal_le_of_le_ofReal (h.params.1.le.trans h.params.2.1) h.mass.2).trans hK
  have he := integral_mono (hg.integrable.sub' (integrable_const K⁻¹)) hg.finite (by
    intro p
    dsimp only
    rw [weighted_log hp (hg.nonneg p)]
    have ht := entropy_tangent (hg.nonneg p) (inv_pos.mpr hp)
    rw [Real.log_inv] at ht
    linarith)
  rw [integral_sub hg.integrable (integrable_const _), hg.mass, integral_const,
    smul_eq_mul, ← div_eq_mul_inv] at he
  exact le_add_of_nonneg_right ((sub_nonneg.mpr ((div_le_one hp).mpr hm)).trans he)

section EntropyIntegrability

/-- The original restriction is carried into the unit ball by the zoom. -/
lemma source_unit (h : G.normalized l U M σ) : UnitSupported σ := by
  obtain ⟨μ, p, R, _, _, hR, _, rfl⟩ := h
  have hmem : ∀ᵐ x ∂G.source μ p R, x ∈ G.ball 0 1 := by
    unfold Geometry.source
    apply Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le
    apply (ae_map_iff (G.zoom_measurable p R).aemeasurable
      (G.ball_isOpen 0 1).measurableSet).mpr
    filter_upwards [ae_restrict_mem (G.ball_isOpen p R).measurableSet] with x hx
    constructor
    · simp only [Geometry.zoom, Prod.fst_zero, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
      exact (div_lt_one hR).mpr hx.1
    · intro i
      simp only [Geometry.zoom, Prod.snd_zero, Pi.zero_apply, sub_zero, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hR _), Real.one_rpow]
      exact (div_lt_one (Real.rpow_pos_of_pos hR _)).mpr (hx.2 i)
  filter_upwards [hmem] with x hx
  simp only [Geometry.ball, mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero,
    Real.one_rpow] at hx
  exact ⟨hx.1.le, fun i => (hx.2 i).le⟩

private lemma coord_unit {p : Point d b} (hp : ‖p.1‖ ≤ 1 ∧ ∀ i, |p.2 i| ≤ 1)
    (i : Index d b) : |coord i p| ≤ 1 := by
  cases i with
  | inl j => simpa [coord] using (PiLp.norm_apply_le p.1 j).trans hp.1
  | inr j => exact hp.2 j

private lemma tail_quad {x y u v : ℝ} (hx : |x| ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : 4 ≤ v) :
    y ^ 2 / (2 * v) ≤ 1 + (x - y) ^ 2 / (2 * u) / 2 := by
  have h1 : y ^ 2 / (2 * v) ≤ y ^ 2 / 8 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have h2 : (x - y) ^ 2 / 2 ≤ (x - y) ^ 2 / (2 * u) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have h3 : x ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  nlinarith [sq_nonneg (2 * x - y)]

/-- A centered Gaussian of scale two dominates the square root of the
kernel for all inputs in the unit ball. -/
lemma kernel_tail (G : Geometry d b) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ z p : Point d b, (‖p.1‖ ≤ 1 ∧ ∀ i, |p.2 i| ≤ 1) →
      kernel G.weight r z p ≤ (A * kernel G.weight 2 z 0) ^ 2 := by
  let c := fun (t : ℝ) (i : Index d b) =>
    -Real.log (Real.sqrt (2 * Real.pi)) - weight G.weight i * Real.log t
  refine ⟨Real.exp (∑ i, (1 + c r i / 2 - c 2 i)), Real.exp_pos _, ?_⟩
  intro z p hp
  unfold kernel
  rw [← Real.exp_add, sq, ← Real.exp_add, Real.exp_le_exp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hw : 1 ≤ weight G.weight i := by
    cases i with
    | inl j => exact le_rfl
    | inr j => exact G.ge j
  have hv : 4 ≤ variance G.weight 2 i := by
    calc
      (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have he := tail_quad (coord_unit hp i) (y := coord i z) (variance_pos G.weight hr i)
    (Real.rpow_le_one hr.le hr' (by linarith)) hv
  have hzero : coord i 0 = 0 := by cases i <;> simp [coord]
  simp only [logFactor, hzero, zero_sub, neg_sq, c]
  linarith only [he]

lemma smooth_le_const (G : Geometry d b) (hr : 0 < r) (hg : Reweight σ g K)
    (z : Point d b) {a : ℝ} (ha : ∀ᵐ p ∂σ, kernel G.weight r z p ≤ a) :
    smooth G σ r g z ≤ a := by
  have h := integral_mono_ae (smooth_input G hr hg.integrable z)
    (hg.integrable.mul_const a) (by
      filter_upwards [ha] with p hp
      exact mul_le_mul_of_nonneg_left hp (hg.nonneg p))
  rw [integral_mul_const, hg.mass, one_mul] at h
  exact h

lemma log_lower {x : ℝ} (hx : 0 < x) : -2 * Real.sqrt x ≤ x * Real.log x := by
  have h := entropy_tangent hx.le (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- Absolute integrability of the convolved entropy at the lower endpoint.
The positive part uses bounded height and the negative part a Gaussian tail. -/
theorem entropy_integrable (h : G.normalized l U M σ) (hr : 0 < r) (hr' : r ≤ 1)
    (hg : Reweight σ g K) :
    Integrable (entropyDensity G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r)
      volume := by
  have := h.finite
  have hf := (smooth_integral G hr hg.integrable hg.measurable).1
  have hp := smooth_pos G hr hg.integrable hg.nonneg (by rw [hg.mass]; exact one_pos)
  obtain ⟨A, hA, htail⟩ := kernel_tail G hr hr'
  unfold entropyDensity
  rw [reweighted_density G r hg]
  refine integrable_of_le_of_le (hf.aemeasurable.mul hf.aemeasurable.log).aestronglyMeasurable
    ?_ ?_ (((kernel_integrable G.weight (by norm_num : (0 : ℝ) < 2) (0 : Point d b)).const_mul
      A).const_mul (-2)) (hf.mul_const (Real.log (r ^ ((G.k : ℝ) - d - G.dim))))
  · filter_upwards with z
    apply le_trans _ (log_lower (hp z))
    apply mul_le_mul_of_nonpos_left _ (by norm_num)
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hA.le (kernel_pos _ _ _ _).le, smooth_le_const G hr hg z ?_⟩
    filter_upwards [source_unit h] with p hq
    exact htail z p hq
  · filter_upwards with z
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hp z) (smooth_le_const G hr hg z
      (Eventually.of_forall (kernel_bound hr G z)))) (hp z).le

end EntropyIntegrability

lemma density_integral (h : G.normalized l U M σ) (hr : 0 < r) (hg : Reweight σ g K) :
    let f := Gaussian.density G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r
    Integrable f volume ∧ (∫ z, f z) = 1 := by
  have := h.finite
  dsimp only
  rw [reweighted_density G r hg]
  have hf := smooth_integral G hr hg.integrable hg.measurable
  exact ⟨hf.1, hf.2.trans hg.mass⟩

/-- The endpoint with the exact change of normalization of the entropy cost. -/
theorem entropy_lower_exact (h : G.normalized l U M σ) (hr : 0 < r) (hr' : r ≤ 1)
    (hK : 0 < K) (hg : Reweight σ g K) :
    ((d : ℝ) - G.k) * Real.log r + 1 - cost σ g K + Real.log (K / (comparison G * U)) ≤
      -(∫ z, entropyDensity G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r z) := by
  let f := Gaussian.density G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r
  let F := Gaussian.density G.weight σ r
  let B := comparison G * U * r ^ ((G.k : ℝ) - d)
  have hU := h.params.1.trans_le h.params.2.1
  have hC := zero_lt_one.trans_le (one_le_comparison G)
  have hf : ∀ z, 0 < f z := by
    unfold f
    rw [reweighted_density G r hg]
    exact smooth_pos G hr hg.integrable hg.nonneg (by rw [hg.mass]; exact one_pos)
  have hj := jensen h hr hK hg
  have hi := density_integral h hr hg
  have he := integral_mono (entropy_integrable h hr hr' hg)
    (hj.1.add (hi.1.mul_const (Real.log B))) (by
      intro z
      change f z * Real.log (f z) ≤ f z * Real.log (f z / F z) + f z * Real.log B
      have hF : 0 < F z := source_density_pos h hr z
      rw [Real.log_div (hf z).ne' hF.ne', ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hf z).le
      have hlog : Real.log (F z) ≤ Real.log B := Real.log_le_log hF (density_upper h hr z)
      linarith only [hlog])
  rw [integral_add' hj.1 (hi.1.mul_const _), integral_mul_const, hi.2, one_mul] at he
  unfold B at he
  have hCU : 0 < comparison G * U := mul_pos hC hU
  rw [Real.log_mul hCU.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at he
  rw [cost_eq hK hg, Real.log_div hK.ne' hCU.ne']
  linarith only [he, hj.2]

/-- For the choice of cost constant at least the comparison constant the
coefficient of the entropy cost can be one. -/
theorem entropy_lower_of_comparison (h : G.normalized l U M σ) (hr : 0 < r) (hr' : r ≤ 1)
    (hK : comparison G ≤ K) (hg : Reweight σ g (K * U)) :
    ((d : ℝ) - G.k) * Real.log r + 1 - cost σ g (K * U) ≤
      -(∫ z, entropyDensity G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r z) := by
  have hU := h.params.1.trans_le h.params.2.1
  have hp := zero_lt_one.trans_le (one_le_comparison G)
  apply le_trans _ (entropy_lower_exact h hr hr' (mul_pos (hp.trans_le hK) hU) hg)
  exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (mul_pos hp hU)).mpr
    (mul_le_mul_of_nonneg_right hK hU.le)))

/-- The lower differential entropy endpoint for any geometric multiplier K ≥ 1. -/
theorem entropy_lower (h : G.normalized l U M σ) (hr : 0 < r) (hr' : r ≤ 1)
    (hK : 1 ≤ K) (hg : Reweight σ g (K * U)) :
    ((d : ℝ) - G.k) * Real.log r - (1 + Real.log (comparison G)) * cost σ g (K * U) ≤
      -(∫ z, entropyDensity G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r z) := by
  have hU := h.params.1.trans_le h.params.2.1
  have hp := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le (one_le_comparison G)
  have hcost := one_le_cost h (le_mul_of_one_le_left hU.le hK) hg
  apply le_trans _ (entropy_lower_exact h hr hr' (mul_pos hp hU) hg)
  rw [Real.log_div (mul_pos hp hU).ne' (mul_pos hc hU).ne', Real.log_mul hp.ne' hU.ne',
    Real.log_mul hc.ne' hU.ne']
  have hlog := Real.log_nonneg (one_le_comparison G)
  linarith only [Real.log_nonneg hK, mul_le_mul_of_nonneg_left hcost hlog]

end Vertical.Endpoint
