-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Mathlib.Analysis.Real.Pi.Bounds
public import Vertical.Normalize
public import Vertical.Gaussian

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Endpoint

variable {d b : ℕ} {G : Geometry d b} {l U M r : ℝ} {σ : Measure (Point d b)}

lemma dim_nonneg (G : Geometry d b) : 0 ≤ G.dim := by
  unfold Geometry.dim
  exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => zero_le_one.trans (G.ge i))

lemma zoom_ball_subset {p x y z : Point d b} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hx : G.zoom p R x ∈ G.ball z t) (hy : G.zoom p R y ∈ G.ball z t) :
    y ∈ G.ball x (2 * t * R) := by
  constructor
  · have h := (norm_sub_le_norm_sub_add_norm_sub (G.zoom p R y).1 z.1 (G.zoom p R x).1)
    rw [norm_sub_rev z.1] at h
    have h' : ‖(G.zoom p R y).1 - (G.zoom p R x).1‖ < 2 * t := by
      linarith only [h, hx.1, hy.1]
    simp only [Geometry.zoom, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div] at h'
    exact (div_lt_iff₀ hR).mp h'
  · intro i
    have ha := G.ge i
    have ht' : |(G.zoom p R y).2 i - (G.zoom p R x).2 i| < 2 * t ^ G.weight i := by
      have h := abs_sub_le ((G.zoom p R y).2 i) (z.2 i) ((G.zoom p R x).2 i)
      rw [abs_sub_comm (z.2 i)] at h
      linarith only [h, hx.2 i, hy.2 i]
    have hr' := Real.rpow_pos_of_pos hR (G.weight i)
    simp only [Geometry.zoom, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr'] at ht'
    refine ((div_lt_iff₀ hr').mp ht').trans_le ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * t) hR.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    gcongr
    exact Real.self_le_rpow_of_one_le (by norm_num) ha

lemma belowDiameter_mono {μ : Measure (Point d b)} {R t : ℝ}
    (h : G.belowDiameter μ R) (ht : 0 ≤ t) (hle : t ≤ R) :
    G.belowDiameter μ t := by
  obtain ⟨p, hp, q, hq, h⟩ := h
  refine ⟨p, hp, q, hq, ?_⟩
  rcases h with h|⟨i, hi⟩
  · exact Or.inl (hle.trans_lt h)
  · exact Or.inr ⟨i, (Real.rpow_le_rpow ht hle (zero_le_one.trans (G.ge i))).trans_lt hi⟩

set_option maxHeartbeats 600000 in
/-- Growth for the restricted source at every center and radius. -/
theorem ball_upper (h : G.normalized l U M σ) (z : Point d b) {t : ℝ} (ht : 0 < t) :
    σ (G.ball z t) ≤ ENNReal.ofReal (U * (2 * t) ^ G.dim) := by
  have hU := h.params.1.trans_le h.params.2.1
  by_cases ht' : 1 ≤ 2 * t
  · apply (measure_mono (subset_univ _)).trans
    exact h.mass.2.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hU.le
      (Real.one_le_rpow ht' (dim_nonneg G))))
  obtain ⟨μ, p, R, hμ, _, hR, hD, rfl⟩ := h
  have hpos : 0 < 2 * t * R := by positivity
  have hD' := belowDiameter_mono hD hpos.le
    (mul_le_of_le_one_left hR.le (le_of_not_ge ht'))
  have hmeas := (G.ball_isOpen z t).measurableSet
  rw [Geometry.source, smul_apply, smul_eq_mul, Measure.map_apply (G.zoom_measurable p R)
    hmeas, Measure.restrict_apply ((G.zoom_measurable p R) hmeas)]
  let S := G.zoom p R ⁻¹' G.ball z t ∩ G.ball p R
  have hs : μ S ≤ μ (S ∩ μ.support) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact fun hx' => ⟨hx', hx⟩
  have hbound : μ S ≤ ENNReal.ofReal (U * (2 * t * R) ^ G.dim) := by
    apply hs.trans
    rcases (S ∩ μ.support).eq_empty_or_nonempty with he | ⟨x, hx, hxs⟩
    · rw [he, measure_empty]
      exact bot_le
    · refine (measure_mono ?_).trans (hμ.growth x hxs _ hpos hD').2
      exact fun y hy => zoom_ball_subset (G := G) (x := x) (y := y) (z := z) (p := p) hR ht hx.1 hy.1.1
  apply (mul_le_mul_right hbound _).trans
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * t) hR.le, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ U * (2 * t) ^ G.dim), mul_comm (ENNReal.ofReal (R ^ G.dim))⁻¹,
    mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hR G.dim)).ne' ENNReal.ofReal_ne_top, mul_one]

open Gaussian

/-- Half of the squared standardized Euclidean distance. -/
def penalty (G : Geometry d b) (r : ℝ) (z p : Point d b) :=
  ∑ i : Index d b, (coord i p - coord i z) ^ 2 / (2 * variance G.weight r i)

lemma penalty_nonneg (hr : 0 < r) (G : Geometry d b) (z p : Point d b) :
    0 ≤ penalty G r z p :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (mul_nonneg zero_le_two (variance_pos G.weight hr i).le)

lemma kernel_le (hr : 0 < r) (G : Geometry d b) (z p : Point d b) :
    kernel G.weight r z p ≤ r ^ ((G.k : ℝ) - d - G.dim) * Real.exp (-penalty G r z p) := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add, kernel, Real.exp_le_exp]
  simp only [logFactor, Finset.sum_sub_distrib, ← Finset.sum_mul, penalty]
  have hw : (∑ i : Index d b, weight G.weight i) = d + ∑ i, G.weight i := by
    simp [Fintype.sum_sum_type, weight]
  have hc : (∑ _ : Index d b, -Real.log (Real.sqrt (2 * Real.pi))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro _ _
    exact neg_nonpos.mpr (Real.log_nonneg (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
  rw [hw, Geometry.dim]
  linarith

lemma kernel_bound (hr : 0 < r) (G : Geometry d b) (z p : Point d b) :
    kernel G.weight r z p ≤ r ^ ((G.k : ℝ) - d - G.dim) :=
  (kernel_le hr G z p).trans (mul_le_of_le_one_right (Real.rpow_pos_of_pos hr _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (penalty_nonneg hr G z p))))

lemma penalty_outside (hr : 0 < r) {z p : Point d b} {t : ℝ} (ht : 1 ≤ t)
    (hp : p ∉ G.ball z (t * r)) : t ^ 2 / 2 ≤ penalty G r z p := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsplit : penalty G r z p =
      ‖p.1 - z.1‖ ^ 2 / (2 * r ^ 2) +
      ∑ i : Fin b, (p.2 i - z.2 i) ^ 2 / (2 * (r ^ G.weight i) ^ 2) := by
    simp only [penalty, Fintype.sum_sum_type, coord, variance_spatial, variance_vertical,
      EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm 2 (G.weight i), Real.rpow_mul hr.le, Real.rpow_two]
  rw [hsplit]
  change ¬ (‖p.1 - z.1‖ < t * r ∧ ∀ i, |p.2 i - z.2 i| < (t * r) ^ G.weight i) at hp
  by_cases hs : ‖p.1 - z.1‖ < t * r
  · have hv : ¬ ∀ i, |p.2 i - z.2 i| < (t * r) ^ G.weight i := fun h => hp ⟨hs, h⟩
    push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [Real.mul_rpow ht0 hr.le] at hi
    have hu := (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le ht (G.ge i))
      (Real.rpow_pos_of_pos hr _).le).trans hi
    refine le_add_of_nonneg_of_le (by positivity) ?_
    apply le_trans _ (Finset.single_le_sum (f := fun j =>
      (p.2 j - z.2 j) ^ 2 / (2 * (r ^ G.weight j) ^ 2)) (fun j _ => by positivity)
      (Finset.mem_univ i))
    have hsq := pow_le_pow_left₀ (by positivity) hu 2
    rw [sq_abs, mul_pow] at hsq
    rw [le_div_iff₀ (by positivity)]
    linarith
  · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun j _ => by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) (le_of_not_gt hs) 2
    rw [mul_pow] at hsq
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Choose the first open ball of integer radius (in units of r) containing p. -/
lemma exists_shell (hr : 0 < r) (G : Geometry d b) (z p : Point d b) :
    ∃ n : ℕ, p ∈ G.ball z (((n : ℝ) + 1) * r) ∧
      (n : ℝ) ^ 2 / 2 ≤ penalty G r z p := by
  classical
  have hex : ∃ n : ℕ, p ∈ G.ball z (((n : ℝ) + 1) * r) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max ‖p.1 - z.1‖ ‖p.2 - z.2‖) / r)
    have hm := (div_lt_iff₀ hr).mp hn
    have h : max 1 (max ‖p.1 - z.1‖ ‖p.2 - z.2‖) < (n + 1 : ℝ) * r := by
      linarith
    rw [max_lt_iff, max_lt_iff] at h
    refine ⟨n, h.2.1, fun i => ?_⟩
    have hi := (pi_norm_lt_iff (by positivity : 0 < ((n : ℝ) + 1) * r)).mp h.2.2 i
    rw [Pi.sub_apply, Real.norm_eq_abs] at hi
    exact hi.trans_le (Real.self_le_rpow_of_one_le h.1.le (G.ge i))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simpa using penalty_nonneg hr G z p
  | succ n =>
    apply penalty_outside hr (by norm_cast; omega)
    simpa only [Nat.cast_succ] using Nat.find_min hex (m := n) (by omega)

lemma shell_decay {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    Real.exp (-(x ^ 2 / 2)) * (x + 1) ^ s ≤
      Real.exp ((s + 1) ^ 2 / 2) * Real.exp (-x) := by
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log (x + 1) ≤ x := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < x + 1)
  nlinarith [sq_nonneg (x - (s + 1))]

/-- A geometric constant for comparison with the unweighted convolution. -/
def comparison (G : Geometry d b) : ℝ :=
  (2 : ℝ) ^ G.dim * Real.exp ((G.dim + 1) ^ 2 / 2) *
    ∑' n : ℕ, Real.exp (-(n : ℝ))

lemma one_le_comparison (G : Geometry d b) : 1 ≤ comparison G := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (dim_nonneg _))
      (Real.one_le_exp_iff.mpr (by positivity))
  · simpa using Real.summable_exp_neg_nat.le_tsum 0 (fun n _ => (Real.exp_pos _).le)

lemma shell_bound (hr : 0 < r) (G : Geometry d b) (hU : 0 < U) (n : ℕ) :
    r ^ ((G.k : ℝ) - d - G.dim) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
      (U * (2 * (((n : ℝ) + 1) * r)) ^ G.dim) ≤
    ((2 : ℝ) ^ G.dim * Real.exp ((G.dim + 1) ^ 2 / 2) * (U * r ^ ((G.k : ℝ) - d))) *
      Real.exp (-(n : ℝ)) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ (n : ℝ) + 1) hr.le,
    Real.rpow_sub hr]
  have h := shell_decay (dim_nonneg G) (Nat.cast_nonneg n)
  have he := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (2 : ℝ) ^ G.dim * U * r ^ ((G.k : ℝ) - d) by positivity)
  have hp := Real.rpow_pos_of_pos hr G.dim
  calc
    _ = (2 : ℝ) ^ G.dim * U * r ^ ((G.k : ℝ) - d) *
        (Real.exp (-((n : ℝ) ^ 2 / 2)) * ((n : ℝ) + 1) ^ G.dim) := by field_simp
    _ ≤ _ := by convert he using 1; ring

/-- Gaussian comparison by summing over concentric shells. The bound also
holds at scales above one, since the source has been restricted. -/
theorem density_upper (h : G.normalized l U M σ) (hr : 0 < r) (z : Point d b) :
    Gaussian.density G.weight σ r z ≤ comparison G * U * r ^ ((G.k : ℝ) - d) := by
  have hU := h.params.1.trans_le h.params.2.1
  have hc := zero_lt_one.trans_le (one_le_comparison G)
  let B := fun n : ℕ => G.ball z (((n : ℝ) + 1) * r)
  let H := fun n : ℕ => r ^ ((G.k : ℝ) - d - G.dim) * Real.exp (-((n : ℝ) ^ 2 / 2))
  let A := (2 : ℝ) ^ G.dim * Real.exp ((G.dim + 1) ^ 2 / 2) * (U * r ^ ((G.k : ℝ) - d))
  let D := fun n : ℕ => (B n).indicator (fun _ => ENNReal.ofReal (H n))
  have hm : ∀ n, MeasurableSet (B n) := fun n => (G.ball_isOpen _ _).measurableSet
  have hD : ∀ n, AEMeasurable (D n) σ := fun n =>
    (measurable_const.indicator (hm n)).aemeasurable
  have hp (p : Point d b) : ENNReal.ofReal (kernel G.weight r z p) ≤ ∑' n, D n p := by
    obtain ⟨n, hn, hn'⟩ := exists_shell hr G z p
    refine le_trans ?_ (le_tsum (fun n => D n p) n)
    dsimp only [D]
    rw [indicator_of_mem (show p ∈ B n from hn)]
    apply ENNReal.ofReal_le_ofReal
    exact (kernel_le hr G z p).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hn')) (Real.rpow_pos_of_pos hr _).le)
  have hI (n : ℕ) : (∫⁻ p, D n p ∂σ) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    have hn : 0 ≤ H n := by unfold H; positivity
    dsimp only [D]
    rw [lintegral_indicator (hm n), lintegral_const,
      Measure.restrict_apply_univ]
    apply (mul_le_mul_right (ball_upper h z (by positivity : 0 < ((n : ℝ) + 1) * r)) _).trans
    rw [← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (by unfold A; positivity : 0 ≤ A)]
    exact ENNReal.ofReal_le_ofReal (shell_bound hr G hU n)
  rw [density_eq_integral, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun p => (kernel_pos G.weight r z p).le)
    (continuous_kernel G.weight r z).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (lintegral_mono hp).trans
  rw [lintegral_tsum hD]
  apply (tsum_le_tsum (f := fun n => ∫⁻ p, D n p ∂σ)
    (g := fun n => ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(n : ℝ)))) hI).trans
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => (Real.exp_pos _).le) Real.summable_exp_neg_nat,
    ← ENNReal.ofReal_mul (by unfold A; positivity : 0 ≤ A)]
  apply ENNReal.ofReal_le_ofReal
  unfold A comparison
  exact le_of_eq (by ring)

section GaussianMass

private def normal (a t x : ℝ) :=
  Real.exp (-((a - x) ^ 2 / (2 * t ^ 2))) / (Real.sqrt (2 * Real.pi) * t)

private lemma normal_mass (a t : ℝ) (ht : 0 < t) :
    (∫ x, normal a t x) = 1 := by
  have he : normal a t = fun x =>
      Real.exp (-(1 / (2 * t ^ 2)) * (a - x) ^ 2) / (Real.sqrt (2 * Real.pi) * t) := by
    ext x
    unfold normal
    congr 2
    ring
  rw [he, integral_div, integral_sub_left_eq_self
    (fun x : ℝ => Real.exp (-(1 / (2 * t ^ 2)) * x ^ 2)) volume a, integral_gaussian,
    show Real.pi / (1 / (2 * t ^ 2)) = 2 * Real.pi * t ^ 2 by rw [one_div, div_inv_eq_mul]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, div_self (by positivity)]

private lemma normal_prod_mass {n : ℕ} (a t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    (∫ x : Fin n → ℝ, ∏ i, normal (a i) (t i) (x i)) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
    (fun i => normal (a i) (t i))]
  exact Finset.prod_eq_one (fun i _ => normal_mass _ _ (ht i))

/-- Normalization in the observation variable, for the actual product volume. -/
theorem kernel_mass (α : Fin b → ℝ) (hr : 0 < r) (p : Point d b) :
    (∫ z, kernel α r z p) = 1 := by
  let f := fun x : Fin d → ℝ => ∏ j, normal (p.1 j) r (x j)
  let g := fun y : Fin b → ℝ => ∏ i, normal (p.2 i) (r ^ α i) (y i)
  have hf : (∫ x : Space d, f x.ofLp) = 1 :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp' f).trans
      (normal_prod_mass p.1.ofLp (fun _ => r) (fun _ => hr))
  have hg : (∫ y, g y) = 1 := normal_prod_mass p.2 _ (fun _ => Real.rpow_pos_of_pos hr _)
  have he (z : Point d b) : kernel α r z p = f z.1.ofLp * g z.2 := by
    rw [kernel_eq_prod α z p hr, Fintype.prod_sum_type]
    simp only [coord, variance_spatial, variance_vertical, weight, Real.rpow_one, f, g, normal]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm 2 (α i), Real.rpow_mul hr.le, Real.rpow_two]
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : Space d => f x.ofLp) g, hf, hg, one_mul]

lemma kernel_integrable (α : Fin b → ℝ) (hr : 0 < r) (p : Point d b) :
    Integrable (fun z => kernel α r z p) volume := by
  by_contra hn
  exact one_ne_zero ((kernel_mass α hr p).symm.trans (integral_undef hn))

end GaussianMass

section Convolution

variable {g : Point d b → ℝ} {K : ℝ}

/-- A signed input weight against the restricted source. -/
def smooth (G : Geometry d b) (σ : Measure (Point d b)) (r : ℝ)
    (g : Point d b → ℝ) (z : Point d b) :=
  ∫ p, g p * kernel G.weight r z p ∂σ

lemma smooth_one (G : Geometry d b) (σ : Measure (Point d b)) (r : ℝ) :
    smooth G σ r (fun _ => 1) = Gaussian.density G.weight σ r := by
  ext z
  simp only [smooth, one_mul, density_eq_integral]

lemma reweighted_density (G : Geometry d b) (r : ℝ) (hg : Reweight σ g K) :
    Gaussian.density G.weight (σ.withDensity (fun p => ENNReal.ofReal (g p))) r =
      smooth G σ r g := by
  ext z
  rw [density_eq_integral, integral_withDensity_eq_integral_toReal_smul
    hg.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg.nonneg _), smul_eq_mul, smooth]

lemma smooth_input (G : Geometry d b) (hr : 0 < r) (hg : Integrable g σ) (z : Point d b) :
    Integrable (fun p => g p * kernel G.weight r z p) σ := by
  apply hg.mul_bdd (c := r ^ ((G.k : ℝ) - d - G.dim))
    (continuous_kernel G.weight r z).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _ _ _)]
  exact kernel_bound hr G z p

lemma smooth_pos (G : Geometry d b) (hr : 0 < r) (hg : Integrable g σ) (hn : 0 ≤ g)
    (hm : 0 < ∫ p, g p ∂σ) (z : Point d b) : 0 < smooth G σ r g z := by
  rw [smooth, integral_pos_iff_support_of_nonneg (fun p => mul_nonneg (hn p)
    (kernel_pos _ _ _ _).le) (smooth_input G hr hg z)]
  refine lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg hn hg).mp hm) (measure_mono ?_)
  exact fun p hp => mul_ne_zero hp (kernel_pos _ _ _ _).ne'

lemma source_density_pos (h : G.normalized l U M σ) (hr : 0 < r) (z : Point d b) :
    0 < Gaussian.density G.weight σ r z := by
  have := h.finite
  rw [← smooth_one]
  refine smooth_pos G hr (integrable_const _) (fun _ => zero_le_one) ?_ z
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr h.params.1).trans_le h.mass.1).ne'
    (measure_ne_top _ _)

/-- Fubini for signed integrable weights, including the entropy weight. -/
lemma smooth_integral [IsFiniteMeasure σ] (G : Geometry d b) (hr : 0 < r)
    (hg : Integrable g σ) (hm : Measurable g) :
    Integrable (smooth G σ r g) volume ∧
      (∫ z, smooth G σ r g z) = ∫ p, g p ∂σ := by
  let f := fun (p z : Point d b) => g p * kernel G.weight r z p
  have hc : Continuous (fun x : Point d b × Point d b => kernel G.weight r x.2 x.1) := by
    unfold kernel logFactor
    fun_prop
  have hf : Integrable (Function.uncurry f) (σ.prod volume) := by
    apply (integrable_prod_iff ((hm.comp measurable_fst).mul hc.measurable).aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun p => (kernel_integrable G.weight hr p).const_mul (g p)
    · apply hg.norm.congr
      filter_upwards with p
      change ‖g p‖ = ∫ z, ‖g p * kernel G.weight r z p‖
      simp_rw [norm_mul, Real.norm_eq_abs (kernel _ _ _ _), abs_of_pos (kernel_pos _ _ _ _)]
      rw [integral_const_mul, kernel_mass _ hr, mul_one]
  refine ⟨hf.integral_prod_right, ?_⟩
  change (∫ z, ∫ p, f p z ∂σ) = _
  rw [← integral_integral_swap hf]
  simp only [f, integral_const_mul, kernel_mass G.weight hr, mul_one]

end Convolution

end Vertical.Endpoint
