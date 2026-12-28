-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace Vertical.Gaussian

/-!
# Gaussian convolutions for the anisotropic observation model

Spatial and vertical coordinates share an index type, with spatial weights
equal to one. All scale equations hold for positive scales and arbitrary
real vertical weights. The spatial identities also hold for the total
extensions of the formulas used by Lean.

* `kernel_eq_prod` gives the Gaussian product formula. `kernel_heat` uses
  the coordinate derivatives of this kernel, with `heat_eq` separating the
  spatial and vertical sums.
* `UnitSupported.hasDerivAt_integral` supplies local domination on the input
  side. `moment_heat` applies to every continuous scalar test function.
* `hasFDerivAt_posteriorMean` identifies the spatial Jacobian. The individual
  derivatives are in `partialD_mean` and `partialD_mean_vertical`.
* `verticalDensity_heat` specializes the argument to the projected observation.
* `entropyDensity_heat` and `density_mul_mean_sq_heat` retain all pointwise
  heat terms, before integration over observation space.
-/

abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev T (b : ℕ) := Fin b → ℝ
abbrev P (d b : ℕ) := X d × T b
abbrev Index (d b : ℕ) := Fin d ⊕ Fin b

section Kernel

variable {d b : ℕ} (α : Fin b → ℝ) (r : ℝ) (z p : P d b)

def coord : Index d b → P d b → ℝ
  | .inl j => fun q => q.1 j
  | .inr i => fun q => q.2 i

def axis : Index d b → P d b
  | .inl j => (EuclideanSpace.single j 1, 0)
  | .inr i => (0, Pi.single i 1)

def weight : Index d b → ℝ
  | .inl _ => 1
  | .inr i => α i

def variance (k : Index d b) : ℝ := r ^ (2 * weight α k)

@[simp] theorem variance_spatial (j : Fin d) :
    variance α r (.inl j) = r ^ 2 := by
  simp [variance, weight]

@[simp] theorem variance_vertical (i : Fin b) :
    variance (d := d) α r (.inr i) = r ^ (2 * α i) := rfl

variable {r} in
theorem variance_pos (hr : 0 < r) (k : Index d b) :
    0 < variance α r k := Real.rpow_pos_of_pos hr _

@[fun_prop] theorem continuous_coord (k : Index d b) : Continuous (coord k) := by
  cases k <;> unfold coord <;> fun_prop

@[fun_prop] theorem differentiable_coord (k : Index d b) :
    Differentiable ℝ (coord k) := by
  cases k <;> unfold coord <;> fun_prop

theorem coord_shift (k l : Index d b) (s : ℝ) :
    coord k (z + s • axis l) = coord k z + s * (if k = l then 1 else 0) := by
  cases k <;> cases l <;>
    simp [coord, axis, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]

/-- One log-density contribution for variance `r^(2 * weight α k)`. -/
def logFactor (k : Index d b) : ℝ :=
  -Real.log (Real.sqrt (2 * Real.pi)) - weight α k * Real.log r -
    (coord k p - coord k z) ^ 2 / (2 * variance α r k)

/-- Density of the Gaussian noise at the displacement `z - p`. -/
def kernel : ℝ := Real.exp (∑ k, logFactor α r z p k)

theorem kernel_pos : 0 < kernel α r z p := Real.exp_pos _

variable {r} in
theorem kernel_eq_prod (hr : 0 < r) :
    kernel α r z p = ∏ k : Index d b,
      Real.exp (-((coord k p - coord k z) ^ 2 / (2 * variance α r k))) /
        (Real.sqrt (2 * Real.pi) * r ^ weight α k) := by
  unfold kernel
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  unfold logFactor
  rw [Real.rpow_def_of_pos hr, mul_comm (Real.log r), ← Real.exp_log
    (show 0 < Real.sqrt (2 * Real.pi) by positivity), ← Real.exp_add, ← Real.exp_sub,
    Real.log_exp]
  congr 1
  ring

/-- First partial and diagonal second partial of the kernel in observation space. -/
def kernelFirst (k : Index d b) : ℝ :=
  kernel α r z p * ((coord k p - coord k z) / variance α r k)

def kernelSecond (k : Index d b) : ℝ :=
  kernel α r z p * ((coord k p - coord k z) ^ 2 / variance α r k - 1) /
    variance α r k

/-- Ordinary scale derivative, before multiplying by the scale. -/
def kernelScale : ℝ :=
  kernel α r z p * ∑ k : Index d b, weight α k / r *
    ((coord k p - coord k z) ^ 2 / variance α r k - 1)

variable {r} in
theorem hasDerivAt_logFactor_scale (hr : 0 < r) (k : Index d b) :
    HasDerivAt (fun s => logFactor α s z p k)
      (weight α k / r * ((coord k p - coord k z) ^ 2 / variance α r k - 1)) r := by
  have hv : HasDerivAt (fun s => variance α s k)
      (2 * weight α k * (variance α r k / r)) r := by
    unfold variance
    rw [← Real.rpow_sub_one hr.ne']
    exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hn := (variance_pos α hr k).ne'
  unfold logFactor
  refine ((((Real.hasDerivAt_log hr.ne').const_mul (weight α k)).const_sub _).sub
    ((hasDerivAt_const _ _).div (hv.const_mul 2) (mul_ne_zero two_ne_zero hn))).congr_deriv ?_
  field_simp
  ring

variable {r} in
theorem hasDerivAt_kernel_scale (hr : 0 < r) :
    HasDerivAt (fun s => kernel α s z p) (kernelScale α r z p) r := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    hasDerivAt_logFactor_scale α z p hr k)).exp

theorem hasDerivAt_logFactor_line (k l : Index d b) (s : ℝ) :
    HasDerivAt (fun t : ℝ => logFactor α r (z + t • axis l) p k)
      (if k = l then (coord k p - coord k (z + s • axis l)) / variance α r k else 0) s := by
  unfold logFactor
  simp only [coord_shift]
  have hc := (((hasDerivAt_id' s).mul_const (if k = l then (1 : ℝ) else 0)).const_add
    (coord k z)).const_sub (coord k p)
  refine (((hc.fun_pow 2).div_const (2 * variance α r k)).const_sub _).congr_deriv ?_
  split <;> norm_num
  ring

theorem hasDerivAt_kernel_line (k : Index d b) (s : ℝ) :
    HasDerivAt (fun t : ℝ => kernel α r (z + t • axis k) p)
      (kernelFirst α r (z + s • axis k) p k) s := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    hasDerivAt_logFactor_line α r z p l k s)).exp
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, kernelFirst, kernel] using h

theorem hasDerivAt_kernelFirst_line (k : Index d b) (s : ℝ) :
    HasDerivAt (fun t : ℝ => kernelFirst α r (z + t • axis k) p k)
      (kernelSecond α r (z + s • axis k) p k) s := by
  have hc : HasDerivAt (fun t : ℝ => coord k (z + t • axis k)) 1 s := by
    simpa [coord_shift] using (hasDerivAt_id' s).const_add (coord k z)
  refine ((hasDerivAt_kernel_line α r z p k s).mul
    ((hc.const_sub (coord k p)).div_const (variance α r k))).congr_deriv ?_
  unfold kernelFirst kernelSecond
  ring

/-- The coordinate partial derivative in the observation variable. -/
def partialD (k : Index d b) (f : P d b → ℝ) (q : P d b) : ℝ :=
  lineDeriv ℝ f q (axis k)

/-- Weighted heat operator at scale `r`. -/
def heat (f : P d b → ℝ) (q : P d b) : ℝ :=
  ∑ k : Index d b, weight α k * variance α r k * partialD k (partialD k f) q

theorem heat_eq (f : P d b → ℝ) :
    heat α r f z =
      r ^ 2 * (∑ j : Fin d, partialD (.inl j) (partialD (.inl j) f) z) +
      ∑ i : Fin b, α i * r ^ (2 * α i) * partialD (.inr i) (partialD (.inr i) f) z := by
  simp only [heat, Fintype.sum_sum_type, variance_spatial, variance_vertical,
    weight, one_mul, Finset.mul_sum]

theorem partialD_kernel (k : Index d b) :
    partialD k (fun q => kernel α r q p) z = kernelFirst α r z p k := by
  simpa [partialD, lineDeriv] using (hasDerivAt_kernel_line α r z p k 0).deriv

theorem partialD_partialD_kernel (k : Index d b) :
    partialD k (partialD k (fun q => kernel α r q p)) z = kernelSecond α r z p k := by
  rw [show partialD k (fun q => kernel α r q p) = (fun q => kernelFirst α r q p k) from
    funext (fun q => partialD_kernel α r q p k)]
  simpa [partialD, lineDeriv] using (hasDerivAt_kernelFirst_line α r z p k 0).deriv

variable {r} in
theorem scale_mul_kernelScale (hr : 0 < r) :
    r * kernelScale α r z p =
      ∑ k : Index d b, weight α k * variance α r k * kernelSecond α r z p k := by
  simp only [kernelScale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold kernelSecond
  have hv := (variance_pos α hr k).ne'
  field_simp

variable {r} in
theorem kernel_heat (hr : 0 < r) :
    r * deriv (fun s => kernel α s z p) r = heat α r (fun q => kernel α r q p) z := by
  simp only [(hasDerivAt_kernel_scale α z p hr).deriv, scale_mul_kernelScale α z p hr,
    heat, partialD_partialD_kernel]

/-! Compact support and differentiation through the input law. -/

def UnitSupported (ν : Measure (P d b)) : Prop :=
  ∀ᵐ q ∂ν, ‖q.1‖ ≤ 1 ∧ ∀ i, |q.2 i| ≤ 1

variable {ν : Measure (P d b)}

theorem UnitSupported.ae_closedBall (hν : UnitSupported ν) :
    ∀ᵐ q ∂ν, q ∈ Metric.closedBall (0 : P d b) 1 := by
  filter_upwards [hν] with q hq
  simpa [Metric.mem_closedBall, Prod.norm_def, pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1),
    Real.norm_eq_abs] using hq

variable [IsFiniteMeasure ν]

theorem UnitSupported.integrable (hν : UnitSupported ν) {g : P d b → ℝ} (hg : Continuous g) :
    Integrable g ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : P d b) 1).exists_bound_of_continuousOn
    hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (hν.ae_closedBall.mono fun q hq => hC q hq)

/-- A continuous family with continuous parameter derivative on an open
neighbourhood admits differentiation under the integral. Compactness gives
one local integrable majorant, uniform in both the parameter and input. -/
theorem UnitSupported.hasDerivAt_integral (hν : UnitSupported ν)
    {F F' : ℝ → P d b → ℝ} {x : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 x)
    (hF : ∀ t ∈ u, Continuous (F t))
    (hc : ∀ t ∈ u, ∀ q, ContinuousAt (Function.uncurry F') (t, q))
    (hd : ∀ t ∈ u, ∀ q, HasDerivAt (fun s => F s q) (F' t q) t) :
    HasDerivAt (fun t => ∫ q, F t q ∂ν) (∫ q, F' x q ∂ν) x := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  have hx := mem_of_mem_nhds hu
  have hc' : Continuous (F' x) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (hc x hx q).comp (f := fun p => (x,p)) (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x δ).prod
    (isCompact_closedBall (0 : P d b) 1)).exists_bound_of_continuousOn
      (f := Function.uncurry F') (fun y hy => (hc y.1 (hsub hy.1) y.2).continuousWithinAt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hδ)
    (eventually_of_mem hu fun t ht => (hF t ht).aestronglyMeasurable)
    (hν.integrable (hF x hx)) hc'.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · filter_upwards [hν.ae_closedBall] with q hq t ht using hC (t,q) ⟨ht, hq⟩
  · exact ae_of_all ν fun q t ht => hd t (hsub ht) q

@[fun_prop] theorem continuous_kernel : Continuous (fun q => kernel α r z q) := by
  unfold kernel logFactor
  fun_prop

@[fun_prop] theorem continuous_kernelFirst (k : Index d b) :
    Continuous (fun q => kernelFirst α r z q k) := by
  unfold kernelFirst
  fun_prop

@[fun_prop] theorem continuous_kernelSecond (k : Index d b) :
    Continuous (fun q => kernelSecond α r z q k) := by
  unfold kernelSecond
  fun_prop

variable {r} in
theorem continuousAt_kernelScale (hr : 0 < r) :
    ContinuousAt (fun y : ℝ × P d b => kernelScale α y.1 z y.2) (r,p) := by
  unfold kernelScale kernel logFactor variance
  fun_prop (disch := first | exact hr.ne' | exact Or.inl hr.ne' | positivity)

theorem continuous_kernelFirst_line (k : Index d b) :
    Continuous (fun y : ℝ × P d b => kernelFirst α r (z + y.1 • axis k) y.2 k) := by
  unfold kernelFirst kernel logFactor
  fun_prop

theorem continuous_kernelSecond_line (k : Index d b) :
    Continuous (fun y : ℝ × P d b => kernelSecond α r (z + y.1 • axis k) y.2 k) := by
  unfold kernelSecond kernel logFactor
  fun_prop

end Kernel

section Mixture

variable {d b : ℕ} (α : Fin b → ℝ) (ν : Measure (P d b)) (g : P d b → ℝ)
    (r : ℝ) (z : P d b)

/-- Convolution of the test-weighted law with the Gaussian noise. -/
def moment : ℝ := ∫ p, kernel α r z p * g p ∂ν

def density : ℝ := moment α ν (fun _ => 1) r z

def firstMoment (j : Fin d) : ℝ := moment α ν (coord (.inl j)) r z

/-- Posterior expectation of a scalar test function. -/
def posterior : ℝ := moment α ν g r z / density α ν r z

def mean (j : Fin d) : ℝ := posterior α ν (coord (.inl j)) r z

/-- Spatial conditional covariance, expressed using the raw second moment. -/
def covariance (i j : Fin d) : ℝ :=
  posterior α ν (fun p => p.1 i * p.1 j) r z - mean α ν r z i * mean α ν r z j

theorem density_eq_integral : density α ν r z = ∫ p, kernel α r z p ∂ν := by
  simp [density, moment]

theorem firstMoment_eq_integral (j : Fin d) :
    firstMoment α ν r z j = ∫ p, kernel α r z p * p.1 j ∂ν := rfl

variable {ν g r}

section Finite
variable [IsFiniteMeasure ν] (hν : UnitSupported ν) (hg : Continuous g)
include hν hg

theorem integrable_moment (r : ℝ) :
    Integrable (fun p => kernel α r z p * g p) ν :=
  hν.integrable ((continuous_kernel α r z).mul hg)

theorem hasDerivAt_moment_scale (hr : 0 < r) :
    HasDerivAt (fun s => moment α ν g s z)
      (∫ p, kernelScale α r z p * g p ∂ν) r := by
  refine hν.hasDerivAt_integral
    (F := fun s p => kernel α s z p * g p)
    (F' := fun s p => kernelScale α s z p * g p)
    (Ioi_mem_nhds hr) (fun t _ => (continuous_kernel α t z).mul hg) ?_ ?_
  · intro t ht p
    exact (continuousAt_kernelScale α z p ht).mul (hg.comp continuous_snd).continuousAt
  · intro t ht p
    exact (hasDerivAt_kernel_scale α z p ht).mul_const (g p)

theorem hasDerivAt_moment_line (r : ℝ) (k : Index d b) (s : ℝ) :
    HasDerivAt (fun t : ℝ => moment α ν g r (z + t • axis k))
      (∫ p, kernelFirst α r (z + s • axis k) p k * g p ∂ν) s := by
  refine hν.hasDerivAt_integral
    (F := fun t p => kernel α r (z + t • axis k) p * g p)
    (F' := fun t p => kernelFirst α r (z + t • axis k) p k * g p)
    univ_mem (fun t _ => (continuous_kernel α r _).mul hg) ?_ ?_
  · intro t _ p
    exact ((continuous_kernelFirst_line α r z k).mul (hg.comp continuous_snd)).continuousAt
  · intro t _ p
    exact (hasDerivAt_kernel_line α r z p k t).mul_const (g p)

theorem hasLineDerivAt_moment (r : ℝ) (k : Index d b) :
    HasLineDerivAt ℝ (moment α ν g r)
      (∫ p, kernelFirst α r z p k * g p ∂ν) z (axis k) := by
  simpa only [HasLineDerivAt, zero_smul, add_zero] using
    hasDerivAt_moment_line α z hν hg r k 0

theorem partialD_moment (r : ℝ) (k : Index d b) :
    partialD k (moment α ν g r) z = ∫ p, kernelFirst α r z p k * g p ∂ν :=
  (hasLineDerivAt_moment α z hν hg r k).lineDeriv

theorem hasLineDerivAt_partialD_moment (r : ℝ) (k : Index d b) :
    HasLineDerivAt ℝ (partialD k (moment α ν g r))
      (∫ p, kernelSecond α r z p k * g p ∂ν) z (axis k) := by
  have h : HasDerivAt
      (fun t : ℝ => ∫ p, kernelFirst α r (z + t • axis k) p k * g p ∂ν)
      (∫ p, kernelSecond α r (z + (0 : ℝ) • axis k) p k * g p ∂ν) 0 := by
    refine hν.hasDerivAt_integral
      (F := fun t p => kernelFirst α r (z + t • axis k) p k * g p)
      (F' := fun t p => kernelSecond α r (z + t • axis k) p k * g p)
      univ_mem (fun t _ => (continuous_kernelFirst α r _ k).mul hg) ?_ ?_
    · intro t _ p
      exact ((continuous_kernelSecond_line α r z k).mul (hg.comp continuous_snd)).continuousAt
    · intro t _ p
      exact (hasDerivAt_kernelFirst_line α r z p k t).mul_const (g p)
  unfold HasLineDerivAt
  simp only [partialD_moment α _ hν hg, zero_smul, add_zero] at h ⊢
  exact h

theorem partialD_partialD_moment (r : ℝ) (k : Index d b) :
    partialD k (partialD k (moment α ν g r)) z = ∫ p, kernelSecond α r z p k * g p ∂ν :=
  (hasLineDerivAt_partialD_moment α z hν hg r k).lineDeriv

/-- Evolution of any continuous scalar moment, including the density
and each spatial component of the unnormalised conditional mean. -/
theorem moment_heat (hr : 0 < r) :
    r * deriv (fun s => moment α ν g s z) r = heat α r (moment α ν g r) z := by
  rw [(hasDerivAt_moment_scale α z hν hg hr).deriv, ← integral_const_mul]
  simp only [← mul_assoc r, scale_mul_kernelScale α z _ hr, Finset.sum_mul]
  rw [integral_finsetSum]
  · unfold heat
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialD_partialD_moment α z hν hg, ← integral_const_mul]
    simp only [mul_assoc]
  · intro k _
    exact hν.integrable (((continuous_kernelSecond α r z k).const_mul _).mul hg)

omit hg in
theorem density_heat (hr : 0 < r) :
    r * deriv (fun s => density α ν s z) r = heat α r (density α ν r) z :=
  moment_heat α z hν (continuous_const (y := (1 : ℝ))) hr

omit hg in
theorem firstMoment_heat (hr : 0 < r) (j : Fin d) :
    r * deriv (fun s => firstMoment α ν s z j) r =
      heat α r (fun q => firstMoment α ν r q j) z :=
  moment_heat α z hν (continuous_coord (.inl j)) hr

end Finite

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem density_pos (r : ℝ) : 0 < density α ν r z := by
  rw [density_eq_integral]
  have hs : Function.support (kernel α r z) = Set.univ := by
    ext p
    simp [Function.mem_support, (kernel_pos α r z p).ne']
  rw [integral_pos_iff_support_of_nonneg (fun p => (kernel_pos α r z p).le)
    (hν.integrable (continuous_kernel α r z)), hs, measure_univ]
  exact zero_lt_one

theorem density_mul_posterior (g : P d b → ℝ) (r : ℝ) :
    density α ν r z * posterior α ν g r z = moment α ν g r z := by
  unfold posterior
  exact mul_div_cancel₀ _ (density_pos α z hν r).ne'

theorem density_mul_mean (r : ℝ) (i : Fin d) :
    density α ν r z * mean α ν r z i = firstMoment α ν r z i :=
  density_mul_posterior α z hν _ r

end Mixture

section Posterior

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)}
  {g : P d b → ℝ} (r : ℝ) (z : P d b) (k : Index d b)

section Finite
variable [IsFiniteMeasure ν] (hν : UnitSupported ν)
include hν

theorem hasLineDerivAt_moment_coord (hg : Continuous g) :
    HasLineDerivAt ℝ (moment α ν g r)
      ((moment α ν (fun p => g p * coord k p) r z - moment α ν g r z * coord k z) /
        variance α r k) z (axis k) := by
  have h := hasLineDerivAt_moment α z hν hg r k
  unfold HasLineDerivAt at h ⊢
  refine h.congr_deriv ?_
  unfold moment
  rw [← integral_mul_const, ← integral_sub, ← integral_div]
  · apply integral_congr_ae
    exact ae_of_all ν fun p => by unfold kernelFirst; ring
  · exact integrable_moment α z hν (hg.mul (continuous_coord k)) r
  · exact (integrable_moment α z hν hg r).mul_const _

theorem hasLineDerivAt_density :
    HasLineDerivAt ℝ (density α ν r)
      ((moment α ν (coord k) r z - density α ν r z * coord k z) / variance α r k)
      z (axis k) := by
  simpa only [one_mul, density] using! hasLineDerivAt_moment_coord α r z k hν
    (continuous_const (y := (1 : ℝ)))

end Finite

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

/-- Score of the observation density in any coordinate. -/
theorem hasLineDerivAt_log_density :
    HasLineDerivAt ℝ (fun q => Real.log (density α ν r q))
      ((posterior α ν (coord k) r z - coord k z) / variance α r k) z (axis k) := by
  have hd := hasLineDerivAt_density α r z k hν
  unfold HasLineDerivAt at hd ⊢
  have hn := (density_pos α z hν r).ne'
  refine (hd.log (by simpa using hn)).congr_deriv ?_
  simp only [zero_smul, add_zero, posterior]
  rw [div_right_comm, sub_div, mul_div_cancel_left₀ _ hn]

/-- A conditional expectation differentiated in coordinate `k` gives
its conditional covariance with that input coordinate divided by the
corresponding noise variance. -/
theorem hasLineDerivAt_posterior (hg : Continuous g) :
    HasLineDerivAt ℝ (posterior α ν g r)
      ((posterior α ν (fun p => g p * coord k p) r z -
          posterior α ν g r z * posterior α ν (coord k) r z) /
        variance α r k) z (axis k) := by
  have hm := hasLineDerivAt_moment_coord α r z k hν hg
  have hd := hasLineDerivAt_density α r z k hν
  unfold HasLineDerivAt at hm hd ⊢
  have hn := (density_pos α z hν r).ne'
  refine (hm.div hd (by simpa using hn)).congr_deriv ?_
  simp only [zero_smul, add_zero, posterior]
  field_simp
  ring

theorem hasLineDerivAt_mean (i j : Fin d) :
    HasLineDerivAt ℝ (fun q => mean α ν r q i)
      (covariance α ν r z i j / r ^ 2) z (axis (.inl j)) := by
  have h := hasLineDerivAt_posterior α r z (.inl j) hν
    (continuous_coord (b := b) (.inl i))
  rw [variance_spatial] at h
  exact h

theorem partialD_mean (i j : Fin d) :
    partialD (.inl j) (fun q => mean α ν r q i) z =
      covariance α ν r z i j / r ^ 2 :=
  (hasLineDerivAt_mean α r z hν i j).lineDeriv

theorem partialD_mean_vertical (i : Fin d) (j : Fin b) :
    partialD (.inr j) (fun q => mean α ν r q i) z =
      (posterior α ν (fun p => p.1 i * p.2 j) r z -
        mean α ν r z i * posterior α ν (fun p => p.2 j) r z) / r ^ (2 * α j) :=
  (hasLineDerivAt_posterior α r z (.inr j) hν
    (continuous_coord (b := b) (.inl i))).lineDeriv

/-- A centered-integral formula for the same covariance. -/
theorem covariance_eq_centered (i j : Fin d) :
    covariance α ν r z i j =
      (∫ p, kernel α r z p * ((p.1 i - mean α ν r z i) * (p.1 j - mean α ν r z j)) ∂ν) /
        density α ν r z := by
  let m := mean α ν r z
  let f := kernel α r z
  have hi : Integrable (fun p => f p * p.1 i) ν := integrable_moment α z hν
    (continuous_coord (.inl i)) r
  have hj : Integrable (fun p => f p * p.1 j) ν := integrable_moment α z hν
    (continuous_coord (.inl j)) r
  have hij : Integrable (fun p => f p * (p.1 i * p.1 j)) ν := integrable_moment α z hν
    ((continuous_coord (.inl i)).mul (continuous_coord (.inl j))) r
  have hf : Integrable f ν := hν.integrable (continuous_kernel α r z)
  have eq : (fun p => kernel α r z p *
        ((p.1 i - mean α ν r z i) * (p.1 j - mean α ν r z j))) =
      (fun p => f p * (p.1 i * p.1 j) - f p * p.1 i * m j -
        f p * p.1 j * m i + f p * (m i * m j)) := by
    funext p
    dsimp [m, f]
    ring
  rw [eq, integral_add ((hij.sub' (hi.mul_const _)).sub' (hj.mul_const _)) (hf.mul_const _),
    integral_sub (hij.sub' (hi.mul_const _)) (hj.mul_const _),
    integral_sub hij (hi.mul_const _), integral_mul_const, integral_mul_const, integral_mul_const]
  change covariance α ν r z i j =
    (moment α ν (fun p => p.1 i * p.1 j) r z -
     firstMoment α ν r z i * m j - firstMoment α ν r z j * m i +
       (∫ p, kernel α r z p ∂ν) * (m i * m j)) / density α ν r z
  rw [← density_eq_integral, ← density_mul_mean α z hν, ← density_mul_mean α z hν]
  have hn := (density_pos α z hν r).ne'
  unfold covariance
  rw [posterior]
  dsimp [m]
  field_simp
  ring

end Posterior

section Jacobian

variable {d b : ℕ} (α : Fin b → ℝ) (ν : Measure (P d b)) (r : ℝ)

/-- Vector-valued posterior mean in Euclidean coordinates. -/
def posteriorMean (z : P d b) : X d := WithLp.toLp 2 (mean α ν r z)

/-- The normalized conditional covariance matrix. -/
def normalizedCovariance (z : P d b) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => covariance α ν r z i j / r ^ 2

@[fun_prop] theorem contDiff_coord (k : Index d b) : ContDiff ℝ 1 (coord k) := by
  cases k <;> unfold coord <;> fun_prop

theorem contDiff_kernel : ContDiff ℝ 1
    (fun y : P d b × P d b => kernel α r y.1 y.2) := by
  unfold kernel logFactor
  fun_prop

variable {ν}

theorem differentiable_moment [IsFiniteMeasure ν] (hν : UnitSupported ν)
    {g : P d b → ℝ} (hg : ContDiff ℝ 1 g) :
    Differentiable ℝ (moment α ν g r) := by
  intro z
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := ν) (x₀ := z)
    (f := fun q p => kernel α r q p * g p) (u := univ) univ_mem
    (isCompact_closedBall (0 : P d b) 1) (measure_ne_top ν _) (Subset.rfl)
    (((contDiff_kernel α r).mul (hg.comp contDiff_snd)).contDiffOn)
  rw [Measure.restrict_eq_self_of_ae_mem hν.ae_closedBall] at h
  exact h.differentiableAt

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

theorem differentiable_posterior {g : P d b → ℝ} (hg : ContDiff ℝ 1 g) :
    Differentiable ℝ (posterior α ν g r) := by
  intro z
  change DifferentiableAt ℝ (fun q => moment α ν g r q / density α ν r q) z
  simp only [div_eq_mul_inv]
  exact (differentiable_moment α r hν hg z).mul
    ((differentiable_moment α r hν (contDiff_const (c := (1 : ℝ))) z).inv
      (density_pos α z hν r).ne')

theorem differentiable_posteriorMean : Differentiable ℝ (posteriorMean α ν r) := by
  intro z
  apply (differentiableAt_piLp 2).mpr
  intro i
  exact differentiable_posterior α r hν (contDiff_coord (.inl i)) z

/-- With the vertical observation fixed, the full Fréchet derivative is the
linear map of the normalized conditional covariance matrix. -/
theorem hasFDerivAt_posteriorMean (y : X d) (v : T b) :
    HasFDerivAt (fun x => posteriorMean α ν r (x,v))
      (normalizedCovariance α ν r (y,v)).toEuclideanLin.toContinuousLinearMap y := by
  let F : X d → X d := fun x => posteriorMean α ν r (x,v)
  have hd : DifferentiableAt ℝ F y :=
    (differentiable_posteriorMean α r hν (y,v)).comp y
      (f := fun x => (x,v)) (by fun_prop)
  have he : ∀ j, fderiv ℝ F y (EuclideanSpace.single j 1) =
      (normalizedCovariance α ν r (y,v)).toEuclideanLin.toContinuousLinearMap
        (EuclideanSpace.single j 1) := by
    intro j
    ext i
    have h := ((EuclideanSpace.proj i : X d →L[ℝ] ℝ).hasFDerivAt.comp y
      hd.hasFDerivAt).hasLineDerivAt (EuclideanSpace.single j 1)
    have hc : HasLineDerivAt ℝ (fun x => mean α ν r (x,v) i)
        (covariance α ν r (y,v) i j / r ^ 2) y (EuclideanSpace.single j 1) := by
      simpa [HasLineDerivAt, axis, Prod.mk_add_mk, Prod.smul_mk] using!
        hasLineDerivAt_mean α r (y,v) hν i j
    have hval : (fderiv ℝ F y (EuclideanSpace.single j 1)) i =
        covariance α ν r (y,v) i j / r ^ 2 := h.unique hc
    rw [hval]
    change _ = (Matrix.mulVec (normalizedCovariance α ν r (y,v))
      (EuclideanSpace.single j (1 : ℝ)).ofLp) i
    simp [Matrix.mulVec, dotProduct, normalizedCovariance, EuclideanSpace.single,
      PiLp.single_apply]
  have heq : fderiv ℝ F y =
      (normalizedCovariance α ν r (y,v)).toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, he]
  rw [← heq]
  exact hd.hasFDerivAt

end Jacobian

/-! The marginal observation in the vertical variables uses the same kernel
with zero spatial dimensions. -/

section VerticalMarginal

variable {d b : ℕ} (α : Fin b → ℝ) (ν : Measure (P d b)) (r : ℝ) (v : T b)

def verticalInput (p : P d b) : P 0 b := (0, p.2)

@[fun_prop] theorem measurable_verticalInput : Measurable (verticalInput (d := d) (b := b)) := by
  unfold verticalInput
  fun_prop

def verticalDensity : ℝ := density α (ν.map verticalInput) r (0,v)

def verticalD (i : Fin b) (f : T b → ℝ) (w : T b) : ℝ :=
  lineDeriv ℝ f w (Pi.single i 1)

theorem verticalD_eq (i : Fin b) (f : P 0 b → ℝ) :
    verticalD i (fun w => f (0,w)) v = partialD (.inr i) f (0,v) := by
  simp [verticalD, partialD, lineDeriv, axis, Prod.mk_add_mk, Prod.smul_mk]

theorem verticalDensity_eq_integral :
    verticalDensity α ν r v = ∫ p, kernel α r (0,v) (verticalInput p) ∂ν := by
  unfold verticalDensity
  rw [density_eq_integral, integral_map measurable_verticalInput.aemeasurable
    (continuous_kernel α r (0,v)).aestronglyMeasurable]

variable {r} in
theorem verticalDensity_eq_integral_prod (hr : 0 < r) :
    verticalDensity α ν r v = ∫ p, ∏ i : Fin b,
      Real.exp (-((p.2 i - v i) ^ 2 / (2 * r ^ (2 * α i)))) /
        (Real.sqrt (2 * Real.pi) * r ^ α i) ∂ν := by
  rw [verticalDensity_eq_integral]
  apply integral_congr_ae
  refine ae_of_all ν fun p => ?_
  dsimp only
  rw [kernel_eq_prod α _ _ hr, Fintype.prod_sum_type]
  simp [coord, verticalInput, weight]

variable {ν}

theorem UnitSupported.vertical (hν : UnitSupported ν) :
    UnitSupported (ν.map verticalInput) := by
  unfold UnitSupported
  rw [ae_map_iff measurable_verticalInput.aemeasurable]
  · filter_upwards [hν] with p hp
    exact ⟨by simp [verticalInput], hp.2⟩
  · measurability

theorem verticalDensity_pos [IsProbabilityMeasure ν] (hν : UnitSupported ν) :
    0 < verticalDensity α ν r v :=
  density_pos α (0,v) hν.vertical r

variable {r} in
theorem hasDerivAt_verticalDensity_scale [IsFiniteMeasure ν] (hν : UnitSupported ν)
    (hr : 0 < r) :
    HasDerivAt (fun s => verticalDensity α ν s v)
      (∫ p, kernelScale α r (0,v) (verticalInput p) ∂ν) r := by
  have hc : Continuous (kernelScale α r (0,v) : P 0 b → ℝ) := by
    unfold kernelScale
    fun_prop
  have h := hasDerivAt_moment_scale α (0,v) hν.vertical (continuous_const (y := (1 : ℝ))) hr
  simp only [mul_one] at h
  rw [integral_map measurable_verticalInput.aemeasurable hc.aestronglyMeasurable] at h
  exact h

variable {r} in
theorem verticalDensity_heat [IsFiniteMeasure ν] (hν : UnitSupported ν) (hr : 0 < r) :
    r * deriv (fun s => verticalDensity α ν s v) r =
      ∑ i : Fin b, α i * r ^ (2 * α i) *
        verticalD i (verticalD i (verticalDensity α ν r)) v := by
  have h := density_heat α (0,v) hν.vertical hr
  rw [heat_eq] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have he : verticalD i (verticalDensity α ν r) =
      (fun w => partialD (.inr i) (density α (ν.map verticalInput) r) (0,w)) :=
    funext (fun w => verticalD_eq w i _)
  rw [he, verticalD_eq]

end VerticalMarginal

section Scale

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)}
  {r : ℝ} (z : P d b)

theorem hasDerivAt_density_scale [IsFiniteMeasure ν] (hν : UnitSupported ν)
    (hr : 0 < r) :
    HasDerivAt (fun s => density α ν s z) (∫ p, kernelScale α r z p ∂ν) r := by
  simpa only [mul_one] using! hasDerivAt_moment_scale α z hν (continuous_const (y := (1 : ℝ))) hr

theorem hasDerivAt_firstMoment_scale [IsFiniteMeasure ν] (hν : UnitSupported ν)
    (hr : 0 < r) (i : Fin d) :
    HasDerivAt (fun s => firstMoment α ν s z i)
      (∫ p, kernelScale α r z p * p.1 i ∂ν) r :=
  hasDerivAt_moment_scale α z hν (continuous_coord (.inl i)) hr

variable [IsProbabilityMeasure ν] (hν : UnitSupported ν) (hr : 0 < r)
include hν hr

theorem hasDerivAt_posterior_scale {g : P d b → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => posterior α ν g s z)
      (((∫ p, kernelScale α r z p * g p ∂ν) * density α ν r z -
       moment α ν g r z * (∫ p, kernelScale α r z p ∂ν)) / density α ν r z ^ 2) r :=
  (hasDerivAt_moment_scale α z hν hg hr).fun_div (hasDerivAt_density_scale α z hν hr)
    (density_pos α z hν r).ne'

theorem density_mul_mean_heat (i : Fin d) :
    r * deriv (fun s => density α ν s z * mean α ν s z i) r =
      heat α r (fun q => density α ν r q * mean α ν r q i) z := by
  simp only [density_mul_mean α _ hν, firstMoment_heat α z hν hr]

end Scale

/-! Pointwise entropy and squared-mean identities, before spatial integration.
The heat terms on the right are retained explicitly. -/

section Pointwise

variable {d b : ℕ} (α : Fin b → ℝ) (ν : Measure (P d b)) (g : P d b → ℝ)
  (r : ℝ) (z : P d b)

def gradientSq (f : P d b → ℝ) (q : P d b) : ℝ :=
  ∑ k, weight α k * variance α r k * (partialD k f q) ^ 2

def entropyDensity : ℝ := density α ν r z * Real.log (density α ν r z)

def energyDensity : ℝ := moment α ν g r z ^ 2 / density α ν r z

/-- Rewriting the square of the unnormalised moment over the density. -/
theorem energyDensity_eq :
    energyDensity α ν g r z = density α ν r z * posterior α ν g r z ^ 2 := by
  unfold energyDensity posterior
  by_cases hf : density α ν r z = 0
  · simp [hf]
  field_simp

private theorem deriv_mul_log {f : ℝ → ℝ} {a x : ℝ}
    (h : HasDerivAt f a x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => f t * Real.log (f t)) ((Real.log (f x) + 1) * a) x := by
  refine (h.mul (h.log hn)).congr_deriv ?_
  field_simp

private theorem deriv_sq_div {f m : ℝ → ℝ} {a c x : ℝ}
    (hm : HasDerivAt m c x) (hf : HasDerivAt f a x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => m t ^ 2 / f t)
      (2 * (m x / f x) * c - (m x / f x) ^ 2 * a) x := by
  refine ((hm.fun_pow 2).fun_div hf hn).congr_deriv ?_
  norm_num
  field_simp

variable {ν g} [IsProbabilityMeasure ν] (hν : UnitSupported ν)
include hν

private theorem moment_partial (hg : Continuous g) (k : Index d b) :
    HasLineDerivAt ℝ (moment α ν g r) (partialD k (moment α ν g r) z) z (axis k) := by
  rw [partialD_moment α z hν hg]
  exact hasLineDerivAt_moment α z hν hg r k

private theorem moment_partial₂ (hg : Continuous g) (k : Index d b) :
    HasLineDerivAt ℝ (partialD k (moment α ν g r))
      (partialD k (partialD k (moment α ν g r)) z) z (axis k) := by
  rw [partialD_partialD_moment α z hν hg]
  exact hasLineDerivAt_partialD_moment α z hν hg r k

private theorem density_partial (k : Index d b) :
    HasLineDerivAt ℝ (density α ν r) (partialD k (density α ν r) z) z (axis k) :=
  moment_partial α r z hν (continuous_const (y := (1 : ℝ))) k

private theorem density_partial₂ (k : Index d b) :
    HasLineDerivAt ℝ (partialD k (density α ν r))
      (partialD k (partialD k (density α ν r)) z) z (axis k) :=
  moment_partial₂ α r z hν (continuous_const (y := (1 : ℝ))) k

theorem partialD_entropyDensity (k : Index d b) :
    partialD k (entropyDensity α ν r) z =
      (Real.log (density α ν r z) + 1) * partialD k (density α ν r) z := by
  have hf := density_partial α r z hν k
  unfold HasLineDerivAt at hf
  have h := deriv_mul_log hf (by simpa using (density_pos α z hν r).ne')
  simpa only [zero_smul, add_zero, partialD, lineDeriv] using! h.deriv

theorem partialD_partialD_entropyDensity (k : Index d b) :
    partialD k (partialD k (entropyDensity α ν r)) z =
      (Real.log (density α ν r z) + 1) * partialD k (partialD k (density α ν r)) z +
      density α ν r z * (partialD k (fun q => Real.log (density α ν r q)) z) ^ 2 := by
  have hf := density_partial α r z hν k
  have hf' := density_partial₂ α r z hν k
  unfold HasLineDerivAt at hf hf'
  have hn := (density_pos α z hν r).ne'
  have hl := hf.log (by simpa using hn)
  have hl' : partialD k (fun q => Real.log (density α ν r q)) z =
      partialD k (density α ν r) z / density α ν r z := by
    simpa only [zero_smul, add_zero] using! hl.deriv
  rw [hl', show partialD k (entropyDensity α ν r) = (fun q =>
      (Real.log (density α ν r q) + 1) * partialD k (density α ν r) q) from
    funext (fun q => partialD_entropyDensity α r q hν k)]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  refine ((hl.add_const 1).mul hf').congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp
  ring

variable {r} in
theorem hasDerivAt_entropyDensity_scale (hr : 0 < r) :
    HasDerivAt (fun s => entropyDensity α ν s z)
      ((Real.log (density α ν r z) + 1) * deriv (fun s => density α ν s z) r) r := by
  have hf := hasDerivAt_density_scale α z hν hr
  exact deriv_mul_log (hf.congr_deriv hf.deriv.symm) (density_pos α z hν r).ne'

variable {r} in
theorem entropyDensity_heat (hr : 0 < r) :
    r * deriv (fun s => entropyDensity α ν s z) r =
      heat α r (entropyDensity α ν r) z -
        density α ν r z * gradientSq α r (fun q => Real.log (density α ν r q)) z := by
  rw [(hasDerivAt_entropyDensity_scale α z hν hr).deriv, mul_left_comm r,
    density_heat α z hν hr]
  simp only [heat, gradientSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialD_partialD_entropyDensity α r z hν k]
  ring

theorem partialD_energyDensity (hg : Continuous g) (k : Index d b) :
    partialD k (energyDensity α ν g r) z =
      2 * posterior α ν g r z * partialD k (moment α ν g r) z -
        posterior α ν g r z ^ 2 * partialD k (density α ν r) z := by
  have hm := moment_partial α r z hν hg k
  have hf := density_partial α r z hν k
  unfold HasLineDerivAt at hm hf
  have h := deriv_sq_div hm hf (by simpa using (density_pos α z hν r).ne')
  simpa only [zero_smul, add_zero] using! h.deriv

theorem partialD_partialD_energyDensity (hg : Continuous g) (k : Index d b) :
    partialD k (partialD k (energyDensity α ν g r)) z =
      2 * posterior α ν g r z * partialD k (partialD k (moment α ν g r)) z -
        posterior α ν g r z ^ 2 * partialD k (partialD k (density α ν r)) z +
        2 * density α ν r z * (partialD k (posterior α ν g r) z) ^ 2 := by
  have hm := moment_partial α r z hν hg k
  have hf := density_partial α r z hν k
  have hm' := moment_partial₂ α r z hν hg k
  have hf' := density_partial₂ α r z hν k
  unfold HasLineDerivAt at hm hf hm' hf'
  have hn := (density_pos α z hν r).ne'
  have hb := hm.fun_div hf (by simpa using hn)
  have hb' : partialD k (posterior α ν g r) z =
      (partialD k (moment α ν g r) z * density α ν r z -
        moment α ν g r z * partialD k (density α ν r) z) / density α ν r z ^ 2 := by
    simpa only [zero_smul, add_zero] using! hb.deriv
  rw [hb', show partialD k (energyDensity α ν g r) = (fun q =>
      2 * posterior α ν g r q * partialD k (moment α ν g r) q -
        posterior α ν g r q ^ 2 * partialD k (density α ν r) q) from
    funext (fun q => partialD_energyDensity α r q hν hg k)]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  refine (((hb.const_mul 2).mul hm').sub ((hb.fun_pow 2).mul hf')).congr_deriv ?_
  simp only [zero_smul, add_zero, posterior, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

variable {r} in
theorem hasDerivAt_energyDensity_scale (hr : 0 < r) (hg : Continuous g) :
    HasDerivAt (fun s => energyDensity α ν g s z)
      (2 * posterior α ν g r z * deriv (fun s => moment α ν g s z) r -
        posterior α ν g r z ^ 2 * deriv (fun s => density α ν s z) r) r := by
  have hm := hasDerivAt_moment_scale α z hν hg hr
  have hf := hasDerivAt_density_scale α z hν hr
  exact deriv_sq_div (hm.congr_deriv hm.deriv.symm) (hf.congr_deriv hf.deriv.symm)
    (density_pos α z hν r).ne'

variable {r} in
theorem energyDensity_heat (hr : 0 < r) (hg : Continuous g) :
    r * deriv (fun s => energyDensity α ν g s z) r =
      heat α r (energyDensity α ν g r) z -
        2 * density α ν r z * gradientSq α r (posterior α ν g r) z := by
  rw [(hasDerivAt_energyDensity_scale α z hν hr hg).deriv, mul_sub,
    mul_left_comm r, mul_left_comm r,
    moment_heat α z hν hg hr, density_heat α z hν hr]
  simp only [heat, gradientSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialD_partialD_energyDensity α r z hν hg k]
  ring

theorem gradientSq_mean (i : Fin d) :
    gradientSq α r (fun q => mean α ν r q i) z =
      r ^ 2 * (∑ j, normalizedCovariance α ν r z i j ^ 2) +
      ∑ l : Fin b, α l * r ^ (2 * α l) *
        (partialD (.inr l) (fun q => mean α ν r q i) z) ^ 2 := by
  simp only [gradientSq, Fintype.sum_sum_type, variance_spatial, variance_vertical,
    weight, one_mul, Finset.mul_sum, partialD_mean α r z hν, normalizedCovariance,
    Matrix.of_apply]

variable {r} in
/-- The coordinate form of the pointwise energy equation. The spatial part
of the dissipation is the squared norm of a row of the normalized covariance. -/
theorem density_mul_mean_sq_heat (hr : 0 < r) (i : Fin d) :
    r * deriv (fun s => density α ν s z * mean α ν s z i ^ 2) r =
      heat α r (fun q => density α ν r q * mean α ν r q i ^ 2) z -
        2 * density α ν r z *
          (r ^ 2 * (∑ j, normalizedCovariance α ν r z i j ^ 2) +
            ∑ l : Fin b, α l * r ^ (2 * α l) *
              (partialD (.inr l) (fun q => mean α ν r q i) z) ^ 2) := by
  rw [← gradientSq_mean α r z hν i]
  have h := energyDensity_heat α z hν hr (continuous_coord (.inl i))
  have he : energyDensity α ν (coord (.inl i)) r =
      (fun q => density α ν r q * mean α ν r q i ^ 2) :=
    funext (fun q => energyDensity_eq α ν _ r q)
  rw [he] at h
  simpa only [energyDensity_eq] using! h

end Pointwise

end Vertical.Gaussian
