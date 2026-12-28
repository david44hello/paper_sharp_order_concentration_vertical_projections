-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralTail

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

variable {d b : ℕ} {S : Set ℝ} (α : Fin b → ℝ)
  {ν : Measure (P d b)} [IsProbabilityMeasure ν] {g : P d b → ℝ}

theorem measurable_moment (r : ℝ) (hg : Continuous g) :
    Measurable (moment α ν g r) := by
  exact (((contDiff_kernel α r).continuous.mul
    (hg.comp continuous_snd)).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_density (r : ℝ) : Measurable (density α ν r) :=
  measurable_moment α r (continuous_const (y := (1 : ℝ)))

theorem slow_variance_inv (hS : IsCompact S) (hs : S ⊆ Ioi 0) (k : Index d b) :
    Slow S (fun r (_ : P d b) => (variance α r k)⁻¹) :=
  Slow.param hS ((continuousOn_variance α hs k).inv₀
    (fun _ hr => (variance_pos α (hs hr) k).ne'))

variable (hν : UnitSupported ν)
include hν

theorem rapid_density (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    Rapid S (density α ν) := by
  obtain ⟨A,c,hc,h⟩ := kernel_gaussian_bound (d := d) α hS hs
  refine (rapid_gaussian (A := A) hc).mono (fun r _ => measurable_density α r)
    (fun r hr z => ?_)
  rw [abs_of_pos (density_pos α z hν r), density_eq_integral]
  have hi := hν.integrable (continuous_kernel α r z)
  apply le_trans (integral_mono_ae hi (integrable_const (Real.exp (A - c * radius z ^ 2))) ?_)
  · simp
  filter_upwards [hν.ae_closedBall] with p hp
  exact h r hr z p (by simpa [Metric.mem_closedBall] using hp)

/-- Positivity of every kernel together with the probability mass gives
a two-sided bound for the log of the mixture, without dividing by a tail. -/
theorem slow_log_density (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    Slow S (fun r z => Real.log (density α ν r z)) := by
  let M (k : Index d b) (r : ℝ) (z : P d b) :=
    |prefactorLog α r k| + radius z ^ 2 * (2 * variance α r k)⁻¹
  have hM (k : Index d b) : Slow S (M k) := by
    have h := (continuousOn_const (c := (2:ℝ))).mul (continuousOn_variance α hs k)
    exact (Slow.param hS (continuousOn_prefactorLog α hs k)).abs.add
      (slow_radius.sq.mul (Slow.param hS (h.inv₀ fun r hr =>
        mul_ne_zero (by norm_num) (variance_pos α (hs hr) k).ne')))
  refine (Slow.sum Finset.univ hM).mono (fun r _ =>
    Real.measurable_log.comp (measurable_density α r)) (fun r hr z => ?_)
  let C := ∑ k : Index d b, M k r z
  have h : ∀ᵐ p ∂ν, |∑ k, logFactor α r z p k| ≤ C := by
    filter_upwards [hν.ae_closedBall] with p hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hv := variance_pos α (show 0 < r from hs hr) k
    have hh := coord_diff_le k z p (by simpa [Metric.mem_closedBall] using hp)
    unfold logFactor M prefactorLog
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2)
      (by positivity)
  have hi := hν.integrable (continuous_kernel α r z)
  have hd := density_pos α z hν r
  apply abs_le.mpr
  constructor
  · apply (Real.le_log_iff_exp_le hd).mpr
    rw [density_eq_integral]
    refine le_trans ?_ (integral_mono_ae (integrable_const (Real.exp (-C))) hi ?_)
    · simp [C]
    filter_upwards [h] with p hp using Real.exp_le_exp.mpr (abs_le.mp hp).1
  · apply (Real.log_le_iff_le_exp hd).mpr
    rw [density_eq_integral]
    refine le_trans (integral_mono_ae hi (integrable_const (Real.exp C)) ?_) ?_
    · filter_upwards [h] with p hp using Real.exp_le_exp.mpr (abs_le.mp hp).2
    simp [C]

theorem integral_kernel_bound {r : ℝ} {z : P d b} {f : P d b → ℝ} {C : ℝ}
    (h : ∀ p : P d b, ‖p‖ ≤ 1 → |f p| ≤ kernel α r z p * C) :
    |∫ p, f p ∂ν| ≤ density α ν r z * C := by
  rw [density_eq_integral, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hν.integrable (continuous_kernel α r z)).mul_const C)
  filter_upwards [hν.ae_closedBall] with p hp
  rw [Real.norm_eq_abs]
  exact h p (by simpa [Metric.mem_closedBall] using hp)

theorem slow_posterior (hg : Continuous g) : Slow S (posterior α ν g) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : P d b) 1).exists_bound_of_continuousOn
    hg.continuousOn
  refine (Slow.const C).mono (fun r _ => (measurable_moment α r hg).div
    (measurable_density α r)) (fun r _ z => ?_)
  have hd := density_pos α z hν r
  rw [posterior, abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm C]
  apply integral_kernel_bound α hν
  intro p hp
  rw [abs_mul, abs_of_pos (kernel_pos α r z p)]
  exact mul_le_mul_of_nonneg_left (by simpa using hC p (by simpa [Metric.mem_closedBall]))
    (kernel_pos α r z p).le

theorem rapid_moment (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g) :
    Rapid S (moment α ν g) :=
  ((rapid_density α hν hS hs).mul (slow_posterior α hν hg)).congr
    (fun r _ z => (density_mul_posterior α z hν g r).symm)

omit hν in
theorem slow_coord (k : Index d b) : Slow S (fun _ => coord k) :=
  slow_radius.mono (fun _ _ => (continuous_coord k).measurable)
    (fun _ _ z => (abs_coord_le k z).trans (le_add_of_nonneg_left zero_le_one))

theorem rapid_partialD_moment (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g)
    (k : Index d b) : Rapid S (fun r => partialD k (moment α ν g r)) := by
  refine (((rapid_moment α hν hS hs (hg.mul (continuous_coord k))).sub
    ((rapid_moment α hν hS hs hg).mul (slow_coord k))).mul
      (slow_variance_inv α hS hs k)).congr (fun r _ z => ?_)
  rw [← div_eq_mul_inv]
  exact (hasLineDerivAt_moment_coord α r z k hν hg).lineDeriv

theorem rapid_partialD_partialD_moment (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (hg : Continuous g) (k : Index d b) :
    Rapid S (fun r => partialD k (partialD k (moment α ν g r))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : P d b) 1).exists_bound_of_continuousOn
    hg.continuousOn
  have hi := slow_variance_inv α hS hs k
  have H := ((((slow_radius.sq.mul hi).add (Slow.const 1)).mul hi).mul (Slow.const |C|))
  refine ((rapid_density α hν hS hs).mul H).mono ?_ (fun r hr z => ?_)
  · intro r _
    simp_rw [show partialD k (partialD k (moment α ν g r)) = fun z =>
      ∫ p, kernelSecond α r z p k * g p ∂ν from funext
        (fun z => partialD_partialD_moment α z hν hg r k)]
    have hc : Continuous (fun y : P d b × P d b => kernelSecond α r y.1 y.2 k * g y.2) := by
      unfold kernelSecond kernel logFactor
      fun_prop
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  rw [partialD_partialD_moment α z hν hg]
  apply integral_kernel_bound α hν
  intro p hp
  have hv := variance_pos α (show 0 < r from hs hr) k
  have hk := kernel_pos α r z p
  have hb : |g p| ≤ |C| := by
    simpa using (hC p (by simpa [Metric.mem_closedBall])).trans (le_abs_self _)
  have hh := coord_diff_le k z p hp
  have ht : |(coord k p - coord k z) ^ 2 / variance α r k - 1| ≤
      radius z ^ 2 * (variance α r k)⁻¹ + 1 := by
    apply (abs_sub _ _).trans
    rw [abs_one, abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2) (by positivity)) le_rfl
  rw [kernelSecond, abs_mul, abs_div, abs_mul, abs_of_pos hk, abs_of_pos hv, div_eq_mul_inv,
    mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ht (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
       (by positivity)) hk.le

end Vertical.HeatIntegral
