-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-! The spatial part of the entropy dissipation and the trace of the
normalized covariance. We retain the mass of the density explicitly. -/

variable {d b : ℕ} (α : Fin b → ℝ) {ν : Measure (P d b)} [IsProbabilityMeasure ν]
    (hν : UnitSupported ν) {r : ℝ}
include hν

theorem integrable_density (hr : 0 < r) : Integrable (density α ν r) volume :=
  (rapid_density α hν isCompact_singleton (singleton_pos hr)).integrable rfl

theorem integral_partialD_partialD_density_zero (hr : 0 < r) (k : Index d b) :
    ∫ z, partialD k (partialD k (density α ν r)) z = 0 :=
  integral_partialD_zero k
    ((rapid_partialD_moment α hν isCompact_singleton (singleton_pos hr)
      (continuous_const (y := (1:ℝ))) k).integrable rfl)
    ((rapid_partialD_partialD_moment α hν isCompact_singleton (singleton_pos hr)
      (continuous_const (y := (1:ℝ))) k).integrable rfl)
    (fun z => (hasLineDerivAt_partialD_moment α z hν
      (continuous_const (y := (1:ℝ))) r k).lineDifferentiableAt)

theorem partialD_density_eq (r : ℝ) (k : Index d b) (z : P d b) :
    partialD k (density α ν r) z = density α ν r z *
      partialD k (fun q => Real.log (density α ν r q)) z := by
  have hd := hasLineDerivAt_density α r z k hν
  have he := hd.lineDeriv
  unfold HasLineDerivAt at hd
  have hl := (hd.log (by simpa using (density_pos α z hν r).ne')).deriv
  simp only [zero_smul, add_zero] at hl
  unfold partialD lineDeriv
  rw [hl, mul_div_cancel₀ _ (density_pos α z hν r).ne']
  exact he

theorem hasLineDerivAt_score_spatial (r : ℝ) (i : Fin d) (z : P d b) :
    HasLineDerivAt ℝ (partialD (.inl i) (fun q => Real.log (density α ν r q)))
      ((normalizedCovariance α ν r z i i - 1) / r ^ 2) z (axis (.inl i)) := by
  have e (q : P d b) :
      partialD (.inl i) (fun u => Real.log (density α ν r u)) q =
        (mean α ν r q i - coord (.inl i) q) / r ^ 2 := by
    rw [← variance_spatial (b := b) α r i]
    exact (hasLineDerivAt_log_density α r q (.inl i) hν).lineDeriv
  have hx : HasDerivAt (fun t : ℝ => coord (.inl i) (z + t • axis (.inl i))) 1 0 := by
    simp only [coord_shift, ite_true, mul_one]
    exact (hasDerivAt_id' (0:ℝ)).const_add _
  have hm := hasLineDerivAt_mean α r z hν i i
  unfold HasLineDerivAt at hm ⊢
  simp_rw [e]
  exact (hm.sub hx).div_const _

theorem density_score_sq_spatial (hr : 0 < r) (i : Fin d) (z : P d b) :
    r ^ 2 * (density α ν r z *
      partialD (.inl i) (fun q => Real.log (density α ν r q)) z ^ 2) =
        r ^ 2 * partialD (.inl i) (partialD (.inl i) (density α ν r)) z +
          (density α ν r z - density α ν r z * normalizedCovariance α ν r z i i) := by
  let k : Index d b := .inl i
  let u := partialD k (fun q => Real.log (density α ν r q))
  have he : partialD k (density α ν r) = fun q => density α ν r q * u q :=
    funext (partialD_density_eq α hν r k)
  have hf : HasLineDerivAt ℝ (density α ν r) (density α ν r z * u z) z (axis k) := by
    rw [← show partialD k (density α ν r) z = _ from congrFun he z]
    exact (hasLineDerivAt_density α r z k hν).lineDifferentiableAt.hasLineDerivAt
  have hs := hasLineDerivAt_score_spatial α hν r i z
  unfold HasLineDerivAt at hf hs
  have hh := (hf.mul hs).deriv
  simp only [zero_smul, add_zero] at hh
  have hh' : partialD k (partialD k (density α ν r)) z =
      density α ν r z * u z * u z +
        density α ν r z * ((normalizedCovariance α ν r z i i - 1) / r ^ 2) := by
    rw [he]
    exact hh
  change r ^ 2 * (density α ν r z * u z ^ 2) = r ^ 2 *
    partialD k (partialD k (density α ν r)) z + _
  rw [hh']
  field_simp
  ring

theorem integrable_density_normalizedCovariance (hr : 0 < r) (i j : Fin d) :
    Integrable (fun z => density α ν r z * normalizedCovariance α ν r z i j) volume := by
  have h := ((rapid_density α hν isCompact_singleton (singleton_pos hr)).mul
    (slow_partialD_posterior α hν isCompact_singleton (singleton_pos hr)
      (continuous_coord (.inl i)) (.inl j))).integrable rfl
  have he (z : P d b) : normalizedCovariance α ν r z i j =
      partialD (.inl j) (posterior α ν (coord (.inl i)) r) z :=
    (partialD_mean α r z hν i j).symm
  simp_rw [he]
  exact h

theorem integrable_density_trace (hr : 0 < r) :
    Integrable (fun z => density α ν r z * (normalizedCovariance α ν r z).trace) volume := by
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_density_normalizedCovariance α hν hr i i

theorem integral_density_score_sq_spatial (hr : 0 < r) (i : Fin d) :
    r ^ 2 * (∫ z, density α ν r z *
      partialD (.inl i) (fun q => Real.log (density α ν r q)) z ^ 2) =
        (∫ z, density α ν r z) - ∫ z, density α ν r z * normalizedCovariance α ν r z i i := by
  have h₂ := (rapid_partialD_partialD_moment α hν isCompact_singleton (singleton_pos hr)
    (continuous_const (y := (1:ℝ))) (.inl i)).integrable rfl
  have hi := integrable_density α hν hr
  have hj := integrable_density_normalizedCovariance α hν hr i i
  rw [← integral_const_mul]
  simp_rw [density_score_sq_spatial α hν hr]
  rw [integral_add, integral_const_mul,
    integral_partialD_partialD_density_zero α hν hr, mul_zero, zero_add, integral_sub hi hj]
  · exact h₂.const_mul _
  · exact hi.sub hj

/-- The complete spatial term, with the factor of total mass explicit. -/
theorem integral_spatial_fisher (hr : 0 < r) :
    r ^ 2 * (∫ z, density α ν r z *
      ∑ i : Fin d, partialD (.inl i) (fun q => Real.log (density α ν r q)) z ^ 2) =
        d * (∫ z, density α ν r z) -
          ∫ z, density α ν r z * (normalizedCovariance α ν r z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_density_score_sq α hν hr (.inl i)),
    integral_finsetSum _ (fun i _ => integrable_density_normalizedCovariance α hν hr i i),
    Finset.mul_sum]
  simp_rw [integral_density_score_sq_spatial α hν hr]
  rw [Finset.sum_sub_distrib]
  simp

/-- Horizontal entropy production plus the individual vertical terms. -/
theorem integral_entropyDensity_heat_split (hr : 0 < r) :
    r * deriv (fun s => ∫ z, entropyDensity α ν s z) r =
      -((d * (∫ z, density α ν r z) -
        ∫ z, density α ν r z * (normalizedCovariance α ν r z).trace) +
        ∑ l : Fin b, α l * r ^ (2 * α l) *
          ∫ z, density α ν r z *
            partialD (.inr l) (fun q => Real.log (density α ν r q)) z ^ 2) := by
  rw [integral_entropyDensity_heat α hν hr, ← integral_spatial_fisher α hν hr]
  simp only [gradientSq, Finset.mul_sum, mul_left_comm (density α ν r _)]
  rw [integral_finsetSum _ (fun k _ => (integrable_density_score_sq α hν hr k).const_mul _),
      integral_finsetSum _ (fun i _ => integrable_density_score_sq α hν hr (.inl i)),
      Fintype.sum_sum_type]
  simp only [integral_const_mul, variance_spatial, variance_vertical, weight, one_mul, Finset.mul_sum]

end Vertical.HeatIntegral
