-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.HeatIntegralMixture

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

variable {d b : ℕ} {S : Set ℝ} (α : Fin b → ℝ)
  {ν : Measure (P d b)} [IsProbabilityMeasure ν] {g : P d b → ℝ}

theorem Slow.congr {F G : ℝ → P d b → ℝ} (h : Slow S G)
    (e : ∀ r ∈ S, ∀ z, F r z = G r z) : Slow S F := by
  refine ⟨fun r hr => by rw [show F r = G r from funext (e r hr)]; exact h.meas r hr, ?_⟩
  obtain ⟨n,C,hC,H⟩ := h.bound
  exact ⟨n,C,hC, fun r hr z => by rw [e r hr]; exact H r hr z⟩

theorem slow_diffusivity (hS : IsCompact S) (hs : S ⊆ Ioi 0) (k : Index d b) :
    Slow S (fun r (_ : P d b) => weight α k * variance α r k) :=
  Slow.param hS (continuousOn_const.mul (continuousOn_variance α hs k))

theorem rapid_heat (hS : IsCompact S) (hs : S ⊆ Ioi 0) {F : ℝ → P d b → ℝ}
    (h : ∀ k, Rapid S (fun r => partialD k (partialD k (F r)))) :
    Rapid S (fun r => heat α r (F r)) :=
  Rapid.sum Finset.univ (fun k => (slow_diffusivity α hS hs k).mulRapid (h k))

variable (hν : UnitSupported ν)
include hν

theorem rapid_deriv_moment (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g) :
    Rapid S (fun r z => deriv (fun t => moment α ν g t z) r) := by
  have hi : Slow S (fun r (_ : P d b) => r⁻¹) :=
    Slow.param hS (continuousOn_id.inv₀ fun _ hr => ne_of_gt (hs hr))
  refine (hi.mulRapid (rapid_heat α hS hs
    (rapid_partialD_partialD_moment α hν hS hs hg))).congr (fun r hr z => ?_)
  rw [← moment_heat α z hν hg (hs hr), inv_mul_cancel_left₀ (ne_of_gt (hs hr))]

theorem slow_score (hS : IsCompact S) (hs : S ⊆ Ioi 0) (k : Index d b) :
    Slow S (fun r => partialD k (fun z => Real.log (density α ν r z))) := by
  refine (((slow_posterior α hν (continuous_coord k)).sub (slow_coord k)).mul
    (slow_variance_inv α hS hs k)).congr (fun r _ z => ?_)
  rw [← div_eq_mul_inv]
  exact (hasLineDerivAt_log_density α r z k hν).lineDeriv

theorem slow_partialD_posterior (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g)
    (k : Index d b) : Slow S (fun r => partialD k (posterior α ν g r)) := by
  refine (((slow_posterior α hν (hg.mul (continuous_coord k))).sub
    ((slow_posterior α hν hg).mul (slow_posterior α hν (continuous_coord k)))).mul
      (slow_variance_inv α hS hs k)).congr (fun r _ z => ?_)
  rw [← div_eq_mul_inv]
  exact (hasLineDerivAt_posterior α r z k hν hg).lineDeriv

theorem rapid_entropyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    Rapid S (entropyDensity α ν) :=
  (rapid_density α hν hS hs).mul (slow_log_density α hν hS hs)

theorem rapid_partialD_entropyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0) (k : Index d b) :
    Rapid S (fun r => partialD k (entropyDensity α ν r)) :=
  (((slow_log_density α hν hS hs).add (Slow.const 1)).mulRapid
    (rapid_partialD_moment α hν hS hs (continuous_const (y := (1:ℝ))) k)).congr
      (fun r _ z => partialD_entropyDensity α r z hν k)

theorem rapid_partialD_partialD_entropyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (k : Index d b) : Rapid S (fun r => partialD k (partialD k (entropyDensity α ν r))) :=
  ((((slow_log_density α hν hS hs).add (Slow.const 1)).mulRapid
    (rapid_partialD_partialD_moment α hν hS hs (continuous_const (y := (1:ℝ))) k)).add
      ((rapid_density α hν hS hs).mul (slow_score α hν hS hs k).sq)).congr
        (fun r _ z => partialD_partialD_entropyDensity α r z hν k)

theorem rapid_deriv_entropyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0) :
    Rapid S (fun r z => deriv (fun t => entropyDensity α ν t z) r) :=
  (((slow_log_density α hν hS hs).add (Slow.const 1)).mulRapid
    (rapid_deriv_moment α hν hS hs (continuous_const (y := (1:ℝ))))).congr
      (fun _ hr z => (hasDerivAt_entropyDensity_scale α z hν (hs hr)).deriv)

theorem rapid_energyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g) :
    Rapid S (energyDensity α ν g) :=
  ((rapid_density α hν hS hs).mul (slow_posterior α hν hg).sq).congr
    (fun r _ z => energyDensity_eq α ν g r z)

theorem rapid_partialD_energyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (hg : Continuous g) (k : Index d b) :
    Rapid S (fun r => partialD k (energyDensity α ν g r)) :=
  ((((Slow.const 2).mul (slow_posterior α hν hg)).mulRapid
    (rapid_partialD_moment α hν hS hs hg k)).sub
      ((slow_posterior α hν hg).sq.mulRapid
        (rapid_partialD_moment α hν hS hs (continuous_const (y := (1:ℝ))) k))).congr
          (fun r _ z => partialD_energyDensity α r z hν hg k)

theorem rapid_partialD_partialD_energyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (hg : Continuous g) (k : Index d b) :
    Rapid S (fun r => partialD k (partialD k (energyDensity α ν g r))) :=
  (((((Slow.const 2).mul (slow_posterior α hν hg)).mulRapid
    (rapid_partialD_partialD_moment α hν hS hs hg k)).sub
      ((slow_posterior α hν hg).sq.mulRapid
        (rapid_partialD_partialD_moment α hν hS hs (continuous_const (y := (1:ℝ))) k))).add
          (((Slow.const 2).mulRapid (rapid_density α hν hS hs)).mul
            (slow_partialD_posterior α hν hS hs hg k).sq)).congr
              (fun r _ z => partialD_partialD_energyDensity α r z hν hg k)

theorem rapid_deriv_energyDensity (hS : IsCompact S) (hs : S ⊆ Ioi 0) (hg : Continuous g) :
    Rapid S (fun r z => deriv (fun t => energyDensity α ν g t z) r) :=
  ((((Slow.const 2).mul (slow_posterior α hν hg)).mulRapid
    (rapid_deriv_moment α hν hS hs hg)).sub
      ((slow_posterior α hν hg).sq.mulRapid
        (rapid_deriv_moment α hν hS hs (continuous_const (y := (1:ℝ)))))).congr
          (fun _ hr z => (hasDerivAt_energyDensity_scale α z hν (hs hr) hg).deriv)

end Vertical.HeatIntegral
