-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.SharpUpper
public import Vertical.SmoothLimit
public import Vertical.GaussianLaw
public import Vertical.HeatIntegral
public import Vertical.GaussFTC

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open Gaussian GaussianLaw
variable {d b : ℕ} {G : Geometry d b} {σ ν : Measure (Point d b)} {l U M K C : ℝ}
  {g : Point d b → ℝ}

def weighted (σ : Measure (Point d b)) (g : Point d b → ℝ) : Measure (Point d b) :=
  σ.withDensity (fun z => ENNReal.ofReal (g z))

theorem Reweight.probability (h : Reweight σ g K) : IsProbabilityMeasure (weighted σ g) := by
  constructor
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg), h.mass,
    ENNReal.ofReal_one]

theorem Geometry.normalized.supported (h : G.normalized l U M σ) :
    Gaussian.UnitSupported σ := by
  have hx : ∀ᵐ p ∂σ, ‖p.1‖ ≤ 1 := by
    obtain ⟨μ, x, R, _, _, hR, _, rfl⟩ := h
    have hm : MeasurableSet {p : Point d b | ¬ ‖p.1‖ ≤ 1} :=
      (measurableSet_le measurable_fst.norm measurable_const).compl
    rw [ae_iff, source, smul_apply, smul_eq_mul,
      Measure.map_apply (G.zoom_measurable _ _) hm,
      Measure.restrict_apply ((G.zoom_measurable _ _) hm)]
    have he : G.zoom x R ⁻¹' {p : Point d b | ¬ ‖p.1‖ ≤ 1} ∩ G.ball x R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      apply hy.1
      simp only [zoom, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
      exact (inv_mul_le_iff₀ hR).mpr (by simpa using hy.2.1.le)
    rw [he, measure_empty, mul_zero]
  filter_upwards [hx, h.projected] with p hp ht
  rw [cube, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos] at ht
  exact ⟨hp, fun i => by simpa only [Real.norm_eq_abs] using (ht i).le⟩

lemma weighted_supported (h : G.normalized l U M σ) (g : Point d b → ℝ) :
    UnitSupported (weighted σ g) :=
  (withDensity_absolutelyContinuous σ _).ae_le h.supported

theorem remove_smoothing [IsProbabilityMeasure ν] (hν : UnitSupported ν)
    (hs : ∀ᵐ p ∂ν, p.2 ∈ cube b)
    (h : ∀ r : ℝ, 0 < r → r < 1 → entropyLE (verticalLaw G.weight ν r) C) :
    entropyLE (ν.map Prod.snd) C := by
  let _ : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hp := (ae_map_iff (p := fun y => y ∈ cube b)
    (μ := ν) measurable_snd.aemeasurable cube_measurable).mpr hs
  have hi : Integrable (fun z : Point d b => verticalSq z.2) (noise d b) := by
    exact integrable_finsetSum _ fun i _ => integrable_noise_coord_sq (.inr i)
  have hn : Integrable (fun z : Point d b => ‖z.2‖^2) (noise d b) := by
    apply hi.mono' (by fun_prop)
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z.2‖)]
      exact norm_sq_le_verticalSq z.2
  refine SmoothLimit.entropyLE_of_scaled_noise hp G.ge measurable_snd hn fun r hr h1 => ?_
  have hmap : (ν.map Prod.snd).prod (noise d b) =
      (ν.prod (noise d b)).map (Prod.map Prod.snd id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν (noise d b) measurable_snd measurable_id
  have hf : Measurable (fun p : Target b × Point d b =>
      p.1 + (fun i => r ^ G.weight i * p.2.2 i)) := by fun_prop
  rw [hmap, Measure.map_map hf (by fun_prop)]
  have hh := h r hr h1
  rw [verticalLaw_eq_map G.weight hν hr] at hh
  exact hh

namespace Geometry

def error (G : Geometry d b) (ν : Measure (Point d b)) (r : ℝ) :=
  ∫ z, Gaussian.density G.weight ν r z *
    max (2 * (normalizedCovariance G.weight ν r z).trace -
      ((normalizedCovariance G.weight ν r z)^2).trace - (G.k : ℝ)) 0

def integralError (G : Geometry d b) (ν : Measure (Point d b)) (r₀ : ℝ) :=
  ∫ r in r₀..1, G.error ν r / r

/-- Lemma 2.1 at the chosen entropy normalization. -/
def GaussianEstimate (G : Geometry d b) (K : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (l U M : ℝ) (σ : Measure (Point d b)), G.normalized l U M σ →
    ∀ g, Reweight σ g (K*U) → ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 →
      entropyLE (verticalLaw G.weight (weighted σ g) r₀)
        (C * cost σ g (K*U) + G.integralError (weighted σ g) r₀)

/-- Uniform truncated form of the integral bound (4.2). -/
def ErrorEstimate (G : Geometry d b) (K : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l U M : ℝ) (σ : Measure (Point d b)), G.normalized l U M σ →
    ∀ g, Reweight σ g (K*U) → ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 →
      G.integralError (weighted σ g) r₀ ≤ C * (1 + M/l^2) * cost σ g (K*U)

/-- The uniform estimates pass to the unsmoothed law without any error term. -/
theorem entropy_of_estimates (hK : 1 ≤ K) (ha : G.GaussianEstimate K) (hb : G.ErrorEstimate K) :
    G.Entropy := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨K,A+B,hK,by positivity,?_⟩
  intro l U M σ hσ g hg
  let _ := hσ.finite
  let _ := hg.probability
  have hu := hσ.params.1.trans_le hσ.params.2.1
  have hm := hσ.params.2.2
  have hc := cost_lower hg hσ.mass.2 hu hK
  refine remove_smoothing (G := G) (ν := weighted σ g) (weighted_supported hσ g)
    ((withDensity_absolutelyContinuous σ _).ae_le hσ.projected) ?_
  intro r hr h1
  obtain ⟨w,hd,hi,hw⟩ := ha l U M σ hσ g hg r hr h1
  refine ⟨w,hd,hi,hw.trans ?_⟩
  have hp : 0 ≤ A * (M/l^2) * cost σ g (K*U) :=
    mul_nonneg (by positivity) (zero_le_one.trans hc)
  linarith only [hp, hb l U M σ hσ g hg r hr h1]

end Geometry
end Vertical
