-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.StandardizeBase
public import Vertical.GaussianLaw
public import Vertical.Shell
public import Vertical.SimplexId

@[expose] public section
noncomputable section

namespace Vertical.Standardize

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d b : ℕ} (G : Geometry d b) {r : ℝ}

/-- The prefactor of the anisotropic density is its value at zero displacement. -/
theorem kernel_eq_weight (hr : 0 < r) (z p : Point d b) :
    Gaussian.kernel G.weight r z p = Gaussian.kernel G.weight r (0 : Point d b) 0 *
      Shell.weight (scale G r p) (scale G r z) := by
  rw [Gaussian.kernel, Gaussian.kernel, Shell.weight, ← Real.exp_add, dist_eq_norm,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Gaussian.logFactor, Gaussian.logFactor, sub_self, PiLp.sub_apply, scale_apply,
    scale_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow, GaussianLaw.variance_eq_sq _ hr]
  ring

theorem measurableEmbedding_scale (hr : 0 < r) :
    MeasurableEmbedding (scale G r) :=
  (homeomorph G hr).measurableEmbedding

/-- The evidence differs from the observation density by a single constant. -/
theorem density_eq_evidence (ν : Measure (Point d b)) (hr : 0 < r) (z : Point d b) :
    Gaussian.density G.weight ν r z = Gaussian.kernel G.weight r (0 : Point d b) 0 *
      Shell.evidence (ν.map (scale G r)) (scale G r z) := by
  rw [Gaussian.density_eq_integral, Shell.evidence, (measurableEmbedding_scale G hr).integral_map,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => kernel_eq_weight G hr z p)

/-- All posterior test integrals transform by the same change of coordinates. -/
theorem integral_posterior (ν : Measure (Point d b)) [IsProbabilityMeasure ν]
    (hr : 0 < r) (z : Point d b) (g : E d b → ℝ) :
    (∫ a, g a ∂Shell.posterior (ν.map (scale G r)) (scale G r z)) =
      Gaussian.posterior G.weight ν (fun p => g (scale G r p)) r z := by
  have h := Shell.evidence_mul_posterior (ν.map (scale G r)) (scale G r z) Set.univ g
  rw [Measure.restrict_univ, Measure.restrict_univ,
    (measurableEmbedding_scale G hr).integral_map] at h
  rw [Gaussian.posterior, Gaussian.moment, density_eq_evidence G ν hr]
  refine (eq_div_iff (mul_pos (Gaussian.kernel_pos _ _ _ _) (Shell.evidence_pos _ _)).ne').2 ?_
  rw [mul_comm, mul_assoc, h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [kernel_eq_weight G hr z p, mul_assoc]

theorem covariance_eq (ν : Measure (Point d b)) [IsProbabilityMeasure ν]
    (hr : 0 < r) (z : Point d b) :
    SimplexId.covariance (Shell.posterior (ν.map (scale G r)) (scale G r z))
      (fun a j => a (.inl j)) = Gaussian.normalizedCovariance G.weight ν r z := by
  have hdiv (g : Point d b → ℝ) (s : ℝ) :
      Gaussian.posterior G.weight ν (fun p => g p / s) r z =
        Gaussian.posterior G.weight ν g r z / s := by
    simp only [Gaussian.posterior, Gaussian.moment, ← mul_div_assoc, integral_div]
    ring
  ext i j
  simp only [SimplexId.covariance, Gaussian.normalizedCovariance, Matrix.of_apply,
    integral_posterior G ν hr, scale_inl, div_mul_div_comm, ← sq, Gaussian.covariance,
    Gaussian.mean, Gaussian.coord]
  rw [hdiv (fun p => p.1 i * p.1 j), hdiv (fun p => p.1 i), hdiv (fun p => p.1 j),
    div_mul_div_comm, ← sq, sub_div]

theorem scale_one_assemble : scale G 1 ∘ GaussianLaw.assemble =
    (WithLp.toLp 2 : ((Fin d ⊕ Fin b) → ℝ) → E d b) := by
  ext x i
  simp only [Function.comp_apply, scale_apply, GaussianLaw.coord_assemble, Real.one_rpow, div_one]

/-- Grouping the independent standard normal coordinates gives the standard Gaussian. -/
theorem map_noise_standard :
    (GaussianLaw.noise d b).map (scale G 1) = stdGaussian (E d b) := by
  rw [GaussianLaw.noise, Measure.map_map (continuous_scale G 1).measurable
    GaussianLaw.volume_assemble.measurable, scale_one_assemble]
  exact map_pi_eq_stdGaussian

/-- At unit scale the change from two blocks to Euclidean coordinates preserves volume. -/
theorem volume_scale_one : MeasurePreserving (scale G 1) := by
  refine ⟨(continuous_scale G 1).measurable, ?_⟩
  rw [← GaussianLaw.volume_assemble.map_eq, Measure.map_map (continuous_scale G 1).measurable
    GaussianLaw.volume_assemble.measurable, scale_one_assemble]
  exact (PiLp.volume_preserving_toLp _).map_eq

theorem scale_observe (hr : 0 < r) (p n : Point d b) :
    scale G r (GaussianLaw.observe G.weight r (p, n)) = scale G r p + scale G 1 n := by
  ext i
  rw [PiLp.add_apply, scale_apply, scale_apply, scale_apply, GaussianLaw.coord_observe,
    Real.one_rpow, div_one, add_div, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr _).ne']

/-- Identify the reference measure by normalization of the two unit-scale laws. -/
theorem reference_eq :
    Shell.reference (E d b) =
      ENNReal.ofReal (Gaussian.kernel G.weight 1 (0 : Point d b) 0) • volume := by
  have h := Shell.reference_normalized (V := E d b) (scale G 1 0)
  rw [Shell.reference, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← (volume_scale_one G).map_eq,
    (measurableEmbedding_scale G zero_lt_one).integral_map] at h
  have hk := GaussianLaw.integral_kernel G.weight zero_lt_one (0 : Point d b)
  conv_lhs at hk =>
    enter [2, z]
    rw [kernel_eq_weight G zero_lt_one z 0]
  rw [integral_const_mul] at hk
  have he := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hk) (h.trans hk.symm)
  rw [Shell.reference, he]

/-- Standard normal noise added at an arbitrary standardized location. -/
theorem map_noise_add (a : E d b) :
    (GaussianLaw.noise d b).map (fun n => a + scale G 1 n) =
      Shell.observation (Shell.reference (E d b)) a := by
  let q := unscale G 1 a
  have hq : scale G 1 q = a := scale_unscale G zero_lt_one _
  have hf : (fun n => a + scale G 1 n) =
      scale G 1 ∘ (fun n => GaussianLaw.observe G.weight 1 (q,n)) := by
    funext n
    rw [Function.comp_apply, scale_observe G zero_lt_one, hq]
  have hm : Measurable (fun n => GaussianLaw.observe G.weight 1 (q,n)) := by fun_prop
  rw [hf, ← Measure.map_map (continuous_scale G 1).measurable hm,
    GaussianLaw.map_noise G.weight zero_lt_one q]
  change _ = (Shell.reference (E d b)).withDensity (fun z => ENNReal.ofReal (Shell.weight a z))
  have hw : Measurable (Shell.weight a) := by unfold Shell.weight; fun_prop
  ext s hs
  rw [Measure.map_apply (continuous_scale G 1).measurable hs,
    withDensity_apply _ ((continuous_scale G 1).measurable hs), reference_eq G,
    withDensity_smul_measure, smul_apply, withDensity_apply _ hs,
    ← (volume_scale_one G).map_eq, setLIntegral_map hs hw.ennreal_ofReal
      (continuous_scale G 1).measurable, smul_eq_mul, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [kernel_eq_weight G zero_lt_one z q, hq, ENNReal.ofReal_mul (Gaussian.kernel_pos _ _ _ _).le]

include G in
theorem observation_eq_map_stdGaussian (a : E d b) :
    Shell.observation (Shell.reference (E d b)) a =
      (stdGaussian (E d b)).map (fun z => a + z) := by
  rw [← map_noise_standard G, Measure.map_map (by fun_prop) (continuous_scale G 1).measurable]
  exact (map_noise_add G a).symm

variable {ν : Measure (Point d b)} [IsProbabilityMeasure ν]

/-- The standardized observation has exactly the shell marginal. -/
theorem map_law (hν : Gaussian.UnitSupported ν) (hr : 0 < r) :
    (GaussianLaw.law G.weight ν r).map (scale G r) =
      Shell.marginal (ν.map (scale G r)) (Shell.reference (E d b)) := by
  have hm := (continuous_scale G r).measurable
  have ho := (GaussianLaw.continuous_observe (d := d) G.weight r).measurable
  let K := Shell.observation (Shell.reference (E d b))
  rw [GaussianLaw.law_eq_map G.weight hν hr, Measure.map_map hm ho, Shell.marginal_eq_comp]
  ext s hs
  rw [Measure.map_apply (hm.comp ho) hs, Measure.prod_apply ((hm.comp ho) hs),
    Measure.bind_apply hs K.aemeasurable, lintegral_map (K.measurable_coe hs) hm]
  refine lintegral_congr fun p => ?_
  have hadd : Measurable (fun n => scale G r p + scale G 1 n) := by fun_prop
  change GaussianLaw.noise d b ((fun n => scale G r (GaussianLaw.observe G.weight r (p,n))) ⁻¹' s)
    = Shell.observation (Shell.reference (E d b)) (scale G r p) s
  rw [← map_noise_add G, Measure.map_apply hadd hs]
  simp_rw [scale_observe G hr]

/-- Unit support before standardization gives a uniform bound for every posterior. -/
theorem posterior_bound (hν : Gaussian.UnitSupported ν) (hr : 0 < r) (z : E d b) :
    ∀ᵐ a ∂Shell.posterior (ν.map (scale G r)) z, ∀ i : Fin d, |a (.inl i)| ≤ 1 / r := by
  have hac : Shell.posterior (ν.map (scale G r)) z ≪ ν.map (scale G r) :=
    tilted_absolutelyContinuous _ (fun a => -(dist a z) ^ 2 / 2)
  refine Filter.Eventually.filter_mono hac.ae_le ?_
  rw [(measurableEmbedding_scale G hr).ae_map_iff]
  filter_upwards [hν] with p hp i
  rw [scale_inl, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (GaussianLaw.coord_le_one hp (.inl i)) hr.le

theorem measurable_spatial :
    Measurable (fun a : E d b => fun j : Fin d => a (.inl j)) := by
  fun_prop

/-- Transport any real test of the conditional covariance to the shell marginal. -/
theorem integral_density_covariance (hν : Gaussian.UnitSupported ν) (hr : 0 < r)
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (∫ z, Gaussian.density G.weight ν r z *
      F (Gaussian.normalizedCovariance G.weight ν r z)) =
      ∫ a, F (SimplexId.covariance (Shell.posterior (ν.map (scale G r)) a)
        (fun x j => x (.inl j)))
        ∂Shell.marginal (ν.map (scale G r)) (Shell.reference (E d b)) := by
  rw [← map_law G hν hr, (measurableEmbedding_scale G hr).integral_map,
    GaussianLaw.law, GaussianLaw.integral_weight
      (GaussianLaw.continuous_density G.weight hν r).measurable
      (fun z => (Gaussian.density_pos G.weight z hν r).le)]
  simp_rw [covariance_eq G ν hr]

/-- In particular, continuous tests of the normalized covariance are integrable. -/
theorem integrable_density_covariance (hν : Gaussian.UnitSupported ν) (hr : 0 < r)
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun z => Gaussian.density G.weight ν r z *
      F (Gaussian.normalizedCovariance G.weight ν r z)) volume := by
  let := Shell.marginal_probability (ν.map (scale G r)) (Shell.reference (E d b))
    Shell.reference_normalized
  have hi := SimplexId.integrable_covariance_eval
    (ν := Shell.marginal (ν.map (scale G r)) (Shell.reference (E d b)))
    (κ := Shell.posterior (ν.map (scale G r))) measurable_spatial
    ⟨1 / r, ae_of_all _ (posterior_bound G hν hr)⟩ hF
  rw [← map_law G hν hr, (measurableEmbedding_scale G hr).integrable_map_iff,
    GaussianLaw.law, GaussianLaw.integrable_weight
      (GaussianLaw.continuous_density G.weight hν r).measurable
      (fun z => (Gaussian.density_pos G.weight z hν r).le)] at hi
  simpa only [Function.comp_apply, covariance_eq G ν hr] using hi

/-- The original density-weighted excess is integrable at every positive scale. -/
theorem integrable_excess (hν : Gaussian.UnitSupported ν) (hr : 0 < r) :
    Integrable (fun z => Gaussian.density G.weight ν r z *
      max (2 * (Gaussian.normalizedCovariance G.weight ν r z).trace -
        ((Gaussian.normalizedCovariance G.weight ν r z) ^ 2).trace - (G.k : ℝ)) 0) volume := by
  apply integrable_density_covariance G hν hr
    (F := fun A => max (2 * A.trace - (A ^ 2).trace - (G.k : ℝ)) 0)
  simp only [sq]
  fun_prop

/-- Absolute integrability of the simplex statistic on the actual joint law. -/
theorem integrable_W (hν : Gaussian.UnitSupported ν) (hr : 0 < r) (k : ℕ) :
    Integrable (fun a => SimplexId.W k (fun i j => a.2 i (.inl j)))
      (Shell.joint (ν.map (scale G r)) (k + 1) (Shell.reference (E d b))) := by
  let := Shell.marginal_probability (ν.map (scale G r)) (Shell.reference (E d b))
    Shell.reference_normalized
  have hm : Measurable (fun a : E d b × (Fin (k + 2) → E d b) =>
      fun i (j : Fin d) => a.2 i (.inl j)) := by fun_prop
  have hinner (z : E d b) := SimplexId.integrable_W
    (μ := Shell.posterior (ν.map (scale G r)) z) k measurable_spatial
    ⟨1 / r, posterior_bound G hν hr z⟩
  have houter := SimplexId.integrable_integral_W
    (ν := Shell.marginal (ν.map (scale G r)) (Shell.reference (E d b)))
    (κ := Shell.posterior (ν.map (scale G r))) k measurable_spatial
    ⟨1 / r, ae_of_all _ (posterior_bound G hν hr)⟩
  rw [Shell.joint]
  refine (Measure.integrable_compProd_iff
    ((SimplexId.measurable_W k).comp hm).aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_, ?_⟩
  · exact hinner z
  · simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (SimplexId.W_nonneg _ _)]
    exact houter

/-- Gaussian excess at scale r is controlled by the joint standardized simplex moment. -/
theorem integral_excess_le_integral_W (hν : Gaussian.UnitSupported ν) (hr : 0 < r) :
    (∫ z, Gaussian.density G.weight ν r z *
      max (2 * (Gaussian.normalizedCovariance G.weight ν r z).trace -
        ((Gaussian.normalizedCovariance G.weight ν r z) ^ 2).trace - (G.k : ℝ)) 0) ≤
      (2 * (2 * (d : ℝ)) ^ G.k / ((G.k + 2).factorial : ℝ)) *
        ∫ a, SimplexId.W G.k (fun i j => a.2 i (.inl j))
          ∂Shell.joint (ν.map (scale G r)) (G.k + 1) (Shell.reference (E d b)) := by
  let := Shell.marginal_probability (ν.map (scale G r)) (Shell.reference (E d b))
    Shell.reference_normalized
  refine (integral_density_covariance G hν hr
    (fun A => max (2 * A.trace - (A ^ 2).trace - (G.k : ℝ)) 0)).trans_le ?_
  have hw := integrable_W G hν hr G.k
  rw [Shell.joint] at hw ⊢
  rw [Measure.integral_compProd hw]
  exact SimplexId.integral_excess_le_integral_W
    (κ := Shell.posterior (ν.map (scale G r))) G.k measurable_spatial
    ⟨1 / r, ae_of_all _ (posterior_bound G hν hr)⟩

end Vertical.Standardize
end
end
