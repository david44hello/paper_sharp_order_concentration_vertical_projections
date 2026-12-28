-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.Gaussian
public import Vertical.Definitions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Vertical.GaussianLaw
open Gaussian

/-!
The noise is a fixed law on the same space as the signal. We work first in
ordinary product coordinates to identify Lebesgue volume and each conditional
law, including in dimension zero.
-/

/-- Product normal density against Lebesgue volume in ordinary coordinates. -/
theorem pi_gaussian_density {ι : Type} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) (v i)) =
      volume.withDensity (fun x : ι → ℝ =>
        ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs)]
  change (∫⁻ x in univ.pi s, ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (x i))
    ∂Measure.pi (fun _ : ι => (volume : Measure ℝ))) = _
  rw [Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (μ := fun i => volume.restrict (s i))
    (f := fun i => gaussianPDFReal (m i) (v i))
    (fun i => (integrable_gaussianPDFReal _ _).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) (v i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ (hv i) _).symm

def sqScale (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg _⟩

private theorem map_affine (m s : ℝ) :
    (gaussianReal 0 1).map (fun x => m + s * x) = gaussianReal m (sqScale s) := by
  rw [show (fun x : ℝ => m + s * x) = (m + ·) ∘ (s * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  rfl

variable {d b : ℕ}

def assemble (x : Index d b → ℝ) : P d b :=
  (WithLp.toLp 2 (fun j => x (.inl j)), fun i => x (.inr i))

@[simp] theorem coord_assemble (k : Index d b) (x : Index d b → ℝ) :
    coord k (assemble x) = x k := by cases k <;> rfl

theorem volume_assemble : MeasurePreserving (assemble (d := d) (b := b)) := by
  exact ((PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id
      (volume : Measure (T b)))).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Index d b => ℝ))

/-- Independent real standard normals, in the spatial and vertical blocks. -/
def noise (d b : ℕ) : Measure (P d b) :=
  (Measure.pi (fun _ : Index d b => gaussianReal 0 1)).map assemble

instance noise_probability : IsProbabilityMeasure (noise d b) :=
  by unfold noise; infer_instance

theorem noise_map_coord (k : Index d b) :
    (noise d b).map (coord k) = gaussianReal 0 1 := by
  rw [noise, Measure.map_map (continuous_coord k).measurable volume_assemble.measurable,
    show coord k ∘ assemble = Function.eval k from funext (coord_assemble k)]
  exact (measurePreserving_eval _ k).map_eq

variable (α : Fin b → ℝ) (r : ℝ)

/-- Observation on the fixed product space of input and independent noise. -/
def observe (a : P d b × P d b) : P d b :=
  (a.1.1 + r • a.2.1, fun i => a.1.2 i + r ^ α i * a.2.2 i)

@[fun_prop] theorem continuous_observe :
    Continuous (observe (d := d) α r) := by
  unfold observe
  fun_prop

theorem coord_observe (k : Index d b) (a : P d b × P d b) :
    coord k (observe α r a) = coord k a.1 + r ^ weight α k * coord k a.2 := by
  cases k <;> simp [coord, observe, weight]

variable {r}

theorem variance_eq_sq (hr : 0 < r) (k : Index d b) :
    Gaussian.variance α r k = (r ^ weight α k) ^ 2 := by
  unfold Gaussian.variance
  rw [mul_comm]
  simpa using Real.rpow_mul_natCast hr.le (weight α k) 2

theorem kernel_eq_pdf (hr : 0 < r) (z p : P d b) :
    kernel α r z p = ∏ k : Index d b,
      gaussianPDFReal (coord k p) (sqScale (r ^ weight α k)) (coord k z) := by
  rw [kernel_eq_prod α _ _ hr]
  apply Finset.prod_congr rfl
  intro k _
  rw [variance_eq_sq α hr, gaussianPDFReal,
    show (↑(sqScale (r ^ weight α k)) : ℝ) = (r ^ weight α k) ^ 2 from rfl,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    Real.sqrt_sq (Real.rpow_pos_of_pos hr _).le, sub_sq_comm,
    neg_div, div_eq_mul_inv, mul_comm]

/-- The conditional law given one input, relative to actual product volume. -/
theorem map_noise (hr : 0 < r) (p : P d b) :
    (noise d b).map (fun n => observe α r (p,n)) =
      volume.withDensity (fun z => ENNReal.ofReal (kernel α r z p)) := by
  let m := fun k => coord k p
  let s := fun k : Index d b => r ^ weight α k
  let f := fun k (x : ℝ) => m k + s k * x
  have hf : ∀ k, Measurable (f k) := by intro k; unfold f; fun_prop
  have hobs : Measurable (fun n => observe α r (p,n)) := by fun_prop
  have he : (fun n => observe α r (p,n)) ∘ assemble =
      assemble ∘ (fun x k => f k (x k)) := by
    funext x
    apply Prod.ext
    · ext j
      simp [assemble, f, s, m, observe, coord, weight]
    · rfl
  have hv : ∀ k, sqScale (s k) ≠ 0 := fun k =>
    ne_of_gt (show 0 < (s k) ^ 2 from sq_pos_of_pos (Real.rpow_pos_of_pos hr _))
  have hpi : (Measure.pi (fun _ : Index d b => gaussianReal 0 1)).map
      (fun x k => f k (x k)) =
      Measure.pi (fun k => gaussianReal (m k) (sqScale (s k))) := by
    rw [Measure.pi_map_pi (f := f) (fun k => (hf k).aemeasurable)]
    exact congrArg Measure.pi (funext fun k => map_affine (m k) (s k))
  have hc : Measurable (fun z => ENNReal.ofReal (kernel α r z p)) := by
    unfold kernel logFactor
    fun_prop
  have hfm : Measurable (fun (x : Index d b → ℝ) k => f k (x k)) :=
    .of_eval fun k => (hf k).comp (measurable_pi_apply k)
  rw [noise, Measure.map_map hobs volume_assemble.measurable, he,
    ← Measure.map_map volume_assemble.measurable hfm,
    hpi, pi_gaussian_density _ _ hv]
  ext u hu
  rw [Measure.map_apply volume_assemble.measurable hu,
    withDensity_apply _ (volume_assemble.measurable hu), withDensity_apply _ hu,
    ← volume_assemble.map_eq, setLIntegral_map hu hc volume_assemble.measurable]
  simp only [kernel_eq_pdf α hr, coord_assemble, s, m]

theorem noise_independent : iIndepFun (coord (d := d) (b := b)) (noise d b) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map fun k =>
    (continuous_coord k).measurable.aemeasurable).2
  simp only [noise_map_coord]
  rw [noise, Measure.map_map (Measurable.of_eval fun k => (continuous_coord k).measurable)
    volume_assemble.measurable,
    show (fun n k => coord k n) ∘ assemble = @id (Index d b → ℝ) by
      funext x k; exact coord_assemble k x, Measure.map_id]

theorem independent_input_noise (ν : Measure (P d b)) [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (ν.prod (noise d b)) :=
  indepFun_prod measurable_id measurable_id

/-- The volume integral corresponding to an expectation under a real density. -/
theorem integral_weight {E : Type} [MeasureSpace E] {w : E → ℝ}
    (hw : Measurable w) (hpos : ∀ z, 0 ≤ w z) (g : E → ℝ) :
    (∫ z, g z ∂volume.withDensity (fun z => ENNReal.ofReal (w z))) =
      ∫ z, w z * g z := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

theorem integrable_weight {E : Type} [MeasureSpace E] {w : E → ℝ}
    (hw : Measurable w) (hpos : ∀ z, 0 ≤ w z) (g : E → ℝ) :
    Integrable g (volume.withDensity (fun z => ENNReal.ofReal (w z))) ↔
      Integrable (fun z => w z * g z) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

theorem integral_one_of_probability {E : Type} [MeasureSpace E] {w : E → ℝ}
    (hw : Measurable w) (hpos : ∀ z, 0 ≤ w z)
    (h : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (w z)))) :
    (∫ z, w z) = 1 := by
  simpa using (integral_weight hw hpos (fun _ => 1)).symm

theorem measurable_kernel_obs (r : ℝ) (p : P d b) :
    Measurable (fun z => kernel α r z p) := by
  unfold kernel logFactor
  fun_prop

theorem integral_kernel (hr : 0 < r) (p : P d b) :
    (∫ z, kernel α r z p) = 1 := by
  apply integral_one_of_probability (measurable_kernel_obs α r p) (fun z => (kernel_pos _ _ _ _).le)
  rw [← map_noise α hr p]
  infer_instance

theorem integrable_kernel (hr : 0 < r) (p : P d b) :
    Integrable (fun z => kernel α r z p) volume :=
  .of_integral_ne_zero (by rw [integral_kernel α hr p]; exact one_ne_zero)

end Vertical.GaussianLaw
