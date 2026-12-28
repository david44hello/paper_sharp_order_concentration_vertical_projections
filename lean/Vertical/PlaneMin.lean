-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Definitions
public import Vertical.BoxCost

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Vertical.Plane
open BoxCost

variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)}
  {Q : Set (Point d b)} {p : Point d b} {L R : ℝ}

/-! ## Least squares through the spatial barycenter

We minimize the integrated squared residual of a contractive idempotent of trace
`k`. Every orthogonal projection of rank `k` is a competitor. Conversely, the
distance to the range of any competitor is at most its residual. This avoids
having to identify all contractive idempotents with orthogonal projections.
-/

/-- The spatial barycenter of the measure restricted to the box. -/
def barycenter (μ : Measure (Point d b)) (Q : Set (Point d b)) : Space d :=
  ⨍ p in Q, p.1 ∂μ

private theorem integrable_spatial {F : Type} [NormedAddCommGroup F]
    (hm : MeasurableSet Q) (hf : μ Q ≠ ∞) (hb : Bornology.IsBounded (Prod.fst '' Q))
    {f : Space d → F} (hc : Continuous f) :
    Integrable (fun p => f p.1) (μ.restrict Q) := by
  let : Fact (μ Q < ∞) := ⟨hf.lt_top⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound (hc.comp continuous_fst).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hm] with p hp
  exact hC _ (hR (mem_image_of_mem Prod.fst hp))

private abbrev Op (d : ℕ) := Space d →L[ℝ] Space d

private def candidates (G : Geometry d b) : Set (Op d) :=
  Metric.closedBall 0 1 ∩ {T | IsIdempotentElem T ∧
    LinearMap.trace ℝ (Space d) T.toLinearMap = (G.k : ℝ)}

private theorem candidates_compact (G : Geometry d b) : IsCompact (candidates G) := by
  have ht : Continuous (fun T : Op d => LinearMap.trace ℝ (Space d) T.toLinearMap) :=
    ((LinearMap.trace ℝ (Space d)).comp (ContinuousLinearMap.coeLM ℝ :
      Op d →ₗ[ℝ] Space d →ₗ[ℝ] Space d)).continuous_of_finiteDimensional
  exact (isCompact_closedBall _ _).inter_right
    ((isClosed_eq (continuous_id'.mul continuous_id') continuous_id').inter
      (isClosed_eq ht continuous_const))

private theorem trace_range {T : Op d} (ht : IsIdempotentElem T) :
    LinearMap.trace ℝ (Space d) T.toLinearMap =
      (Module.finrank ℝ T.toLinearMap.range : ℝ) :=
  (LinearMap.IsIdempotentElem.isProj_range _
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap ht)).trace

private theorem star_mem {V : Submodule ℝ (Space d)} (hV : Module.finrank ℝ V = G.k) :
    V.starProjection ∈ candidates G := by
  refine ⟨?_, V.isIdempotentElem_starProjection, ?_⟩
  · simpa [Metric.mem_closedBall] using V.starProjection_norm_le
  · rw [trace_range V.isIdempotentElem_starProjection, V.range_starProjection, hV]

private def residual (T : Op d) : Op d := ContinuousLinearMap.id ℝ _ - T

private def energy (μ : Measure (Point d b)) (Q : Set (Point d b)) (a : Space d)
    (T : Op d) : ℝ :=
  ∫ p in Q, ‖residual T (p.1 - a)‖ ^ 2 ∂μ

private theorem energy_integrable (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) (T : Op d) :
    Integrable (fun p => ‖residual T (p.1 - a)‖ ^ 2) (μ.restrict Q) :=
  integrable_spatial hm hf hb (f := fun x => ‖residual T (x - a)‖ ^ 2) (by fun_prop)

private theorem energy_continuousOn (G : Geometry d b) (hm : MeasurableSet Q)
    (hf : μ Q ≠ ∞) (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) :
    ContinuousOn (energy μ Q a) (candidates G) := by
  refine continuousOn_of_dominated (μ := μ.restrict Q)
    (F := fun T p => ‖residual T (p.1 - a)‖ ^ 2)
    (bound := fun p => (2 * ‖p.1 - a‖) ^ 2)
    (fun T _ => (energy_integrable hm hf hb a T).aestronglyMeasurable) ?_
    (integrable_spatial hm hf hb (f := fun x => (2 * ‖x - a‖) ^ 2) (by fun_prop)) ?_
  · intro T hT
    have hn : ‖T‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hT.1
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    let x := p.1 - a
    change ‖x - T x‖ ≤ 2 * ‖x‖
    have h := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
    linarith [norm_sub_le x (T x)]
  · refine Filter.Eventually.of_forall fun p => Continuous.continuousOn ?_
    change Continuous (fun T : Op d => ‖p.1 - a - T (p.1 - a)‖ ^ 2)
    fun_prop

private theorem energy_barycenter_le (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) (T : Op d) :
    energy μ Q (barycenter μ Q) T ≤ energy μ Q a T := by
  let : Fact (μ Q < ∞) := ⟨hf.lt_top⟩
  let c := barycenter μ Q
  let v := residual T (c - a)
  let f := fun p : Point d b => residual T (p.1 - c)
  have hg : Integrable (fun p => p.1 - c) (μ.restrict Q) :=
    integrable_spatial hm hf hb (f := fun x => x - c) (by fun_prop)
  have hi : Integrable f (μ.restrict Q) := (residual T).integrable_comp hg
  have hz : ∫ p in Q, f p ∂μ = 0 := by
    rw [show f = fun p => residual T (p.1 - c) from rfl,
      (residual T).integral_comp_comm hg,
      show (∫ p in Q, p.1 - c ∂μ) = 0 from integral_sub_average (μ.restrict Q) Prod.fst,
      map_zero]
  have he : (∫ p in Q, ‖f p‖ ^ 2 + 2 * inner ℝ v (f p) ∂μ) = energy μ Q c T := by
    rw [integral_add (energy_integrable hm hf hb c T)
      ((hi.const_inner (𝕜 := ℝ) v).const_mul 2), integral_const_mul, integral_inner hi,
      hz, inner_zero_right, mul_zero, add_zero]
    rfl
  rw [← show (∫ p in Q, ‖f p‖ ^ 2 + 2 * inner ℝ v (f p) ∂μ) =
    energy μ Q (barycenter μ Q) T from he]
  refine integral_mono ((energy_integrable hm hf hb c T).add
    ((hi.const_inner (𝕜 := ℝ) v).const_mul 2)) (energy_integrable hm hf hb a T) ?_
  intro p
  change ‖f p‖ ^ 2 + 2 * inner ℝ v (f p) ≤ ‖residual T (p.1 - a)‖ ^ 2
  have heq : residual T (p.1 - a) = v + f p := by
    rw [show p.1 - a = (c - a) + (p.1 - c) by abel, map_add]
  rw [heq, norm_add_sq_real]
  linarith [sq_nonneg ‖v‖]

private theorem planeCost_eq_energy (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) (V : Submodule ℝ (Space d)) :
    Geometry.planeCost μ Q a V = ENNReal.ofReal (energy μ Q a V.starProjection) := by
  unfold energy Geometry.planeCost
  rw [ofReal_integral_eq_lintegral_ofReal (energy_integrable hm hf hb a V.starProjection)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun p => ?_
  rw [← V.dist_starProjection_eq_infDist, dist_eq_norm]
  rfl

theorem planeCost_ne_top (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) (V : Submodule ℝ (Space d)) :
    Geometry.planeCost μ Q a V ≠ ∞ := by
  rw [planeCost_eq_energy hm hf hb]
  exact ENNReal.ofReal_ne_top

private theorem planeCost_range_le (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) (a : Space d) (T : Op d) :
    Geometry.planeCost μ Q a T.toLinearMap.range ≤ ENNReal.ofReal (energy μ Q a T) := by
  unfold energy Geometry.planeCost
  rw [ofReal_integral_eq_lintegral_ofReal (energy_integrable hm hf hb a T)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2)
  let x := p.1 - a
  have h := Metric.infDist_le_dist_of_mem (x := x)
    (show T x ∈ (T.toLinearMap.range : Set (Space d)) from ⟨x, rfl⟩)
  rw [dist_eq_norm] at h
  exact h

/-- A minimizing affine plane, with its offset specified explicitly. -/
structure IsMinimizer (G : Geometry d b) (μ : Measure (Point d b)) (Q : Set (Point d b))
    (a : Space d) (V : Submodule ℝ (Space d)) : Prop where
  rank : Module.finrank ℝ V = G.k
  le : ∀ (z : Space d) (W : Submodule ℝ (Space d)), Module.finrank ℝ W = G.k →
    Geometry.planeCost μ Q a V ≤ Geometry.planeCost μ Q z W

/-- Least squares has a minimizer through the spatial barycenter, even at rank zero.
The conclusion also holds in the zero-mass case. -/
theorem exists_minimizer (G : Geometry d b) (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) :
    ∃ V, IsMinimizer G μ Q (barycenter μ Q) V := by
  obtain ⟨V, hV⟩ := exists_direction G
  obtain ⟨T, hT, hmin⟩ := (candidates_compact G).exists_isMinOn
    ⟨V.starProjection, star_mem hV⟩ (energy_continuousOn G hm hf hb (barycenter μ Q))
  refine ⟨T.toLinearMap.range, ?_, ?_⟩
  · have hr := (trace_range hT.2.1).symm.trans hT.2.2
    exact_mod_cast hr
  · intro z W hW
    rw [planeCost_eq_energy hm hf hb z W]
    exact (planeCost_range_le hm hf hb _ T).trans (ENNReal.ofReal_le_ofReal
      ((hmin (star_mem hW)).trans (energy_barycenter_le hm hf hb z W.starProjection)))

variable {a : Space d} {V : Submodule ℝ (Space d)}

theorem IsMinimizer.eq_iInf (h : IsMinimizer G μ Q a V) :
    Geometry.planeCost μ Q a V =
      ⨅ (z : Space d) (W : Submodule ℝ (Space d)) (_ : Module.finrank ℝ W = G.k),
        Geometry.planeCost μ Q z W := by
  exact le_antisymm (le_iInf fun z => le_iInf fun W => le_iInf (h.le z W))
    (iInf_le_of_le a (iInf_le_of_le V (iInf_le_of_le h.rank le_rfl)))

theorem IsMinimizer.boxCost_eq (h : IsMinimizer G μ Q a V) (L : ℝ) :
    boxCost G μ Q L = ENNReal.ofReal (L ^ (-G.dim - 2)) * Geometry.planeCost μ Q a V := by
  unfold boxCost
  exact le_antisymm (iInf_le_of_le a (iInf_le_of_le V (iInf_le_of_le h.rank le_rfl)))
    (le_iInf fun z => le_iInf fun W => le_iInf fun hW => mul_le_mul_right (h.le z W hW) _)

theorem IsMinimizer.boxCostReal_eq (h : IsMinimizer G μ Q a V) (hL : 0 < L) :
    boxCostReal G μ Q L = L ^ (-G.dim - 2) * (Geometry.planeCost μ Q a V).toReal := by
  rw [boxCostReal, h.boxCost_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The closed spatial ball about any point of the box that contains the
spatial image also contains the barycenter. -/
theorem norm_sub_barycenter_le (hm : MeasurableSet Q) (hf : μ Q ≠ ∞) (h0 : μ Q ≠ 0)
    (hR : ∀ q ∈ Q, ‖q.1 - p.1‖ ≤ R) :
    ‖p.1 - barycenter μ Q‖ ≤ R := by
  have hsub : Prod.fst '' Q ⊆ Metric.closedBall p.1 R := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hR q hq
  have hi : IntegrableOn Prod.fst Q μ :=
    integrable_spatial hm hf (Metric.isBounded_closedBall.subset hsub) (f := id) continuous_id
  have hc : barycenter μ Q ∈ Metric.closedBall p.1 R :=
    (convex_closedBall p.1 R).set_average_mem Metric.isClosed_closedBall h0 hf
      ((ae_restrict_mem hm).mono fun q hq => hsub (mem_image_of_mem Prod.fst hq)) hi
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hc

/-- The infimum written directly using the paper's parameterization. -/
theorem exists_planeCost_eq_iInf (G : Geometry d b) (hm : MeasurableSet Q) (hf : μ Q ≠ ∞)
    (hb : Bornology.IsBounded (Prod.fst '' Q)) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = G.k ∧
      Geometry.planeCost μ Q (barycenter μ Q) V =
        ⨅ (z : Space d) (W : Submodule ℝ (Space d)) (_ : Module.finrank ℝ W = G.k),
          Geometry.planeCost μ Q z W := by
  obtain ⟨V, hV⟩ := exists_minimizer G hm hf hb
  exact ⟨V, hV.rank, hV.eq_iInf⟩

end Vertical.Plane
