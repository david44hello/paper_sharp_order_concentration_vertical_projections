-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports

@[expose] public section
noncomputable section

namespace Vertical.GaussFTC

open Set MeasureTheory
open scoped Topology

/- The entropy gap needs continuity up to the endpoints, since an arbitrary
jump at 1 would invalidate the estimate. No endpoint regularity of m is needed.
-/

/-- A bounded correction to a monotone function can be removed before
passing to the endpoints. -/
theorem le_add_of_bounded_correction
    {a b B : ℝ} {f u : ℝ → ℝ}
    (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hu : ∀ x ∈ Ioo a b, 0 ≤ u x ∧ u x ≤ B)
    (hm : MonotoneOn (fun x => f x + u x) (Ioo a b)) :
    f a ≤ f b + B := by
  have hright (x : ℝ) (hx : x ∈ Ioo a b) : f x ≤ f b + B := by
    refine le_on_closure (s := Ioo x b)
      (f := fun _ => f x) (g := fun y => f y + B) (x := b)
      ?_ continuousOn_const ?_ ?_
    · intro y hy
      have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
      have hxy : f x + u x ≤ f y + u y := hm hx hy' hy.1.le
      change f x ≤ f y + B
      linarith only [hxy, (hu x hx).1, (hu y hy').2]
    · rw [closure_Ioo hx.2.ne]
      have hs : Icc x b ⊆ Icc a b :=
        fun _ hz => ⟨hx.1.le.trans hz.1, hz.2⟩
      exact (hf.mono hs).add_const B
    · rw [closure_Ioo hx.2.ne]
      exact ⟨hx.2.le, le_rfl⟩
  refine le_on_closure (s := Ioo a b)
    (f := f) (g := fun _ => f b + B) (x := a)
    hright ?_ continuousOn_const ?_
  · rw [closure_Ioo hab.ne]
    exact hf
  · rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩

/-- The integrated dimension deficit on an arbitrary positive interval.
The mean value comparison uses the primitive of `e r / r`, so neither
derivative is required to be continuous or separately integrable. -/
theorem integrated_gap_bound
    {a b d k : ℝ} {f m e f' m' : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (he : ContinuousOn e (Icc a b))
    (hm : ∀ r ∈ Ioo a b, 0 ≤ m r ∧ m r ≤ d)
    (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hm' : ∀ r ∈ Ioo a b, HasDerivAt m (m' r) r)
    (hdef : ∀ r ∈ Ioo a b, d - m r ≤ r * f' r)
    (herr : ∀ r ∈ Ioo a b, m r ≤ k + e r + r * m' r / 2) :
    f a - (d - k) * Real.log a ≤
      f b - (d - k) * Real.log b +
        (∫ r in a..b, e r / r) + d / 2 := by
  let g : ℝ → ℝ := fun r => e r / r
  have hg : ContinuousOn g (Icc a b) := by
    exact he.div continuousOn_id (fun r hr => (ha.trans_le hr.1).ne')
  have hi : IntegrableOn g (Icc a b) volume := hg.integrableOn_Icc
  let P : ℝ → ℝ := fun x => ∫ r in a..x, g r
  have hP : ContinuousOn P (Icc a b) := by
    have hi' : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab.le]
      exact hi
    have hc := intervalIntegral.continuousOn_primitive_interval hi'
    rw [uIcc_of_le hab.le] at hc
    exact hc
  have hP' (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt P (g r) r := by
    have hn : Icc a b ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hir : IntervalIntegrable g volume a r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact hg.mono (fun _ hx => ⟨hx.1, hx.2.trans hr.2.le⟩)
    exact intervalIntegral.integral_hasDerivAt_right hir
      ⟨Icc a b, hn, hi.integrable.aestronglyMeasurable⟩
      (hg.continuousAt hn)
  let F : ℝ → ℝ := fun r => f r - (d - k) * Real.log r + P r
  have hlog : ContinuousOn Real.log (Icc a b) := by
    intro r hr
    exact (Real.continuousAt_log (ha.trans_le hr.1).ne').continuousWithinAt
  have hF : ContinuousOn F (Icc a b) :=
    (hf.sub (hlog.const_mul (d - k))).add hP
  let D : ℝ → ℝ :=
    fun r => f' r - (d - k) * r⁻¹ + e r / r + m' r / 2
  have hD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun x => F x + m x / 2) (D r) r := by
    have hrpos : 0 < r := ha.trans hr.1
    have hlog' := (Real.hasDerivAt_log hrpos.ne').const_mul (d - k)
    exact (((hf' r hr).sub hlog').add (hP' r hr)).add
      ((hm' r hr).div_const 2)
  have hDnonneg (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ D r := by
    have hrpos : 0 < r := ha.trans hr.1
    have hs : 0 ≤ r * f' r - (d - k) + e r + r * m' r / 2 := by
      linarith only [hdef r hr, herr r hr]
    calc
      0 ≤ (r * f' r - (d - k) + e r + r * m' r / 2) / r :=
        div_nonneg hs hrpos.le
      _ = D r := by
        dsimp only [D]
        field_simp [hrpos.ne']
  have hmono : MonotoneOn (fun r => F r + m r / 2) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := D) (convex_Ioo a b) ?_ ?_ ?_
    · intro r hr
      exact (hD r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hD r (interior_subset hr)).hasDerivWithinAt
    · intro r hr
      exact hDnonneg r (interior_subset hr)
  have hu : ∀ r ∈ Ioo a b, 0 ≤ m r / 2 ∧ m r / 2 ≤ d / 2 := by
    intro r hr
    constructor
    · exact div_nonneg (hm r hr).1 (by norm_num)
    · exact div_le_div_of_nonneg_right (hm r hr).2 (by norm_num)
  have hle : F a ≤ F b + d / 2 :=
    le_add_of_bounded_correction (u := fun r => m r / 2)
      hab hF hu hmono
  simpa only [F, P, g, intervalIntegral.integral_same, add_zero] using hle

/-- Lemma 2.1, the one-variable analytic integration step for Gaussian
observations. The function `gap'` is the derivative of `hZ - hV`. -/
theorem lemma4_entropy_bound
    {hZ hV m e gap' m' : ℝ → ℝ}
    {r₀ d k C H : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hgap : ContinuousOn (fun r => hZ r - hV r) (Icc r₀ 1))
    (he : ContinuousOn e (Icc r₀ 1))
    (hm : ∀ r ∈ Ioo r₀ 1, 0 ≤ m r ∧ m r ≤ d)
    (hgap' : ∀ r ∈ Ioo r₀ 1,
      HasDerivAt (fun x => hZ x - hV x) (gap' r) r)
    (hm' : ∀ r ∈ Ioo r₀ 1, HasDerivAt m (m' r) r)
    (hdef : ∀ r ∈ Ioo r₀ 1, d - m r ≤ r * gap' r)
    (herr : ∀ r ∈ Ioo r₀ 1, m r ≤ k + e r + r * m' r / 2)
    (htop : hZ 1 - hV 1 ≤ C)
    (hbottom : (d - k) * Real.log r₀ - C * H ≤ hZ r₀) :
    -hV r₀ ≤ (2 * C + d / 2) * H + (∫ r in r₀..1, e r / r) := by
  have h := integrated_gap_bound
    (f := fun r => hZ r - hV r)
    hr₀ hr₁ hgap he hm hgap' hm' hdef herr
  simp only [Real.log_one, mul_zero, sub_zero] at h
  have hcost : 0 ≤ (C + d / 2) * (H - 1) :=
    mul_nonneg (add_nonneg hC (div_nonneg hd (by norm_num)))
      (sub_nonneg.mpr hH)
  linear_combination h + htop + hbottom + hcost

end Vertical.GaussFTC
end
