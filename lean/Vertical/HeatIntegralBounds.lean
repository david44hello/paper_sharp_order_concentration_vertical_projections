-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.Gaussian

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Vertical.HeatIntegral
open Vertical.Gaussian

/-!
Uniform bounds over a set of scales. We retain Gaussian decay even after
multiplication by arbitrary polynomial factors. This absorbs terms from
log densities and posterior derivatives. All bounds are for the volume
variable, including measurability at each fixed scale.
-/

variable {d b : ℕ} {S : Set ℝ}

def radius (z : P d b) : ℝ := 1 + ‖z‖

theorem one_le_radius (z : P d b) : 1 ≤ radius z := le_add_of_nonneg_right (norm_nonneg _)

theorem radius_pos (z : P d b) : 0 < radius z := zero_lt_one.trans_le (one_le_radius z)

structure Slow (S : Set ℝ) (F : ℝ → P d b → ℝ) : Prop where
  meas : ∀ r ∈ S, Measurable (F r)
  bound : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r ∈ S, ∀ z, |F r z| ≤ C * radius z ^ n

structure Rapid (S : Set ℝ) (F : ℝ → P d b → ℝ) : Prop where
  meas : ∀ r ∈ S, Measurable (F r)
  bound : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ r ∈ S, ∀ z,
    |F r z| * radius z ^ n * Real.exp (c * radius z ^ 2) ≤ C

scoped instance instHaarVolumeP : (volume : Measure (P d b)).IsAddHaarMeasure := by
  change ((volume : Measure (X d)).prod (volume : Measure (T b))).IsAddHaarMeasure
  infer_instance

section Algebra

variable {F G : ℝ → P d b → ℝ}

theorem Slow.const (c : ℝ) : Slow S (fun _ (_ : P d b) => c) :=
  ⟨fun _ _ => measurable_const, 0, |c|, abs_nonneg _, fun _ _ _ => by simp⟩

theorem Slow.param {a : ℝ → ℝ} (hS : IsCompact S) (ha : ContinuousOn a S) :
    Slow S (fun r (_ : P d b) => a r) := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn ha
  refine ⟨fun _ _ => measurable_const, 0, |C|, abs_nonneg _, fun r hr _ => ?_⟩
  simpa using (hC r hr).trans (le_abs_self _)

theorem slow_radius : Slow S (fun _ (z : P d b) => radius z) :=
  ⟨fun _ _ => by unfold radius; fun_prop, 1, 1, zero_le_one,
    fun _ _ z => by simp [abs_of_pos (radius_pos z)]⟩

theorem Slow.mono (hG : Slow S G) (hm : ∀ r ∈ S, Measurable (F r))
    (h : ∀ r ∈ S, ∀ z, |F r z| ≤ G r z) : Slow S F := by
  obtain ⟨n,C,hC,H⟩ := hG.bound
  exact ⟨hm, n, C, hC, fun r hr z => (h r hr z).trans ((le_abs_self _).trans (H r hr z))⟩

theorem Slow.abs (h : Slow S F) : Slow S (fun r z => |F r z|) := by
  obtain ⟨n,C,hC,H⟩ := h.bound
  exact ⟨fun r hr => (h.meas r hr).abs, n, C, hC, fun r hr z => by simpa using H r hr z⟩

theorem Slow.add (h : Slow S F) (g : Slow S G) : Slow S (fun r z => F r z + G r z) := by
  obtain ⟨n,C,hC,H⟩ := h.bound
  obtain ⟨m,D,hD,J⟩ := g.bound
  refine ⟨fun r hr => (h.meas r hr).add (g.meas r hr), max n m, C+D, add_nonneg hC hD,
    fun r hr z => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((H r hr z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_radius z) (le_max_left _ _)) hC))
    ((J r hr z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_radius z) (le_max_right _ _)) hD)))

theorem Slow.mul (h : Slow S F) (g : Slow S G) : Slow S (fun r z => F r z * G r z) := by
  obtain ⟨n,C,hC,H⟩ := h.bound
  obtain ⟨m,D,hD,J⟩ := g.bound
  refine ⟨fun r hr => (h.meas r hr).mul (g.meas r hr), n+m, C*D, mul_nonneg hC hD,
    fun r hr z => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm C D]
  exact mul_le_mul (H r hr z) (J r hr z) (abs_nonneg _) ((abs_nonneg _).trans (H r hr z))

theorem Slow.sub (h : Slow S F) (g : Slow S G) : Slow S (fun r z => F r z - G r z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((Slow.const (-1)).mul g)

theorem Slow.sq (h : Slow S F) : Slow S (fun r z => F r z ^ 2) := by
  simpa only [pow_two] using (h.mul h)

theorem Slow.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → P d b → ℝ}
    (h : ∀ i, Slow S (f i)) : Slow S (fun r z => ∑ i ∈ s, f i r z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Slow.const (d := d) (b := b) (S := S) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Rapid.congr (h : Rapid S G) (e : ∀ r ∈ S, ∀ z, F r z = G r z) : Rapid S F := by
  refine ⟨fun r hr => by rw [show F r = G r from funext (e r hr)]; exact h.meas r hr, ?_⟩
  intro n
  obtain ⟨c,hc,C,H⟩ := h.bound n
  exact ⟨c, hc, C, fun r hr z => by rw [e r hr]; exact H r hr z⟩

theorem Rapid.mono (h : Rapid S G) (hm : ∀ r ∈ S, Measurable (F r))
    (he : ∀ r ∈ S, ∀ z, |F r z| ≤ G r z) : Rapid S F := by
  refine ⟨hm, fun n => ?_⟩
  obtain ⟨c,hc,C,H⟩ := h.bound n
  refine ⟨c, hc, C, fun r hr z => ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((he r hr z).trans (le_abs_self _)) (pow_nonneg (radius_pos z).le _))
    (Real.exp_pos _).le).trans (H r hr z)

theorem Rapid.add (h : Rapid S F) (g : Rapid S G) : Rapid S (fun r z => F r z + G r z) := by
  refine ⟨fun r hr => (h.meas r hr).add (g.meas r hr), fun n => ?_⟩
  obtain ⟨c,hc,C,H⟩ := h.bound n
  obtain ⟨e,he,D,J⟩ := g.bound n
  refine ⟨min c e, lt_min hc he, C + D, fun r hr z => ?_⟩
  have hp := (radius_pos z).le
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
    (pow_nonneg hp n)) (Real.exp_pos _).le).trans
  rw [add_mul, add_mul]
  refine add_le_add (le_trans ?_ (H r hr z)) (le_trans ?_ (J r hr z))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by positivity)

theorem Rapid.mul (h : Rapid S F) (g : Slow S G) : Rapid S (fun r z => F r z * G r z) := by
  obtain ⟨m,D,hD,J⟩ := g.bound
  refine ⟨fun r hr => (h.meas r hr).mul (g.meas r hr), fun n => ?_⟩
  obtain ⟨c,hc,C,H⟩ := h.bound (m+n)
  refine ⟨c, hc, D*C, fun r hr z => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ |F r z| * (D * radius z ^ m) * radius z ^ n * Real.exp (c * radius z ^ 2) := by
      gcongr
      · exact pow_nonneg (radius_pos z).le _
      · exact J r hr z
    _ = D * (|F r z| * radius z ^ (m+n) * Real.exp (c * radius z ^ 2)) := by
      rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H r hr z) hD

theorem Slow.mulRapid (g : Slow S G) (h : Rapid S F) : Rapid S (fun r z => G r z * F r z) :=
  (h.mul g).congr fun _ _ _ => mul_comm _ _

theorem Rapid.sub (h : Rapid S F) (g : Rapid S G) : Rapid S (fun r z => F r z - G r z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((Slow.const (-1)).mulRapid g)

theorem Rapid.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → P d b → ℝ}
    (h : ∀ i, Rapid S (f i)) : Rapid S (fun r z => ∑ i ∈ s, f i r z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun _ => ⟨1, zero_lt_one, 0, by simp⟩⟩
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A single Gaussian envelope on the entire set of scales. -/
theorem Rapid.gaussian (h : Rapid S F) :
    ∃ (A c : ℝ), 0 < c ∧ ∀ r ∈ S, ∀ z, ‖F r z‖ ≤ Real.exp (A - c * radius z ^ 2) := by
  obtain ⟨c,hc,C,H⟩ := h.bound 0
  refine ⟨C,c,hc, fun r hr z => ?_⟩
  rw [Real.norm_eq_abs, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have he : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  simpa using (H r hr z).trans he

theorem Rapid.dominated (h : Rapid S F) :
    ∃ B : P d b → ℝ, Integrable B volume ∧ ∀ r ∈ S, ∀ z, ‖F r z‖ ≤ B z := by
  let n := Module.finrank ℝ (P d b) + 1
  have hi : Integrable (fun z : P d b => (1 + ‖z‖) ^ (-(n : ℝ))) volume :=
    integrable_one_add_norm (by simp [n])
  obtain ⟨c,hc,C,H⟩ := h.bound n
  refine ⟨_, hi.const_mul C, fun r hr z => ?_⟩
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (radius_pos z) n)).mpr
  have hp := (radius_pos z).le
  exact (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by positivity : 0 ≤ c * radius z ^ 2))).trans (H r hr z)

theorem Rapid.integrable (h : Rapid S F) {r : ℝ} (hr : r ∈ S) : Integrable (F r) volume := by
  obtain ⟨B,hB,H⟩ := h.dominated
  exact hB.mono' (h.meas r hr).aestronglyMeasurable (ae_of_all _ (H r hr))

theorem Rapid.hasDerivAt_integral (h : Rapid S F) (g : Rapid S G) {r : ℝ} (hr : S ∈ 𝓝 r)
    (hd : ∀ s ∈ S, ∀ z, HasDerivAt (fun t => F t z) (G s z) s) :
    HasDerivAt (fun s => ∫ z, F s z) (∫ z, G r z) r := by
  obtain ⟨B,hB,H⟩ := g.dominated
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hr
    (eventually_of_mem hr fun s hs => (h.meas s hs).aestronglyMeasurable)
    (h.integrable (mem_of_mem_nhds hr))
    (g.meas r (mem_of_mem_nhds hr)).aestronglyMeasurable
    (ae_of_all _ fun z s hs => H s hs z) hB (ae_of_all _ fun z s hs => hd s hs z)).2

end Algebra

end Vertical.HeatIntegral
