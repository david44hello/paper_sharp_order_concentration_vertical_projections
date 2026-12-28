-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.MartMax

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Vertical.Mart
open GridGeometry

variable {d b : ℕ} {G : Geometry d b} {j : Shift d b} {μ : Measure (Point d b)}
  {g : Point d b → ℝ} {h k : ℕ} {a : Index d b} {x : Point d b}
  {r : Finset (Index d b)} {K : ℝ}

theorem measurable_maximal (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) : Measurable (maximal G j μ g) :=
  Measurable.iSup fun h => (measurable_avg G j μ g h).ennreal_ofReal

theorem avg_le_maximal (G : Geometry d b) (j : Shift d b) (μ : Measure (Point d b))
    (g : Point d b → ℝ) (h : ℕ) (x : Point d b) :
    ENNReal.ofReal (avg G j μ g h x) ≤ maximal G j μ g x :=
  le_iSup (fun k => ENNReal.ofReal (avg G j μ g k x)) h

theorem boxAvg_le_maximal (μ : Measure (Point d b)) (g : Point d b → ℝ)
    (hx : x ∈ box G j h a) :
    ENNReal.ofReal (boxAvg G j μ g h a) ≤ maximal G j μ g x := by
  rw [← avg_eq hx]
  exact avg_le_maximal G j μ g h x

theorem avg_le_toReal_maximal (hg : 0 ≤ g) (hx : maximal G j μ g x < ⊤) (h : ℕ) :
    avg G j μ g h x ≤ (maximal G j μ g x).toReal := by
  simpa only [ENNReal.toReal_ofReal (avg_nonneg hg)] using
    ENNReal.toReal_mono hx.ne (avg_le_maximal G j μ g h x)

theorem iSup_avg_eq (hg : 0 ≤ g) (hx : maximal G j μ g x < ⊤) :
    (⨆ h, avg G j μ g h x) = (maximal G j μ g x).toReal := by
  have hb : BddAbove (range (fun h => avg G j μ g h x)) :=
    ⟨_, forall_mem_range.mpr (avg_le_toReal_maximal hg hx)⟩
  refine le_antisymm (ciSup_le (avg_le_toReal_maximal hg hx)) ?_
  have hle : maximal G j μ g x ≤ ENNReal.ofReal (⨆ h, avg G j μ g h x) :=
    iSup_le fun h => ENNReal.ofReal_le_ofReal (le_ciSup hb h)
  have hn : 0 ≤ ⨆ h, avg G j μ g h x := (avg_nonneg hg).trans (le_ciSup hb 0)
  simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

namespace Input

variable [IsLocallyFiniteMeasure μ] (I : Input G j μ g K r)
include I

theorem lintegral_maximal_le :
    (∫⁻ x, maximal G j μ g x ∂μ) ≤ ENNReal.ofReal (2 * cost μ g K) := by
  let F := fun n x => ENNReal.ofReal (running G j μ g K r n x)
  have hmeas (n : ℕ) : Measurable (F n) := (I.running_step n).1.meas.ennreal_ofReal
  have hmono : Monotone F := fun _ _ hmn y =>
    ENNReal.ofReal_le_ofReal (running_mono G j μ g K r hmn y)
  have hle (x : Point d b) : maximal G j μ g x ≤ ⨆ n, F n x := by
    apply iSup_le
    intro h
    exact le_iSup_of_le (h+1) (ENNReal.ofReal_le_ofReal (avg_le_running K r h x))
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun n => ?_
  dsimp only [F]
  rw [← ofReal_integral_eq_lintegral_ofReal (I.running_int n)
    (.of_forall (I.running_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (I.running_le n)

theorem lintegral_maximal_lt_top : (∫⁻ x, maximal G j μ g x ∂μ) < ⊤ :=
  I.lintegral_maximal_le.trans_lt ENNReal.ofReal_lt_top

theorem ae_maximal_lt_top : ∀ᵐ x ∂μ, maximal G j μ g x < ⊤ :=
  ae_lt_top (measurable_maximal G j μ g) I.lintegral_maximal_lt_top.ne

theorem ae_iSup_avg_eq : (fun x => ⨆ h, avg G j μ g h x) =ᵐ[μ]
    fun x => (maximal G j μ g x).toReal := by
  filter_upwards [I.ae_maximal_lt_top] with x hx
  exact iSup_avg_eq I.weight.nonneg hx

theorem integrable_maximal : Integrable (fun x => (maximal G j μ g x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top (measurable_maximal G j μ g).aemeasurable
    I.lintegral_maximal_lt_top.ne

theorem integrable_iSup_avg : Integrable (fun x => ⨆ h, avg G j μ g h x) μ :=
  I.integrable_maximal.congr I.ae_iSup_avg_eq.symm

theorem integral_maximal_le :
    (∫ x, (maximal G j μ g x).toReal ∂μ) ≤ 2 * cost μ g K := by
  rw [integral_toReal (measurable_maximal G j μ g).aemeasurable I.ae_maximal_lt_top]
  have hc : 0 ≤ 2 * cost μ g K := mul_nonneg (by norm_num) (zero_le_one.trans I.one_le_cost)
  simpa only [ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top I.lintegral_maximal_le

theorem integral_iSup_avg_le :
    (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 2 * cost μ g K := by
  rw [integral_congr_ae I.ae_iSup_avg_eq]
  exact I.integral_maximal_le

theorem bounds : Summable (D G j μ g) ∧ Integrable (fun x => ⨆ h, avg G j μ g h x) μ ∧
    (∑' h, D G j μ g h) + (∫ x, ⨆ h, avg G j μ g h x ∂μ) ≤ 3 * cost μ g K := by
  refine ⟨I.summable_D, I.integrable_iSup_avg, ?_⟩
  have hm := I.integral_iSup_avg_le
  unfold cost at hm ⊢
  linarith only [hm, I.tsum_D_le]

end Input
end Vertical.Mart
