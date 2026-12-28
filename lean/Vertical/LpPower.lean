-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports

@[expose] public section
noncomputable section

namespace Vertical.LpPower

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]
variable {μ σ : Measure X} {w : X → ℝ} {p q K : ℝ} {F : Set X}

/-- Hölder's inequality lowers the exponent on a finite measure space,
with the sharp volume factor expressed using real powers. -/
theorem eLpNorm_lower [IsFiniteMeasure σ]
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    eLpNorm w (ENNReal.ofReal q) σ ≤
      eLpNorm w (ENNReal.ofReal p) σ *
        ENNReal.ofReal ((σ.real Set.univ) ^ (1 / q - 1 / p)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  have he : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp)
  have hσ : 0 ≤ σ.real Set.univ := measureReal_nonneg
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := w) (μ := σ) (ENNReal.ofReal_le_ofReal hqp)
    (ENNReal.ofReal_pos.mpr hq0)
  rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le] at h
  rw [← ENNReal.ofReal_rpow_of_nonneg hσ he,
    ofReal_measureReal (measure_ne_top σ Set.univ)]
  exact h

/-- Lowering an explicit real upper bound for the Lp norm. -/
theorem eLpNorm_lower_bound [IsFiniteMeasure σ]
    (hq : 1 ≤ q) (hqp : q ≤ p) (hK : 0 ≤ K)
    (hwK : eLpNorm w (ENNReal.ofReal p) σ ≤ ENNReal.ofReal K) :
    eLpNorm w (ENNReal.ofReal q) σ ≤
      ENNReal.ofReal (K * (σ.real Set.univ) ^ (1 / q - 1 / p)) := by
  rw [ENNReal.ofReal_mul hK]
  exact (eLpNorm_lower (σ := σ) (w := w) hq hqp).trans
    (mul_le_mul_left hwK _)

/-- The mass of a measurable set under a nonnegative density is the
L1 norm of that density with respect to the restricted measure. -/
theorem measure_eq_eLpNorm_one_restrict
    (hw : Measurable w) (hw0 : 0 ≤ w)
    (hμ : μ = σ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hF : MeasurableSet F) :
    μ F = eLpNorm w 1 (σ.restrict F) := by
  have hwm : AEStronglyMeasurable w (σ.restrict F) :=
    hw.aestronglyMeasurable
  rw [hμ, withDensity_apply _ hF, eLpNorm_one_eq_lintegral_eNorm hwm]
  apply lintegral_congr
  intro x
  exact (Real.eNorm_eq_ofReal (hw0 x)).symm

/-- Hölder's mass estimate in the extended nonnegative reals.
Only the reference volume of F needs to be finite. -/
theorem measure_le_of_density
    (hp : 1 < p) (hK : 0 ≤ K)
    (hw : Measurable w) (hw0 : 0 ≤ w)
    (hμ : μ = σ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hwK : eLpNorm w (ENNReal.ofReal p) σ ≤ ENNReal.ofReal K)
    (hF : MeasurableSet F) (hfin : σ F < ∞) :
    μ F ≤ ENNReal.ofReal (K * (σ.real F) ^ (1 - 1 / p)) := by
  let _ : IsFiniteMeasure (σ.restrict F) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hrestr :
      eLpNorm w (ENNReal.ofReal p) (σ.restrict F) ≤ ENNReal.ofReal K :=
    (eLpNorm_restrict_le w (ENNReal.ofReal p) σ F).trans hwK
  have h := eLpNorm_lower_bound
    (σ := σ.restrict F) (w := w) (q := 1) le_rfl hp.le hK hrestr
  rw [ENNReal.ofReal_one, one_div_one, measureReal_restrict_apply_univ] at h
  rw [measure_eq_eLpNorm_one_restrict hw hw0 hμ hF]
  exact h

/-- A density with Lp norm at most K gives the concentration power
1 - 1 / p on every measurable set of finite reference volume. -/
theorem measureReal_le_of_exists_density
    (hp : 1 < p) (hK : 0 ≤ K)
    (hdens : ∃ w : X → ℝ,
      Measurable w ∧ 0 ≤ w ∧
      μ = σ.withDensity (fun x => ENNReal.ofReal (w x)) ∧
      eLpNorm w (ENNReal.ofReal p) σ ≤ ENNReal.ofReal K)
    (hF : MeasurableSet F) (hfin : σ F < ∞) :
    (μ.real F) ≤ K * (σ.real F) ^ (1 - 1 / p) := by
  obtain ⟨w, hw, hw0, hμ, hwK⟩ := hdens
  have h := measure_le_of_density hp hK hw hw0 hμ hwK hF hfin
  have hnonneg : 0 ≤ K * (σ.real F) ^ (1 - 1 / p) :=
    mul_nonneg hK (Real.rpow_nonneg measureReal_nonneg _)
  rw [measureReal_def μ F]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg h

end Vertical.LpPower

end
