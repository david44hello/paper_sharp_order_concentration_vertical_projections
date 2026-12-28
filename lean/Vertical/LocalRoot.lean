-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
public import Vertical.LocalSum

@[expose] public section

noncomputable section

namespace Vertical.LocalRoot

open MeasureTheory Filter
open scoped ENNReal Topology

/-!
The one-step estimate and the weighted telescope from Lemma 3.1.
The finite estimates require no convergence hypotheses.

-/

variable {X : Type*} [MeasurableSpace X]

/-- The squared norm of the weighted function. -/
def energy (μ : Measure X) (ψ u : X → ℝ) : ℝ :=
  ∫ x, ψ x ^ (2 : ℝ) * u x ^ (2 : ℝ) ∂μ

/-- The squared norm of an increment. -/
def jump (μ : Measure X) (u v : X → ℝ) : ℝ :=
  ∫ x, (u x - v x) ^ (2 : ℝ) ∂μ

theorem energy_nonneg (μ : Measure X) (ψ u : X → ℝ) :
    0 ≤ energy μ ψ u := by
  simp only [energy, Real.rpow_two]
  exact integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem jump_nonneg (μ : Measure X) (u v : X → ℝ) :
    0 ≤ jump μ u v := by
  simp only [jump, Real.rpow_two]
  exact integral_nonneg fun x => sq_nonneg _

variable {μ : Measure X}

private theorem memLp_of_bounds [IsFiniteMeasure μ]
    {p : ℝ≥0∞} {f : X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hb : ∃ C : ℝ, ∀ x, f x ≤ C) :
    MemLp f p μ := by
  obtain ⟨C, hC⟩ := hb
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact ae_of_all μ fun x => by
    rw [Real.norm_of_nonneg (hf₀ x)]
    exact hC x

private theorem energy_integrable {ψ u : X → ℝ}
    (hψ : MemLp ψ ⊤ μ) (hu : MemLp u 2 μ) :
    Integrable (fun x => ψ x ^ (2 : ℝ) * u x ^ (2 : ℝ)) μ := by
  have h : MemLp (fun x => ψ x * u x) 2 μ := hψ.mul hu
  simpa only [Real.rpow_two, mul_pow] using h.integrable_sq

/--
Integral Cauchy–Schwarz with one weighted factor.

This specializes [Mathlib's integral Hölder inequality](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1082)
to the conjugate exponents two and two.
-/
theorem cross_bound {u v ψ w : X → ℝ}
    (hd : MemLp (fun x => u x - v x) 2 μ)
    (hw : MemLp (fun x => ψ x * w x) 2 μ) :
    (∫ x, ‖u x - v x‖ * ‖ψ x * w x‖ ∂μ) ≤
      Real.sqrt (jump μ u v) * Real.sqrt (energy μ ψ w) := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := fun x => u x - v x)
    (g := fun x => ψ x * w x)
    Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hd)
    (by simpa only [ENNReal.ofReal_ofNat] using hw)
  simpa only [jump, energy, Real.sqrt_eq_rpow, Real.norm_eq_abs,
    Real.rpow_two, sq_abs, mul_pow] using h

/-- Pointwise estimate after subtracting the lower weight. -/
private theorem pointwise_bound (u v : ℝ) {p q a : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hpq : q ≤ p) (hδ : p - q ≤ a) :
    ‖(p ^ (2 : ℝ) * u ^ (2 : ℝ) - p ^ (2 : ℝ) * v ^ (2 : ℝ)) -
      (q ^ (2 : ℝ) * u ^ (2 : ℝ) - q ^ (2 : ℝ) * v ^ (2 : ℝ))‖ ≤
      2 * a * (‖u - v‖ * ‖p * u‖ + ‖u - v‖ * ‖p * v‖) := by
  have hp : 0 ≤ p := hq.trans hpq
  have hw : |(p - q) * (p + q)| ≤ 2 * a * p := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hpq),
      abs_of_nonneg (add_nonneg hp hq)]
    calc
      (p - q) * (p + q) ≤ a * (p + p) :=
        mul_le_mul hδ (add_le_add (le_refl p) hpq)
          (add_nonneg hp hq) ha
      _ = 2 * a * p := by ring
  have hid :
      (p ^ (2 : ℝ) * u ^ (2 : ℝ) - p ^ (2 : ℝ) * v ^ (2 : ℝ)) -
        (q ^ (2 : ℝ) * u ^ (2 : ℝ) - q ^ (2 : ℝ) * v ^ (2 : ℝ)) =
        (p - q) * (p + q) * ((u - v) * (u + v)) := by
    simp only [Real.rpow_two]
    ring
  rw [hid]
  simp only [Real.norm_eq_abs]
  rw [abs_mul ((p - q) * (p + q)) ((u - v) * (u + v)),
    abs_mul (u - v) (u + v)]
  calc
    |(p - q) * (p + q)| * (|u - v| * |u + v|) ≤
        2 * a * p * (|u - v| * (|u| + |v|)) :=
      mul_le_mul hw
        (mul_le_mul_of_nonneg_left (abs_add_le u v) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by positivity)
    _ = 2 * a * (|u - v| * |p * u| + |u - v| * |p * v|) := by
      rw [abs_mul p u, abs_mul p v, abs_of_nonneg hp]
      ring

/-- Cancel the sum of the roots, including the case where both vanish. -/
private theorem cancel_roots {A B c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : |A - B| ≤ c * (Real.sqrt A + Real.sqrt B)) :
    |Real.sqrt A - Real.sqrt B| ≤ c := by
  by_cases hp : 0 < Real.sqrt A + Real.sqrt B
  · have hid :
        A - B =
          (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) := by
      nlinarith only [Real.sq_sqrt hA, Real.sq_sqrt hB]
    rw [hid, abs_mul, abs_of_pos hp] at h
    exact le_of_mul_le_mul_right h hp
  · have he : Real.sqrt A = Real.sqrt B := by
      linarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
    rw [he, sub_self, abs_zero]
    exact hc

/--
The hypotheses for one comparison. The lower weight may depend on the
step. Its matching identity is the cancellation supplied by averaging
on the parent boxes.
-/
structure Step (μ : Measure X) (ψ u v : X → ℝ) (a : ℝ) : Prop where
  mem_u : MemLp u 2 μ
  mem_v : MemLp v 2 μ
  mem_ψ : MemLp ψ ⊤ μ
  nonneg : 0 ≤ a
  matching : ∃ ψ₀ : X → ℝ, MemLp ψ₀ ⊤ μ ∧
    (∀ᵐ x ∂μ, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ ψ x ∧ ψ x - ψ₀ x ≤ a) ∧
    energy μ ψ₀ u = energy μ ψ₀ v

/--
The one-step estimate in its square-integrable form.
The functions `u` and `v` may have either sign.
-/
theorem Step.estimate {ψ u v : X → ℝ} {a : ℝ}
    (s : Step μ ψ u v a) :
    |Real.sqrt (energy μ ψ u) - Real.sqrt (energy μ ψ v)| ≤
      2 * a * Real.sqrt (jump μ u v) := by
  obtain ⟨ψ₀, hψ₀, hcut, hcancel⟩ := s.matching
  let R (φ : X → ℝ) (x : X) :=
    φ x ^ (2 : ℝ) * u x ^ (2 : ℝ) -
      φ x ^ (2 : ℝ) * v x ^ (2 : ℝ)
  have hR (φ : X → ℝ) (hφ : MemLp φ ⊤ μ) :
      Integrable (R φ) μ ∧
        (∫ x, R φ x ∂μ) = energy μ φ u - energy μ φ v := by
    have hu := energy_integrable hφ s.mem_u
    have hv := energy_integrable hφ s.mem_v
    exact ⟨hu.sub hv, integral_sub hu hv⟩
  have hsub :
      (∫ x, R ψ x - R ψ₀ x ∂μ) =
        energy μ ψ u - energy μ ψ v := by
    rw [integral_sub (hR ψ s.mem_ψ).1 (hR ψ₀ hψ₀).1,
      (hR ψ s.mem_ψ).2, (hR ψ₀ hψ₀).2, hcancel, sub_self, sub_zero]
  have hd : MemLp (fun x => u x - v x) 2 μ :=
    s.mem_u.sub s.mem_v
  have hpu : MemLp (fun x => ψ x * u x) 2 μ :=
    s.mem_ψ.mul s.mem_u
  have hpv : MemLp (fun x => ψ x * v x) 2 μ :=
    s.mem_ψ.mul s.mem_v
  let T (w : X → ℝ) (x : X) := ‖u x - v x‖ * ‖ψ x * w x‖
  have iu : Integrable (T u) μ := hd.norm.integrable_mul hpu.norm
  have iv : Integrable (T v) μ := hd.norm.integrable_mul hpv.norm
  have h :
      ‖∫ x, R ψ x - R ψ₀ x ∂μ‖ ≤
        ∫ x, 2 * a * (T u x + T v x) ∂μ := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact (iu.add iv).const_mul (2 * a)
    · filter_upwards [hcut] with x hx
      exact pointwise_bound (u x) (v x) s.nonneg hx.1 hx.2.1 hx.2.2
  rw [hsub, Real.norm_eq_abs, integral_const_mul, integral_add iu iv] at h
  have h2a : 0 ≤ 2 * a := mul_nonneg (by norm_num) s.nonneg
  refine cancel_roots (energy_nonneg μ ψ u) (energy_nonneg μ ψ v)
    (mul_nonneg h2a (Real.sqrt_nonneg (jump μ u v))) ?_
  refine h.trans ?_
  rw [mul_assoc (2 * a) (Real.sqrt (jump μ u v)),
    mul_add (Real.sqrt (jump μ u v))]
  -- Apply integral Cauchy–Schwarz separately to the two summands.
  exact mul_le_mul_of_nonneg_left
    (add_le_add (cross_bound hd hpu) (cross_bound hd hpv)) h2a

/--
Lemma 3.1, one step on a finite measure space.

The nonnegativity of `ψ` and the upper bound on `ψ₀` follow from the
ordering of the two weights.
-/
theorem oneStep [IsFiniteMeasure μ] {u v ψ ψ₀ : X → ℝ} {a : ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hψ : Measurable ψ) (hψ₀ : Measurable ψ₀)
    (hu₀ : ∀ x, 0 ≤ u x) (hv₀ : ∀ x, 0 ≤ v x)
    (h₀ : ∀ x, 0 ≤ ψ₀ x)
    (bu : ∃ C : ℝ, ∀ x, u x ≤ C)
    (bv : ∃ C : ℝ, ∀ x, v x ≤ C)
    (bψ : ∃ C : ℝ, ∀ x, ψ x ≤ C)
    (ha : 0 ≤ a)
    (hle : ∀ x, ψ₀ x ≤ ψ x)
    (hδ : ∀ x, ψ x - ψ₀ x ≤ a)
    (hcancel :
      (∫ x, ψ₀ x ^ (2 : ℝ) * u x ^ (2 : ℝ) ∂μ) =
        ∫ x, ψ₀ x ^ (2 : ℝ) * v x ^ (2 : ℝ) ∂μ) :
    |Real.sqrt (∫ x, ψ x ^ (2 : ℝ) * u x ^ (2 : ℝ) ∂μ) -
      Real.sqrt (∫ x, ψ x ^ (2 : ℝ) * v x ^ (2 : ℝ) ∂μ)| ≤
      2 * a * Real.sqrt (∫ x, (u x - v x) ^ (2 : ℝ) ∂μ) := by
  have hψn : ∀ x, 0 ≤ ψ x := fun x => (h₀ x).trans (hle x)
  have bψ₀ : ∃ C : ℝ, ∀ x, ψ₀ x ≤ C := by
    obtain ⟨C, hC⟩ := bψ
    exact ⟨C, fun x => (hle x).trans (hC x)⟩
  have s : Step μ ψ u v a := by
    refine ⟨memLp_of_bounds hu hu₀ bu,
      memLp_of_bounds hv hv₀ bv,
      memLp_of_bounds hψ hψn bψ, ha, ?_⟩
    refine ⟨ψ₀, memLp_of_bounds hψ₀ h₀ bψ₀, ?_, hcancel⟩
    exact ae_of_all μ fun x => ⟨h₀ x, hle x, hδ x⟩
  exact s.estimate

/-! ## Finite telescoping -/

variable {ψ : X → ℝ} {u : ℕ → X → ℝ} {a : ℕ → ℝ}

/-! ## The dyadic weights of Lemma 3.1 -/

def dyadic (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(j : ℝ) / 2)

theorem dyadic_nonneg (j : ℕ) : 0 ≤ dyadic j :=
  Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _

theorem dyadic_sq (j : ℕ) :
    dyadic j ^ (2 : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := by
  unfold dyadic
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-(j : ℝ) / 2) * 2 = -(j : ℝ) by ring]

theorem hasSum_dyadic :
    HasSum dyadic (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹ := by
  have h₀ : 0 ≤ (2 : ℝ) ^ ((-1 : ℝ) / 2) :=
    Real.rpow_nonneg (by norm_num) _
  have h₁ : (2 : ℝ) ^ ((-1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have he (j : ℕ) :
      (-1 : ℝ) / 2 * (j : ℝ) = -(j : ℝ) / 2 := by ring
  have h := hasSum_geometric_of_lt_one h₀ h₁
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), he] at h
  exact h

/-- Interpolate the uniform and geometric bounds on the oscillation. -/
theorem dyadic_majorant {η C b : ℝ} {j : ℕ}
    (hη : 0 ≤ η) (hb : 0 ≤ b)
    (h₁ : b ≤ η) (h₂ : b ≤ C * (2 : ℝ) ^ (-(j : ℝ))) :
    b ^ (2 : ℝ) ≤ (η * C) * dyadic j ^ (2 : ℝ) := by
  rw [dyadic_sq, Real.rpow_two, sq]
  calc
    b * b ≤ η * (C * (2 : ℝ) ^ (-(j : ℝ))) :=
      mul_le_mul h₁ h₂ hb hη
    _ = η * C * (2 : ℝ) ^ (-(j : ℝ)) := by ring

/--
Pass the dyadic estimate to a limit. In the manuscript the convergence
of the energies comes from averaging on shrinking boxes.
-/
theorem dyadic_telescope_limit {η C L : ℝ}
    (hs : ∀ j, Step μ ψ (u (j + 1)) (u j) (a j))
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (ha₁ : ∀ j, a j ≤ η)
    (ha₂ : ∀ j, a j ≤ C * (2 : ℝ) ^ (-(j : ℝ)))
    (hlim : Tendsto (fun n => energy μ ψ (u n)) atTop (𝓝 L))
    (hsum : Summable fun j =>
      dyadic j * jump μ (u (j + 1)) (u j)) :
    L ≤ 2 * energy μ ψ (u 0) +
      8 * (η * C) * (1 - (2 : ℝ) ^ ((-1 : ℝ) / 2))⁻¹ *
        (∑' j, dyadic j * jump μ (u (j + 1)) (u j)) := by
  let q := (2 : ℝ) ^ ((-1 : ℝ) / 2)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow (j : ℕ) : q^j = dyadic j := by
    unfold q dyadic
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hfinite (n : ℕ) : energy μ ψ (u n) ≤
      2 * energy μ ψ (u 0) + 8 * (η * C) * (1-q)⁻¹ *
        ∑ j ∈ Finset.range n, dyadic j * jump μ (u (j+1)) (u j) := by
    have hj (j : ℕ) : a j ≤ Real.sqrt (η*C) * q^j := by
      rw [hpow]
      apply (sq_le_sq₀ (hs j).nonneg (mul_nonneg (Real.sqrt_nonneg _) (dyadic_nonneg j))).mp
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hη hC)]
      simpa only [Real.rpow_two] using dyadic_majorant hη (hs j).nonneg (ha₁ j) (ha₂ j)
    have ht := LocalSum.weighted_local
      (fun i => Real.sqrt (energy μ ψ (u i))) (fun i => jump μ (u (i+1)) (u i))
      2 (η*C) q (by norm_num) (mul_nonneg hη hC) hq h1
      (fun _ => jump_nonneg _ _ _) (Real.sqrt_nonneg _)
      (fun i => (hs i).estimate.trans (by
        rw [mul_assoc (2:ℝ) (Real.sqrt (η*C))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj i) (by norm_num))
          (Real.sqrt_nonneg _))) n
    simp only [Real.sq_sqrt (energy_nonneg _ _ _), hpow] at ht
    norm_num at ht
    exact ht
  exact le_of_tendsto_of_tendsto' hlim
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat)) hfinite

/-- The initial energy when the initial density is the box average. -/
theorem energy_const_on (μ ν : Measure X) (F : Set X) (ψ : X → ℝ) :
    energy (μ.restrict F) ψ
      (fun _ => Real.sqrt ((ν.real F) / (μ.real F))) =
      (ν.real F) / (μ.real F) *
        (∫ x in F, ψ x ^ (2 : ℝ) ∂μ) := by
  have h : 0 ≤ (ν.real F) / (μ.real F) :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  unfold energy
  rw [integral_mul_const,
    Real.rpow_two (Real.sqrt ((ν.real F) / (μ.real F))),
    Real.sq_sqrt h, mul_comm]

end Vertical.LocalRoot

end

end
