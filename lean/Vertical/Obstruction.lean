-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Cover
public import Vertical.Main
public import Vertical.SharpFloor
public import Vertical.Flat

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open Filter
namespace Geometry
variable {d b : ℕ} {G : Geometry d b} {μ : Measure (Point d b)} {A M θ ε C : ℝ}

/-- The quantitative data required from the stopped construction, before dilution.
Both the mass and the target volumes are on the original scale. -/
def ThinProducts (G : Geometry d b) : Prop :=
  ∃ l U K : ℝ, 0 < l ∧ 0 < U ∧ 0 < K ∧
    ∀ N : ℕ, 2 ≤ N → ∃ μ : Measure (Point d b),
      G.Admissible μ l U (K * N) ∧ IsCompact μ.support ∧ G.patches μ ∧
      ∃ F : ℕ → Set (Target b), ∀ j, MeasurableSet (F j) ∧
        volume (F j) = (2⁻¹ : ℝ≥0∞) ^ (N*j) ∧
        (2⁻¹ : ℝ≥0∞) ^ j ≤ μ (Prod.snd ⁻¹' F j)

def fails (G : Geometry d b) (A M θ : ℝ) : Prop :=
  ∀ C > (0 : ℝ), ∃ σ, G.compactExample A M σ ∧ ¬ powerBound (σ.map Prod.snd) θ C

theorem compactExample.normalized {σ : Measure (Point d b)} (h : G.compactExample A M σ) :
    G.normalized A⁻¹ A M σ := by
  obtain ⟨μ, p, R, ha, _, _, hp, hR, hd, he⟩ := h
  exact ⟨μ, p, R, ha, hp, hR, hd, he⟩

lemma obstruct {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    {F : ℕ → Set (Target b)}
    (hf : ∀ j, MeasurableSet (F j) ∧ volume (F j) = (2⁻¹ : ℝ≥0∞) ^ (N*j) ∧
      (2⁻¹ : ℝ≥0∞) ^ j ≤ μ (Prod.snd ⁻¹' F j))
    (hθ : 1 / (N : ℝ) < θ) (hC : 0 ≤ C) :
    ¬ powerBound ((ENNReal.ofReal t • μ).map Prod.snd) θ C := by
  intro he
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ' := (div_lt_iff₀ hn).mp hθ
  have hp : 0 < θ := (by positivity : 0 < 1/(N:ℝ)).trans hθ
  let a := (2:ℝ)⁻¹ ^ ((N:ℝ)*θ)
  have ha : 0 < a := by unfold a; positivity
  have hlt : a < (2:ℝ)⁻¹ := by
    simpa [a] using Real.rpow_lt_rpow_of_exponent_gt (x := (2:ℝ)⁻¹)
      (by norm_num) (by norm_num) (show (1:ℝ) < N * θ by linarith)
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hlt)).eventually
    (eventually_gt_atTop (C / t))).exists
  rw [div_pow, div_lt_div_iff₀ ht (pow_pos ha j)] at hj
  obtain ⟨hF,hvol,hlower⟩ := hf j
  have hbound := he _ hF
  rw [Measure.map_apply measurable_snd hF, smul_apply, smul_eq_mul, hvol] at hbound
  have hle := (mul_le_mul_right hlower (ENNReal.ofReal t)).trans hbound
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le (by finiteness))) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  rw [← Real.rpow_natCast_mul (by norm_num),
      show (↑(N*j) : ℝ) * θ = ((N:ℝ)*θ) * j by push_cast; ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast] at hreal
  exact hj.not_ge (by simpa only [a, mul_comm t] using hreal)

lemma small_radius (hd : G.belowDiameter μ 0) :
    ∃ R, 0 < R ∧ G.belowDiameter μ R := by
  obtain ⟨p,hp,q,hq,h⟩ := hd
  rcases h with h | ⟨i,hi⟩
  · exact ⟨‖q.1 - p.1‖ / 2, half_pos h, p,hp,q,hq,Or.inl (half_lt_self h)⟩
  have hα : 0 < G.weight i := zero_lt_one.trans_le (G.ge i)
  rw [Real.zero_rpow hα.ne'] at hi
  let R := min 1 (|q.2 i - p.2 i| / 2)
  have hr : 0 < R := lt_min one_pos (half_pos hi)
  refine ⟨R,hr,p,hp,q,hq,Or.inr ⟨i,?_⟩⟩
  have hb : R ^ (G.weight i) ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr (show R ≤ 1 from min_le_left _ _) (G.ge i)
  exact hb.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hi))

theorem patches.smul (h : G.patches μ) (c : ℝ≥0∞) : G.patches (c • μ) := by
  obtain ⟨V,a,hV,ha⟩ := h
  refine ⟨V,a,hV,?_⟩
  rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.mp ha, mul_zero]

theorem ThinProducts.failure (h : G.ThinProducts) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ A ≥ B, ∀ M : ℝ, 0 ≤ M →
      ∀ N : ℕ, 2 ≤ N → (N : ℝ) ≤ c * (A^2 * M) →
      ∀ θ : ℝ, 1 / (N:ℝ) < θ → G.fails A M θ := by
  obtain ⟨l,U,K,hl,hu,hK,hthin⟩ := h
  refine ⟨max 1 (U/l), l^2/K, le_max_left _ _, by positivity, ?_⟩
  intro A hA M hM N hN hbudget θ hθ C hC
  have ha : 1 ≤ A := (le_max_left _ _).trans hA
  have hap : 0 < A := zero_lt_one.trans_le ha
  have ht : 0 < (A*l)⁻¹ := by positivity
  obtain ⟨μ,had,hcomp,hpatch,F,hF⟩ := hthin N hN
  have had' : G.Admissible (ENNReal.ofReal (A*l)⁻¹ • μ) A⁻¹ A M := by
    apply (had.dilute ht).relax (by positivity)
    · exact le_of_eq (by field_simp)
    · have hU := (div_le_iff₀ hl).mp ((le_max_right _ _).trans hA)
      rw [inv_mul_le_iff₀ (by positivity : 0 < A*l)]
      exact hU.trans (le_mul_of_one_le_right (by positivity) ha)
    · field_simp at hbudget ⊢
      nlinarith only [hbudget]
  have hs := smul_support (μ := μ) (ENNReal.ofReal_pos.mpr ht).ne'
  obtain ⟨R,hR,hd'⟩ := small_radius had'.diameter
  have hc' : IsCompact (ENNReal.ofReal (A*l)⁻¹ • μ).support := hs.symm ▸ hcomp
  by_contra! hf
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨D,hD,hpow⟩ := compact_cover (G := G) hc' hR
    ((by positivity : 0 < 1 / (N : ℝ)).trans hθ) hC
    (fun p hp => hf _ ⟨_,p,_,had',hc',hpatch.smul _,hp,hR,hd',rfl⟩)
  exact obstruct hN ht hF hθ hD hpow

end Geometry
end Vertical
