-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Obstruction

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Geometry
variable {d b : ℕ} {G : Geometry d b} {A M θ ε C : ℝ}

lemma fails.no_gain {N : ℕ} (hN : 2 ≤ N)
    (hf : ∀ t > 1 / (N:ℝ), G.fails A M t)
    (he : 1 / ((N:ℝ) - 1) < ε) (hC : 0 < C) :
    ∃ σ, G.compactExample A M σ ∧ ¬lpBound (σ.map Prod.snd) ε C := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hn' := sub_pos.mpr hn
  have he' : 0 < ε := (by positivity : 0 < 1/((N:ℝ) - 1)).trans he
  have hexp : 1 / (N:ℝ) < 1 - 1 / (1 + ε) := by
    rw [div_lt_iff₀ (by linarith : 0 < (N:ℝ)-1)] at he
    field_simp
    linarith
  obtain ⟨σ, hc, hbad⟩ := hf _ hexp C hC
  refine ⟨σ, hc, fun hl => hbad ?_⟩
  obtain ⟨w, ⟨hm, hw, heq⟩, hwC⟩ := hl
  intro F hF
  have hpos := (by positivity : 0 < 1 / (N:ℝ)).trans hexp
  rcases eq_or_lt_of_le (le_top : volume F ≤ ∞) with ht|ht
  · rw [ht, ENNReal.top_rpow_of_pos hpos, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have h := LpPower.measure_le_of_density (show 1 < 1 + ε by linarith)
    hC.le hm hw heq hwC hF ht
  rwa [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hpos.le,
    ofReal_measureReal ht.ne] at h

lemma range_of_witness {S : Set ℝ} {P : Measure (Target b) → ℝ → ℝ → Prop}
    {lo hi x : ℝ} (hx : x ∈ S) (hl : lo ≤ x)
    (hdef : ∀ y ∈ S, ∃ C : ℝ, 0 < C ∧ ∀ σ, G.normalized A⁻¹ A M σ → P (σ.map Prod.snd) y C)
    (hf : ∀ t > hi, ∀ C > (0 : ℝ), ∃ σ, G.compactExample A M σ ∧ ¬ P (σ.map Prod.snd) t C) :
    G.rangeEstimate S P A M lo hi := by
  have hu : ∀ y ∈ S, y ≤ hi := by
    intro y hy
    by_contra! h
    obtain ⟨C,hC,hp⟩ := hdef y hy
    obtain ⟨σ,hσ,hbad⟩ := hf y h C hC
    exact hbad (hp σ hσ.normalized)
  have hb : BddAbove S := ⟨hi, hu⟩
  exact ⟨⟨x,hx⟩, hb, hl.trans (le_csSup hb hx), csSup_le ⟨x,hx⟩ hu, hf⟩

lemma main_witnesses (h : G.Main) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ A : ℝ, 1 ≤ A → ∀ M : ℝ, 0 ≤ M →
      c' / (1 + A^2*M) ∈ G.powers A M ∧ c / (1 + A^2*M) ∈ G.gains A M := by
  obtain ⟨c,c',C,hc,hc',hC,h⟩ := h
  refine ⟨c,c',hc,hc',?_⟩
  intro A hA M hM
  have ha := zero_lt_one.trans_le hA
  have hp := h A⁻¹ A M
  rw [inv_pow, div_inv_eq_mul, mul_comm M] at hp
  exact ⟨⟨by positivity,C*A,by positivity,fun σ hσ => (hp σ hσ).2⟩,
         ⟨by positivity,C*A,by positivity,fun σ hσ => (hp σ hσ).1⟩⟩

end Geometry
end Vertical
