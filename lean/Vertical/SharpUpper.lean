-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Products
public import Vertical.ProductSquare

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

namespace Geometry
variable {d b : ℕ} (G : Geometry d b)

/-- The stopped probability family, with constants uniform in the block size. -/
theorem thinProducts : G.ThinProducts :=
  Product.thin_of_square G (ProductSquare.square_bound G)

/-- Compact obstructions in the two parameter ranges. For large A²M the
power and the gain have the same upper bound up to the geometric constant. -/
theorem upper_obstructions :
    ∃ A₀ C₀ C : ℝ, 1 ≤ A₀ ∧ 0 < C₀ ∧ 0 < C ∧ ∀ A ≥ A₀, ∀ M : ℝ, 0 ≤ M →
      (∀ θ > C / (1 + A^2*M), G.fails A M θ) ∧
      (C₀ ≤ A^2*M → ∀ ε > C / (1 + A^2*M), ∀ D > (0 : ℝ),
        ∃ σ, G.compactExample A M σ ∧ ¬lpBound (σ.map Prod.snd) ε D) := by
  obtain ⟨B,a,hB,ha,hfail⟩ := G.thinProducts.failure
  obtain ⟨D,_,hflat⟩ := Flat.exists_compactExample_not_powerBound G
  let C := max (1 + 4/a) (2/a + 1)
  refine ⟨max B D, 4/a, C, hB.trans (le_max_left _ _), by positivity,
    lt_of_lt_of_le (by positivity : 0 < 1 + 4/a) (le_max_left _ _), ?_⟩
  intro A hA M hM
  obtain ⟨haB,haD⟩ := max_le_iff.mp hA
  let x := A^2*M
  have hx : 0 ≤ x := by unfold x; positivity
  have hden : 0 < 1+x := by positivity
  have hlarge (h : 4/a ≤ x) :
      ∃ N : ℕ, 2 ≤ N ∧ 1 / ((N:ℝ)-1) ≤ C / (1+x) ∧
        ∀ t > 1 / (N:ℝ), G.fails A M t := by
    obtain ⟨N,hN,hsize,hgain⟩ := SharpFloor.choose_depth x a ha
      (by rw [mul_comm]; exact (div_le_iff₀ ha).mp h)
    exact ⟨N,hN,hgain.trans (div_le_div_of_nonneg_right (le_max_right _ _) hden.le),
      hfail A haB M hM N hN hsize⟩
  constructor
  · intro t ht
    rcases le_total (4/a) x with h|h
    · obtain ⟨N,hN,hbound,hf⟩ := hlarge h
      have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
      exact hf t ((one_div_le_one_div_of_le (sub_pos.mpr hn) (by linarith :
        (N:ℝ) - 1 ≤ N)).trans_lt (hbound.trans_lt ht))
    · have h1 : 1 ≤ C / (1+x) := by
        rw [le_div_iff₀ hden, one_mul]
        exact (add_le_add_right h 1).trans (le_max_left _ _)
      exact hflat A haD M hM t (h1.trans_lt ht)
  · intro h
    obtain ⟨N,hN,hbound,hf⟩ := hlarge h
    intro t ht C' hC'
    exact fails.no_gain hN hf (hbound.trans_lt ht) hC'

/-- Theorem 1.2. Only the positive estimates of Theorem 1.1 are used as input.
The compact examples above give both upper estimates independently. -/
theorem Main.sharp (hm : G.Main) : G.Sharp := by
  obtain ⟨c,c',hc,hc',hw⟩ := main_witnesses hm
  obtain ⟨A₀,C₀,C,hA₀,hC₀,hC,hup⟩ := G.upper_obstructions
  refine ⟨min c c', C, A₀, C₀, lt_min hc hc', hC, hA₀, hC₀, ?_⟩
  intro A hA M hM
  obtain ⟨hp,hg⟩ := hw A (hA₀.trans hA) M hM
  have hden : 0 ≤ 1 + A^2*M := by positivity
  have h := hup A hA M hM
  refine ⟨range_of_witness hp (div_le_div_of_nonneg_right (min_le_right _ _) hden)
    (fun _ hy => hy.2) h.1, fun hlarge => ?_⟩
  exact range_of_witness hg (div_le_div_of_nonneg_right (min_le_left _ _) hden)
    (fun _ hy => hy.2) (h.2 hlarge)

end Geometry
end Vertical
