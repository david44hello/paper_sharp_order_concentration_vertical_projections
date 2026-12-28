-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vertical.AnalysisImports
@[expose] public section
noncomputable section
namespace Vertical.Spectrum

private lemma quadratic_sum_le_split
    (d n : ℕ) (hn : n ≤ d) (lam : ℕ → ℝ) :
    (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) ≤
      (n : ℝ) +
        ∑ j ∈ Finset.range (d - n),
          (2 * lam (n + j) - (lam (n + j))^2) := by
  have hhead :
      (∑ i ∈ Finset.range n, (2 * lam i - (lam i)^2)) ≤ (n : ℝ) := by
    calc
      (∑ i ∈ Finset.range n, (2 * lam i - (lam i)^2)) ≤
          ∑ i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith [sq_nonneg (lam i - 1)]
      _ = (n : ℝ) := by simp
  calc
    (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) =
        (∑ i ∈ Finset.range n, (2 * lam i - (lam i)^2)) +
          ∑ j ∈ Finset.range (d - n),
            (2 * lam (n + j) - (lam (n + j))^2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hn]
      simp only [Finset.sum_range_add]
    _ ≤ _ := by linarith

private lemma quadratic_sum_excess_le_tail
    (d n : ℕ) (hn : n ≤ d) (lam : ℕ → ℝ) :
    (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) - (n : ℝ) ≤
      2 * ∑ j ∈ Finset.range (d - n), lam (n + j) := by
  have htail :
      (∑ j ∈ Finset.range (d - n),
        (2 * lam (n + j) - (lam (n + j))^2)) ≤
        2 * ∑ j ∈ Finset.range (d - n), lam (n + j) := by
    calc
      (∑ j ∈ Finset.range (d - n),
          (2 * lam (n + j) - (lam (n + j))^2)) ≤
          ∑ j ∈ Finset.range (d - n), 2 * lam (n + j) := by
        apply Finset.sum_le_sum
        intro j hj
        nlinarith [sq_nonneg (lam (n + j))]
      _ = _ := by rw [Finset.mul_sum]
  have hsplit := quadratic_sum_le_split d n hn lam
  linarith

private lemma quadratic_sum_le_cutoff
    (d n : ℕ) (hn : n ≤ d) (lam : ℕ → ℝ)
    (hmono : Antitone lam) :
    (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) ≤
      (n : ℝ) + 2 * ((d - n : ℕ) : ℝ) * lam n := by
  have htail :
      (∑ j ∈ Finset.range (d - n),
        (2 * lam (n + j) - (lam (n + j))^2)) ≤
        ((d - n : ℕ) : ℝ) * (2 * lam n) := by
    calc
      (∑ j ∈ Finset.range (d - n),
          (2 * lam (n + j) - (lam (n + j))^2)) ≤
          ∑ j ∈ Finset.range (d - n), 2 * lam n := by
        apply Finset.sum_le_sum
        intro j hj
        have hm : lam (n + j) ≤ lam n := hmono (by omega)
        nlinarith [sq_nonneg (lam (n + j))]
      _ = _ := by simp [nsmul_eq_mul]
  have hsplit := quadratic_sum_le_split d n hn lam
  nlinarith

private lemma selected_subsets_sum_le
    (d k : ℕ) (hk : k < d) (lam : ℕ → ℝ)
    (hpos : ∀ i, 0 ≤ lam i) :
    (∏ i ∈ Finset.range k, lam i) *
        (∑ j ∈ Finset.range (d - k), lam (k + j)) ≤
      ∑ J ∈ (Finset.range d).powersetCard (k + 1), ∏ i ∈ J, lam i := by
  let f : ℕ → Finset ℕ := fun j => insert (k + j) (Finset.range k)
  have hout (j : ℕ) : k + j ∉ Finset.range k := by
    simp only [Finset.mem_range, not_lt]
    omega
  have hinj :
      ∀ a ∈ Finset.range (d - k), ∀ b ∈ Finset.range (d - k),
        f a = f b → a = b := by
    intro a ha b hb hab
    have hmem : k + a ∈ f b := by
      rw [← hab]
      simp [f]
    change k + a ∈ insert (k + b) (Finset.range k) at hmem
    rcases Finset.mem_insert.mp hmem with hab' | ha'
    · omega
    · have hlt : k + a < k := Finset.mem_range.mp ha'
      omega
  have hsubset :
      (Finset.range (d - k)).image f ⊆
        (Finset.range d).powersetCard (k + 1) := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨j, hj, rfl⟩
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro i hi
      change i ∈ insert (k + j) (Finset.range k) at hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · apply Finset.mem_range.mpr
        have hj' := Finset.mem_range.mp hj
        omega
      · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hk)
    · change (insert (k + j) (Finset.range k)).card = k + 1
      simp [hout j]
  calc
    (∏ i ∈ Finset.range k, lam i) *
        (∑ j ∈ Finset.range (d - k), lam (k + j)) =
        ∑ j ∈ Finset.range (d - k), ∏ i ∈ f j, lam i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      change (∏ i ∈ Finset.range k, lam i) * lam (k + j) =
        ∏ i ∈ insert (k + j) (Finset.range k), lam i
      rw [Finset.prod_insert (hout j)]
      exact mul_comm _ _
    _ = ∑ J ∈ (Finset.range (d - k)).image f, ∏ i ∈ J, lam i := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ J ∈ (Finset.range d).powersetCard (k + 1), ∏ i ∈ J, lam i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro J hJ hJ'
      exact Finset.prod_nonneg (fun i hi => hpos i)

theorem excess_bound (d k : ℕ) (hk : k < d) (lam : ℕ → ℝ)
    (hpos : ∀ i, 0 ≤ lam i) (hmono : Antitone lam) :
    max ((∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) - (k : ℝ)) 0 ≤
      2 * (2 * (d : ℝ))^k *
        ∑ J ∈ (Finset.range d).powersetCard (k+1), ∏ i ∈ J, lam i := by
  have hsym_nonneg :
      0 ≤ ∑ J ∈ (Finset.range d).powersetCard (k + 1), ∏ i ∈ J, lam i := by
    apply Finset.sum_nonneg
    intro J hJ
    exact Finset.prod_nonneg (fun i hi => hpos i)
  have hcoeff_nonneg : 0 ≤ 2 * (2 * (d : ℝ))^k := by positivity
  by_cases hnonpos :
      (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) - (k : ℝ) ≤ 0
  · rw [max_eq_right hnonpos]
    exact mul_nonneg hcoeff_nonneg hsym_nonneg
  · have hsum_gt :
        (k : ℝ) < ∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2) := by
      linarith
    have hlarge :
        ∀ i ∈ Finset.range k, (1 : ℝ) ≤ (2 * (d : ℝ)) * lam i := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hid : i ≤ d := by omega
      have hcut := quadratic_sum_le_cutoff d i hid lam hmono
      have hcount : ((d - i : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Nat.sub_le d i)
      have hmul :
          ((d - i : ℕ) : ℝ) * lam i ≤ (d : ℝ) * lam i :=
        mul_le_mul_of_nonneg_right hcount (hpos i)
      have hikR : (i : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hik)
      by_contra hi'
      have hsmall : (2 * (d : ℝ)) * lam i < 1 := lt_of_not_ge hi'
      nlinarith
    have hprod :
        (1 : ℝ) ≤ (2 * (d : ℝ))^k * ∏ i ∈ Finset.range k, lam i := by
      have haux :
          ∀ n : ℕ, n ≤ k →
            (1 : ℝ) ≤ ∏ i ∈ Finset.range n, (2 * (d : ℝ)) * lam i := by
        intro n
        induction n with
        | zero =>
            intro hn
            simp
        | succ n ih =>
            intro hn
            rw [Finset.prod_range_succ]
            have hp := ih (show n ≤ k by omega)
            have hi := hlarge n (Finset.mem_range.mpr (show n < k by omega))
            nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hi)]
      calc
        (1 : ℝ) ≤ ∏ i ∈ Finset.range k, (2 * (d : ℝ)) * lam i :=
          haux k le_rfl
        _ = (2 * (d : ℝ))^k * ∏ i ∈ Finset.range k, lam i := by
          rw [Finset.prod_mul_distrib]
          simp
    have htail_nonneg :
        0 ≤ ∑ j ∈ Finset.range (d - k), lam (k + j) :=
      Finset.sum_nonneg (fun j hj => hpos (k + j))
    have htail_scale :
        (∑ j ∈ Finset.range (d - k), lam (k + j)) ≤
          (2 * (d : ℝ))^k *
            ((∏ i ∈ Finset.range k, lam i) *
              (∑ j ∈ Finset.range (d - k), lam (k + j))) := by
      simpa only [one_mul, mul_assoc] using
        (mul_le_mul_of_nonneg_right hprod htail_nonneg)
    have hselected := selected_subsets_sum_le d k hk lam hpos
    calc
      max ((∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) - (k : ℝ)) 0 =
          (∑ i ∈ Finset.range d, (2 * lam i - (lam i)^2)) - (k : ℝ) :=
        max_eq_left (by linarith)
      _ ≤ 2 * ∑ j ∈ Finset.range (d - k), lam (k + j) :=
        quadratic_sum_excess_le_tail d k (Nat.le_of_lt hk) lam
      _ ≤ 2 * ((2 * (d : ℝ))^k *
          ((∏ i ∈ Finset.range k, lam i) *
            (∑ j ∈ Finset.range (d - k), lam (k + j)))) :=
        mul_le_mul_of_nonneg_left htail_scale (by norm_num)
      _ = (2 * (2 * (d : ℝ))^k) *
          ((∏ i ∈ Finset.range k, lam i) *
            (∑ j ∈ Finset.range (d - k), lam (k + j))) := by ring
      _ ≤ 2 * (2 * (d : ℝ))^k *
          ∑ J ∈ (Finset.range d).powersetCard (k + 1), ∏ i ∈ J, lam i :=
        mul_le_mul_of_nonneg_left hselected hcoeff_nonneg

end Vertical.Spectrum
