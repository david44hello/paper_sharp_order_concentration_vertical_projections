-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Vertical.Stopped

/-! The grid uses half-open intervals throughout. Each step takes all children
of a prescribed parity. For time, the step is one level. For space, the
step is a full block, so parity tests exactly the last bit of that block. -/

structure Grid where
  half : ℕ → ℕ
  pos : ∀ h, 0 < half h

def interval (m i : ℕ) : Set ℝ := Ico (i / (m : ℝ)) (((i : ℝ) + 1) / m)

def center (m i : ℕ) : ℝ := ((i : ℝ) + 1/2) / m

theorem center_mem {m : ℕ} (hm : 0 < m) (i : ℕ) : center m i ∈ interval m i := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [center, interval, mem_Ico, div_le_div_iff_of_pos_right h, div_lt_div_iff_of_pos_right h]
  constructor <;> linarith

theorem interval_disjoint {m : ℕ} (hm : 0 < m) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (interval m i) (interval m j) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have aux : ∀ a b : ℕ, a < b → Disjoint (interval m a) (interval m b) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro t ha hb
    have e : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact (not_lt_of_ge ((div_le_div_of_nonneg_right e h.le).trans hb.1)) ha.2
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact aux i j h'
  · exact (aux j i h').symm

theorem interval_refine {m r k : ℕ} (hm : 0 < m) (hk : k < r) (i : ℕ) :
    interval (m*r) (i*r+k) ⊆ interval m i := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hkr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  intro t ht
  simp only [interval, mem_Ico, Nat.cast_mul, Nat.cast_add] at ht ⊢
  constructor
  · refine le_trans ?_ ht.1
    field_simp
    linarith
  · refine lt_of_lt_of_le ht.2 ?_
    field_simp
    linarith

theorem volume_interval {m : ℕ} (hm : 0 < m) (i : ℕ) : volume (interval m i) = (m : ℝ≥0∞)⁻¹ := by
  rw [interval, Real.volume_Ico, add_div, add_sub_cancel_left, one_div,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hm), ENNReal.ofReal_natCast]

namespace Grid

variable (g : Grid)

def scale (g : Grid) : ℕ → ℕ
  | 0 => 1
  | h+1 => g.scale h * (g.half h * 2)

theorem scale_pos (h : ℕ) : 0 < g.scale h := by
  induction h with
  | zero => simp [scale]
  | succ h ih => rw [scale]; exact Nat.mul_pos ih (Nat.mul_pos (g.pos h) (by decide))

def children (h b : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (s ×ˢ Finset.range (g.half h)).image
    (fun p => p.1 * (g.half h * 2) + (p.2 * 2 + b))

theorem mem_children {h b i : ℕ} {s : Finset ℕ} :
    i ∈ g.children h b s ↔ ∃ a ∈ s, ∃ k < g.half h, a*(g.half h*2)+(k*2+b) = i := by
  simp [children, Finset.mem_image, and_assoc]

theorem card_children (h b : ℕ) (s : Finset ℕ) :
    (g.children h b s).card = s.card * g.half h := by
  unfold children
  rw [Finset.card_image_iff.mpr, Finset.card_product, Finset.card_range]
  rintro ⟨a, k⟩ hak ⟨c, l⟩ hcl he
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hak hcl
  simp only [Prod.mk.injEq] at he ⊢
  have ac : a = c := by
    rcases lt_trichotomy a c with h'|h'|h'
    · have e := Nat.mul_le_mul_right (g.half h * 2) h'
      rw [Nat.succ_mul] at e
      omega
    · exact h'
    · have e := Nat.mul_le_mul_right (g.half h * 2) h'
      rw [Nat.succ_mul] at e
      omega
  subst c
  exact ⟨rfl, by omega⟩

/-- For `b = 0` or `b = 1`, these indices select children of parity `b` at each step. -/
def words (g : Grid) (b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | h+1 => g.children h b (g.words b h)

theorem card_words (b h : ℕ) : (g.words b h).card * 2 ^ h = g.scale h := by
  induction h with
  | zero => simp [words, scale]
  | succ h ih =>
    rw [words, scale, g.card_children, pow_succ, ← ih]
    ring

def cover (h : ℕ) (s : Finset ℕ) : Set ℝ := ⋃ i ∈ s, interval (g.scale h) i

theorem measurable_cover (h : ℕ) (s : Finset ℕ) : MeasurableSet (g.cover h s) :=
  s.measurableSet_biUnion (fun _ _ => measurableSet_Ico)

theorem child_subset {b : ℕ} (hb : b ≤ 1) (h : ℕ) (s : Finset ℕ) :
    g.cover (h+1) (g.children h b s) ⊆ g.cover h s := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := mem_iUnion₂.mp ht
  obtain ⟨a, ha, k, hk, rfl⟩ := (g.mem_children).mp hi
  rw [scale] at ht
  exact mem_iUnion₂.mpr ⟨a, ha, interval_refine (g.scale_pos h)
    (show k*2+b < g.half h*2 by omega) a ht⟩

theorem antitone_cover {b : ℕ} (hb : b ≤ 1) :
    Antitone (fun h => g.cover h (g.words b h)) := by
  apply antitone_nat_of_succ_le
  intro h
  simpa only [words] using g.child_subset hb h (g.words b h)

theorem cover_unit {b : ℕ} (hb : b ≤ 1) (h : ℕ) :
    g.cover h (g.words b h) ⊆ Ico 0 1 := by
  simpa [cover, words, scale, interval] using g.antitone_cover hb (Nat.zero_le h)

theorem volume_cover (b h : ℕ) :
    volume (g.cover h (g.words b h)) = (2⁻¹ : ℝ≥0∞) ^ h := by
  have hd : (↑(g.words b h) : Set ℕ).PairwiseDisjoint (interval (g.scale h)) :=
    fun _ _ _ _ hne => interval_disjoint (g.scale_pos h) hne
  have hc : (g.words b h).card ≠ 0 := by
    have e := g.scale_pos h
    rw [← g.card_words b h] at e
    exact left_ne_zero_of_mul (ne_of_gt e)
  rw [cover, measure_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  simp only [volume_interval (g.scale_pos h), Finset.sum_const, nsmul_eq_mul]
  rw [← g.card_words b h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel
      (by exact_mod_cast hc) (by simp), one_mul, ENNReal.inv_pow]

end Grid

/-- The number of binary time digits at level h. -/
def bits (α : ℝ) (h : ℕ) : ℕ := ⌊α * h⌋₊

def time (α : ℝ) : Grid where
  half h := 2 ^ (bits α (h+1) - bits α h - 1)
  pos _ := by positivity

theorem bits_step {α : ℝ} (hα : 1 ≤ α) (h : ℕ) : bits α h + 1 ≤ bits α (h+1) := by
  have ha : 0 ≤ α := by linarith
  unfold bits
  rw [← Nat.floor_add_one (by positivity)]
  apply Nat.floor_le_floor
  push_cast
  linarith

theorem time_scale {α : ℝ} (hα : 1 ≤ α) (h : ℕ) : (time α).scale h = 2 ^ bits α h := by
  induction h with
  | zero => simp [Grid.scale, bits]
  | succ h ih =>
    rw [Grid.scale, ih]
    change 2 ^ bits α h * (2 ^ (bits α (h+1) - bits α h - 1) * 2) = _
    rw [← pow_succ, ← pow_add]
    congr 1
    have := bits_step hα h
    omega

/-- Spatial words store N successive bits per step. -/
def space (N : ℕ) : Grid where
  half _ := 2 ^ (N-1)
  pos _ := by positivity

theorem space_scale {N : ℕ} (hN : 2 ≤ N) (j : ℕ) : (space N).scale j = 2 ^ (N*j) := by
  induction j with
  | zero => simp [Grid.scale]
  | succ j ih =>
    rw [Grid.scale, ih]
    change 2 ^ (N*j) * (2 ^ (N-1) * 2) = _
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← pow_add, Nat.mul_succ]

/-- The time test set at the end of block j, with j=0 denoting the whole unit interval. -/
def F (α : ℝ) (N j : ℕ) := (time α).cover (N*j) ((time α).words 0 (N*j))

theorem measurable_F (α : ℝ) (N j : ℕ) : MeasurableSet (F α N j) :=
  (time α).measurable_cover _ _

theorem F_antitone (α : ℝ) (N : ℕ) : Antitone (F α N) :=
  fun _ _ h => (time α).antitone_cover (Nat.zero_le 1) (Nat.mul_le_mul_left N h)

theorem F_unit (α : ℝ) (N j : ℕ) : F α N j ⊆ Ico 0 1 :=
  (time α).cover_unit (Nat.zero_le 1) _

theorem volume_F (α : ℝ) (N j : ℕ) : volume (F α N j) = (2⁻¹ : ℝ≥0∞) ^ (N*j) :=
  (time α).volume_cover 0 _

/-- Zero-based layer j stops at depth N*(j+1). All earlier blocks end in one. -/
def stops (N j : ℕ) := (space N).children j 0 ((space N).words 1 j)

theorem card_stops {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (stops N j).card = 2 ^ ((N-1)*(j+1)) := by
  have e : (stops N j).card = ((space N).words 1 (j+1)).card := by
    rw [stops, Grid.words, Grid.card_children, Grid.card_children]
  rw [e]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (j+1) by positivity)
  rw [Grid.card_words, space_scale hN, ← pow_add]
  congr 1
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]

def xStop (N j i : ℕ) := center ((space N).scale (j+1)) i

/-- Each spatial word contributes one copy of Lebesgue measure on the allowed
time intervals, carried by the vertical line through its center. -/
def layer (α : ℝ) (N j : ℕ) : Measure (ℝ × ℝ) :=
  ∑ i ∈ stops N j, (volume.restrict (F α N (j+1))).map (Prod.mk (xStop N j i))

/-- The part of the law still active immediately after the j-th test. -/
def survivors (α : ℝ) (N j : ℕ) : Measure (ℝ × ℝ) :=
  Measure.sum (fun k : ℕ => layer α N (k+j))

def mu (α : ℝ) (N : ℕ) := survivors α N 0

theorem layer_apply (α : ℝ) (N j : ℕ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    layer α N j s = ∑ i ∈ stops N j,
      volume ((Prod.mk (xStop N j i) ⁻¹' s) ∩ F α N (j+1)) := by
  rw [layer, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (by exact hs.preimage (by fun_prop))]

theorem layer_rectangle (α : ℝ) (N j : ℕ) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    layer α N j (s ×ˢ t) =
      ∑ i ∈ stops N j, if xStop N j i ∈ s then volume (t ∩ F α N (j+1)) else 0 := by
  rw [layer_apply α N j (hs.prod ht)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : xStop N j i ∈ s
  · have e : Prod.mk (xStop N j i) ⁻¹' (s ×ˢ t) = t := by ext; simp [hi]
    simp [hi, e]
  · have e : Prod.mk (xStop N j i) ⁻¹' (s ×ˢ t) = ∅ := by ext; simp [hi]
    simp [hi, e]

theorem layer_proj (α : ℝ) (N j : ℕ) :
    (layer α N j).map Prod.snd = ((stops N j).card : ℝ≥0∞) • volume.restrict (F α N (j+1)) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, layer_apply α N j (hs.preimage measurable_snd),
    _root_.smul_apply, Measure.restrict_apply hs]
  have e : ∀ x : ℝ, Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ => rfl
  simp [e, nsmul_eq_mul]

theorem layer_mass {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    layer α N j univ = (2⁻¹ : ℝ≥0∞) ^ (j+1) := by
  have e := congrArg (fun ν : Measure ℝ => ν univ) (layer_proj α N j)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, _root_.smul_apply,
    Measure.restrict_apply_univ, volume_F, smul_eq_mul, card_stops hN, Nat.cast_pow,
    Nat.cast_ofNat] at e
  rw [e]
  have h : N*(j+1) = (N-1)*(j+1) + (j+1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [h, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp),
    one_pow, one_mul]

theorem survivors_mass {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    survivors α N j univ = (2⁻¹ : ℝ≥0∞) ^ j := by
  rw [survivors, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [layer_mass hN, Nat.add_assoc, pow_add (2⁻¹ : ℝ≥0∞) _ (j+1)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

theorem probability {N : ℕ} (hN : 2 ≤ N) (α : ℝ) : IsProbabilityMeasure (mu α N) :=
  ⟨by rw [mu, survivors_mass hN, pow_zero]⟩

theorem survivors_le (α : ℝ) (N j : ℕ) : survivors α N j ≤ mu α N := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [mu, survivors, Measure.sum_apply _ hs, Nat.add_zero]
  exact tsum_comp_le_tsum_of_injective (f := fun k : ℕ => k + j)
    (fun a b h => Nat.add_right_cancel h) (fun i => layer α N i s)

theorem layer_proj_restrict (α : ℝ) (N j : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : F α N (j+1) ⊆ s) :
    layer α N j (Prod.snd ⁻¹' s) = layer α N j univ := by
  have e : (layer α N j).map Prod.snd univ = layer α N j univ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  rw [← e, ← Measure.map_apply measurable_snd hs, layer_proj]
  simp [Measure.restrict_apply hs, inter_eq_self_of_subset_right hsub]

theorem survivors_F {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    survivors α N j (Prod.snd ⁻¹' F α N j) = (2⁻¹ : ℝ≥0∞) ^ j := by
  rw [← survivors_mass hN α j, survivors, Measure.sum_apply _
    ((measurable_F α N j).preimage measurable_snd), Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun k => layer_proj_restrict α N _ (measurable_F α N j)
    (F_antitone α N (by omega))

theorem projection_lower {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ j ≤ (mu α N).map Prod.snd (F α N j) := by
  rw [Measure.map_apply measurable_snd (measurable_F α N j), ← survivors_F hN α j]
  exact survivors_le α N j _

theorem volume_F_real (α : ℝ) (N j : ℕ) :
    volume.real (F α N j) = ((2:ℝ)⁻¹) ^ (N*j) := by
  simp [Measure.real, volume_F]

theorem projection_lower_real {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    ((2:ℝ)⁻¹)^j ≤ ((mu α N).map Prod.snd).real (F α N j) := by
  have := probability hN α
  simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _) (projection_lower hN α j)

/-- No global power estimate above the threshold, even with arbitrary prefactor. -/
theorem power_obstruction {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {θ : ℝ}
    (hθ : 1 / (N : ℝ) < θ) (C : ℝ) :
    ∃ j : ℕ, C * volume.real (F α N j) ^ θ <
      ((mu α N).map Prod.snd).real (F α N j) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ' := (div_lt_iff₀ hn).mp hθ
  have hbase : (2:ℝ)⁻¹ ^ ((N:ℝ)*θ) < (2:ℝ)⁻¹ := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (2:ℝ)⁻¹)
      (by norm_num) (by norm_num) (show (1:ℝ) < N * θ by linarith)
  let r := (2:ℝ)⁻¹ ^ ((N:ℝ)*θ)
  have hr : 0 < r := by unfold r; positivity
  have hg : 1 < (2:ℝ)⁻¹ / r := (one_lt_div hr).mpr hbase
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_gt_atTop C)).exists
  refine ⟨j, lt_of_lt_of_le ?_ (projection_lower_real hN α j)⟩
  rw [volume_F_real, ← Real.rpow_natCast_mul (by norm_num)]
  rw [div_pow] at hj
  have e : ((↑(N*j) : ℝ) * θ) = j * ((N:ℝ) * θ) := by push_cast; ring
  rw [e, mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact (lt_div_iff₀ (pow_pos hr j)).mp hj

/-! Projection and the endpoint. Each layer contributes one unit to the
integral of its critical power. Superadditivity lets us sum these lower
bounds without having to make the sets F disjoint. -/

def piece (α : ℝ) (N j : ℕ) : ℝ → ℝ≥0∞ :=
  (F α N (j+1)).indicator (fun _ => (2 : ℝ≥0∞) ^ ((N-1)*(j+1)))

def density (α : ℝ) (N : ℕ) : ℝ → ℝ≥0∞ := ∑' j, piece α N j

theorem measurable_piece (α : ℝ) (N j : ℕ) : Measurable (piece α N j) :=
  measurable_const.indicator (measurable_F α N _)

theorem measurable_density (α : ℝ) (N : ℕ) : Measurable (density α N) := by
  unfold density
  simp_rw [show (∑' j, piece α N j) = (fun t => ∑' j, piece α N j t) from
    funext fun _ => ENNReal.tsum_apply]
  exact Measurable.tsum (measurable_piece α N)

theorem layer_density {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    (layer α N j).map Prod.snd = volume.withDensity (piece α N j) := by
  rw [layer_proj, card_stops hN, Nat.cast_pow, Nat.cast_ofNat, piece,
    withDensity_indicator (measurable_F α N _), withDensity_const]

theorem projection_density {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (mu α N).map Prod.snd = volume.withDensity (density α N) := by
  rw [mu, survivors, Measure.map_sum measurable_snd.aemeasurable, density,
    withDensity_tsum (measurable_piece α N)]
  simp only [Nat.add_zero, layer_density hN]

def critical (N : ℕ) : ℝ := N / ((N : ℝ) - 1)

theorem one_le_critical {N : ℕ} (hN : 2 ≤ N) : 1 ≤ critical N := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact (one_le_div (by linarith : 0 < (N:ℝ) - 1)).mpr (by linarith)

theorem piece_integral {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    (∫⁻ t, piece α N j t ^ critical N) = 1 := by
  have hp : 0 < critical N := lt_of_lt_of_le zero_lt_one (one_le_critical hN)
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : (↑((N-1)*(j+1)) : ℝ) * critical N = (↑(N*(j+1)) : ℝ) := by
    unfold critical
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]
    field_simp [show (N:ℝ) - 1 ≠ 0 by linarith]
  have e : (fun t => piece α N j t ^ critical N) =
      (F α N (j+1)).indicator (fun _ => (2 : ℝ≥0∞) ^ (N*(j+1))) := by
    ext t : 1
    by_cases ht : t ∈ F α N (j+1)
    · simp only [piece, indicator_of_mem ht, ← ENNReal.rpow_natCast_mul, he,
        ENNReal.rpow_natCast]
    · simp [piece, ht, ENNReal.zero_rpow_of_pos hp]
  rw [e, lintegral_indicator (measurable_F α N _), setLIntegral_const, volume_F,
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow]

theorem density_integral_top {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {p : ℝ} (hp : critical N ≤ p) :
    (∫⁻ t, density α N t ^ p) = ∞ := by
  have hc := one_le_critical hN
  have hp' : 0 < p := by linarith
  have hcp : 0 < critical N := by linarith
  have hsum (t : ℝ) : (∑' j, piece α N j t ^ critical N) ≤ density α N t ^ p := by
    rw [tsum_eq_iSup_sum, density, ENNReal.tsum_apply]
    refine iSup_le fun s => le_trans (Finset.sum_le_sum (g := fun j => piece α N j t ^ p) ?_)
      (le_trans (ENNReal.sum_rpow_le_rpow_sum s _ (hc.trans hp))
        (ENNReal.rpow_le_rpow (sum_le_tsum _) hp'.le))
    intro j _
    by_cases ht : t ∈ F α N (j+1)
    · simp only [piece, indicator_of_mem ht]
      exact ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hp
    · simp [piece, ht, ENNReal.zero_rpow_of_pos hp', ENNReal.zero_rpow_of_pos hcp]
  apply top_unique
  refine le_trans ?_ (lintegral_mono hsum)
  rw [lintegral_tsum (f := fun j t => piece α N j t ^ critical N)
    (fun j => ((measurable_piece α N j).pow_const _).aemeasurable)]
  simp_rw [piece_integral hN]
  exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).ge

theorem no_Lp_density {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {p : ℝ} (hp : critical N ≤ p)
    {f : ℝ → ℝ} (hf : (mu α N).map Prod.snd =
      volume.withDensity (fun t => ENNReal.ofReal (f t))) :
    ¬ MemLp f (ENNReal.ofReal p) volume := by
  intro h
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one ((one_le_critical hN).trans hp)
  have hi : (∫⁻ t, density α N t) ≠ ∞ := by
    have := probability hN α
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← withDensity_apply _ MeasurableSet.univ, ← projection_density hN]
    exact measure_ne_top _ _
  have he := (withDensity_eq_iff (measurable_density α N).aemeasurable
    h.aestronglyMeasurable.aemeasurable.ennreal_ofReal hi).mp
    ((projection_density hN α).symm.trans hf)
  have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top h.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp'.le] at hfin
  refine (density_integral_top hN α hp).not_lt (lt_of_le_of_lt ?_ hfin)
  apply lintegral_mono_ae
  filter_upwards [he] with t ht
  rw [ht]
  apply ENNReal.rpow_le_rpow _ hp'.le
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (f t))

/-! Spatial cylinders. At the first differing test the even and odd children
are disjoint. No two stopped prefixes can ever overlap. -/

def alive (N j : ℕ) := (space N).cover j ((space N).words 1 j)
def stopped (N j : ℕ) := (space N).cover (j+1) (stops N j)
def xInterval (N j : ℕ) := interval ((space N).scale (j+1))

theorem alive_antitone (N : ℕ) : Antitone (alive N) :=
  (space N).antitone_cover le_rfl

theorem stopped_subset (N j : ℕ) : stopped N j ⊆ alive N j :=
  (space N).child_subset (Nat.zero_le 1) _ _

theorem stopped_disjoint_alive (N j : ℕ) : Disjoint (stopped N j) (alive N (j+1)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨k, hk, hy⟩ := mem_iUnion₂.mp hy
  rw [Grid.words] at hk
  have hne : i ≠ k := by
    obtain ⟨a, _, u, _, rfl⟩ := (space N).mem_children.mp hi
    obtain ⟨b, _, v, _, rfl⟩ := (space N).mem_children.mp hk
    simp only [← Nat.mul_assoc]
    omega
  exact Set.disjoint_left.mp (interval_disjoint ((space N).scale_pos (j+1)) hne) hx hy

theorem stopped_disjoint (N : ℕ) : Pairwise (fun j k => Disjoint (stopped N j) (stopped N k)) := by
  have aux : ∀ j k, j < k → Disjoint (stopped N j) (stopped N k) :=
    fun j k h => (stopped_disjoint_alive N j).mono_right
      ((stopped_subset N k).trans (alive_antitone N h))
  intro j k hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux j k h
  · exact (aux k j h).symm

theorem xStop_mem {N j i : ℕ} (hi : i ∈ stops N j) : xStop N j i ∈ stopped N j :=
  mem_iUnion₂.mpr ⟨i, hi, center_mem ((space N).scale_pos (j+1)) i⟩

theorem xStop_unit {N j i : ℕ} (hi : i ∈ stops N j) : xStop N j i ∈ Ico 0 1 :=
  (space N).cover_unit le_rfl j (stopped_subset N j (xStop_mem hi))

theorem xStop_mem_interval_iff {N j i k a : ℕ} (hi : i ∈ stops N j) (ha : a ∈ stops N k) :
    xStop N k a ∈ xInterval N j i ↔ k = j ∧ a = i := by
  constructor
  · intro hx
    have hkj : k = j := by
      by_contra hne
      exact Set.disjoint_left.mp (stopped_disjoint N hne) (xStop_mem ha)
        (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
    subst k
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (interval_disjoint ((space N).scale_pos (j+1)) hne)
      (center_mem ((space N).scale_pos (j+1)) a) hx
  · rintro ⟨rfl, rfl⟩
    exact center_mem ((space N).scale_pos _) _

/-- Full conditional law inside any stopping interval, including all later
unrestricted time refinements. -/
theorem mu_stop_restrict (α : ℝ) {N j i : ℕ} (hi : i ∈ stops N j) :
    (mu α N).restrict (Prod.fst ⁻¹' xInterval N j i) =
      (volume.restrict (F α N (j+1))).map (Prod.mk (xStop N j i)) := by
  ext s hs
  have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' xInterval N j i) :=
    measurable_fst measurableSet_Ico
  rw [Measure.restrict_apply hs, mu, survivors, Measure.sum_apply _ (hs.inter hm),
    Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop))]
  simp only [Nat.add_zero, layer_apply _ _ _ (hs.inter hm)]
  rw [tsum_eq_single j]
  · rw [Finset.sum_eq_single_of_mem i hi]
    · have e := (xStop_mem_interval_iff hi hi).mpr ⟨rfl, rfl⟩
      congr 2
      ext t
      simp [e]
    · intro a ha hai
      have e := (xStop_mem_interval_iff hi ha).not.mpr (by simp [hai])
      have f : Prod.mk (xStop N j a) ⁻¹' (s ∩ Prod.fst ⁻¹' xInterval N j i) = ∅ := by
        ext t; simp [e]
      simp [f]
  · intro k hkj
    refine Finset.sum_eq_zero fun a ha => ?_
    have e := (xStop_mem_interval_iff hi ha).not.mpr (by simp [hkj])
    have f : Prod.mk (xStop N k a) ⁻¹' (s ∩ Prod.fst ⁻¹' xInterval N j i) = ∅ := by
      ext t; simp [e]
    simp [f]

theorem mu_stop_rectangle (α : ℝ) {N j i : ℕ} (hi : i ∈ stops N j)
    {t : Set ℝ} (ht : MeasurableSet t) :
    mu α N (xInterval N j i ×ˢ t) = volume (t ∩ F α N (j+1)) := by
  have e : xInterval N j i ×ˢ t = (Prod.snd ⁻¹' t) ∩
      (Prod.fst ⁻¹' xInterval N j i) := by ext; simp [and_comm]
  rw [e, ← Measure.restrict_apply (ht.preimage measurable_snd), mu_stop_restrict α hi,
    Measure.map_apply (by fun_prop) (ht.preimage measurable_snd)]
  exact Measure.restrict_apply ht

theorem stop_cell_mass {α : ℝ} (hα : 1 ≤ α) {N j i u : ℕ} (hi : i ∈ stops N j)
    (hu : u ∈ (time α).words 0 (N*(j+1))) :
    mu α N (xInterval N j i ×ˢ interval ((time α).scale (N*(j+1))) u) =
      (2⁻¹ : ℝ≥0∞) ^ bits α (N*(j+1)) := by
  have hs : interval ((time α).scale (N*(j+1))) u ⊆ F α N (j+1) :=
    fun _ ht => mem_iUnion₂.mpr ⟨u, hu, ht⟩
  rw [mu_stop_rectangle α hi (t := interval ((time α).scale (N*(j+1))) u) measurableSet_Ico, inter_eq_self_of_subset_left hs,
    volume_interval ((time α).scale_pos _), time_scale hα, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow]

/-- Almost sure description as a countable collection of vertical patches. -/
theorem ae_stops (α : ℝ) (N : ℕ) :
    ∀ᵐ z ∂mu α N, ∃ j, ∃ i ∈ stops N j, z.1 = xStop N j i ∧ z.2 ∈ F α N (j+1) := by
  let s : Set (ℝ × ℝ) := {z | ∃ j, ∃ i ∈ stops N j, z.1 = xStop N j i ∧ z.2 ∈ F α N (j+1)}
  have hs : MeasurableSet s := by
    have e : s = ⋃ j, ⋃ i ∈ stops N j, {xStop N j i} ×ˢ F α N (j+1) := by
      ext z
      simp [s, and_left_comm]
    rw [e]
    exact MeasurableSet.iUnion fun j => (stops N j).measurableSet_biUnion
      fun i _ => (measurableSet_singleton _).prod (measurable_F α N _)
  change mu α N sᶜ = 0
  rw [mu, survivors, Measure.sum_apply _ hs.compl, tsum_eq_zero_iff]
  intro j
  rw [Nat.add_zero, layer_apply _ _ _ hs.compl]
  refine Finset.sum_eq_zero fun i hi => ?_
  refine measure_mono_null ?_ (measure_empty (μ := (volume : Measure ℝ)))
  intro t ht
  exact False.elim (ht.1 ⟨j, i, hi, rfl, ht.2⟩)

theorem support_unit (α : ℝ) (N : ℕ) :
    (mu α N).support ⊆ (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := by
  apply Measure.support_subset_of_isClosed (isClosed_Icc.prod isClosed_Icc)
  change ∀ᵐ z ∂mu α N, z ∈ (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ))
  filter_upwards [ae_stops α N] with z hz
  obtain ⟨j, i, hi, hx, ht⟩ := hz
  exact ⟨hx.symm ▸ Ico_subset_Icc_self (xStop_unit hi), Ico_subset_Icc_self (F_unit α N _ ht)⟩

theorem compact_support (α : ℝ) (N : ℕ) : IsCompact (mu α N).support :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset Measure.isClosed_support
    (support_unit α N)

/-- Even limit points within half a stopping width lie on the same vertical. -/
theorem support_vertical (α : ℝ) {N j i : ℕ} (hN : 2 ≤ N) (hi : i ∈ stops N j)
    {z : ℝ × ℝ} (hz : z ∈ (mu α N).support)
    (hd : |z.1 - xStop N j i| < (2:ℝ)⁻¹ ^ (N*(j+1)) / 2) :
    z.1 = xStop N j i := by
  let r : ℝ := (2:ℝ)⁻¹ ^ (N*(j+1)) / 2
  have hs : IsClosed {w : ℝ × ℝ | w.1 = xStop N j i ∨ r ≤ |w.1 - xStop N j i|} :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_le continuous_const (continuous_fst.sub continuous_const).abs)
  have ha : ∀ᵐ w ∂mu α N, w.1 = xStop N j i ∨ r ≤ |w.1 - xStop N j i| := by
    filter_upwards [ae_stops α N] with w hw
    refine or_iff_not_imp_right.mpr fun h => ?_
    have hint : w.1 ∈ xInterval N j i := by
      have hx := abs_lt.mp (lt_of_not_ge h)
      unfold r xStop center at hx
      unfold xInterval interval
      rw [space_scale hN, Nat.cast_pow, Nat.cast_ofNat] at hx ⊢
      rw [inv_pow] at hx
      simp only [mem_Ico]
      have hr : 0 < (2:ℝ) ^ (N*(j+1)) := by positivity
      field_simp at hx ⊢
      constructor <;> linarith
    obtain ⟨k, a, ha, hw, _⟩ := hw
    rw [hw] at hint
    obtain ⟨rfl, rfl⟩ := (xStop_mem_interval_iff hi ha).mp hint
    exact hw
  exact (Measure.support_subset_of_isClosed hs ha hz).resolve_right (not_le.mpr hd)

/-! Conditional counts inside earlier cells. A coarse test interval is
constant on each finer half-open interval. This also handles grid endpoints. -/

theorem ancestor {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (a : ℕ) :
    interval (m*r) a ⊆ interval m (a/r) := by
  have h := interval_refine hm (Nat.mod_lt a hr) (a/r)
  rwa [Nat.div_add_mod' a r] at h

theorem same_cell {m M i a : ℕ} (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M)
    {x y : ℝ} (hx : x ∈ interval M a) (hy : y ∈ interval M a) :
    x ∈ interval m i ↔ y ∈ interval m i := by
  obtain ⟨r, rfl⟩ := hd
  have h := ancestor hm (Nat.pos_of_mul_pos_left hM) a
  by_cases e : a/r = i
  · rw [← e]
    exact iff_of_true (h hx) (h hy)
  · have hn := Set.disjoint_left.mp (interval_disjoint hm e)
    exact iff_of_false (hn (h hx)) (hn (h hy))

namespace Grid

variable (g : Grid)

theorem scale_dvd {h k : ℕ} (hle : h ≤ k) : g.scale h ∣ g.scale k := by
  induction k, hle using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => rw [scale]; exact ih.trans (dvd_mul_right _ _)

def trim (m i h : ℕ) (s : Finset ℕ) :=
  s.filter (fun a => center (g.scale h) a ∈ interval m i)

theorem trim_step {m h b : ℕ} (hm : 0 < m) (hd : m ∣ g.scale h) (hb : b ≤ 1)
    (i : ℕ) (s : Finset ℕ) :
    g.trim m i (h+1) (g.children h b s) = g.children h b (g.trim m i h s) := by
  have key {a k : ℕ} (hk : k < g.half h) :
      center (g.scale (h+1)) (a*(g.half h*2)+(k*2+b)) ∈ interval m i ↔
      center (g.scale h) a ∈ interval m i := by
    refine same_cell hm (g.scale_pos h) hd ?_ (center_mem (g.scale_pos h) a)
    have hx := center_mem (g.scale_pos (h+1)) (a*(g.half h*2)+(k*2+b))
    rw [scale] at hx ⊢
    exact interval_refine (g.scale_pos h) (show k*2+b < g.half h*2 by omega) a hx
  ext x
  simp only [trim, Finset.mem_filter, mem_children]
  constructor
  · rintro ⟨⟨a, ha, k, hk, rfl⟩, hx⟩
    exact ⟨a, ⟨ha, (key hk).mp hx⟩, k, hk, rfl⟩
  · rintro ⟨a, ⟨ha, hc⟩, k, hk, rfl⟩
    exact ⟨⟨a, ha, k, hk, rfl⟩, (key hk).mpr hc⟩

theorem trim_word {b i h : ℕ} (hi : i ∈ g.words b h) :
    g.trim (g.scale h) i h (g.words b h) = {i} := by
  ext a
  simp only [trim, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro h'
    by_contra e
    exact Set.disjoint_left.mp (interval_disjoint (g.scale_pos h) e)
      (center_mem (g.scale_pos h) a) h'.2
  · rintro rfl
    exact ⟨hi, center_mem (g.scale_pos _) _⟩

theorem trim_card {b i h k : ℕ} (hb : b ≤ 1) (hi : i ∈ g.words b h) (hle : h ≤ k) :
    (g.trim (g.scale h) i k (g.words b k)).card * (g.scale h * 2^(k-h)) = g.scale k := by
  induction k, hle using Nat.le_induction with
  | base => simp [g.trim_word hi]
  | succ k hk ih =>
    rw [words, g.trim_step (g.scale_pos h) (g.scale_dvd hk) hb, card_children, scale,
      Nat.succ_sub hk, pow_succ]
    conv => rhs; rw [← ih]
    ring

theorem volume_inter {b i h k : ℕ} (hb : b ≤ 1) (hi : i ∈ g.words b h) (hle : h ≤ k) :
    volume (interval (g.scale h) i ∩ g.cover k (g.words b k)) =
      (g.scale h : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (k-h) := by
  let s := g.trim (g.scale h) i k (g.words b k)
  have he : interval (g.scale h) i ∩ g.cover k (g.words b k) = g.cover k s := by
    ext t
    constructor
    · rintro ⟨ht, ht'⟩
      obtain ⟨a, ha, hta⟩ := mem_iUnion₂.mp ht'
      exact mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,
        (same_cell (g.scale_pos h) (g.scale_pos k) (g.scale_dvd hle)
          hta (center_mem (g.scale_pos k) a)).mp ht⟩, hta⟩
    · intro ht
      obtain ⟨a, ha, hta⟩ := mem_iUnion₂.mp ht
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      exact ⟨(same_cell (g.scale_pos h) (g.scale_pos k) (g.scale_dvd hle)
        (center_mem (g.scale_pos k) a) hta).mp ha', mem_iUnion₂.mpr ⟨a, ha, hta⟩⟩
  have hd : (↑s : Set ℕ).PairwiseDisjoint (interval (g.scale k)) :=
    fun _ _ _ _ hne => interval_disjoint (g.scale_pos k) hne
  have hc : s.card * (g.scale h * 2^(k-h)) = g.scale k := g.trim_card hb hi hle
  have hn : s.card ≠ 0 := left_ne_zero_of_mul (hc ▸ (g.scale_pos k).ne' : s.card *
    (g.scale h * 2^(k-h)) ≠ 0)
  rw [he, cover, measure_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  simp only [volume_interval (g.scale_pos k), Finset.sum_const, nsmul_eq_mul]
  rw [← hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_inv (by simp [Finset.card_ne_zero.mp hn]) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel
      (by exact_mod_cast hn) (by simp), one_mul, ENNReal.mul_inv (by simp) (by simp),
    ENNReal.inv_pow]

end Grid

theorem center_ancestor {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (a i : ℕ) :
    center (m*r) a ∈ interval m i ↔ a / r = i := by
  have hx := ancestor hm hr a (center_mem (Nat.mul_pos hm hr) a)
  exact ⟨fun h => by
    by_contra hne
    exact Set.disjoint_left.mp (interval_disjoint hm hne) hx h,
    fun h => h ▸ hx⟩

theorem Grid.trim_partial (g : Grid) {m r h i b : ℕ} (hm : 0 < m) (hr : 0 < r)
    (he : g.scale (h+1) = m*(r*2)) (hb : b ≤ 1) {s : Finset ℕ}
    (hi : interval m i ⊆ g.cover h s) :
    (g.trim m i (h+1) (g.children h b s)).card = r := by
  have hr' : 0 < r*2 := by omega
  have hd : 0 < g.half h * 2 := Nat.mul_pos (g.pos h) (by decide)
  let f : ℕ → ℕ := fun k => i*(r*2)+(k*2+b)
  have hf : Function.Injective f := by intro x y hxy; unfold f at hxy; omega
  suffices e : g.trim m i (h+1) (g.children h b s) = (Finset.range r).image f by
    rw [e, Finset.card_image_of_injective _ hf, Finset.card_range]
  ext a
  simp only [Grid.trim, Finset.mem_filter, Grid.mem_children, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨u, _, k, hk, hu⟩, hx⟩
    rw [he, center_ancestor hm hr'] at hx
    have ha := Nat.div_add_mod' a (r*2)
    rw [hx] at ha
    have ht := Nat.mod_lt a hr'
    refine ⟨a%(r*2)/2, by omega, ?_⟩
    unfold f
    rw [← Nat.mul_assoc] at ha hu ⊢
    omega
  · rintro ⟨k, hk, rfl⟩
    have hx : center (g.scale (h+1)) (f k) ∈ interval m i := by
      rw [he, center_ancestor hm hr']
      unfold f
      rw [Nat.mul_comm i, Nat.mul_add_div hr', Nat.div_eq_of_lt (by omega), Nat.add_zero]
    refine ⟨?_, hx⟩
    obtain ⟨u, hu, hx'⟩ := mem_iUnion₂.mp (hi hx)
    rw [Grid.scale, center_ancestor (g.scale_pos h) hd] at hx'
    have ha := Nat.div_add_mod' (f k) (g.half h*2)
    rw [hx'] at ha
    have ht := Nat.mod_lt (f k) hd
    refine ⟨u, hu, f k%(g.half h*2)/2, by omega, ?_⟩
    unfold f at ha ⊢
    simp only [← Nat.mul_assoc] at ha ⊢
    omega

/-- Number of descendants after the first subsequent test. The interval
may start at any intermediate level in the block. -/
theorem spatial_count {N h i j k : ℕ} (hN : 2 ≤ N) (hh : h < N*(j+1))
    (hi : interval (2^h) i ⊆ alive N j) (hk : j ≤ k) {b :  ℕ} (hb : b ≤ 1) :
    ((space N).trim (2^h) i (k+1)
      ((space N).children k b ((space N).words 1 k))).card =
      2 ^ (N*(k+1)-h-(k+1-j)) := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    have he : (space N).scale (j+1) = 2^h * (2^(N*(j+1)-h-1)*2) := by
      rw [space_scale hN, ← pow_succ, ← pow_add]
      congr 1
      omega
    rw [show j+1-j = 1 by omega]
    exact (space N).trim_partial (by positivity) (by positivity) he hb hi
  | succ k hk ih =>
    have hl := hh.trans_le (Nat.mul_le_mul_left N (Nat.succ_le_succ hk))
    have hd : 2^h ∣ (space N).scale (k+1) := by
      rw [space_scale hN]
      exact pow_dvd_pow 2 hl.le
    rw [Grid.trim_step _ (by positivity) hd hb, Grid.card_children, Grid.words, ih le_rfl]
    change 2 ^ (N*(k+1)-h-(k+1-j)) * 2 ^ (N-1) = _
    rw [← pow_add, Nat.mul_succ N (k+1)]
    congr 1
    have hg := Nat.mul_le_mul_right (k-j) hN
    have e : N*(k+1) = N*(j+1) + N*(k-j) := by
      rw [← mul_add, show j+1+(k-j) = k+1 by omega]
    omega

theorem xStop_alive_iff {N k a : ℕ} (ha : a ∈ stops N k) (j : ℕ) :
    xStop N k a ∈ alive N j ↔ j ≤ k := by
  constructor
  · intro hx
    by_contra! h
    exact Set.disjoint_left.mp (stopped_disjoint_alive N k) (xStop_mem ha)
      (alive_antitone N h hx)
  · exact fun h => alive_antitone N h (stopped_subset N k (xStop_mem ha))

/-- The geometric tail is a restriction to a concrete Borel event in x. -/
theorem survivors_restrict (α : ℝ) (N j : ℕ) :
    (mu α N).restrict (Prod.fst ⁻¹' alive N j) = survivors α N j := by
  ext s hs
  have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' alive N j) :=
    measurable_fst ((space N).measurable_cover _ _)
  rw [Measure.restrict_apply hs, mu, survivors, survivors, Measure.sum_apply _ (hs.inter hm),
    Measure.sum_apply _ hs]
  simp only [Nat.add_zero]
  rw [← Summable.sum_add_tsum_nat_add' (k := j) CompleteLattice.summable]
  have he : (∑ k ∈ Finset.range j, layer α N k (s ∩ Prod.fst ⁻¹' alive N j)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [layer_apply _ _ _ (hs.inter hm)]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hn := (xStop_alive_iff ha j).not.mpr (Nat.not_le.mpr (Finset.mem_range.mp hk))
    have e : Prod.mk (xStop N k a) ⁻¹' (s ∩ Prod.fst ⁻¹' alive N j) = ∅ := by
      ext t; simp [hn]
    simp [e]
  rw [he, zero_add]
  refine tsum_congr fun k => ?_
  rw [layer_apply _ _ _ (hs.inter hm), layer_apply _ _ _ hs]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hx := (xStop_alive_iff ha j).mpr (Nat.le_add_left j k)
  have e : Prod.mk (xStop N (k+j) a) ⁻¹' (s ∩ Prod.fst ⁻¹' alive N j) =
      Prod.mk (xStop N (k+j) a) ⁻¹' s := by ext t; simp [hx]
  rw [e]

theorem mu_alive_F {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (j : ℕ) :
    mu α N (alive N j ×ˢ F α N j) = (2⁻¹ : ℝ≥0∞) ^ j := by
  have e : alive N j ×ˢ F α N j = (Prod.snd ⁻¹' F α N j) ∩ (Prod.fst ⁻¹' alive N j) := by
    ext; simp [and_comm]
  rw [e, ← Measure.restrict_apply ((measurable_F α N j).preimage measurable_snd),
    survivors_restrict, survivors_F hN]

/-- Level-h grid box before stopping. -/
def cell (α : ℝ) (h i u : ℕ) :=
  interval (2^h) i ×ˢ interval ((time α).scale h) u

theorem measurable_cell (α : ℝ) (h i u : ℕ) : MeasurableSet (cell α h i u) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem layer_cell {α : ℝ} {N h i u j k : ℕ} (hN : 2 ≤ N)
    (hh : h < N*(j+1)) (hi : interval (2^h) i ⊆ alive N j)
    (hu : u ∈ (time α).words 0 h) (hk : j ≤ k) :
    layer α N k (cell α h i u) =
      ((time α).scale h : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (k+1-j) := by
  have hl := hh.trans_le (Nat.mul_le_mul_left N (Nat.succ_le_succ hk))
  have hg := Nat.mul_le_mul_right (k-j) hN
  have e : N*(k+1) = N*(j+1) + N*(k-j) := by
    rw [← mul_add, show j+1+(k-j) = k+1 by omega]
  have hex : N*(k+1)-h = (N*(k+1)-h-(k+1-j)) + (k+1-j) := by omega
  have hv : volume (interval ((time α).scale h) u ∩ F α N (k+1)) =
      ((time α).scale h : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (N*(k+1)-h) :=
    (time α).volume_inter (Nat.zero_le _) hu hl.le
  rw [cell, layer_rectangle α N k (s := interval (2^h) i)
    (t := interval ((time α).scale h) u) measurableSet_Ico measurableSet_Ico,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hv, hex]
  change (((space N).trim (2^h) i (k+1) (stops N k)).card : ℝ≥0∞) * _ = _
  rw [stops, spatial_count hN hh hi hk (Nat.zero_le 1), Nat.cast_pow, Nat.cast_ofNat, pow_add,
    mul_left_comm, ← mul_assoc (2 ^ _ : ℝ≥0∞), ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow, one_mul]

/-- Among the active cells the proportion surviving any further m tests
is exactly 2^(-m), independently of the position of the cell in its block. -/
theorem active_tail {α : ℝ} {N h i u j : ℕ} (hN : 2 ≤ N)
    (hh : h < N*(j+1)) (hi : interval (2^h) i ⊆ alive N j)
    (hu : u ∈ (time α).words 0 h) (m : ℕ) :
    survivors α N (m+j) (cell α h i u) =
      ((time α).scale h : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := by
  rw [survivors, Measure.sum_apply _ (measurable_cell _ _ _ _)]
  have e (k : ℕ) : layer α N (k+(m+j)) (cell α h i u) =
      ((time α).scale h : ℝ≥0∞)⁻¹ * ((2⁻¹ : ℝ≥0∞)^k * 2⁻¹ ^ (m+1)) := by
    rw [layer_cell hN hh hi hu (by omega : j ≤ k+(m+j)),
      show k+(m+j)+1-j = k+(m+1) by omega, pow_add]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
    pow_succ', ← mul_assoc (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

theorem active_cell_mass {α : ℝ} (hα : 1 ≤ α) {N h i u j : ℕ} (hN : 2 ≤ N)
    (hh : h < N*(j+1)) (hi : interval (2^h) i ⊆ alive N j)
    (hu : u ∈ (time α).words 0 h) :
    mu α N (cell α h i u) = (2⁻¹ : ℝ≥0∞) ^ bits α h := by
  have ht := active_tail hN hh hi hu 0
  have hs : cell α h i u ⊆ Prod.fst ⁻¹' alive N j := fun _ hx => hi hx.1
  rw [zero_add, ← survivors_restrict, Measure.restrict_apply (measurable_cell _ _ _ _),
    inter_eq_self_of_subset_left hs, pow_zero, mul_one, time_scale hα, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.inv_pow] at ht
  exact ht

/-! The full dyadic grid in x works after a stop too. Among descendants
of a stopped interval only the unique interval containing its center has
positive mass. The alternatives below exhaust all positive cells. -/

theorem interval_subset_of_mem {m M i a : ℕ} (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M)
    {x : ℝ} (hx : x ∈ interval M a) (hy : x ∈ interval m i) :
    interval M a ⊆ interval m i :=
  fun _ hz => (same_cell hm hM hd hx hz).mp hy

theorem post_cell {α : ℝ} {N k a h i u : ℕ} (ha : a ∈ stops N k)
    (hi : interval (2^h) i ⊆ xInterval N k a)
    (hx : xStop N k a ∈ interval (2^h) i)
    (hu : interval ((time α).scale h) u ⊆ F α N (k+1)) :
    mu α N (cell α h i u) = ((time α).scale h : ℝ≥0∞)⁻¹ := by
  have hs : cell α h i u ⊆ Prod.fst ⁻¹' xInterval N k a := fun _ hy => hi hy.1
  have he : Prod.mk (xStop N k a) ⁻¹' cell α h i u = interval ((time α).scale h) u := by
    ext t; simp [cell, hx]
  rw [← inter_eq_self_of_subset_left hs, ← Measure.restrict_apply (measurable_cell _ _ _ _),
    mu_stop_restrict α ha, Measure.map_apply (by fun_prop) (measurable_cell _ _ _ _), he,
    Measure.restrict_apply (show MeasurableSet (interval ((time α).scale h) u)
      from measurableSet_Ico), inter_eq_self_of_subset_left hu,
    volume_interval ((time α).scale_pos _)]

def onPatch (α : ℝ) (N : ℕ) (z : ℝ × ℝ) :=
  ∃ k, ∃ a ∈ stops N k, z.1 = xStop N k a ∧ z.2 ∈ F α N (k+1)

theorem cell_law {α : ℝ} {N h i u j : ℕ} (hN : 2 ≤ N)
    (hj : N*j ≤ h) (hh : h < N*(j+1)) {z : ℝ × ℝ}
    (hz : onPatch α N z) (hc : z ∈ cell α h i u) :
    mu α N (cell α h i u) = ((time α).scale h : ℝ≥0∞)⁻¹ ∧
    ∀ m : ℕ, survivors α N (m+j) (cell α h i u) ≤
      ((time α).scale h : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := by
  obtain ⟨k, a, ha, hx, ht⟩ := hz
  have hx' : xStop N k a ∈ interval (2^h) i := hx ▸ hc.1
  by_cases hk : k < j
  · have hl : N*(k+1) ≤ h := (Nat.mul_le_mul_left N hk).trans hj
    have hd : (space N).scale (k+1) ∣ 2^h := by
      rw [space_scale hN]
      exact pow_dvd_pow 2 hl
    have hi := interval_subset_of_mem ((space N).scale_pos _) (by positivity) hd
      hx' (center_mem ((space N).scale_pos (k+1)) a)
    obtain ⟨v, hv, htv⟩ := mem_iUnion₂.mp ht
    have hu : interval ((time α).scale h) u ⊆ F α N (k+1) := by
      intro t ht'
      exact mem_iUnion₂.mpr ⟨v, hv, interval_subset_of_mem ((time α).scale_pos _)
        ((time α).scale_pos _) ((time α).scale_dvd hl) hc.2 htv ht'⟩
    refine ⟨post_cell ha hi hx' hu, fun m => ?_⟩
    have hd' : Disjoint (cell α h i u) (Prod.fst ⁻¹' alive N (m+j)) := by
      apply Set.disjoint_left.mpr
      intro w hw hw'
      exact Set.disjoint_left.mp (stopped_disjoint_alive N k)
        (mem_iUnion₂.mpr ⟨a, ha, hi hw.1⟩) (alive_antitone N (by omega : k+1 ≤ m+j) hw')
    rw [← survivors_restrict, Measure.restrict_apply (measurable_cell _ _ _ _),
      Set.disjoint_iff_inter_eq_empty.mp hd', measure_empty]
    exact zero_le
  · have hkj := Nat.le_of_not_gt hk
    have hl := hh.le.trans (Nat.mul_le_mul_left N (Nat.succ_le_succ hkj))
    have hd : (space N).scale j ∣ 2^h := by
      rw [space_scale hN]
      exact pow_dvd_pow 2 hj
    obtain ⟨v, hv, htv⟩ := mem_iUnion₂.mp ((xStop_alive_iff ha j).mpr hkj)
    have hi : interval (2^h) i ⊆ alive N j := by
      intro t ht'
      exact mem_iUnion₂.mpr ⟨v, hv, interval_subset_of_mem ((space N).scale_pos _)
        (by positivity) hd hx' htv ht'⟩
    have hu : u ∈ (time α).words 0 h := by
      obtain ⟨w, hw, htw⟩ := mem_iUnion₂.mp ((time α).antitone_cover (Nat.zero_le 1) hl ht)
      have he : w = u := by
        by_contra hne
        exact Set.disjoint_left.mp (interval_disjoint ((time α).scale_pos _) hne) htw hc.2
      exact he ▸ hw
    refine ⟨?_, fun m => (active_tail hN hh hi hu m).le⟩
    have ht' := active_tail hN hh hi hu 0
    have hs : cell α h i u ⊆ Prod.fst ⁻¹' alive N j := fun _ hy => hi hy.1
    rw [zero_add, ← survivors_restrict, Measure.restrict_apply (measurable_cell _ _ _ _),
      inter_eq_self_of_subset_left hs, pow_zero, mul_one] at ht'
    exact ht'

theorem level_index {N : ℕ} (hN : 2 ≤ N) (h : ℕ) :
    N*(h/N) ≤ h ∧ h < N*(h/N+1) := by
  have hp : 0 < N := by omega
  exact ⟨Nat.mul_div_le _ _, by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩

theorem cell_mass {α : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N) (h i u : ℕ) :
    mu α N (cell α h i u) = 0 ∨
    mu α N (cell α h i u) = (2⁻¹ : ℝ≥0∞) ^ bits α h := by
  by_cases he : ∃ z ∈ cell α h i u, onPatch α N z
  · obtain ⟨z, hz, hp⟩ := he
    have hm := (cell_law hN (level_index hN h).1 (level_index hN h).2 hp hz).1
    right
    rw [hm, time_scale hα, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  · left
    exact measure_mono_null (by intro z hz hp; exact he ⟨z, hz, hp⟩) (ae_iff.mp (ae_stops α N))

theorem cell_survival_bound {α : ℝ} {N : ℕ} (hN : 2 ≤ N) (h i u m : ℕ) :
    survivors α N (m+h/N) (cell α h i u) ≤ mu α N (cell α h i u) * (2⁻¹ : ℝ≥0∞)^m := by
  by_cases he : ∃ z ∈ cell α h i u, onPatch α N z
  · obtain ⟨z, hz, hp⟩ := he
    have H := cell_law hN (level_index hN h).1 (level_index hN h).2 hp hz
    rw [H.1]
    exact H.2 m
  · have hzero : mu α N (cell α h i u) = 0 :=
      measure_mono_null (by intro z hz hp; exact he ⟨z, hz, hp⟩) (ae_iff.mp (ae_stops α N))
    refine le_trans (survivors_le α N _ _) ?_
    rw [hzero, zero_mul]

def testsLeft (N j : ℕ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' m : ℕ, (alive N (m+j)).indicator (fun _ => (1 : ℝ≥0∞)) z.1

def depth (N : ℕ) (z : ℝ × ℝ) : ℝ≥0∞ := N * testsLeft N 0 z

theorem measurable_testsLeft (N j : ℕ) : Measurable (testsLeft N j) :=
  Measurable.tsum fun m =>
    (measurable_const.indicator ((space N).measurable_cover (m+j)
      ((space N).words 1 (m+j)))).comp measurable_fst

theorem measurable_depth (N : ℕ) : Measurable (depth N) :=
  measurable_const.mul (measurable_testsLeft N 0)

theorem testsLeft_of_stop {N k a : ℕ} (ha : a ∈ stops N k) {z : ℝ × ℝ}
    (hx : z.1 = xStop N k a) (j : ℕ) :
    testsLeft N j z = ↑(k+1-j) := by
  unfold testsLeft
  rw [tsum_eq_sum (s := Finset.range (k+1-j))]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (by
      intro m hm
      rw [Finset.mem_range] at hm
      exact indicator_of_mem (hx.symm ▸ (xStop_alive_iff ha (m+j)).mpr (by omega)) _)]
    simp
  · intro m hm
    rw [Finset.mem_range] at hm
    exact indicator_of_notMem (by rw [hx, xStop_alive_iff ha]; omega) _

theorem depth_of_stop {N k a : ℕ} (ha : a ∈ stops N k) {z : ℝ × ℝ}
    (hx : z.1 = xStop N k a) : depth N z = ↑(N*(k+1)) := by
  rw [depth, testsLeft_of_stop ha hx, Nat.sub_zero, Nat.cast_mul]

theorem integral_testsLeft (α : ℝ) (N j : ℕ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (∫⁻ z in s, testsLeft N j z ∂mu α N) = ∑' m, survivors α N (m+j) s := by
  unfold testsLeft
  rw [lintegral_tsum]
  · refine tsum_congr fun m => ?_
    have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' alive N (m+j)) :=
      measurable_fst ((space N).measurable_cover _ _)
    have he : (fun z : ℝ × ℝ => (alive N (m+j)).indicator (fun _ => (1 : ℝ≥0∞)) z.1) =
        (Prod.fst ⁻¹' alive N (m+j)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z : 1
      simp [Set.indicator]
    rw [he, setLIntegral_indicator hm, setLIntegral_const, one_mul, inter_comm,
      ← Measure.restrict_apply hs, survivors_restrict]
  · exact fun m => ((measurable_const.indicator ((space N).measurable_cover (m+j)
      ((space N).words 1 (m+j)))).comp measurable_fst).aemeasurable

theorem mean_depth (α : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (∫⁻ z, depth N z ∂mu α N) = 2 * (N : ℝ≥0∞) := by
  unfold depth
  rw [lintegral_const_mul _ (measurable_testsLeft _ _)]
  have he := integral_testsLeft α N 0 MeasurableSet.univ
  simp only [Measure.restrict_univ, Nat.add_zero, survivors_mass hN, ENNReal.tsum_geometric_two] at he
  rw [he, mul_comm]

theorem remaining_bound (α : ℝ) (N h : ℕ) :
    ∀ᵐ z ∂mu α N, depth N z - h ≤ (N : ℝ≥0∞) * testsLeft N (h/N) z := by
  filter_upwards [ae_stops α N] with z hz
  obtain ⟨k, a, ha, hx, _⟩ := hz
  rw [depth_of_stop ha hx, testsLeft_of_stop ha hx, tsub_le_iff_right, ← Nat.cast_mul,
    ← Nat.cast_add]
  have hl := Nat.mul_div_le h N
  have e : N*(k+1) ≤ N*(k+1-h/N) + N*(h/N) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast (e.trans (Nat.add_le_add_left hl _))

/-- Integral form of the conditional waiting-time bound, including stopped cells. -/
theorem remaining_cell (α : ℝ) {N : ℕ} (hN : 2 ≤ N) (h i u : ℕ) :
    (∫⁻ z in cell α h i u, depth N z - h ∂mu α N) ≤
      2 * (N : ℝ≥0∞) * mu α N (cell α h i u) := by
  refine le_trans (lintegral_mono_ae (ae_restrict_of_ae (remaining_bound α N h))) ?_
  rw [lintegral_const_mul _ (measurable_testsLeft _ _),
    integral_testsLeft α N _ (measurable_cell _ _ _ _)]
  refine (mul_le_mul_right (tsum_le_tsum (cell_survival_bound hN h i u)) (N : ℝ≥0∞)).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact le_of_eq (by ring)

/-! Growth and local control of the remaining depth in the two-coordinate
metric. The constants in these estimates are independent of N. -/

def box (α : ℝ) (p : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - p.1| < R ∧ |z.2 - p.2| < R ^ α}

theorem isOpen_box (α : ℝ) (p : ℝ × ℝ) (R : ℝ) : IsOpen (box α p R) :=
  (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)

def neighbors (m : ℕ) (x : ℝ) := Finset.Icc (⌊x*m⌋₊ - 1) (⌊x*m⌋₊ + 1)

theorem card_neighbors (m : ℕ) (x : ℝ) : (neighbors m x).card ≤ 3 := by
  rw [neighbors, Nat.card_Icc]
  omega

theorem mem_floor_interval {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y) :
    y ∈ interval m ⌊y*m⌋₊ := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (by positivity)), (lt_div_iff₀ hp).mpr
    (Nat.lt_floor_add_one _)⟩

theorem mem_neighbors {m : ℕ} (hm : 0 < m) {x y : ℝ} (hy : 0 ≤ y)
    (hd : |y-x| < (m : ℝ)⁻¹) : ⌊y*m⌋₊ ∈ neighbors m x := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← one_div, lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt] at hd
  have hyt : 0 ≤ y*m := by positivity
  have h1 : y*m < x*m+1 := by linarith
  have h2 : x*m < y*m+1 := by linarith
  rw [neighbors, Finset.mem_Icc, tsub_le_iff_right]
  constructor
  · rw [← Nat.floor_add_one hyt]
    exact Nat.floor_le_floor h2.le
  · have ht := Nat.lt_floor_add_one (x*m)
    have hle : (↑⌊y*m⌋₊ : ℝ) < (↑⌊x*m⌋₊ : ℝ)+1+1 := by
      linarith [Nat.floor_le hyt]
    exact Nat.le_of_lt_succ (by exact_mod_cast hle)

theorem patch_nonneg {α : ℝ} {N : ℕ} {z : ℝ × ℝ} (hz : onPatch α N z) :
    0 ≤ z.1 ∧ 0 ≤ z.2 := by
  obtain ⟨k, a, ha, hx, ht⟩ := hz
  rw [hx]
  exact ⟨(xStop_unit ha).1, (F_unit α N _ ht).1⟩

def dyadic (h : ℕ) : ℝ := (2:ℝ)⁻¹ ^ h
def width (α : ℝ) (h : ℕ) := dyadic (bits α h)

theorem dyadic_pos (h : ℕ) : 0 < dyadic h := by unfold dyadic; positivity

theorem width_bounds {α : ℝ} (hα : 1 ≤ α) (h : ℕ) :
    dyadic h ^ α ≤ width α h ∧ width α h ≤ 2 * dyadic h ^ α := by
  have ha : 0 ≤ α := by linarith
  have hl : (bits α h : ℝ) ≤ α * h := Nat.floor_le (by positivity)
  have hu : α * h < (bits α h : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold width dyadic
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (h : ℝ), ← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hl
  · have e := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num) hu.le
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at e
    linarith

theorem width_scale {α : ℝ} (hα : 1 ≤ α) (h : ℕ) :
    ((time α).scale h : ℝ)⁻¹ = width α h := by
  rw [time_scale hα, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
  rfl

theorem cell_bound {α : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N) (h i u : ℕ) :
    mu α N (cell α h i u) ≤ ENNReal.ofReal (width α h) := by
  rcases cell_mass hα hN h i u with e|e
  · rw [e]; exact zero_le
  · rw [e, width, dyadic, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

theorem box_grid_upper {α R : ℝ} (hα : 1 ≤ α) {h : ℕ} (hr : 0 < R)
    (hle : R ≤ dyadic h) (p : ℝ × ℝ) {ν : Measure (ℝ × ℝ)}
    (hae : ∀ᵐ z ∂ν, 0 ≤ z.1 ∧ 0 ≤ z.2)
    {M : ℝ≥0∞} (hc : ∀ i u, ν (cell α h i u) ≤ M) :
    ν (box α p R) ≤ 9 * M := by
  let I := neighbors (2^h) p.1
  let U := neighbors ((time α).scale h) p.2
  have hs : box α p R ≤ᵐ[ν] ⋃ i ∈ I, ⋃ u ∈ U, cell α h i u := by
    filter_upwards [hae] with z hz
    intro hx
    have h1 : |z.1 - p.1| < (↑(2^h : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
      exact hx.1.trans_le hle
    have h2 : |z.2 - p.2| < ((time α).scale h : ℝ)⁻¹ := by
      rw [width_scale hα]
      exact hx.2.trans_le ((Real.rpow_le_rpow hr.le hle (by linarith)).trans (width_bounds hα h).1)
    exact mem_iUnion₂.mpr ⟨_, mem_neighbors (by positivity) hz.1 h1, mem_iUnion₂.mpr
      ⟨_, mem_neighbors ((time α).scale_pos _) hz.2 h2,
        mem_floor_interval (by positivity) hz.1, mem_floor_interval ((time α).scale_pos _) hz.2⟩⟩
  refine (measure_mono_ae hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ I, ∑ _u ∈ U, M := Finset.sum_le_sum fun i _ =>
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u _ => hc i u)
    _ = (I.card : ℝ≥0∞) * (U.card * M) := by simp [nsmul_eq_mul]
    _ ≤ 9 * M := by
      rw [← mul_assoc]
      apply mul_le_mul_left
      have hi : (I.card : ℝ≥0∞) ≤ 3 := by exact_mod_cast card_neighbors _ _
      have hu : (U.card : ℝ≥0∞) ≤ 3 := by exact_mod_cast card_neighbors _ _
      exact (mul_le_mul' hi hu).trans (by norm_num)

theorem dyadic_near {R : ℝ} (hr : 0 < R) (hR : R ≤ 1) :
    ∃ h, dyadic (h+1) < R ∧ R ≤ dyadic h :=
  exists_nat_pow_near_of_lt_one hr hR (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)

theorem width_upper {α R : ℝ} (hα : 1 ≤ α) {h : ℕ} (hl : dyadic (h+1) < R) :
    width α h ≤ 2 * (2*R)^α := by
  have hd : dyadic h ≤ 2*R := by
    unfold dyadic at *
    rw [pow_succ] at hl
    linarith
  exact (width_bounds hα h).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dyadic_pos h).le hd (by linarith))
      (by norm_num))

theorem box_upper {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) (hR : R ≤ 1) (p : ℝ × ℝ) :
    mu α N (box α p R) ≤ ENNReal.ofReal (18 * (2*R)^α) := by
  obtain ⟨h, hl, hu⟩ := dyadic_near hr hR
  have hae : ∀ᵐ z ∂mu α N, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (ae_stops α N).mono fun _ hz => patch_nonneg hz
  refine (box_grid_upper hα hr hu p hae (cell_bound hα hN h)).trans ?_
  rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [width_upper hα hl])

theorem remaining_box {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    {h : ℕ} (hl : dyadic (h+1) < R) (hu : R ≤ dyadic h) (p : ℝ × ℝ) :
    (∫⁻ z in box α p R, depth N z - h ∂mu α N) ≤
      2 * (N : ℝ≥0∞) * ENNReal.ofReal (18 * (2*R)^α) := by
  have hr := (dyadic_pos _).trans hl
  let f := fun z => depth N z - (h : ℝ≥0∞)
  have hae : ∀ᵐ z ∂(mu α N).withDensity f, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (withDensity_absolutelyContinuous (mu α N) f).ae_le
      ((ae_stops α N).mono fun _ hz => patch_nonneg hz)
  have hc (i u : ℕ) : (mu α N).withDensity f (cell α h i u) ≤
      2 * (N : ℝ≥0∞) * ENNReal.ofReal (width α h) := by
    rw [withDensity_apply f (measurable_cell _ _ _ _)]
    exact (remaining_cell α hN h i u).trans (mul_le_mul_right (cell_bound hα hN h i u) _)
  rw [← withDensity_apply f (isOpen_box _ _ _).measurableSet]
  refine (box_grid_upper hα hr hu p hae hc).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [width_upper hα hl])

theorem interval_diam {m i : ℕ} (_hm : 0 < m) {x y : ℝ}
    (hx : x ∈ interval m i) (hy : y ∈ interval m i) : |x-y| < (m:ℝ)⁻¹ := by
  rw [abs_lt]
  simp only [interval, mem_Ico, add_div, one_div] at hx hy
  constructor <;> linarith

theorem box_grid_lower {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) {p : ℝ × ℝ} (hp : p ∈ (mu α N).support)
    {k : ℕ} (hx : dyadic k ≤ R/2) (ht : width α k ≤ R^α/2) :
    ENNReal.ofReal (width α k) ≤ mu α N (box α p R) := by
  let s : Set (ℝ × ℝ) := {z | |z.1 - p.1| < R/2 ∧ |z.2 - p.2| < R^α/2}
  have hopen : IsOpen s :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  have hps : p ∈ s := by
    simp only [s, mem_ofPred_eq, sub_self, abs_zero]
    constructor <;> positivity
  have hpos := (Measure.mem_support_iff_forall p).mp hp s (hopen.mem_nhds hps)
  obtain ⟨z, hz, ha⟩ : ∃ z ∈ s, onPatch α N z := by
    by_contra he
    exact hpos.ne' (measure_mono_null (by intro z hz ha; exact he ⟨z, hz, ha⟩)
      (ae_iff.mp (ae_stops α N)))
  let i := ⌊z.1 * (↑(2^k : ℕ) : ℝ)⌋₊
  let u := ⌊z.2 * (↑((time α).scale k) : ℝ)⌋₊
  have hc : z ∈ cell α k i u :=
    ⟨mem_floor_interval (by positivity) (patch_nonneg ha).1,
      mem_floor_interval ((time α).scale_pos _) (patch_nonneg ha).2⟩
  have he := (cell_law hN (level_index hN k).1 (level_index hN k).2 ha hc).1
  have hsub : cell α k i u ⊆ box α p R := by
    intro w hw
    constructor
    · have hwd := interval_diam (by positivity) hw.1 hc.1
      rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow] at hwd
      exact lt_of_le_of_lt (abs_sub_le _ z.1 _) (by
        have hw' : |w.1-z.1| < R/2 := hwd.trans_le hx
        linarith [hz.1])
    · have hwd := interval_diam ((time α).scale_pos _) hw.2 hc.2
      rw [width_scale hα] at hwd
      exact lt_of_le_of_lt (abs_sub_le _ z.2 _) (by linarith [hz.2])
  refine le_trans ?_ (measure_mono hsub)
  rw [he, ← width_scale hα, ENNReal.ofReal_inv_of_pos (by exact_mod_cast (time α).scale_pos k),
    ENNReal.ofReal_natCast]

theorem box_lower {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) (hR : R ≤ 1) {p : ℝ × ℝ} (hp : p ∈ (mu α N).support) :
    ENNReal.ofReal ((R/8)^α) ≤ mu α N (box α p R) := by
  obtain ⟨h, hl, hu⟩ := dyadic_near hr hR
  have h1 : R/8 ≤ dyadic (h+3) := by
    unfold dyadic at *
    rw [pow_add]
    linarith
  have h2 : dyadic (h+3) ≤ R/4 := by
    unfold dyadic at *
    rw [pow_succ] at hl
    rw [pow_add]
    linarith
  have ht : width α (h+3) ≤ R^α/2 := by
    have h3 : (4:ℝ) ≤ 4^α := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hα
    have h4 := Real.rpow_le_rpow (dyadic_pos _).le h2 (by linarith : 0 ≤ α)
    rw [Real.div_rpow hr.le (by norm_num)] at h4
    have h5 : R^α / 4^α ≤ R^α / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
    linarith [(width_bounds hα (h+3)).2]
  exact le_trans (ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by positivity) h1
    (by linarith : 0 ≤ α)).trans (width_bounds hα _).1))
    (box_grid_lower hα hN hr hp (by linarith) ht)

/-! The square estimate for the pair. We bound the actual cost of the
measurable choice of vertical through the center, which dominates the
infimum over verticals. All integrals here are nonnegative integrals. -/

def growth (α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (18 * (2:ℝ)^α)

theorem growth_ge_one (α : ℝ) (hα : 1 ≤ α) : 1 ≤ growth α := by
  have ha := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by linarith : 0 ≤ α)
  exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ 18 * 2^α by linarith)

theorem growth_eq {R : ℝ} (hr : 0 < R) (α : ℝ) :
    ENNReal.ofReal (18 * (2*R)^α) = growth α * ENNReal.ofReal (R^α) := by
  rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rfl

theorem box_upper_all {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) (p : ℝ × ℝ) :
    mu α N (box α p R) ≤ growth α * ENNReal.ofReal (R^α) := by
  have := probability hN α
  rcases le_total R 1 with hR|hR
  · rw [← growth_eq hr]
    exact box_upper hα hN hr hR p
  · refine (prob_le_one).trans (one_le_mul_of_one_le_of_one_le (growth_ge_one α hα) ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hR (by linarith))

def cost (α : ℝ) (N : ℕ) (q : ℝ × ℝ) (r c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((r^α * r^2)⁻¹) *
    ∫⁻ z in box α q r, ENNReal.ofReal ((z.1 - c)^2) ∂mu α N

def betaSq (α : ℝ) (N : ℕ) (q : ℝ × ℝ) (r : ℝ) := ⨅ c : ℝ, cost α N q r c

def trial (α : ℝ) (N : ℕ) (q : ℝ × ℝ) (r : ℝ) :=
  cost α N q r q.1 * ENNReal.ofReal r⁻¹

theorem cost_bound {α r : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < r) (q : ℝ × ℝ) : cost α N q r q.1 ≤ growth α := by
  have hi : (∫⁻ z in box α q r, ENNReal.ofReal ((z.1-q.1)^2) ∂mu α N) ≤
      ENNReal.ofReal (r^2) * mu α N (box α q r) := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono' (isOpen_box _ _ _).measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hz.1.le))
  unfold cost
  refine (mul_le_mul_right (hi.trans (mul_le_mul_right (box_upper_all hα hN hr q) _)) _).trans ?_
  rw [mul_left_comm (ENNReal.ofReal (r^2)), mul_left_comm _ (growth α),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_comm (r^2), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]

theorem trial_zero {α r : ℝ} {N k a : ℕ} (hN : 2 ≤ N) (ha : a ∈ stops N k)
    {q : ℝ × ℝ} (hx : q.1 = xStop N k a) (hr : r ≤ dyadic (N*(k+1)+1)) :
    trial α N q r = 0 := by
  have hi : (∫⁻ z in box α q r, ENNReal.ofReal ((z.1-q.1)^2) ∂mu α N) = 0 := by
    have hm : ∀ᵐ z ∂mu α N, z ∈ (mu α N).support := Measure.support_mem_ae
    apply le_antisymm _ zero_le
    rw [← lintegral_zero (μ := (mu α N).restrict (box α q r))]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hm, ae_restrict_mem (isOpen_box α q r).measurableSet]
      with z hz hzr
    have hd : |z.1 - xStop N k a| < (2:ℝ)⁻¹ ^ (N*(k+1)) / 2 := by
      rw [← hx, div_eq_mul_inv, ← pow_succ]
      exact hzr.1.trans_le hr
    simp [hx, support_vertical α hN ha hz hd]
  rw [trial, cost, hi, mul_zero, zero_mul]

theorem trial_shell {α : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ × ℝ) (h : ℕ) :
    (∫⁻ r in Ioc (dyadic (h+1)) (dyadic h), trial α N q r) ≤ growth α := by
  have hp := dyadic_pos (h+1)
  have he : dyadic h - dyadic (h+1) = dyadic (h+1) := by
    unfold dyadic; rw [pow_succ]; ring
  calc
    _ ≤ ∫⁻ _r in Ioc (dyadic (h+1)) (dyadic h),
          growth α * ENNReal.ofReal (dyadic (h+1))⁻¹ := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro r hr
      exact mul_le_mul' (cost_bound hα hN (hp.trans hr.1) q)
        (ENNReal.ofReal_le_ofReal (inv_anti₀ hp hr.1.le))
    _ = growth α := by
      rw [setLIntegral_const, Real.volume_Ioc, he, mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, mul_one]

theorem trial_truncated {α : ℝ} (hα : 1 ≤ α) {N k a : ℕ} (hN : 2 ≤ N)
    (ha : a ∈ stops N k) {q : ℝ × ℝ} (hx : q.1 = xStop N k a)
    (n h : ℕ) (hle : N*(k+1)+1 ≤ h+n) :
    (∫⁻ r in Ioc 0 (dyadic h), trial α N q r) ≤ growth α * n := by
  induction n generalizing h with
  | zero =>
    have hd : dyadic h ≤ dyadic (N*(k+1)+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [Nat.cast_zero, mul_zero, ← lintegral_zero (μ := (volume : Measure ℝ).restrict (Ioc 0 (dyadic h)))]
    apply setLIntegral_mono' measurableSet_Ioc
    exact fun r hr => (trial_zero hN ha hx (hr.2.trans hd)).le
  | succ n ih =>
    have hd : dyadic (h+1) ≤ dyadic h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [← Ioc_union_Ioc_eq_Ioc (dyadic_pos _).le hd, Nat.cast_succ, mul_add, mul_one]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add (ih (h+1) (by omega)) (trial_shell hα hN q h))

theorem trial_small {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    {h : ℕ} (hu : R ≤ dyadic h) :
    ∀ᵐ q ∂mu α N, (∫⁻ r in Ioc 0 R, trial α N q r) ≤
      growth α * (1 + (depth N q - h)) := by
  filter_upwards [ae_stops α N] with q hq
  obtain ⟨k, a, ha, hx, _⟩ := hq
  rw [depth_of_stop ha hx, ← ENNReal.natCast_sub, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add]
  exact (lintegral_mono_set (Ioc_subset_Ioc le_rfl hu)).trans
    (trial_truncated hα hN ha hx _ h (by omega))

theorem trial_measurable (α : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Measurable (Function.uncurry (trial α N)) := by
  have := probability hN α
  let s : Set (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) := {w | w.2 ∈ box α w.1.1 w.1.2}
  have hs : MeasurableSet s := by
    change MeasurableSet ({w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) | |w.2.1-w.1.1.1| < w.1.2} ∩
      {w | |w.2.2-w.1.1.2| < w.1.2 ^ α})
    refine MeasurableSet.inter ?_ ?_ <;> apply measurableSet_lt <;> fun_prop
  let F := fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => ENNReal.ofReal ((w.2.1-w.1.1.1)^2)
  have hf : Measurable F := by unfold F; fun_prop
  have hm := (hf.indicator hs).lintegral_prod_right' (ν := mu α N)
  have he (v : (ℝ × ℝ) × ℝ) : (∫⁻ z, s.indicator F (v,z) ∂mu α N) =
      ∫⁻ z in box α v.1 v.2, ENNReal.ofReal ((z.1-v.1.1)^2) ∂mu α N := by
    rw [← lintegral_indicator (isOpen_box _ _ _).measurableSet]
    exact lintegral_congr fun z => by simp only [s, F, Set.indicator, mem_ofPred_eq]
  simp_rw [he] at hm
  unfold Function.uncurry trial cost
  exact (Measurable.mul (by fun_prop) hm).mul (by fun_prop)

theorem trial_large {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N) (hR : 1 ≤ R) :
    ∀ᵐ q ∂mu α N, (∫⁻ r in Ioc 0 R, trial α N q r) ≤
      growth α * (ENNReal.ofReal R + depth N q) := by
  have hu : (1:ℝ) ≤ dyadic 0 := by simp [dyadic]
  filter_upwards [trial_small hα hN hu] with q hq
  simp only [Nat.cast_zero, tsub_zero] at hq
  have he : (∫⁻ r in Ioc 1 R, trial α N q r) ≤ growth α * ENNReal.ofReal (R-1) := by
    rw [← Real.volume_Ioc, ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro r hr
    have hle : ENNReal.ofReal r⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hr.1.le)
    exact (mul_le_mul' (cost_bound hα hN (zero_lt_one.trans hr.1) q) hle).trans (mul_one _).le
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hR]
  refine (lintegral_union_le _ _ _).trans ((add_le_add hq he).trans ?_)
  have hr : ENNReal.ofReal R = 1 + ENNReal.ofReal (R-1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith),
      add_sub_cancel]
  rw [hr]
  exact le_of_eq (by ring)

/-- The square bound in the pair (x,t₁) for a concrete choice of planes. -/
theorem trial_square {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) (p : ℝ × ℝ) :
    (∫⁻ q in box α p R, (∫⁻ r in Ioc 0 R, trial α N q r) ∂mu α N) ≤
      growth α * ((1 + 2*N) * (growth α * ENNReal.ofReal (R^α))) := by
  have := probability hN α
  rcases le_total R 1 with hR|hR
  · obtain ⟨h, hl, hu⟩ := dyadic_near hr hR
    refine (lintegral_mono_ae (ae_restrict_of_ae (trial_small hα hN hu))).trans ?_
    rw [lintegral_const_mul' (growth α) _ (by unfold growth; exact ENNReal.ofReal_ne_top), lintegral_add_left measurable_const,
      setLIntegral_const, one_mul, add_mul, one_mul]
    apply mul_le_mul_right
    rw [← growth_eq hr]
    exact add_le_add (box_upper hα hN hr hR p) (remaining_box hα hN hl hu p)
  · refine (lintegral_mono_set (subset_univ _)).trans ?_
    rw [Measure.restrict_univ]
    refine (lintegral_mono_ae (trial_large hα hN hR)).trans ?_
    rw [lintegral_const_mul' (growth α) _ (by unfold growth; exact ENNReal.ofReal_ne_top), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, mean_depth α hN, add_mul, one_mul]
    have he : ENNReal.ofReal R ≤ growth α * ENNReal.ofReal (R^α) := by
      have ht : R ≤ R^α := by simpa using Real.rpow_le_rpow_of_exponent_le hR hα
      exact (ENNReal.ofReal_le_ofReal ht).trans
        (le_mul_of_one_le_left' (growth_ge_one α hα))
    have hf : 1 ≤ growth α * ENNReal.ofReal (R^α) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal hR).trans he
    exact mul_le_mul_right (add_le_add he (le_mul_of_one_le_right' hf)) _

/-- The actual infimum over vertical lines satisfies the same square bound. -/
theorem square_bound {α R : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (hr : 0 < R) (p : ℝ × ℝ) :
    (∫⁻ q in box α p R, (∫⁻ r in Ioc 0 R, betaSq α N q r * ENNReal.ofReal r⁻¹) ∂mu α N) ≤
      growth α * ((1 + 2*N) * (growth α * ENNReal.ofReal (R^α))) := by
  refine le_trans (lintegral_mono fun q => lintegral_mono fun r => ?_) (trial_square hα hN hr p)
  exact mul_le_mul_left (iInf_le _ q.1) _

end Vertical.Stopped
