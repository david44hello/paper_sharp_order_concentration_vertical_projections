-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.Definitions
public import Vertical.Stopped
public import Vertical.Flat

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Vertical

open scoped Classical
namespace Product
variable {d b : ℕ} (G : Geometry d b)

def i₀ : Fin b := ⟨0, G.pos⟩
def j₀ : Fin d := ⟨G.k, G.lt⟩
def alpha := G.weight (i₀ G)
abbrev Rest := {i : Fin b // i ≠ i₀ G}
abbrev Axis := Fin G.k ⊕ Rest G
abbrev Free := Axis G → ℝ
abbrev Data := (ℝ × ℝ) × Free G

def wt : Axis G → ℝ
  | .inl _ => 1
  | .inr i => G.weight i.val

def exponent : ℝ := ∑ i, wt G i

def unit : Set (Free G) := Icc 0 1
def flat : Measure (Free G) := volume.restrict (unit G)
def base (N : ℕ) := (Stopped.mu (alpha G) N).prod (flat G)
def fill (z : ℝ × ℝ) (y : Free G) (i : Fin b) :=
  if hi : i = i₀ G then z.2 else y (.inr ⟨i,hi⟩)

def embed (p : Data G) : Point d b :=
  (Flat.spatial G (fun i => p.2 (.inl i)) + EuclideanSpace.single (j₀ G) p.1.1,
    fill G p.1 p.2)

def law (N : ℕ) : Measure (Point d b) := (base G N).map (embed G)

def tile (y : Free G) (R : ℝ) : Set (Free G) :=
  {y' | ∀ i, |y' i - y i| < R ^ wt G i}

def rect (p : Data G) (R : ℝ) : Set (Data G) :=
  Stopped.box (alpha G) p.1 R ×ˢ tile G p.2 R

def slab (N j : ℕ) : Set (Target b) :=
  {t | t (i₀ G) ∈ Stopped.F (alpha G) N j ∧ ∀ i : Rest G, t i.val ∈ Icc 0 1}

def upper : ℝ := 2 ^ Fintype.card (Axis G)

lemma weight_ge (i : Axis G) : 1 ≤ wt G i := by
  cases i with
  | inl => exact le_rfl
  | inr i => exact G.ge i

lemma alpha_ge : 1 ≤ alpha G := G.ge _

lemma dim_eq : G.dim = alpha G + exponent G := by
  have ht : (∑ i : {i // i = i₀ G}, G.weight i) + (∑ i : Rest G, G.weight i) = ∑ i, G.weight i := by
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i = i₀ G) G.weight using 1
    congr 2
    ext
    simp
  have hu : (∑ i : {i // i = i₀ G}, G.weight i) = G.weight (i₀ G) := by
    let _ : Unique {i // i = i₀ G} := ⟨⟨⟨i₀ G,rfl⟩⟩, fun i => Subtype.ext i.property⟩
    exact Fintype.sum_unique _
  rw [hu] at ht
  unfold Geometry.dim exponent
  rw [Fintype.sum_sum_type, ← ht]
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold alpha Rest
  ring

lemma embed_continuous : Continuous (embed G) := by
  unfold embed
  apply Continuous.prodMk
  · exact ((Flat.spatial G).continuous_of_finiteDimensional.comp (by fun_prop)).add
      (by
        have heq : (fun p : Data G => EuclideanSpace.single (j₀ G) p.1.1) =
            fun p => p.1.1 • (EuclideanSpace.single (j₀ G) 1 : Space d) := by
          funext p; ext i
          simp [EuclideanSpace.single, PiLp.single_apply]
        rw [heq]
        fun_prop)
  · apply continuous_pi
    intro i
    simp only [fill]
    split <;> fun_prop

lemma tile_open (y : Free G) (R : ℝ) : IsOpen (tile G y R) := by
  simp only [tile, ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

lemma rect_measurable (p : Data G) (R : ℝ) : MeasurableSet (rect G p R) :=
  ((Stopped.isOpen_box _ _ _).prod (tile_open G _ _)).measurableSet

lemma unit_compact : IsCompact (unit G) := isCompact_Icc

lemma flat_probability : IsProbabilityMeasure (flat G) := by
  constructor
  rw [flat, Measure.restrict_apply_univ]
  simp [unit, Real.volume_Icc_pi]

lemma tile_volume (y : Free G) {R : ℝ} (hr : 0 < R) :
    volume (tile G y R) = ENNReal.ofReal (upper G * R ^ exponent G) := by
  have he : tile G y R = pi univ (fun i => Ioo (y i - R ^ wt G i) (y i + R ^ wt G i)) := by
    ext z
    simp only [tile, mem_ofPred_eq, mem_pi, mem_univ, forall_const, mem_Ioo, abs_lt]
    constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith
  rw [he, volume_pi, Measure.pi_pi]
  simp_rw [Real.volume_Ioo, show ∀ i, y i + R ^ wt G i - (y i - R ^ wt G i)
      = 2 * R ^ wt G i by intro i; ring]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.rpow_sum_of_pos hr]
  rfl

lemma tile_upper (y : Free G) {R : ℝ} (hr : 0 < R) :
    flat G (tile G y R) ≤ ENNReal.ofReal (upper G * R ^ exponent G) := by
  rw [← tile_volume G y hr]
  exact Measure.restrict_le_self _

lemma probability {N : ℕ} (hN : 2 ≤ N) : IsProbabilityMeasure (law G N) := by
  let _ := Stopped.probability hN (alpha G)
  let _ := flat_probability G
  constructor
  rw [law, Measure.map_apply (embed_continuous G).measurable MeasurableSet.univ,
    preimage_univ, base, measure_univ]

end Product
end Vertical
