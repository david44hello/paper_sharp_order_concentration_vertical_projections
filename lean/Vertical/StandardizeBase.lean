-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Vertical.AnalysisImports
public import Vertical.GridGeometry
public import Vertical.GaussianLaw.Core

@[expose] public section
noncomputable section

namespace Vertical.Standardize

abbrev E (d b : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin b)

variable {d b : ℕ} (G : Geometry d b) (r : ℝ)

def scale (p : Point d b) : E d b :=
  GridGeometry.standardized G r p 0

def unscale (z : E d b) : Point d b :=
  GaussianLaw.assemble (fun i => z i * r ^ Gaussian.weight G.weight i)

theorem scale_apply (p : Point d b) (i : Fin d ⊕ Fin b) :
    scale G r p i = Gaussian.coord i p / r ^ Gaussian.weight G.weight i := by
  cases i <;> simp [scale, GridGeometry.standardized, GridGeometry.coord,
    GridGeometry.alpha, Gaussian.coord, Gaussian.weight]

@[simp] theorem scale_inl (p : Point d b) (j : Fin d) :
    scale G r p (.inl j) = p.1 j / r := by
  simp [scale_apply, Gaussian.coord, Gaussian.weight]

@[simp] theorem scale_inr (p : Point d b) (j : Fin b) :
    scale G r p (.inr j) = p.2 j / r ^ G.weight j := by
  rw [scale_apply]; rfl

@[simp] theorem coord_unscale (z : E d b) (i : Fin d ⊕ Fin b) :
    Gaussian.coord i (unscale G r z) = z i * r ^ Gaussian.weight G.weight i :=
  GaussianLaw.coord_assemble i _

@[fun_prop] theorem continuous_scale : Continuous (scale G r) := by
  unfold scale GridGeometry.standardized
  have h := fun i : Fin d ⊕ Fin b => GridGeometry.continuous_coord i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ⊕ Fin b => ℝ)).comp
    (continuous_pi fun i =>
      ((h i).sub (continuous_const (y := GridGeometry.coord (0 : Point d b) i))).div_const
        (r ^ GridGeometry.alpha G i))

@[fun_prop] theorem continuous_unscale : Continuous (unscale G r) := by
  unfold unscale GaussianLaw.assemble
  fun_prop

theorem scale_sub_scale (p q : Point d b) :
    scale G r p - scale G r q = GridGeometry.standardized G r p q := by
  ext i
  simp only [PiLp.sub_apply, scale, GridGeometry.standardized, WithLp.ofLp_toLp,
    ← sub_div, sub_sub_sub_cancel_right]

theorem dist_scale (p q : Point d b) :
    dist (scale G r p) (scale G r q) = GridGeometry.standardDist G r p q := by
  rw [dist_eq_norm, scale_sub_scale]; rfl

variable {r}

@[simp] theorem scale_unscale (hr : 0 < r) (z : E d b) :
    scale G r (unscale G r z) = z := by
  ext i
  rw [scale_apply, coord_unscale, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']

@[simp] theorem unscale_scale (hr : 0 < r) (p : Point d b) :
    unscale G r (scale G r p) = p := by
  have h (i : Fin d ⊕ Fin b) :
      Gaussian.coord i (unscale G r (scale G r p)) = Gaussian.coord i p := by
    rw [coord_unscale, scale_apply, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  exact Prod.ext (by ext i; exact h (.inl i)) (funext fun i => h (.inr i))

/-- The change of coordinates between the physical and standardized sample spaces. -/
def homeomorph (hr : 0 < r) : Point d b ≃ₜ E d b where
  toFun := scale G r
  invFun := unscale G r
  left_inv := unscale_scale G hr
  right_inv := scale_unscale G hr
  continuous_toFun := continuous_scale G r
  continuous_invFun := continuous_unscale G r

end Vertical.Standardize
end
end
