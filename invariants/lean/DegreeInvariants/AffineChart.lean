module

public import DegreeInvariants.AffineScore
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Instances.Matrix

/-!
# A cubic local parameterization of real score solutions

Express the deviation Z uniquely as U+W in the model directions
and their trace-orthogonal complement. The sample is X+X*W*X,
where X = I+U. The derivative at zero is the identity.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℝ (Mat ι)} {S X : Mat ι}

def tangent (h : Symmetric L) : Mat ι →L[ℝ] Mat ι :=
  LinearMap.toContinuousLinearMap (L.projection (normal L) h.complement)

def covariance (h : Symmetric L) (Z : Mat ι) : Mat ι := 1 + tangent h Z

def sample (h : Symmetric L) (Z : Mat ι) : Mat ι :=
  covariance h Z + covariance h Z * (Z - tangent h Z) * covariance h Z

def coordinate (S B : Mat ι) : Mat ι := B⁻¹ - 1 + (B * S * B - B)

@[simp]
theorem sample_zero (h : Symmetric L) : sample h 0 = 1 := by
  simp [sample,covariance]

theorem sample_deriv (h : Symmetric L) :
    HasStrictFDerivAt (sample h) (ContinuousLinearEquiv.refl ℝ (Mat ι) :
      Mat ι →L[ℝ] Mat ι) 0 := by
  have hP : HasStrictFDerivAt (tangent h) (tangent h) 0 :=
    (tangent h).hasStrictFDerivAt
  have hI := hasStrictFDerivAt_id (𝕜 := ℝ) (0 : Mat ι)
  have hX := hP.const_add (1 : Mat ι)
  have ht := hX.add ((hX.mul' (hI.sub hP)).mul' hX)
  convert ht using 1
  · rfl
  ext1 x
  simp
  change x = tangent h x + (0 * tangent h x +
    ((1 : Mat ι) * (x - tangent h x) + tangent h x * 0))
  simp

theorem chart_score (h : Symmetric L) (Z : Mat ι)
    (hx : IsUnit (covariance h Z).det) :
    Score L (sample h Z) (covariance h Z) := by
  have hv : tangent h Z ∈ L := Submodule.projection_apply_mem h.complement _
  have hw : Z - tangent h Z ∈ normal L := Submodule.sub_projection_mem h.complement _
  refine ⟨by simpa [covariance] using hv,hx,?_⟩
  have he : (covariance h Z)⁻¹ * sample h Z * (covariance h Z)⁻¹ -
      (covariance h Z)⁻¹ = Z - tangent h Z := by
    let A := covariance h Z
    let W := Z - tangent h Z
    change A⁻¹ * (A + A * W * A) * A⁻¹ - A⁻¹ = W
    rw [mul_add,← mul_assoc,← mul_assoc,nonsing_inv_mul A hx,one_mul,add_mul,one_mul,
      mul_assoc W,mul_nonsing_inv A hx,mul_one,add_sub_cancel_left]
  rw [he]
  exact mem_normal.mp hw

theorem Score.projection (hx : Score L S X) (h : Symmetric L) :
    covariance h (coordinate S X⁻¹) = X := by
  have hw : X⁻¹ * S * X⁻¹ - X⁻¹ ∈ normal L := mem_normal.mpr hx.vanish
  have hu : tangent h (X-1) = X-1 :=
    Submodule.projection_apply_of_mem_left h.complement hx.offset
  have hv : tangent h (X⁻¹ * S * X⁻¹ - X⁻¹) = 0 :=
    Submodule.projection_apply_of_mem_right h.complement hw
  rw [covariance,coordinate,nonsing_inv_nonsing_inv X hx.unit,map_add,hu,hv,add_zero,
    add_sub_cancel]

theorem Score.backward (hx : Score L S X) (h : Symmetric L) :
    sample h (coordinate S X⁻¹) = S := by
  have hu := hx.projection h
  rw [sample,hu]
  have hp : tangent h (coordinate S X⁻¹) = X - 1 := by
    rw [← add_left_cancel_iff (a := (1 : Mat ι)),add_sub_cancel]
    exact hu
  rw [hp,coordinate,nonsing_inv_nonsing_inv X hx.unit,add_sub_cancel_left,
    mul_sub,← mul_assoc,← mul_assoc,mul_nonsing_inv X hx.unit,one_mul,sub_mul,one_mul,
    mul_assoc S,nonsing_inv_mul X hx.unit,mul_one,add_sub_cancel]

end DegreeInvariants.Affine
