module

public import DegreeInvariants.HessianInertia
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The second variation of the five-coordinate covariance likelihood

The real logarithm in Mathlib agrees with log|y| off zero. The
directional first derivative vanishes at the original score solutions.
The second derivative defines the quadratic form used for inertia.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Finset QuadraticMap Filter
open scoped Topology

namespace Input

def yVal (s : Input) (X : Raw ℝ) (i : I) := X.u + X.v*s.x i + X.w*s.y i

def linear (s : Input) : Direction →ₗ[ℝ] (I → ℝ) where
  toFun v i := v 0 + v 1 * s.x i + v 2 * s.y i
  map_add' v w := by ext; simp; ring
  map_smul' c v := by ext; simp; ring

def along (s : Input) (X : Raw ℝ) (v : Direction) (i : I) (t : ℝ) :=
  s.yVal X i + t*s.linear v i

def objective (s : Input) (X : Raw ℝ) (v : Direction) (t : ℝ) :=
  ∑ i, (Real.log (s.along X v i t) + (s.h i:ℝ)*(s.along X v i t)⁻¹)

def firstDeriv (s : Input) (X : Raw ℝ) (v : Direction) (t : ℝ) :=
  ∑ i, (s.linear v i / s.along X v i t +
    (s.h i:ℝ)*(-s.linear v i / s.along X v i t ^ 2))

def hessianForm (s : Input) (X : Raw ℝ) : QuadraticForm ℝ Direction :=
  (weightedSumSquares ℝ
    (fun i ↦ (2 * (s.h i:ℝ) * X.x i - 1) * X.x i * X.x i)).comp s.linear

variable {s : Input} {X : Raw ℝ} (v : Direction)

@[simp] theorem along_zero (s : Input) (X : Raw ℝ) (i : I) :
    s.along X v i 0 = s.yVal X i := by simp [along]

theorem tangent (s : Input) (X : Raw ℝ) (i : I) (t : ℝ) :
    HasDerivAt (s.along X v i) (s.linear v i) t := by
  have h := (((hasDerivAt_id' t).mul_const (s.linear v i)).const_add (s.yVal X i))
  rw [one_mul] at h
  exact h

theorem differentiable_at {t : ℝ} (ht : ∀ i, s.along X v i t ≠ 0) :
    HasDerivAt (s.objective X v) (s.firstDeriv X v t) t := by
  unfold objective firstDeriv
  apply HasDerivAt.fun_sum
  intro i _
  exact ((s.tangent v X i t).log (ht i)).fun_add
    (((s.tangent v X i t).fun_inv (ht i)).const_mul _)

theorem raw.nonzero (hx : s.raw X) (i : I) : s.yVal X i ≠ 0 :=
  right_ne_zero_of_mul_eq_one (hx.1 i)

theorem raw.reciprocal (hx : s.raw X) (i : I) : X.x i = (s.yVal X i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hx.1 i)

theorem stationary (hx : s.raw X) (hc : Covariance s) :
    HasDerivAt (s.objective X v) 0 0 := by
  have he : s.firstDeriv X v 0 = 0 := by
    have e (i : I) :
        s.linear v i / s.along X v i 0 + (s.h i:ℝ)*(-s.linear v i / s.along X v i 0 ^ 2) =
          -v 0 * s.score X i + -v 1 * ((s.x i:ℝ)*s.score X i) +
            -v 2 * ((s.y i:ℝ)*s.score X i) := by
      rw [along_zero,score,hc.1,pow_one,hc.2 i,Int.cast_one,hx.reciprocal]
      change (v 0 + v 1 * s.x i + v 2 * s.y i) / s.yVal X i + (s.h i:ℝ) *
        (-(v 0 + v 1 * s.x i + v 2 * s.y i) / s.yVal X i ^ 2) = _
      simp only [div_eq_mul_inv,← inv_pow]
      ring
    rw [firstDeriv]
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      hx.2.1,hx.2.2.1,hx.2.2.2]
    ring
  have h := s.differentiable_at (X := X) (t := 0) v fun i ↦ by rw [along_zero]; exact hx.nonzero i
  rwa [he] at h

private theorem second_term (hx : s.raw X) (i : I) :
    HasDerivAt (fun t ↦ s.linear v i / s.along X v i t +
      (s.h i:ℝ)*(-s.linear v i / s.along X v i t ^ 2))
      ((2*(s.h i:ℝ)*X.x i - 1)*X.x i*X.x i * (s.linear v i*s.linear v i)) 0 := by
  have h := s.tangent v X i 0
  have hn : s.along X v i 0 ≠ 0 := by rw [along_zero]; exact hx.nonzero i
  have h₁ := (hasDerivAt_const 0 (s.linear v i)).fun_div h hn
  have h₂ := (hasDerivAt_const 0 (-s.linear v i)).fun_div (h.pow 2) (pow_ne_zero _ hn)
  convert h₁.fun_add (h₂.const_mul (s.h i:ℝ)) using 1
  simp only [Pi.pow_apply]
  rw [hx.reciprocal,← along_zero v]
  field_simp
  ring

theorem second (hx : s.raw X) :
    HasDerivAt (deriv (s.objective X v)) (s.hessianForm X v) 0 := by
  have hg : HasDerivAt (s.firstDeriv X v) (s.hessianForm X v) 0 := by
    rw [hessianForm,comp_apply,weightedSumSquares_apply]
    simp only [smul_eq_mul]
    exact HasDerivAt.fun_sum (u := univ) fun i _ ↦ second_term v hx i
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, s.along X v i t ≠ 0 :=
    eventually_all.mpr fun i ↦ (s.tangent v X i 0).continuousAt.eventually_ne
      (by rw [along_zero]; exact hx.nonzero i)
  apply hg.congr_of_eventuallyEq
  exact he.mono fun _ h ↦ (s.differentiable_at v h).deriv

theorem quadratic (s : Input) (X : Raw ℝ) :
    s.hessianForm X v = (s.hessian X).value v := by
  rw [hessianForm,comp_apply,weightedSumSquares_apply]
  simp only [smul_eq_mul,hessian,Hessian.value,assemble,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [linear,slope]
  ring

theorem index_eq {X : Raw ℝ} (hr : (s.hessian X).regular) :
    sigNeg (s.hessianForm X) = (s.hessian X).index :=
  Hessian.negative_index hr (fun v ↦ s.quadratic v X)

end Input
end DegreeInvariants.Eliminant
