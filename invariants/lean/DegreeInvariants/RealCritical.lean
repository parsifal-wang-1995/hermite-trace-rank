module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
For weighted logarithmic derivatives of real affine hyperplane arrangements,
positivity forces all complex critical points in the complement to be real.
The same Gram form gives a negative definite Hessian and injectivity of
the gradient within each chamber. No root count is assumed.
-/

@[expose] public section
noncomputable section

namespace DegreeInvariants.Likelihood

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def linear (a y : J → ℝ) : ℝ := ∑ j, a j * y j

/-- The normals have trivial common kernel. -/
def Essential (a : I → J → ℝ) : Prop :=
  ∀ y, (∀ i, linear (a i) y = 0) → y = 0

def affine (a : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  b i + linear (a i) x

def affineC (a : I → J → ℝ) (b : I → ℝ) (z : J → ℂ) (i : I) : ℂ :=
  b i + ∑ j, (a i j : ℂ) * z j

omit [Fintype I] in
theorem affineC_im (a : I → J → ℝ) (b : I → ℝ) (z : J → ℂ) (i : I) :
    (affineC a b z i).im = linear (a i) (fun j ↦ (z j).im) := by
  simp [affineC, linear, Complex.im_sum, Complex.mul_im]

theorem gram_pos {a : I → J → ℝ} (ha : Essential a)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {y : J → ℝ} (hy : y ≠ 0) :
    0 < ∑ i, w i * linear (a i) y ^ 2 := by
  have : ∃ i, linear (a i) y ≠ 0 := by
    by_contra! h
    exact hy (ha y h)
  obtain ⟨i, hi⟩ := this
  exact sum_pos' (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem gram_kernel {a : I → J → ℝ} (ha : Essential a)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {y : J → ℝ}
    (h : ∀ j, ∑ i, (w i * linear (a i) y) * a i j = 0) : y = 0 := by
  by_contra hy
  apply (gram_pos ha hw hy).ne'
  calc
    _ = ∑ i, ∑ j, (w i * linear (a i) y * a i j) * y j := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp_rw [mul_assoc (w i * linear (a i) y), ← mul_sum]
      unfold linear
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, h, zero_mul, sum_const_zero]

/-- Any positive data vector works, with no genericity assumption on it. -/
theorem real_critical {a : I → J → ℝ} (ha : Essential a) (b : I → ℝ)
    {u : I → ℝ} (hu : ∀ i, 0 < u i) (z : J → ℂ)
    (hz : ∀ i, affineC a b z i ≠ 0)
    (hc : ∀ j, ∑ i, ((u i * a i j : ℝ) : ℂ) / affineC a b z i = 0) :
    ∀ j, (z j).im = 0 := by
  let w := fun i ↦ u i / Complex.normSq (affineC a b z i)
  have hw : ∀ i, 0 < w i :=
    fun i ↦ div_pos (hu i) (Complex.normSq_pos.mpr (hz i))
  suffices (fun j ↦ (z j).im) = 0 from fun j ↦ congrFun this j
  apply gram_kernel ha hw
  intro j
  calc
    _ = - (∑ i, ((u i * a i j : ℝ) : ℂ) / affineC a b z i).im := by
      rw [Complex.im_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [w, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, affineC_im]
      ring
    _ = 0 := by rw [hc j, Complex.zero_im, neg_zero]

/-- The negative of the directional second derivative is positive away
from the origin. -/
theorem negative_hessian {a : I → J → ℝ} (ha : Essential a)
    (b : I → ℝ) {u : I → ℝ} (hu : ∀ i, 0 < u i) (x : J → ℝ)
    (hx : ∀ i, affine a b x i ≠ 0) (v : J → ℝ) (hv : v ≠ 0) :
    - (∑ i, u i / affine a b x i ^ 2 * linear (a i) v ^ 2) < 0 :=
  neg_neg_of_pos (gram_pos ha (fun i ↦ div_pos (hu i) (sq_pos_of_ne_zero (hx i))) hv)

/-- Two points in a common sign chamber with equal gradients coincide. -/
theorem chamber_injective {a : I → J → ℝ} (ha : Essential a)
    (b : I → ℝ) {u : I → ℝ} (hu : ∀ i, 0 < u i) (x y : J → ℝ)
    (hc : ∀ i, 0 < affine a b x i * affine a b y i)
    (he : ∀ j, ∑ i, u i * a i j / affine a b x i =
              ∑ i, u i * a i j / affine a b y i) : x = y := by
  apply sub_eq_zero.mp
  apply gram_kernel ha (fun i ↦ div_pos (hu i) (hc i))
  intro j
  rw [← sub_eq_zero.mpr (he j).symm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : linear (a i) (x - y) = affine a b x i - affine a b y i := by
    simp [linear, affine, mul_sub, sum_sub_distrib]
  rw [hi]
  have hx := left_ne_zero_of_mul (hc i).ne'
  have hy := right_ne_zero_of_mul (hc i).ne'
  field_simp

end DegreeInvariants.Likelihood
