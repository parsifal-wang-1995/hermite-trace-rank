module

public import DegreeInvariants.CycleTrace
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A moment obstruction for the one-block cycle

Power sums are the explicit output of Newton identities in the
manuscript. Two nonnegative sums of squares contradict them.
-/

@[expose] public section
namespace DegreeInvariants.QuadraticCycle
open Finset

theorem variance {y : Fin 8 → ℝ} {u v : ℝ}
    (one : ∑ i, y i = 0) (two : ∑ i, y i ^ 2 = 4)
    (three : ∑ i, y i ^ 3 = 6*u) (four : ∑ i, y i ^ 4 = v) :
    2 + 9*u^2 ≤ v := by
  have sum : 0 ≤ ∑ i, (y i^2 - 3*u/2*y i - 1/2)^2 :=
    sum_nonneg fun i _ ↦ sq_nonneg _
  have eq (x : ℝ) :
      (x^2 - 3*u/2*x - 1/2)^2 =
      x^4 + (-3*u)*x^3 + (9*u^2/4-1)*x^2 + (3*u/2)*x + 1/4 := by ring
  simp only [eq, sum_add_distrib, ← mul_sum, one, two, three, four,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  norm_num at sum
  linarith

theorem obstruction {a c e f v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : 1 ≤ a+c)
    (eq : v = 4 + 8*(a*e^2+c*f^2+a*c)+32*e*f)
    (hv : 2 + 9*(a+c+(e^2+f^2))^2 ≤ v) : False := by
  have bound : v ≤ 4 + 2*(a+c)^2+(8*(a+c)+16)*(e^2+f^2) := by
    linarith only [eq, sq_nonneg (a-c), sq_nonneg (e-f),
      mul_nonneg ha (sq_nonneg f), mul_nonneg hc (sq_nonneg e)]
  have h : (1:ℝ) ≤ (a+c)^2 := by nlinarith
  have h' : 0 ≤ (a+c-1)*(e^2+f^2) :=
    mul_nonneg (sub_nonneg.mpr hac) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith only [hv,bound,h,h',sq_nonneg (3*(e^2+f^2)-1)]

theorem no_eight {x y z : Fin 8 → ℝ} {a c e f : ℝ}
    (xx : ∑ i, x i ^ 2 = 8*a)
    (zz : ∑ i, z i ^ 2 = 8*c)
    (xz : ∑ i, x i*z i = 4)
    (one : ∑ i, y i = 0) (two : ∑ i, y i ^ 2 = 4)
    (three : ∑ i, y i ^ 3 = 6*(a+c+(e^2+f^2)))
    (four : ∑ i, y i ^ 4 = 4 + 8*(a*e^2+c*f^2+a*c)+32*e*f) : False := by
  have h (p : Fin 8 → ℝ) : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have ha : 0 ≤ a := by linarith [h x]
  have hc : 0 ≤ c := by linarith [h z]
  have he := h (fun i ↦ x i - z i)
  have eq (u v : ℝ) : (u-v)^2 = u^2+v^2-2*(u*v) := by ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,xx,zz,xz] at he
  have hac : 1 ≤ a+c := by linarith
  exact obstruction ha hc hac four (variance one two three rfl)

end DegreeInvariants.QuadraticCycle
