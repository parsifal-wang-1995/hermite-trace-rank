module

public import DegreeInvariants.HessianBoxes
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# From leading signs to the actual negative index

An explicit triangular congruence in dimension three identifies the
maximal dimension of a negative definite subspace.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open QuadraticMap Finset

abbrev Direction := Fin 3 → ℝ

namespace Hessian

def value (h : Hessian ℝ) (v : Direction) :=
  h.a*v 0^2 + 2*h.b*v 0*v 1 + 2*h.c*v 0*v 2 + h.d*v 1^2 +
    2*h.e*v 1*v 2 + h.f*v 2^2

def triangle (x y z : ℝ) : Direction ≃ₗ[ℝ] Direction where
  toFun v := ![v 0+x*v 1+y*v 2,v 1+z*v 2,v 2]
  invFun u := ![u 0-x*(u 1-z*u 2)-y*u 2,u 1-z*u 2,u 2]
  left_inv v := by funext i; fin_cases i <;> simp; ring
  right_inv v := by funext i; fin_cases i <;> simp; ring
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' k v := by funext i; fin_cases i <;> simp <;> ring

def diagonal (h : Hessian ℝ) : Direction :=
  ![h.a,h.second / h.a,h.third / h.second]

theorem decompose {h : Hessian ℝ} (hr : h.regular) {Q : QuadraticForm ℝ Direction}
    (he : ∀ v, Q v = h.value v) :
    Equivalent Q (weightedSumSquares ℝ h.diagonal) := by
  refine ⟨⟨triangle (h.b/h.a) (h.c/h.a) ((h.a*h.e-h.b*h.c)/h.second),?_⟩⟩
  intro v
  rw [weightedSumSquares_apply,he,value,Fin.sum_univ_three]
  conv => lhs; simp only [smul_eq_mul,← pow_two]
  change h.a * (v 0+h.b/h.a*v 1+h.c/h.a*v 2)^2 +
    h.second / h.a * (v 1 + (h.a*h.e-h.b*h.c)/h.second*v 2)^2 +
    h.third / h.second * (v 2)^2 = _
  obtain ⟨ha,hb,_⟩ := hr
  field_simp
  unfold second third
  ring

private theorem transitions {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (if a < 0 then 1 else 0 : ℕ) + (if b/a < 0 then 1 else 0) +
        (if c/b < 0 then 1 else 0) =
      variation (decide (0 < a)) (decide (0 < b)) (decide (0 < c)) := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with i|i <;>
    rcases hc.lt_or_gt with j|j <;>
    simp [variation,div_neg_iff,h,i,j,not_lt.mpr h.le,not_lt.mpr i.le,not_lt.mpr j.le]

theorem negative_index {h : Hessian ℝ} (hr : h.regular) {Q : QuadraticForm ℝ Direction}
    (he : ∀ v, Q v = h.value v) : sigNeg Q = h.index := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (decompose hr he)]
  have count (P : Fin 3 → Prop) [DecidablePred P] :
      {i | P i}.ncard = ∑ i, if P i then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [count,Fin.sum_univ_three]
  exact transitions hr.1 hr.2.1 hr.2.2

end Hessian
end DegreeInvariants.Eliminant
