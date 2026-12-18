module

public import DegreeInvariants.Midpoint
public import Mathlib.RingTheory.Int.Basic

/-!
# A prime must divide the leading coefficient

If x > 0, (1/x)^d = p and R(x) = 0 for a nonzero integer polynomial,
then p divides its leading coefficient. We use the reversed polynomial
and integral closedness of the integers. No choice of p-adic embedding
is needed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants
open Polynomial

private theorem integral_eval {y : ℝ} (hy : IsIntegral ℤ y) (P : ℤ[X]) :
    IsIntegral ℤ (aeval y P) := by
  rw [aeval_eq_sum_range]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [zsmul_eq_mul]
  exact (isIntegral_intCast _).mul (hy.pow _)

theorem prime_dvd_lead {x : ℝ} {d p : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hx : 0 < x) (root : x⁻¹ ^ d = p) {R : ℤ[X]} (h : aeval x R = 0) :
    (p : ℤ) ∣ R.leadingCoeff := by
  let : Invertible x := invertibleOfNonzero hx.ne'
  have inv : aeval x⁻¹ R.reverse = 0 := by
    rw [aeval_def,← invOf_eq_inv x,eval₂_reverse_eq_zero_iff]
    exact h
  let b := -aeval x⁻¹ R.reverse.divX
  have e : (R.leadingCoeff : ℝ) = x⁻¹ * b := by
    have eh := congrArg (aeval x⁻¹) (X_mul_divX_add R.reverse)
    rw [map_add,map_mul,aeval_X,aeval_C,eq_intCast,coeff_zero_reverse,inv] at eh
    dsimp only [b]
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eh)
  have hi : IsIntegral ℤ x⁻¹ := IsIntegral.of_pow hd (root.symm ▸ isIntegral_natCast p)
  have hi' : IsIntegral ℤ b := (integral_eval hi R.reverse.divX).neg
  have pn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq : (((R.leadingCoeff:ℚ)^d / (p:ℚ) : ℚ):ℝ) = b^d := by
    push_cast
    rw [e,mul_pow,root,mul_div_cancel_left₀ _ pn]
  let t := (Rat.castHom ℝ).toIntAlgHom
  have rat : IsIntegral ℤ ((R.leadingCoeff:ℚ)^d / p) := by
    apply (isIntegral_algHom_iff t t.injective).mp
    change IsIntegral ℤ (((R.leadingCoeff:ℚ)^d / (p:ℚ) : ℚ):ℝ)
    rw [eq]
    exact hi'.pow _
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply prime.dvd_of_dvd_pow (n := d)
  refine ⟨a,?_⟩
  rw [eq_intCast,eq_div_iff (by exact_mod_cast hp.ne_zero)] at ha
  rw [mul_comm]
  exact_mod_cast ha.symm

end DegreeInvariants
