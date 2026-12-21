module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
# Trace extraction for positive real radicals

If x > 0 and x^v is rational, the field norm shows that x^d
is rational, where d = [Q(x):Q]. Hence the minimal polynomial is
X^d - x^d, and the trace is zero unless x is rational.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Module Polynomial IntermediateField

variable {v : ℕ} {x : ℝ}

def RationalValue (x : ℝ) := ∃ q : ℚ, x = q

theorem integral_of_power (hv : 0 < v) (hx : RationalValue (x^v)) :
    IsIntegral ℚ x := by
  obtain ⟨q,hq⟩ := hx
  apply IsIntegral.of_pow hv
  rw [hq]
  exact isIntegral_algebraMap (A := ℝ) (R := ℚ)

theorem rational_degree (hv : 0 < v) (hx : 0 < x) (hr : RationalValue (x^v)) :
    RationalValue (x^(minpoly ℚ x).natDegree) := by
  have hi := integral_of_power hv hr
  obtain ⟨q,hq⟩ := hr
  let K := ℚ⟮x⟯
  let z : K := AdjoinSimple.gen ℚ x
  have h : z^v = algebraMap ℚ K q := by
    apply Subtype.ext
    change x^v = _
    exact hq
  have hp : (Algebra.norm ℚ z)^v = q ^ (minpoly ℚ x).natDegree := by
    rw [← map_pow,h,Algebra.norm_algebraMap]
    exact congrArg (fun d ↦ q^d) (IntermediateField.adjoin.finrank hi)
  refine ⟨|Algebra.norm ℚ z|,?_⟩
  rw [Rat.cast_abs]
  apply (pow_left_inj₀ (pow_nonneg hx.le _) (abs_nonneg _) hv.ne').mp
  rw [← abs_pow,← Rat.cast_pow,hp,Rat.cast_pow,← hq,← pow_mul,← pow_mul,mul_comm]
  exact (abs_of_nonneg (pow_nonneg hx.le _)).symm

theorem minpoly_binomial (hv : 0 < v) (hx : 0 < x) (hr : RationalValue (x^v)) :
    ∃ q : ℚ, minpoly ℚ x = X^(minpoly ℚ x).natDegree - C q := by
  obtain ⟨q,hq⟩ := rational_degree hv hx hr
  have hi := integral_of_power hv hr
  have hd := minpoly.natDegree_pos hi
  refine ⟨q,(eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (monic_X_pow_sub_C q hd.ne') (minpoly.dvd ℚ x ?_) (natDegree_X_pow_sub_C q).le).symm⟩
  rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
  exact hq

theorem irrational_next (hv : 0 < v) (hx : 0 < x) (hr : RationalValue (x^v))
    (hn : ¬ RationalValue x) : (minpoly ℚ x).nextCoeff = 0 := by
  have hd := minpoly.natDegree_pos (integral_of_power hv hr)
  have h₁ : (minpoly ℚ x).natDegree ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hn ⟨q,hq.symm⟩
  obtain ⟨q,hq⟩ := minpoly_binomial hv hx hr
  refine nextCoeff_eq_zero.mpr (.inr ⟨hd,?_⟩)
  have he := congrArg (fun p : ℚ[X] ↦ p.coeff ((minpoly ℚ x).natDegree-1)) hq
  exact he.trans (by rw [coeff_sub,coeff_X_pow,coeff_C]; split_ifs <;> first | omega | simp)

theorem trace_zero (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    (z : L) (hv : 0 < v) (hz : 0 < (z:ℝ)) (hr : RationalValue ((z:ℝ)^v))
    (hn : ¬ RationalValue z) : Algebra.trace ℚ L z = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,← minpoly.algHom_eq L.val L.val.injective z,
    irrational_next (x := L.val z) hv hz hr hn,neg_zero,mul_zero]

end DegreeInvariants.FiberPowers
