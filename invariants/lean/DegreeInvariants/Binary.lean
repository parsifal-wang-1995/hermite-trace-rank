module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation of block polynomials by square classes

The inputs are finite sets of **distinct** natural numbers containing zero.
After a common change of denominator these are the valuation lists in
Proposition 3 of Evaluation tensors at three sites. The final lemma allows
the positive integer block sizes to be present in the radicands.
-/

noncomputable section
open Polynomial
namespace DegreeInvariants

/-- A block of nonnegative integral orders, in units of one common step. -/
abbrev Block := {s : Finset ℕ // 0 ∈ s}

/-- The binary polynomial associated to a single geometric center. -/
def poly (s : Block) : ℤ[X] := ∑ j ∈ s.val, X ^ j

theorem poly_coeff (s : Block) (n : ℕ) :
    (poly s).coeff n = if n ∈ s.val then 1 else 0 := by
  simp [poly, coeff_X_pow]

@[simp] theorem poly_zero (s : Block) : (poly s).coeff 0 = 1 := by
  simp [poly_coeff, s.property]

theorem poly_ne_zero (s : Block) : poly s ≠ 0 := by
  intro e
  simpa [e] using poly_zero s

theorem poly_injective : Function.Injective poly := by
  intro s t h
  apply Subtype.ext
  ext n
  have hs := congrArg (fun p : ℤ[X] => p.coeff n) h
  simp only [poly_coeff] at hs
  by_cases a : n ∈ s.val <;> by_cases b : n ∈ t.val <;> simp_all

/-- Compare the lowest nonzero coefficients of (A-P)(A+P) and (Q-P)P. -/
private theorem normalized_root {s t : Block} {A : ℤ[X]}
    (h : A ^ 2 = poly s * poly t) (h₀ : A.coeff 0 = 1) : s = t := by
  have he : (A - poly s) * (A + poly s) = (poly t - poly s) * poly s := by
    rw [show (A - poly s) * (A + poly s) = A ^ 2 - poly s ^ 2 by ring, h]
    ring
  have t₂ : (A + poly s).trailingCoeff = 2 := by
    rw [trailingCoeff_eq_coeff_zero (by simp [h₀])]
    simp [h₀]
  have t₁ : (poly s).trailingCoeff = 1 := by
    rw [trailingCoeff_eq_coeff_zero (by simp), poly_zero]
  have even := congrArg trailingCoeff he
  rw [trailingCoeff_mul, trailingCoeff_mul, t₂, t₁, mul_one] at even
  by_contra hne
  have hn : (poly t - poly s).trailingCoeff ≠ 0 :=
    mt trailingCoeff_eq_zero.mp (sub_ne_zero.mpr (poly_injective.ne (Ne.symm hne)))
  let j := (poly t - poly s).natTrailingDegree
  have hc : (poly t - poly s).trailingCoeff =
      (if j ∈ t.val then 1 else 0 : ℤ) - (if j ∈ s.val then 1 else 0 : ℤ) := by
    rw [trailingCoeff, coeff_sub, poly_coeff, poly_coeff]
  rw [hc] at even hn
  split_ifs at even hn <;> omega

theorem binary_product_square {s t : Block} {A : ℤ[X]}
    (h : A ^ 2 = poly s * poly t) : s = t := by
  have h₀ := congrArg constantCoeff h
  rw [map_pow, map_mul, constantCoeff_apply, constantCoeff_apply,
      constantCoeff_apply, poly_zero, poly_zero, one_mul] at h₀
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₀.trans (one_pow 2).symm) with he | he
  · exact normalized_root h he
  · apply normalized_root (A := -A)
    · simpa using h
    · simp [he]

/-- Fraction field of the integer polynomial ring. -/
abbrev Frac := FractionRing ℤ[X]

def inc : ℤ[X] →+* Frac := algebraMap ℤ[X] Frac

theorem inc_injective : Function.Injective inc :=
  IsFractionRing.injective ℤ[X] Frac

private theorem polynomial_root {y : Frac} {P : ℤ[X]} (hy : y ^ 2 = inc P) :
    ∃ A : ℤ[X], A ^ 2 = P := by
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ[X]) (x := y) (n := 2) (by decide)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨P, hy.symm⟩)
  exact ⟨A, inc_injective (by rw [map_pow, show inc A = y from hA, hy])⟩

/-- A nonzero integer factor cannot obscure the square-class separation. -/
theorem weighted_square {s t : Block} (m : ℤ) (hm : m ≠ 0)
    (y : Frac) (hy : y ^ 2 = inc (C m * (poly s * poly t))) : s = t := by
  obtain ⟨A,hA⟩ := polynomial_root hy
  have hc := congrArg constantCoeff hA
  simp only [map_pow, map_mul, constantCoeff_apply, coeff_C, ite_true,
    poly_zero, mul_one] at hc
  let B := C (A.coeff 0)
  have hB : B ^ 2 = C m := by rw [← hc, map_pow]
  have hn : inc B ≠ 0 := by
    have hcm : C m ≠ 0 := by simpa using hm
    exact (map_ne_zero_iff inc inc_injective).mpr (fun h => hcm (hB.symm.trans (by simp [h])))
  have hpow : (y / inc B) ^ 2 = inc (poly s * poly t) := by
    rw [div_pow, hy, ← hB, map_mul, map_pow, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hn)
  obtain ⟨p,hp⟩ := polynomial_root hpow
  exact binary_product_square hp

end DegreeInvariants
