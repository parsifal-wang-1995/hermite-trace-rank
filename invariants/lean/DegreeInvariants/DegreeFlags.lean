module

public import DegreeInvariants.PowerTransform

/-!
# Equivalence of the two integer polynomials

Taking the signed sum of colored degree experiments with deletion and
then making the involutive substitution gives exactly the generating
polynomial of chain profiles. Equalities below also compare matroids
on distinct ground types.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.PowerLevels
open Finset MvPolynomial

variable {I E F : Type} [Fintype I] [LinearOrder I]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev Poly (I : Type) := MvPolynomial (Vars I) ℤ

def degPolynomial (I : Type) [Fintype I] [LinearOrder I] (r : Finset E → ℕ) : Poly I :=
  experiment (fun i ↦ X (.inl i)) (fun j ↦ X (.inr j)) r

def swap (I : Type) [Fintype I] : Vars I → Poly I :=
  Sum.elim (changeVars (fun i ↦ X (.inl i))) (fun j ↦ X (.inr j))

omit [LinearOrder I] in
theorem twice (P : Poly I) : aeval (swap I) (aeval (swap I) P) = P := by
  have he (i : Vars I) : aeval (swap I) (swap I i) = (X i : Poly I) := by
    rcases i with (_|i)|j
    · simp [swap,changeVars,Fintype.sum_option]
    · simp [swap,changeVars]
    simp [swap]
  rw [comp_aeval_apply]
  simpa only [he] using! (aeval_X_left_apply P).trans rfl

theorem degree_to_chain (I : Type) [Fintype I] [LinearOrder I] (r : Finset E → ℕ) :
    aeval (swap I) (chainPolynomial I r) = degPolynomial I r := by
  rw [degPolynomial,power_transform]
  exact chain_evaluation (R := Poly I) (changeVars (fun i ↦ X (.inl i))) (fun j ↦ X (.inr j)) r

theorem recover_chain (I : Type) [Fintype I] [LinearOrder I] (r : Finset E → ℕ) :
    aeval (swap I) (degPolynomial I r) = chainPolynomial I r := by
  rw [← degree_to_chain,twice]

theorem degrees_iff_flags (I : Type) [Fintype I] [LinearOrder I]
    (r : Finset E → ℕ) (s : Finset F → ℕ) :
    degPolynomial I r = degPolynomial I s ↔ ∀ p : Vars I →₀ ℕ, count r p = count s p := by
  constructor
  · intro h p
    have e := congrArg (aeval (swap I) : Poly I →ₐ[ℤ] Poly I) h
    rw [recover_chain,recover_chain] at e
    exact Nat.cast_injective (R := ℤ) (by rw [← chainCoefficient,← chainCoefficient,e])
  intro h
  have he : chainPolynomial I r = chainPolynomial I s := by
    ext p
    rw [chainCoefficient,chainCoefficient,h p]
  rw [← degree_to_chain,← degree_to_chain,he]

omit [Fintype I] [LinearOrder I] [DecidableEq E] in
/-- The signs in signedDegree are exactly (-1)^|S| for the chosen subset. -/
theorem sign_support {R : Type} [CommRing R] (b : Coloring E I) :
    (∏ e, (sgn (b e) : R)) =
      (-1)^(univ.filter fun e ↦ (b e).isSome).card := by
  simp [sgn,prod_ite]

end DegreeInvariants.PowerLevels
