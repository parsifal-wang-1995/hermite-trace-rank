module

public import DegreeInvariants.WhitneyTable
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The degree polynomial as a change of variables

A coloring assigns each element a power level, or none for deletion.
The weighted inner sum defining signedDegree is over subsets of the
retained coordinates, with their inherited colors. The other summand,
chainMonomial, uses one weak chain and its successive rank jumps.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.PowerLevels
open Finset MvPolynomial

variable {I E R : Type} [Fintype I] [Fintype E] [CommRing R]

abbrev Coloring (E I : Type) := E → Option I
abbrev Vars (I : Type) := Option I ⊕ I

def changeVars (X : Option I → R) : Option I → R
  | none => ∑ j, X j
  | some i => -X (some i)

def sgn (c : Option I) : R := if c.isSome then -1 else 1

theorem change_twice (X : Option I → R) : changeVars (changeVars X) = X := by
  funext i
  cases i with
  | none => rw [changeVars,Fintype.sum_option]; simp [changeVars,Fintype.sum_option]
  | some i => simp [changeVars]

variable [LinearOrder I]

def jump (r : Finset E → ℕ) (b : Coloring E I) (j : I) : ℕ :=
  r (univ.filter fun e ↦ ∃ i ≤ j, b e = some i) -
  r (univ.filter fun e ↦ ∃ i < j, b e = some i)

def weight (d : I → R) (r : Finset E → ℕ) (b : Coloring E I) : R :=
  ∏ i, d i ^ jump r b i

variable [DecidableEq E]

open Classical in
def signedDegree (d : I → R) (r : Finset E → ℕ) (a : Coloring E I) : R :=
  ∑ b : Coloring E I, if ∀ e, b e = none ∨ b e = a e then
    (∏ e, sgn (b e)) * weight d r b else 0

def experiment (x : Option I → R) (d : I → R) (r : Finset E → ℕ) : R :=
  ∑ a : Coloring E I, (∏ e, x (a e)) * signedDegree d r a

def chainSum (x : Option I → R) (d : I → R) (r : Finset E → ℕ) : R :=
  ∑ b : Coloring E I, (∏ e, x (b e)) * weight d r b

private def localTerm (x : Option I → R) (b a : Option I) : R :=
  if b = none ∨ b = a then x a * sgn b else 0

private theorem local_sum (x : Option I → R) (b : Option I) :
    ∑ a, localTerm x b a = changeVars x b := by
  cases b with
  | none => simp [localTerm,changeVars,sgn]
  | some i =>
    rw [sum_eq_single_of_mem (some i) (mem_univ _)]
    · simp [localTerm,changeVars,sgn]
    intro a _ ha
    simp [localTerm, Ne.symm ha]

private theorem multi_sum (x : Option I → R) (b : Coloring E I) :
    ∑ a : Coloring E I, ∏ e, localTerm x (b e) (a e) = ∏ e, changeVars x (b e) := by
  classical
  simp_rw [← local_sum]
  exact (Fintype.prod_sum fun e ↦ localTerm x (b e)).symm

theorem power_transform (x : Option I → R) (d : I → R) (r : Finset E → ℕ) :
    experiment x d r = chainSum (changeVars x) d r := by
  classical
  unfold experiment signedDegree chainSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← multi_sum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [localTerm, Fintype.prod_ite_zero, prod_mul_distrib]
  split <;> simp [mul_assoc]

theorem power_inverse (x : Option I → R) (d : I → R) (r : Finset E → ℕ) :
    experiment (changeVars x) d r = chainSum x d r := by
  rw [power_transform,change_twice]

def profile (r : Finset E → ℕ) (b : Coloring E I) : Vars I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim
    (fun i ↦ (univ.filter fun e ↦ b e = i).card) (jump r b))

def chainPolynomial (I : Type) [Fintype I] [LinearOrder I] (r : Finset E → ℕ) :
    MvPolynomial (Vars I) ℤ :=
  ∑ b : Coloring E I, monomial (profile r b) 1

def count (r : Finset E → ℕ) (p : Vars I →₀ ℕ) : ℕ :=
  (univ.filter fun b : Coloring E I ↦ profile r b = p).card

theorem chainCoefficient (r : Finset E → ℕ) (p : Vars I →₀ ℕ) :
    (chainPolynomial I r).coeff p = (count r p : ℤ) := by
  classical
  rw [chainPolynomial,count,coeff_sum]
  simp only [coeff_monomial, eq_comm (a := p)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem chain_evaluation (x : Option I → R) (d : I → R) (r : Finset E → ℕ) :
    aeval (Sum.elim x d) (chainPolynomial I r) = chainSum x d r := by
  classical
  rw [chainPolynomial, map_sum, chainSum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_sum_type]
  simp only [profile,Finsupp.equivFunOnFinite_symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    weight]
  congr 1
  rw [← prod_fiberwise univ b (fun e ↦ x (b e))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_const]
  exact prod_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]

end DegreeInvariants.PowerLevels
