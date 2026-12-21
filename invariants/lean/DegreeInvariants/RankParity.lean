module

public import DegreeInvariants.DegreeHierarchy
public import DegreeInvariants.Interpolation
public import Mathlib.Analysis.Complex.Basic

/-!
# The parity of an ordinary real multiplication rank

A simple Gaussian score algebra with one real point and b conjugate
pairs is a product of one copy of ℝ and b copies of ℂ. Use its actual
multiplication rank, then compare only the parity of those ranks on
labelled submodels with the midpoint infima of the evaluation model.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Digits
open Genus Restriction Finset

def Factor (b : ℕ) : Option (Fin b) → Type
  | none => ℝ
  | some _ => ℂ

instance (b : ℕ) (i : Option (Fin b)) : Field (Factor b i) := by
  cases i
  · exact inferInstanceAs (Field ℝ)
  · exact inferInstanceAs (Field ℂ)

instance (b : ℕ) (i : Option (Fin b)) : Algebra ℝ (Factor b i) := by
  cases i
  · exact inferInstanceAs (Algebra ℝ ℝ)
  · exact inferInstanceAs (Algebra ℝ ℂ)

instance (b : ℕ) (i : Option (Fin b)) : FiniteDimensional ℝ (Factor b i) := by
  cases i
  · exact inferInstanceAs (FiniteDimensional ℝ ℝ)
  · exact inferInstanceAs (FiniteDimensional ℝ ℂ)

instance (b : ℕ) (i : Option (Fin b)) : Algebra.IsSeparable ℝ (Factor b i) := by
  cases i
  · exact inferInstanceAs (Algebra.IsSeparable ℝ ℝ)
  · exact inferInstanceAs (Algebra.IsSeparable ℝ ℂ)

abbrev RealProduct (b : ℕ) := ∀ i : Option (Fin b), Factor b i

theorem product_rank (b : ℕ) : ExactRank ℝ (RealProduct b) (1 + 3*b) := by
  have he : Module.finrank ℝ (RealProduct b) = 1 + 2*b := by
    have h₀ : Module.finrank ℝ (Factor b none) = 1 := Module.finrank_self ℝ
    have h₁ (i : Fin b) : Module.finrank ℝ (Factor b (some i)) = 2 :=
      Complex.finrank_real_complex
    unfold RealProduct
    rw [Module.finrank_pi_fintype,Fintype.sum_option,h₀]
    simp [h₁,mul_comm]
  have h := multiplication_exact ℝ (Factor b)
  have e : 2 * Module.finrank ℝ (RealProduct b) - Fintype.card (Option (Fin b)) = 1+3*b := by
    rw [he,Fintype.card_option,Fintype.card_fin]
    omega
  rw [← e]
  exact h

variable {E : Type} [DecidableEq E] {r s : Finset E → ℕ} {S : Finset E} {q : ℝ}

def pairs (r : Finset E → ℕ) (S : Finset E) := ((degree 2 r S - 1) / 2).toNat

theorem pair_count (hr : RankAxioms r) (h : regular r S) :
    degree 2 r S = 1 + 2 * (pairs r S : ℤ) := by
  obtain ⟨z,hz,hz'⟩ := constant_term hr (by decide : (0:ℤ) ≤ 2) h
  unfold pairs
  omega

theorem parity_iff (hr : RankAxioms r) (h : regular r S)
    {d : ℕ} (hd : ExactRank ℝ (RealProduct (pairs r S)) d) :
    Odd d ↔ pass 2 r S := by
  have he := pair_count hr h
  have hd' := product_rank (pairs r S)
  have := hd.2 _ hd'.1
  have := hd'.2 _ hd.1
  rw [Nat.odd_iff,pass,ite_eq_right (by decide : (2:ℤ) ≠ 1)]
  norm_num
  omega

variable [Fintype E]

theorem parity_hierarchy (hr : RankAxioms r) (hs : RankAxioms s)
    (h₁ : simple r univ) (h₂ : simple s univ)
    (hq : 0 < q) (hq' : q < 1) (k : ℕ)
    (d f : Finset E → ℕ)
    (hd : ∀ A : Finset E, A.card ≤ k → ExactRank ℝ (RealProduct (pairs r A)) (d A))
    (hf : ∀ A : Finset E, A.card ≤ k → ExactRank ℝ (RealProduct (pairs s A)) (f A)) :
    (∀ A : Finset E, A.card ≤ k → (Odd (d A) ↔ Odd (f A))) ↔
    (∀ A, A.Nonempty → A.card ≤ k →
      midpointValue (privateWeights r q) A = midpointValue (privateWeights s q) A) := by
  rw [← bit_iff_midpoint hr hs h₁ h₂ (by decide : (0:ℤ) < 2) hq hq']
  refine forall_congr' fun A ↦ forall_congr' fun ha ↦ ?_
  rw [parity_iff hr (h₁.sub (subset_univ A)).reg (hd A ha),
    parity_iff hs (h₂.sub (subset_univ A)).reg (hf A ha)]

end DegreeInvariants.Digits
