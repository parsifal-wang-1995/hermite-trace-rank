module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Exact midpoint evaluation by one supporting price

The set C contains the row weight vectors of the convex hull.
For pairs of columns the weights are 2(1 + ε xᵢ) with x in the
pivot polytope. This certificate uses only square roots, works
in all finite dimensions, and does not assume minimax equality.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Pivots
open Real Finset

theorem one_term {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    √x ≤ (x*p+1/p)/2 := by
  have ht : 0 ≤ (√x*p-1)^2 := sq_nonneg _
  have h' := mul_le_mul_of_nonneg_right (le_of_eq (sq_sqrt hx)) (sq_nonneg p)
  field_simp
  nlinarith only [ht,h']

theorem equality_term {x : ℝ} (hx : 0 < x) :
    (x*(1/√x)+1/(1/√x))/2 = √x := by
  have hp := sqrt_pos_of_pos hx
  field_simp
  nlinarith only [sq_sqrt hx.le]

variable {I : Type*} [Fintype I]

def feasible (C : Set (I → ℝ)) : Set ℝ :=
  {b | ∃ p : I → ℝ, (∀ i, 0 < p i) ∧
    ∀ c ∈ C, (∑ i, (c i*p i+1/p i)/2) ≤ b}

theorem lower {C : Set (I → ℝ)} {x : I → ℝ} (hc : x ∈ C)
    (h : ∀ i, 0 ≤ x i) {b : ℝ} (hb : b ∈ feasible C) :
    (∑ i, √(x i)) ≤ b := by
  obtain ⟨p,hp,hb⟩ := hb
  exact le_trans (sum_le_sum fun i _ ↦ one_term (h i) (hp i)) (hb _ hc)

theorem supporting {C : Set (I → ℝ)} {x : I → ℝ} (hc : x ∈ C)
    (h : ∀ i, 0 < x i)
    (hs : ∀ c ∈ C, (∑ i, (c i-x i)/√(x i)) ≤ 0) :
    IsLeast (feasible C) (∑ i, √(x i)) := by
  refine ⟨⟨fun i ↦ 1/√(x i),fun i ↦ one_div_pos.mpr (sqrt_pos_of_pos (h i)),?_⟩,
    fun _ hb ↦ lower hc (fun i ↦ (h i).le) hb⟩
  intro c hmem
  have he (i : I) : (c i*(1/√(x i))+1/(1/√(x i)))/2 =
      √(x i) + (1/2)*((c i-x i)/√(x i)) := by
    linear_combination (equality_term (h i))
  simp only [he,sum_add_distrib,← mul_sum]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hs _ hmem))

end DegreeInvariants.Pivots
