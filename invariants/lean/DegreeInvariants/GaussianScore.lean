module

public import DegreeInvariants.ScaleSeparation

/-!
# The polynomial of the two-dimensional Gaussian covariance model

For the diagonal model Σᵢ = t(z + aᵢ), the scale equation solves for t.
Here the sum over ordered pairs bounds the directional degree before
solving and keeps all coefficients real. The evaluation identity is
proved on the complement of the poles.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Polynomial Finset
open scoped ComplexConjugate

variable {n i j : ℕ} {a s : ℕ → ℝ} {z : ℂ}

def term (a s : ℕ → ℝ) (n i j : ℕ) : ℂ[X] :=
  C (s i : ℂ) * C ((a j : ℂ) - a i) * (X + C (a j : ℂ)) *
    ∏ k ∈ ((range n).erase i).erase j, (X + C (a k : ℂ))^2

def score (n : ℕ) (a s : ℕ → ℝ) : ℂ[X] :=
  ∑ i ∈ range n, ∑ j ∈ range n, term a s n i j

def Regular (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : Prop :=
  ∀ i ∈ range n, z + (a i : ℂ) ≠ 0

def funScore (n : ℕ) (a s : ℕ → ℝ) (z : ℂ) : ℂ :=
  n * (∑ i ∈ range n, (s i : ℂ) / (z + a i)^2) -
  (∑ i ∈ range n, (s i : ℂ) / (z + a i)) * (∑ j ∈ range n, 1 / (z + (a j : ℂ)))

theorem score_degree (n : ℕ) (a s : ℕ → ℝ) :
    (score n a s).natDegree ≤ 2 * n - 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  by_cases hij : j = i
  · simp [term,hij]
  have hc : (((range n).erase i).erase j).card = n - 1 - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij,hj⟩),card_erase_of_mem hi,card_range]
  have hn : 2 ≤ n := by
    rw [mem_range] at hi hj
    omega
  unfold term
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add natDegree_mul_le (natDegree_prod_le _ _))
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right natDegree_mul_le _) le_rfl)
  simp [natDegree_pow,hc]
  omega

theorem score_conj (n : ℕ) (a s : ℕ → ℝ) (z : ℂ) :
    conj ((score n a s).eval z) = (score n a s).eval (conj z) := by
  simp only [score, term, eval_finsetSum, eval_mul, eval_C, eval_add, eval_X, eval_prod,
    eval_pow, eval_sub, map_sum, map_prod, map_pow, map_mul, map_add, map_sub, Complex.conj_ofReal]

theorem roots_conj (n : ℕ) (a s : ℕ → ℝ) (z : ℂ) (h : z ∈ (score n a s).roots) :
    conj z ∈ (score n a s).roots := by
  have hn : score n a s ≠ 0 := by
    intro he
    simp [he] at h
  rw [mem_roots hn,IsRoot.def,← score_conj]
  have hz := isRoot_of_mem_roots h
  rw [IsRoot.def] at hz
  simp [hz]

theorem term_eval (hr : Regular n a z) (hi : i ∈ range n) (hj : j ∈ range n) :
    (term a s n i j).eval z =
      (∏ k ∈ range n, (z + (a k : ℂ))^2) *
       ((s i : ℂ) / (z + a i)^2 - (s i : ℂ) / (z + a i) * (1 / (z + (a j : ℂ)))) := by
  simp only [term,eval_mul,eval_C,eval_add,eval_X,eval_prod,eval_pow]
  have h₁ := hr i hi
  have h₂ := hr j hj
  by_cases h : j = i
  · subst j
    rw [sub_self]
    field_simp
    ring
  have he := prod_erase_mul ((range n).erase i) (fun k ↦ (z + (a k : ℂ)) ^ 2)
    (mem_erase.mpr ⟨h,hj⟩)
  have hg := prod_erase_mul (range n) (fun k ↦ (z + (a k : ℂ)) ^ 2) hi
  rw [← hg,← he]
  field_simp
  ring

theorem score_eval (s : ℕ → ℝ) (hr : Regular n a z) :
    (score n a s).eval z = (∏ k ∈ range n, (z + (a k : ℂ))^2) * funScore n a s z := by
  unfold score
  simp_rw [eval_finsetSum]
  let f := fun i j ↦
    (s i : ℂ) / (z + a i)^2 - (s i : ℂ) / (z + a i) * (1 / (z + (a j : ℂ)))
  calc
    _ = (∏ k ∈ range n, (z + (a k : ℂ))^2) *
          ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
      simp_rw [mul_sum]
      exact sum_congr rfl fun _ hi ↦ sum_congr rfl fun _ hj ↦ term_eval hr hi hj
    _ = _ := by
      congr 1
      simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, ← sum_mul, funScore]

end DegreeInvariants.Covariance
