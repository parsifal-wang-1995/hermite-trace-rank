module

public import DegreeInvariants.DiagonalRules
public import DegreeInvariants.PriceElimination

/-!
# The unpriced minor sum is a two-site tensor value

A triangular presentation at unit charges factors as a diagonal
times an upper unitriangular matrix. This proves the formula under
the original coordinate laws, even if some pivots are zero.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Three Matrix Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [Fintype J] [DecidableEq J] {g : Integral O} {z : O}

def pair (p : Laws g z) (V : Matrix I J O) := p.val (fun _ : Unit ↦ V)

theorem high_nilpotent (V : Matrix J J O) (h : J → ℕ) (hv : ∀ i j, V i j ≠ 0 → h i < h j) :
    IsNilpotent V := by
  have hp (k : ℕ) (i j) (hn : h j < h i + k) : (V^k) i j = 0 := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero,one_apply_ne]
      rintro rfl; omega
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      refine sum_eq_zero fun l _ ↦ ?_
      by_cases he : V l j = 0
      · rw [he,mul_zero]
      have := hv _ _ he
      rw [ih l (by omega),zero_mul]
  refine ⟨(∑ i, h i)+1,?_⟩
  ext i j
  apply hp
  have := single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  omega

theorem triangular_diagonal {V : Matrix I J O} {U : Matrix J J O}
    (h : Presentation g V (fun _ ↦ 1) U) :
    ∃ B : Matrix J J O, IsUnit B ∧ U = diagonal (fun j ↦ U j j) * B := by
  choose W hW using fun i j ↦ g.divide (U i j) (U i i)
    (by simpa only [div_one,mul_one] using h.bound i j)
  obtain ⟨height,hh⟩ := h.height
  let T := Matrix.of fun i j ↦ if height i < height j then W i j else 0
  have hn := high_nilpotent T height (by
    intro i j ne
    by_contra h'
    exact ne (by simp [T,h']))
  refine ⟨1+T,hn.isUnit_one_add,?_⟩
  ext i j
  rw [diagonal_mul,Matrix.add_apply]
  by_cases h1 : i = j
  · subst j; simp [T]
  rw [one_apply_ne h1,zero_add]
  by_cases h2 : height i < height j
  · simpa [T,h2] using hW i j
  have h3 : U i j = 0 := by
    by_contra ne
    exact h2 ((hh i j ne).resolve_left h1)
  simp [h3,T,h2]

theorem pair_formula (p : Laws g z) (V : Matrix I J O) :
    pair p V = cost g V (fun _ ↦ 1) := by
  obtain ⟨U,h⟩ := eliminate g V (fun _ ↦ one_pos)
  obtain ⟨A,hA⟩ := h.back
  obtain ⟨L,hL⟩ := h.rows
  obtain ⟨B,hB,ub⟩ := triangular_diagonal h
  obtain ⟨C,hC⟩ := hB.exists_right_inv
  let a (j) := U j j
  let D := diagonal a
  have pd : pair p D = cost g V (fun _ ↦ 1) := by
    have he : (fun _ : Unit ↦ D) = leftDiag a := by
      funext j
      ext x y
      simp [D,diagonal_apply,leftDiag,eq_comm]
    rw [pair,he,p.first,← h.total]
    simp only [a,div_one]
  rw [← pd]
  apply le_antisymm
  · have hm : A * D * B = V := by
      rw [Matrix.mul_assoc,show D*B = U from ub.symm,hA]
    have he := p.maps (fun _ : Unit ↦ D) A B
    simpa only [hm,pair] using he
  have hm : L * V * C = D := by
    rw [hL]
    calc
      U * C = (D*B)*C := congrArg (· * C) ub
      _ = D := by rw [Matrix.mul_assoc,hC,Matrix.mul_one]
  have he := p.maps (fun _ : Unit ↦ V) L C
  simpa only [hm,pair] using he

end DegreeInvariants.Grid
