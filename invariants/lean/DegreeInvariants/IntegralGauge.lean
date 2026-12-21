module

public import DegreeInvariants.ExactPrice
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Integral norms for the direct three-site proof

Only total divisibility, a multiplicative nonarchimedean norm and
one element with norm strictly between zero and one are needed.
The latter need not generate the maximal ideal.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Restriction Matrix Finset

structure Integral (O : Type) [CommRing O] extends Gauge O ℝ where
  mul : ∀ x y, val (x*y) = val x * val y
  divide : ∀ x y, val x ≤ val y → ∃ z, x = y * z
  small : ∃ t, 0 < val t ∧ val t < 1

variable {O : Type} [CommRing O] (g : Integral O)

theorem Integral.le_one (x : O) : g.val x ≤ 1 := by
  simpa only [mul_one,g.one] using g.mul_le x 1

theorem Integral.eq_zero {x : O} : g.val x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ g.zero⟩
  obtain ⟨z,hz⟩ := g.divide x 0 (h.trans g.zero.symm).le
  exact hz.trans (zero_mul z)

theorem Integral.pos {x : O} (h : x ≠ 0) : 0 < g.val x :=
  (g.nonneg x).lt_of_ne fun he ↦ h (g.eq_zero.mp he.symm)

theorem Integral.sub_le (x y : O) : g.val (x-y) ≤ max (g.val x) (g.val y) := by
  rw [sub_eq_add_neg]
  exact (g.add_le _ _).trans (max_le_max le_rfl (by simpa using g.mul_le (-1) y))

theorem Integral.prod {D : Type} (S : Finset D) (f : D → O) :
    g.val (∏ i ∈ S, f i) = ∏ i ∈ S, g.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [g.one]
  | @insert i S hi h => rw [prod_insert hi,prod_insert hi,g.mul,h]

theorem Integral.pow (x : O) (n : ℕ) : g.val (x^n) = g.val x ^ n := by
  induction n with
  | zero => simp [g.one]
  | succ n h => rw [pow_succ,g.mul,h,pow_succ]

/-- A whole row perturbation by a common vector is controlled by
the unperturbed minor and the single-row replacements. -/
theorem Integral.det_bound {D : Type} [Fintype D] [DecidableEq D]
    (M : Matrix D D O) (u a : D → O) {b : ℝ} (h0 : g.val M.det ≤ b)
    (h1 : ∀ i, g.val (M.updateRow i u).det ≤ b) :
    g.val (Matrix.of fun i j ↦ M i j + a i * u j).det ≤ b := by
  classical
  let T (s : Finset D) := Matrix.of (fun i j ↦ M i j + (if i ∈ s then a i else 0) * u j)
  suffices ∀ s, g.val (T s).det ≤ b by simpa [T] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : T ∅ = M := by ext i j; simp [T]
    rw [h]
    exact h0
  | @insert i s hi ih =>
    have h : T (insert i s) = (T s).updateRow i ((T s) i + a i • u) := by
      ext k j
      by_cases hk : k = i
      · subst k
        rw [updateRow_self]
        simp [T,hi]
      rw [updateRow_ne hk]
      simp [T,hk]
    have e : ((T s).updateRow i u).det = (M.updateRow i u).det := by
      apply det_eq_of_forall_row_eq_smul_add_const (fun k ↦ if k ∈ s then a k else 0)
        i (by simp [hi])
      intro k j
      by_cases hk : k = i
      · subst k
        simp [hi]
      rw [updateRow_ne hk,updateRow_ne hk,updateRow_self]
      rfl
    rw [h,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,e]
    exact (g.add_le _ _).trans (max_le ih ((g.mul_le _ _).trans (h1 i)))

end DegreeInvariants.Diagonal
