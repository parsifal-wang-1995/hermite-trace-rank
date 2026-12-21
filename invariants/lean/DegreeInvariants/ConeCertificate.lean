module

public import DegreeInvariants.GradedMatrices

/-!
# A finite integer witness of the exact midpoint reading

The upper and lower matrices need not be related. This permits
independent checks with very small integer certificates. Integer
multiplicities of the triangular presentations occur as repetitions
in the finite type G.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cone
open Diagonal Three Finset

structure Witness (I J G : Type) where
  top : Matrix J J ℤ
  rows : Matrix I J ℤ
  shift : J → ℕ
  den : ℤ
  flags : G → Matrix J I ℤ
  exponent : G → J → ℕ
  height : G → J → ℕ
  mass : ℕ

variable {O I J G : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype G]
  {g : Integral O} {t z : O} {A : Matrix I J ℤ} {d : I → ℕ} {C : ℕ}

def Witness.valid (w : Witness I J G) (d : I → ℕ) (A : Matrix I J ℤ) (C : ℕ) :=
  w.den ≠ 0 ∧
  respects w.shift d w.rows ∧
  (∀ i j, (w.rows*w.top) i j = w.den * A i j) ∧
  (∀ i, w.shift i ≤ 2) ∧
  (∑ i, units (w.shift i)) = C ∧
  (∀ k, respects d (w.exponent k) (w.flags k)) ∧
  (∀ k i j, (w.flags k * A) i j ≠ 0 → i = j ∨ w.height k i < w.height k j) ∧
  (∀ k i, w.exponent k i ≤ 2 ∧ (w.flags k * A) i i ≠ 0) ∧
  (∀ i, (∑ k, units (w.exponent k i)) = w.mass) ∧
  Fintype.card J * w.mass = Fintype.card G * C

variable (p : Laws g z) (h : Half g t) (w : Witness I J G)
include p h

omit [Fintype G] in
theorem Witness.upper (den : w.den ≠ 0) (grade : respects w.shift d w.rows)
    (liftRows : ∀ i j, (w.rows*w.top) i j = w.den * A i j)
    (le : ∀ i, w.shift i ≤ 2) (sum : (∑ i, units (w.shift i)) = C) :
    4 * p.val (copy (graded t d A)) ≤ (Fintype.card J:ℝ) * C := by
  obtain ⟨B,b⟩ := lift h _ den grade liftRows
  have hp := p.rows (graded t w.shift w.top) B
  rw [b] at hp
  let a := fun i ↦ g.val (t^(w.shift i))
  have ht : (∑ i, a i) = (C:ℝ)/4 := by
    simp only [a,h.power (le _),div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,sum]
  have hr := p.bounded_upper (graded t w.shift w.top) a (fun _ ↦ 1)
    (fun i ↦ ⟨g.nonneg _,g.le_one _⟩) (fun _ ↦ ⟨zero_le_one,le_rfl⟩)
    (fun i j ↦ by
      rw [graded,Matrix.of_apply,mul_comm,mul_one]
      exact g.mul_le _ _)
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,mul_one] at hr
  linarith

theorem Witness.lower [Nonempty G]
    (grade : ∀ k, respects d (w.exponent k) (w.flags k))
    (height : ∀ k i j, (w.flags k * A) i j ≠ 0 → i = j ∨ w.height k i < w.height k j)
    (diag : ∀ k i, w.exponent k i ≤ 2 ∧ (w.flags k * A) i i ≠ 0)
    (mass : ∀ i, (∑ k, units (w.exponent k i)) = w.mass)
    (total : Fintype.card J * w.mass = Fintype.card G * C) :
    (Fintype.card J:ℝ) * C ≤ 4 * p.val (copy (graded t d A)) := by
  let U := fun k ↦ graded t (w.exponent k) (w.flags k * A)
  have hU : ∀ k, Flag (graded t d A) (U k) := fun k ↦
    flag h _ (grade k) _ (height k)
  have hh (i) : (∑ k, g.val (U k i i)) = (w.mass:ℝ)/4 := by
    have e (k) : g.val (U k i i) = (units (w.exponent k i):ℝ)/4 :=
      diagonal h _ _ i (diag k i).1 (diag k i).2
    simp only [e,div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,mass]
  have bound := p.lower (graded t d A) U hU
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,mul_pow,Real.sq_sqrt
    (show 0 ≤ (w.mass:ℝ)/4 by positivity)] at bound
  have eq : (Fintype.card J:ℝ)*w.mass = Fintype.card G*C := by exact_mod_cast total
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty G›) :
    0 < (Fintype.card G:ℝ))).mp
  nlinarith only [bound,congrArg ((Fintype.card J:ℝ) * ·) eq]

theorem Witness.exact_value [Nonempty G] (ok : w.valid d A C) :
    4 * p.val (copy (graded t d A)) = (Fintype.card J:ℝ) * C := by
  obtain ⟨den,grade,back,le,sum,flags,he,diag,each,total⟩ := ok
  exact le_antisymm (w.upper p h den grade back le sum)
    (w.lower p h flags he diag each total)

end DegreeInvariants.Cone
