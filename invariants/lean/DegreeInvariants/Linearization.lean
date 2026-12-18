module

public import DegreeInvariants.Variations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The linear equations of a face

We write the monomial with powers α and d − α in the numerator and
denominator coordinates respectively. The common denominator contributes
one multiple of the original equation, which disappears on a solution.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open TrivSqZeroExt

variable {F I L R : Type*} [Field F] [Fintype I] [CommRing R]

/-- A monomial after clearing a uniform denominator in each coordinate. -/
def term (α d : I → ℕ) (p q : I → R) : R :=
  ∏ v, p v ^ α v * q v ^ (d v - α v)

theorem term_ne {α d : I → ℕ} {p q : I → F} (hp : ∀ v, p v ≠ 0)
    (hq : ∀ v, q v ≠ 0) : term α d p q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ =>
    mul_ne_zero (pow_ne_zero _ (hp v)) (pow_ne_zero _ (hq v))

def weight (α : I → ℕ) (x : I → F) : F := ∑ v, (α v : F) * x v

private def logJet (a b : F) : TrivSqZeroExt F F := ⟨a, a*b⟩

private theorem logJet_fst (a b : F) : (logJet a b).fst = a := rfl
private theorem logJet_snd (a b : F) : (logJet a b).snd = a*b := rfl

private theorem logJet_mul (a b c d : F) :
    logJet a b * logJet c d = logJet (a*c) (b+d) := by
  refine TrivSqZeroExt.ext rfl ?_
  change a * (c*d) + (a*b)*c = a*c * (b+d)
  ring

private theorem logJet_pow (a b : F) (n : ℕ) :
    logJet a b ^ n = logJet (a^n) (n*b) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]; exact TrivSqZeroExt.ext rfl (mul_zero _).symm
  | succ n ih => rw [pow_succ, ih, logJet_mul, pow_succ, Nat.cast_succ, add_mul, one_mul]

omit [Fintype I] in
private theorem logJet_prod (s : Finset I) (a b : I → F) :
    ∏ v ∈ s, logJet (a v) (b v) = logJet (∏ v ∈ s, a v) (∑ v ∈ s, b v) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty]
             exact TrivSqZeroExt.ext rfl (mul_zero _).symm
  | @insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, logJet_mul]

def slope (p : I → TrivSqZeroExt F F) (v : I) : F := (p v).snd / (p v).fst

private theorem jet_value {a : TrivSqZeroExt F F} {x : F} (e : a.fst = x) (nz : x ≠ 0) :
    a = logJet x (a.snd / a.fst) := by
  ext
  · exact e
  · change a.snd = x * (a.snd / a.fst)
    rw [e, mul_div_cancel₀ _ nz]

private theorem term_jet (α d : I → ℕ) (bound : ∀ v, α v ≤ d v)
    (p q : I → F) (hp : ∀ v, p v ≠ 0) (hq : ∀ v, q v ≠ 0)
    (u v : I → TrivSqZeroExt F F) (hu : ∀ i, (u i).fst = p i) (hv : ∀ i, (v i).fst = q i) :
    term α d u v = logJet (term α d p q)
      (weight α (slope u - slope v) + weight d (slope v)) := by
  have e : ∀ i, u i ^ α i * v i ^ (d i - α i) =
      logJet (p i ^ α i * q i ^ (d i - α i))
        ((α i:F) * (slope u - slope v) i + (d i:F) * slope v i) := by
    intro i
    conv_lhs =>
      rw [jet_value (hu i) (hp i), jet_value (hv i) (hq i), logJet_pow, logJet_pow, logJet_mul]
    congr 1
    simp only [Nat.cast_sub (bound i), Pi.sub_apply, slope]
    ring
  simp only [term, e, logJet_prod, weight, Finset.sum_add_distrib]

/-- Constant and first-order parts of a row evaluated in the dual numbers.
The constant parts of u and v are p and q. The entries b are held fixed. -/
theorem tangent_row {c b : L → F} {α : L → I → ℕ} {d : I → ℕ}
    (bound : ∀ j i, α j i ≤ d i) (p q : I → F) (hp : ∀ i, p i ≠ 0)
    (hq : ∀ i, q i ≠ 0) (φ : F →+* TrivSqZeroExt F F) (base : ∀ x, (φ x).fst = x)
    (u v : I → TrivSqZeroExt F F) (hu : ∀ i, (u i).fst = p i) (hv : ∀ i, (v i).fst = q i)
    (s : Finset L)
    (e : ∑ j ∈ s, φ (c j) * inl (b j) * term (α j) d u v = 0) :
    (∑ j ∈ s, c j * b j * term (α j) d p q) = 0 ∧
    (∑ j ∈ s, (φ (c j)).snd * (b j * term (α j) d p q)) +
      (∑ j ∈ s, (c j * b j * term (α j) d p q) *
        weight (α j) (slope u - slope v)) = 0 := by
  simp_rw [fun j => term_jet (α j) d (bound j) p q hp hq u v hu hv] at e
  have val := congrArg fst e
  simp only [fst_sum, fst_mul, base, fst_inl, logJet_fst, fst_zero] at val
  refine ⟨val, ?_⟩
  have tan := congrArg snd e
  rw [snd_sum, snd_zero] at tan
  have eq : (∑ j ∈ s, (φ (c j)).snd * (b j * term (α j) d p q)) +
      (∑ j ∈ s, (c j * b j * term (α j) d p q) * weight (α j) (slope u - slope v)) +
      (∑ j ∈ s, c j * b j * term (α j) d p q) * weight d (slope v) = 0 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← tan]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [snd_mul, fst_mul, base, fst_inl, snd_inl, logJet_fst, logJet_snd,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  simpa [val] using eq

end DegreeInvariants.Sheets
