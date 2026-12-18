module

public import DegreeInvariants.Eliminant
public import DegreeInvariants.PrimeLead

/-!
# An obstruction to collisions at the ordinary prime scale

This file concerns arbitrary binary blocks after clearing denominators.
The coefficient c b is a signed difference of multiplicities.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants
open Polynomial Classical
namespace SignProduct

variable (S : Finset Block) (c : Block → ℤ)

def radicand (i : S) : ℕ[X] :=
  C ((c i).natAbs ^ 2 * i.val.val.card) * ∑ j ∈ i.val.val, X ^ j

def size (i : S) : ℕ := (c i).natAbs * i.val.val.card

theorem at_one (i : S) : eval 1 (radicand S c i) = size S c i ^ 2 := by
  simp [radicand,size,eval_finsetSum]
  ring

theorem radical_square {x : ℝ} (hx : 0 < x) (i : S) :
    aeval x (radicand S c i) = ((c i:ℝ) * mass x i)^2 := by
  have he : (mass x i)^2 = (i.val.val.card : ℝ) * ∑ j ∈ i.val.val, x ^ j := by
    exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => pow_nonneg hx.le _))
  rw [mul_pow,he,radicand,map_mul,aeval_C]
  have h : ((c i).natAbs:ℝ)^2 = (c i:ℝ)^2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp only [map_sum,map_pow,aeval_X,eq_natCast,Nat.cast_mul,Nat.cast_pow,h,mul_assoc]

theorem radical_nonzero (ne : S.Nonempty) (hc : ∀ i ∈ S, c i ≠ 0) :
    eliminant (radicand S c) ≠ 0 := by
  let x := Real.exp 1
  have hx : 0 < x := Real.exp_pos _
  have ht : Transcendental ℤ (x:ℂ) := by
    dsimp only [x]
    rw [Complex.ofReal_exp,Complex.ofReal_one]
    exact Complex.transcendental_exp one_ne_zero isAlgebraic_one
  intro zero
  have h := evaluate _ x _ (radical_square S c hx)
  rw [zero,map_zero] at h
  apply (show product (fun i : S => (c i:ℝ) * mass x i) ≠ 0 from ?_) h.symm
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  let d (b : Block) := if h : b ∈ S then sign s ⟨b,h⟩ * c b else 0
  have nd : ∀ i ∈ S, d i ≠ 0 := by
    intro b hb
    simp only [d,dite_eq_left hb,sign]
    split <;> simp [hc b hb]
  have nz := mass_sum_ne_zero hx ht S ne d nd
  rw [← Finset.sum_coe_sort] at nz
  simpa only [d,dite_eq_left (Subtype.property _),Int.cast_mul,mul_assoc] using nz

/-- Any exact nonzero integral relation forces p below a bound depending
on its weighted size and support, independently of exponent magnitudes. -/
theorem collision_bound {x : ℝ} {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hx : 0 < x) (root : x⁻¹ ^ d = p) (ne : S.Nonempty) (hc : ∀ i ∈ S, c i ≠ 0)
    (eq : ∑ i ∈ S, (c i:ℝ) * mass x i = 0) :
    p ≤ (∑ i ∈ S, (c i).natAbs * i.val.card) ^ (2 ^ S.card) := by
  let R := eliminant (radicand S c)
  have he : aeval x R = 0 := by
    rw [show R = eliminant (radicand S c) from rfl,
      evaluate _ x _ (radical_square S c hx),product]
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : S => false)) ?_
    rw [← Finset.sum_coe_sort] at eq
    simpa [sign] using eq
  have nz : 0 < R.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (radical_nonzero S c ne hc))
  have dv := Int.natAbs_dvd_natAbs.mpr (prime_dvd_lead hp hd hx root he)
  rw [Int.natAbs_natCast] at dv
  refine (Nat.le_of_dvd nz dv).trans ?_
  have bd := coeff_bound (radicand S c) (size S c) (at_one S c) R.natDegree
  rw [Fintype.card_coe] at bd
  rw [← Finset.sum_coe_sort]
  simpa only [R,leadingCoeff,size] using bd

end SignProduct
end DegreeInvariants
