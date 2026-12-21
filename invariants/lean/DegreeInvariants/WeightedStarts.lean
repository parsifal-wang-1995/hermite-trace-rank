module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The exponential initial system at the multiple root

Divide the forward difference of order d by d!. A Taylor monomial
of weighted order j gives its coefficient times the filter below.
The exponential-series recurrence then forces all n parameters to
vanish if the n consecutive leading equations vanish.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.LocalSparse
open Finset

variable {K : Type} [Field K] [CharZero K]

def moment (K : Type) [Field K] (d j : ℕ) : K :=
  ∑ k ∈ range (d+1), ((-1 : ℤ) ^ (d-k) * d.choose k) • ((k:K)^j)

def filtered (d j : ℕ) (h : K) := moment K d j / d.factorial * h

omit [CharZero K] in
theorem moment_eq (d j : ℕ) :
    moment K d j = (fwdDiff (1:K))^[d] (fun z ↦ z^j) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [zero_add,nsmul_one,moment]

theorem initial (d j : ℕ) (hj : j ≤ d) (h : K) :
    filtered d j h = if j = d then h else 0 := by
  rw [filtered,moment_eq]
  rcases hj.eq_or_lt with rfl|ht
  · rw [fwdDiff_iter_eq_factorial]
    simp only [Pi.natCast_apply,ite_true]
    rw [div_self (by exact_mod_cast (Nat.factorial_pos _).ne'),one_mul]
  rw [fwdDiff_iter_pow_eq_zero_of_lt ht,ite_eq_right ht.ne]
  simp

/-- Only the first m+n coefficients are used. The recurrence is the
identity H' = P' H for P(t) = Σ z_i t^i. -/
structure Series (m n : ℕ) (z h : ℕ → K) : Prop where
  constant : h 0 = 1
  recurrence : ∀ d, 0 < d → d ≤ m+n →
    (d:K)*h d = ∑ i ∈ Icc 1 (min d n), (i:K)*z i*h (d-i)

variable {m n : ℕ} {z h : ℕ → K}

theorem consecutive (H : Series m n z h)
    (gap : ∀ j, m < j → j ≤ m+n → h j = 0) :
    ∀ i, 0 < i → i ≤ n → z i = 0 := by
  classical
  intro i hi hn
  by_contra ne
  let U := (Icc 1 n).filter fun j ↦ z j ≠ 0
  let W := (Icc 0 m).filter fun j ↦ h j ≠ 0
  have hu : U.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hn⟩,ne⟩⟩
  have hw : W.Nonempty := ⟨0,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,by rw [H.constant]; exact one_ne_zero⟩⟩
  obtain ⟨a,ha,hm⟩ := U.exists_max_image id hu
  obtain ⟨b,hb,hbmax⟩ := W.exists_max_image id hw
  obtain ⟨hal,hah⟩ := mem_Icc.mp (mem_filter.mp ha).1
  obtain ⟨_,hbh⟩ := mem_Icc.mp (mem_filter.mp hb).1
  have van (j : ℕ) (h₁ : b < j) (h₂ : j ≤ m+n) : h j = 0 := by
    by_cases e : j ≤ m
    · by_contra hne
      exact h₁.not_ge (hbmax j (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,e⟩,hne⟩))
    exact gap j (by omega) h₂
  have eq := H.recurrence (a+b) (by omega) (by omega)
  have he : a ∈ Icc 1 (min (a+b) n) := mem_Icc.mpr ⟨hal,le_min (by omega) hah⟩
  rw [van (a+b) (by omega) (by omega),mul_zero,sum_eq_single_of_mem a he,
    Nat.add_sub_cancel_left] at eq
  · exact mul_ne_zero
      (mul_ne_zero (by exact_mod_cast (show a ≠ 0 by omega)) (mem_filter.mp ha).2)
      (mem_filter.mp hb).2 eq.symm
  intro j hj hne
  obtain ⟨hjl,hjh⟩ := mem_Icc.mp hj
  by_cases e : a < j
  · have hz : z j = 0 := by
      by_contra nz
      exact e.not_ge (hm j (mem_filter.mpr ⟨mem_Icc.mpr ⟨hjl,by omega⟩,nz⟩))
    rw [hz,mul_zero,zero_mul]
  rw [van (a+b-j) (by omega) (by omega),mul_zero]

/-- The product in weighted complete-intersection length units. -/
theorem length_factor (m n : ℕ) :
    (m+1).ascFactorial n = n.factorial * (m+n).choose n :=
  Nat.ascFactorial_eq_factorial_mul_choose _ _

end DegreeInvariants.LocalSparse
