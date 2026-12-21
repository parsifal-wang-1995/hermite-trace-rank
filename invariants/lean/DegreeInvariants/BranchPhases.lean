module

public import DegreeInvariants.BranchDigits
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Recovering the individual Fourier indices from pooled fractional classes

Use multiplicative notation for fractional classes modulo one. Raising to
the product of all other orders isolates one branch. The full Fourier
minor theorem is a separate input in the manuscript.
-/

@[expose] public section
namespace DegreeInvariants.BranchPhases
open Finset

variable {I G : Type*} [Fintype I] [CommGroup G]
variable {g z : I → G} {S T : I → Finset ℕ}

def selection (g : I → G) (S : I → Finset ℕ) : Prop :=
  ∀ i, ∀ j ∈ S i, j < orderOf (g i)

def histogram (g z : I → G) (S : I → Finset ℕ) (f : G → ℕ) :=
    ∑ i, ∑ j ∈ S i, f (z i*(g i)^j)

variable [DecidableEq I]

noncomputable def multiplier (g : I → G) (i : I) := ∏ k ∈ univ.erase i, orderOf (g k)

theorem collapse {i k : I} (h : k ≠ i) (j : ℕ) :
    (z k*(g k)^j)^multiplier g i = (z k)^multiplier g i := by
  have hd : orderOf (g k) ∣ multiplier g i :=
    dvd_prod_of_mem (fun r ↦ orderOf (g r)) (mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [mul_pow,← pow_mul',orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_left hd _),mul_one]

theorem separate (cp : Pairwise fun i k ↦ Nat.Coprime (orderOf (g i)) (orderOf (g k)))
    {i : I} {j l : ℕ} (hj : j < orderOf (g i)) (hl : l < orderOf (g i)) :
    (z i*(g i)^j)^multiplier g i = (z i*(g i)^l)^multiplier g i ↔ j = l := by
  refine ⟨fun he ↦ ?_,by rintro rfl; rfl⟩
  rw [mul_pow,mul_pow,← pow_mul',← pow_mul',mul_right_inj] at he
  have hc : Nat.Coprime (orderOf (g i)) (multiplier g i) :=
    Nat.Coprime.prod_right (fun k hk ↦ cp (mem_erase.mp hk).1.symm)
  exact (Nat.ModEq.cancel_left_of_coprime hc (pow_eq_pow_iff_modEq.mp he)).eq_of_lt_of_lt hj hl

theorem recover (cp : Pairwise fun i k ↦ Nat.Coprime (orderOf (g i)) (orderOf (g k)))
    (hs : selection g S) (ht : selection g T) (quota : ∀ i, (S i).card = (T i).card)
    (equal : histogram g z S = histogram g z T) : S = T := by
  classical
  funext i
  ext j
  by_cases hj : j < orderOf (g i)
  · let f : G → ℕ := fun w ↦
      if w^multiplier g i = (z i*(g i)^j)^multiplier g i then 1 else 0
    have main (A : I → Finset ℕ) (ha : selection g A) :
        histogram g z A f = (∑ k ∈ univ.erase i, (A k).card * f (z k)) +
            (if j ∈ A i then 1 else 0) := by
      rw [histogram,← sum_erase_add _ _ (mem_univ i)]
      congr 1
      · apply sum_congr rfl
        intro k hk
        have hn : k ≠ i := (mem_erase.mp hk).1
        simp only [f,collapse (g := g) (z := z) hn,sum_const,smul_eq_mul]
      · rw [← sum_ite_eq' (A i) j (fun _ ↦ 1)]
        refine sum_congr rfl fun l hl ↦ ?_
        simp only [f,separate (z := z) cp (ha i l hl) hj]
    have he := congrFun equal f
    rw [main S hs,main T ht] at he
    simp only [quota,add_right_inj] at he
    split_ifs at he <;> simp_all only [iff_self]
  exact iff_of_false (fun h ↦ hj (hs i j h)) (fun h ↦ hj (ht i j h))

end DegreeInvariants.BranchPhases
