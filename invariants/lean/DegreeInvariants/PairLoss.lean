module

public import DegreeInvariants.ComplementaryOrders
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pair contacts and the conductor defect on all projections

All quantities are integers. The weighted sum formula is stated
after multiplication by (n-2)! to avoid any division. It only
requires that the input table vanish on sets of size zero and one.
-/

@[expose] public section
namespace DegreeInvariants.Conductor
open Finset

variable {E : Type*} [DecidableEq E]

def pairs (f : Finset E → ℤ) (S : Finset E) :=
    ∑ T ∈ S.powerset, if T.card = 2 then f T else 0

def loss (f : Finset E → ℤ) (S : Finset E) := pairs f S - f S

def defect (f : Finset E → ℤ) (S : Finset E) :=
    2 * f S - ∑ i ∈ S, (f S - f (S.erase i))

theorem sum_deletions (F : Finset E → ℤ) (S : Finset E) :
    (∑ i ∈ S, ∑ T ∈ (S.erase i).powerset, F T) =
      ∑ T ∈ S.powerset, ((S.card-T.card:ℕ):ℤ) * F T := by
  have h (i : E) : (S.erase i).powerset = S.powerset.filter (fun T ↦ i ∉ T) := by
    ext T
    simp only [mem_powerset,subset_erase,mem_filter]
  simp_rw [h,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,card_sdiff_of_subset (mem_powerset.mp hT),
    nsmul_eq_mul]

theorem recurrence (f : Finset E → ℤ) (S : Finset E) (hs : 2 ≤ S.card) :
    ((S.card:ℤ)-2)*loss f S = defect f S + ∑ i ∈ S, loss f (S.erase i) := by
  have h : (∑ i ∈ S, pairs f (S.erase i)) = ((S.card:ℤ)-2)*pairs f S := by
    unfold pairs
    rw [sum_deletions,mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    split
    · rename_i he
      rw [he,Nat.cast_sub hs,Nat.cast_ofNat]
    simp
  unfold loss defect
  rw [sum_sub_distrib,sum_sub_distrib,h,sum_const,nsmul_eq_mul]
  ring

def charge (f : Finset E → ℤ) (T : Finset E) :=
    if 3 ≤ T.card then ((T.card-3).factorial : ℤ) * defect f T else 0

def weighted (f : Finset E → ℤ) (n : ℕ) (T : Finset E) :=
    ((n-T.card).factorial : ℤ)*charge f T

theorem step (f : Finset E → ℤ) (S : Finset E) :
    (∑ T ∈ S.powerset, weighted f S.card T) = charge f S +
        ∑ i ∈ S, ∑ T ∈ (S.erase i).powerset, weighted f (S.card-1) T := by
  rw [sum_deletions, ← sum_erase_add _ _ (mem_powerset_self S)]
  conv_rhs => rhs; rw [← sum_erase_add _ _ (mem_powerset_self S)]
  simp only [weighted,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.cast_zero,
    zero_mul,add_zero]
  rw [add_comm]
  refine congrArg (fun z ↦ charge f S+z) (sum_congr rfl fun T ht ↦ ?_)
  have hT := mem_powerset.mp (mem_erase.mp ht).2
  have he : T.card < S.card := lt_of_not_ge fun h ↦
    (mem_erase.mp ht).1 (eq_of_subset_of_card_le hT h)
  rw [show S.card-T.card = S.card-1-T.card+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, mul_assoc]

omit [DecidableEq E] in
theorem small {f : Finset E → ℤ} (hf : ∀ A : Finset E, A.card ≤ 1 → f A = 0)
    {S : Finset E} (h : S.card ≤ 2) : loss f S = 0 := by
  unfold loss pairs
  rw [sum_eq_single_of_mem S (mem_powerset_self _)]
  · split
    · exact sub_self _
    · rw [hf S (by omega),sub_zero]
  intro T hT ht
  rw [ite_eq_right (fun he ↦ ht (eq_of_subset_of_card_le (mem_powerset.mp hT) (by omega)))]

theorem formula {f : Finset E → ℤ} (hf : ∀ A : Finset E, A.card ≤ 1 → f A = 0)
    (S : Finset E) :
    ((S.card-2).factorial:ℤ)*loss f S = ∑ T ∈ S.powerset, weighted f S.card T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ 2
    · rw [small hf hs,mul_zero]
      symm
      exact sum_eq_zero fun T ht ↦ by
        have := card_le_card (mem_powerset.mp ht)
        simp [weighted,charge,show ¬ 3 ≤ T.card by omega]
    have hr : S.card-2 = S.card-3+1 := by omega
    rw [step,hr,Nat.factorial_succ,Nat.cast_mul,
      show ((S.card-3+1:ℕ):ℤ) = (S.card:ℤ)-2 by omega]
    rw [mul_comm ((S.card:ℤ)-2),mul_assoc,recurrence f S (by omega),mul_add,
      charge,ite_eq_left (by omega : 3 ≤ S.card),mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hx := ih (S.erase i) (erase_ssubset hi)
    rw [card_erase_of_mem hi,show S.card-1-2 = S.card-3 by omega] at hx
    exact hx

end DegreeInvariants.Conductor
