module

public import DegreeInvariants.JointMoments
public import DegreeInvariants.DualRanks
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Consecutive endpoints in a restriction

At t = 1 the signed spanning sum is the absolute Möbius number.
At t = 2 and 3 the formula gives the Gaussian and generic reciprocal
distance specializations. We work only with the finite subset formula.
-/

@[expose] public section
namespace DegreeInvariants.Digits
open Genus Reciprocal Reconstruction Finset

variable {E : Type} [DecidableEq E] {r : Finset E → ℕ} {e : E} {A S : Finset E}

def regular (r : Finset E → ℕ) (S : Finset E) : Prop :=
  ∀ i ∈ S, r {i} = 1

structure simple (r : Finset E → ℕ) (S : Finset E) : Prop where
  reg : regular r S
  pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r {i,j} = 2

theorem simple.sub (h : simple r S) (ha : A ⊆ S) : simple r A :=
  ⟨fun i hi ↦ h.reg i (ha hi),fun i hi j hj ↦ h.pairs i (ha hi) j (ha hj)⟩

def degree (t : ℤ) (r : Finset E → ℕ) (S : Finset E) :=
  endpoints (t-1) t r S

def contract (r : Finset E → ℕ) (e : E) (A : Finset E) :=
  r (insert e A) - r {e}

theorem contract_add (hr : RankAxioms r) (e : E) (A : Finset E) :
    contract r e A + r {e} = r (insert e A) :=
  Nat.sub_add_cancel (hr.mono (by simp))

theorem contract_axioms (hr : RankAxioms r) (e : E) : RankAxioms (contract r e) := by
  refine ⟨by simp [contract],?_,?_,?_⟩
  · intro A
    have h := add_le hr A {e}
    rw [union_singleton] at h
    have := contract_add hr e A
    omega
  · intro A B h
    exact Nat.sub_le_sub_right (hr.mono (insert_subset_insert e h)) _
  intro A B
  have ht := hr.submodular (insert e A) (insert e B)
  rw [← insert_inter_distrib,← insert_union_distrib] at ht
  have := contract_add hr e A
  have := contract_add hr e B
  have := contract_add hr e (A ∩ B)
  have := contract_add hr e (A ∪ B)
  omega

@[simp]
theorem empty (t : ℤ) (hr : RankAxioms r) : degree t r ∅ = 1 := by
  simp [degree,endpoints,hr.empty]

theorem loop (t : ℤ) (hr : RankAxioms r) (hz : r {e} = 0) (h : e ∈ S) :
    degree t r S = 0 := by
  rw [← insert_erase h,degree,endpoints,sum_powerset_insert (notMem_erase e S),
      ← sum_add_distrib]
  refine sum_eq_zero fun A hA ↦ ?_
  have ha : e ∉ A := fun he ↦ notMem_erase e S ((mem_powerset.mp hA) he)
  have he : r (insert e ∅) = r ∅ := hz.trans hr.empty.symm
  rw [dependent_mono hr he (empty_subset A),card_insert_of_notMem ha,Nat.add_succ,pow_succ]
  ring

theorem coloop_gain (hr : RankAxioms r) (h : r S < r (insert e S)) (ha : A ⊆ S) :
    r (insert e A) = r A + 1 := by
  have := gain_le hr e A
  have := hr.mono (subset_insert e A)
  have hn : r (insert e A) ≠ r A := fun he ↦ h.ne' (dependent_mono hr he ha)
  omega

theorem coloop (t : ℤ) (hr : RankAxioms r) (he : e ∉ S) (h : r S < r (insert e S)) :
    degree t r (insert e S) = degree t r S := by
  rw [degree,degree,endpoints,endpoints,sum_powerset_insert he,← sum_add_distrib,
    coloop_gain hr h subset_rfl]
  refine sum_congr rfl fun A hA ↦ ?_
  have ha : e ∉ A := fun he' ↦ he ((mem_powerset.mp hA) he')
  have hm := hr.mono (mem_powerset.mp hA)
  rw [coloop_gain hr h (mem_powerset.mp hA),card_insert_of_notMem ha,
    show r S + 1 - r A = r S - r A + 1 by omega,
    show r S + 1 - (r A + 1) = r S - r A by omega,
    show r S + 1 + (A.card + 1) = r S + A.card + 2 by omega,
    show r S + 1 + A.card = r S + A.card + 1 by omega,pow_add]
  simp only [pow_succ,pow_zero]
  ring

theorem recurrence (t : ℤ) (hr : RankAxioms r) (he : e ∉ S) (hn : r {e} = 1)
    (h : r (insert e S) = r S) :
    degree t r (insert e S) = degree t r S + t * degree t (contract r e) S := by
  unfold degree endpoints
  rw [sum_powerset_insert he,h,mul_sum]
  congr 1
  refine sum_congr rfl fun A hA ↦ ?_
  have ha : e ∉ A := fun he' ↦ he ((mem_powerset.mp hA) he')
  have hm := contract_add hr e S
  rw [hn,h] at hm
  have na := contract_add hr e A
  rw [hn] at na
  rw [card_insert_of_notMem ha,← na,
    show r S - (contract r e A + 1) = contract r e S - contract r e A by omega,
    show r S + (A.card+1) = contract r e S + A.card + 2 by omega,pow_add,pow_succ t]
  ring

theorem remove_parallel (t : ℤ) (hr : RankAxioms r) (he : e ∉ S)
    (hn : r {e} = 1) {f : E} (hf : f ∈ S) (hp : r {e,f} = 1) (ho : r {f} = 1) :
    degree t r (insert e S) = degree t r S := by
  have h := dependent_mono hr (hp.trans ho.symm) (singleton_subset_iff.mpr hf)
  have hl : contract r e {f} = 0 := by simp [contract,hp,hn]
  rw [recurrence t hr he hn h,loop t (contract_axioms hr e) hl hf,mul_zero,add_zero]

end DegreeInvariants.Digits
