module

public import DegreeInvariants.DegreeRecursion

/-!
# The first two digits of a geometric degree

The signed subset formula has constant term 1 on loopless
restrictions. Its linear coefficient on a simple restriction is
the nullity. The remaining value is nonnegative, and vanishes
on independent sets.
-/

@[expose] public section
namespace DegreeInvariants.Digits
open Genus Reciprocal Reconstruction Finset

variable {E : Type} [DecidableEq E] {r : Finset E → ℕ} {e : E} {S : Finset E} {t : ℤ}

theorem constant_term (hr : RankAxioms r) (ht : 0 ≤ t) (h : regular r S) :
    ∃ z : ℤ, 0 ≤ z ∧ degree t r S = 1 + t * z := by
  induction S using Finset.induction_on generalizing r with
  | empty => exact ⟨0,le_rfl,by rw [empty t hr]; ring⟩
  | @insert i A hi ih =>
    have hn := h i (mem_insert_self _ _)
    have hA : regular r A := fun j hj ↦ h j (mem_insert_of_mem hj)
    obtain ⟨z,hz,hz'⟩ := ih hr hA
    by_cases hup : r A < r (insert i A)
    · exact ⟨z,hz,by rw [coloop t hr hi hup,hz']⟩
    by_cases hp : ∃ j ∈ A, r {i,j} = 1
    · obtain ⟨j,hj,hij⟩ := hp
      exact ⟨z,hz,by rw [remove_parallel t hr hi hn hj hij (hA j hj),hz']⟩
    have ho : regular (contract r i) A := by
      intro j hj
      have h₁ : r {i,j} ≠ 1 := fun e ↦ hp ⟨j,hj,e⟩
      have h₂ : r {i} ≤ r {i,j} := hr.mono (by simp)
      have h₃ := gain_le hr i {j}
      rw [hA j hj] at h₃
      unfold contract
      omega
    obtain ⟨w,hw,hw'⟩ := ih (contract_axioms hr i) ho
    have he := le_antisymm (le_of_not_gt hup) (hr.mono (subset_insert _ _))
    exact ⟨z + 1 + t*w,by have := mul_nonneg ht hw; omega,
      by rw [recurrence t hr hi hn he,hz',hw']; ring⟩

theorem degree_lower (hr : RankAxioms r) (ht : 0 ≤ t) (h : regular r S) :
    1 ≤ degree t r S := by
  obtain ⟨z,hz,he⟩ := constant_term hr ht h
  exact he.symm ▸ le_add_of_nonneg_right (mul_nonneg ht hz)

theorem independent_one (hr : RankAxioms r) (t : ℤ) (h : Indep r S) :
    degree t r S = 1 := by
  induction S using Finset.induction_on with
  | empty => exact empty _ hr
  | @insert i A hi ih =>
    have ha := indep_sub hr h (subset_insert i A)
    have hc : r A < r (insert i A) := by
      rw [h,card_insert_of_notMem hi,ha]
      exact Nat.lt_succ_self _
    rw [coloop t hr hi hc,ih ha]

/-- At t = 2 this identifies the degree modulo four. At t = 3 it
identifies it modulo nine. The witness z is nonnegative. -/
theorem first_digit (hr : RankAxioms r) (ht : 0 ≤ t) (h : simple r S) :
    ∃ z : ℤ, 0 ≤ z ∧ degree t r S =
      1 + t * ((S.card:ℤ) - (r S:ℤ)) + t^2*z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by rw [empty t hr,hr.empty,card_empty]; simp⟩
  | @insert i A hi ih =>
    obtain ⟨z,hz,hz'⟩ := ih (h.sub (subset_insert i A))
    by_cases hup : r A < r (insert i A)
    · refine ⟨z,hz,?_⟩
      rw [coloop t hr hi hup,coloop_gain hr hup subset_rfl,card_insert_of_notMem hi,hz']
      push_cast
      ring
    have hn := h.reg i (mem_insert_self _ _)
    have hr' : regular (contract r i) A := by
      intro j hj
      have hne : i ≠ j := fun e ↦ hi (e ▸ hj)
      rw [contract,h.pairs i (mem_insert_self _ _) j (mem_insert_of_mem hj) hne,hn]
    obtain ⟨w,hw,hw'⟩ := constant_term (contract_axioms hr i) ht hr'
    have he := le_antisymm (le_of_not_gt hup) (hr.mono (subset_insert _ _))
    refine ⟨z+w,add_nonneg hz hw,?_⟩
    rw [recurrence t hr hi hn he,hz',hw',card_insert_of_notMem hi,he]
    push_cast
    ring

theorem unique_iff (hr : RankAxioms r) (ht : 0 < t) (h : simple r S) :
    degree t r S = 1 ↔ Indep r S := by
  refine ⟨fun he ↦ ?_,independent_one hr t⟩
  obtain ⟨z,hz,hz'⟩ := first_digit hr ht.le h
  have hl := hr.size S
  unfold Indep
  by_contra hn
  have hp : (0:ℤ) < S.card - (r S:ℤ) := by omega
  have := mul_pos ht hp
  have := mul_nonneg (sq_nonneg t) hz
  omega

theorem first_digit_mod (hr : RankAxioms r) (ht : 0 ≤ t) (h : simple r S) :
    (degree t r S - 1) % t^2 = (t*((S.card:ℤ) - (r S:ℤ))) % t^2 := by
  obtain ⟨z,_,hz⟩ := first_digit hr ht h
  rw [hz,show 1 + t * ((S.card:ℤ) - (r S:ℤ)) + t^2*z - 1 =
    t*((S.card:ℤ) - (r S:ℤ)) + t^2*z by ring, Int.add_mul_emod_self_left]

end DegreeInvariants.Digits
