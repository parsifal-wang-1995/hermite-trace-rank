module

public import ATG.Flags
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Coordinates and residue spaces over a valuation subring

A subspace embeds into as many coordinates as its dimension.
Over a valued field a nonzero vector can be rescaled to have
integral entries with at least one nonzero residue.
-/

@[expose] public section
noncomputable section
namespace ATG

open Finset IsLocalRing

variable {K : Type*} [Field K] {I : Type*}

theorem coordinate_test [Fintype I] (S : Space K I) :
    ∃ s : Finset I, s.card ≤ Module.finrank K S ∧
      ∀ x ∈ S, (∀ i ∈ s, x i = 0) → x = 0 := by
  classical
  by_cases h : S = ⊥
  · exact ⟨∅, by simp, fun x hx _ ↦ (Submodule.mem_bot K).mp (h ▸ hx)⟩
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
  let T := keep S (fun j ↦ j ≠ i)
  have hT : T < S := by
    refine lt_of_le_not_ge (fun _ hy ↦ hy.1) ?_
    intro hle
    exact hi ((hle hx).2 i (not_not.mpr rfl))
  have hdim := Submodule.finrank_lt_finrank_of_lt hT
  obtain ⟨s,hcard,hs⟩ := coordinate_test T
  refine ⟨insert i s, (card_insert_le i s).trans (Nat.succ_le_of_lt (hcard.trans_lt hdim)), ?_⟩
  intro y hy hz
  have hyT : y ∈ T := by
    refine ⟨hy, fun j hj ↦ ?_⟩
    have hji : j = i := not_not.mp hj
    exact hz j (mem_insert.mpr (.inl hji))
  exact hs y hyT (fun j hjs ↦ hz j (mem_insert_of_mem hjs))
termination_by Module.finrank K S

namespace Residue

variable (O : ValuationSubring K)

def liftVec (x : I → O) : I → K := fun i ↦ x i

def red (x : I → O) : I → ResidueField O := fun i ↦ residue O (x i)

/-- Reduction of the integral part of an arbitrary O-submodule. -/
def reduce (U : Submodule O (I → K)) : Space (ResidueField O) I where
  carrier := {v | ∃ x : I → O, liftVec O x ∈ U ∧ red O x = v}
  zero_mem' := ⟨0,U.zero_mem,by ext; simp [red]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,U.add_mem hx hy,by ext; simp [red]⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨c,rfl⟩ := residue_surjective (R := O) a
    exact ⟨c • x,U.smul_mem c hx,by ext; simp [red]⟩

theorem mem_reduce (U : Submodule O (I → K)) (v : I → ResidueField O) :
    v ∈ reduce O U ↔ ∃ x : I → O, liftVec O x ∈ U ∧ red O x = v := Iff.rfl

theorem primitive [Fintype I] (v : I → K) (hv : v ≠ 0) :
    ∃ (a : K) (x : I → O), (∀ i, (x i : K) = a * v i) ∧ red O x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun k ↦ O.valuation (v k)) ⟨i,mem_univ i⟩
  have hj : v j ≠ 0 := by
    intro hj
    have h := hm i (mem_univ i)
    simp only [hj, map_zero, nonpos_iff_eq_zero] at h
    exact hi' (O.valuation.zero_iff.mp h)
  have h : ∀ k, ∃ a : O, (a:K) * v j = v k :=
    fun k ↦ (O.valuation_le_iff _ _).mp (hm k (mem_univ k))
  choose x hx using h
  have hj' : x j = 1 := by
    apply Subtype.ext
    exact mul_right_cancel₀ hj ((hx j).trans (one_mul (v j)).symm)
  refine ⟨(v j)⁻¹,x, fun k ↦ ?_, ?_⟩
  · rw [← hx k, mul_comm, mul_assoc, mul_inv_cancel₀ hj,mul_one]
  · intro hz
    have hh : residue O (x j) = 0 := congrFun hz j
    rw [hj',map_one] at hh
    exact one_ne_zero hh

end Residue
end ATG
