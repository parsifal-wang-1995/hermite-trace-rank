module

public import DegreeInvariants.AbelianCone
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-!
# Sixty-four equally likely inputs and eight abelian observations

The last observation is the pair (a-b, 2c) over Z/4. Its two
components must be grouped into one label. The calculation is
by kernel reduction, with no numerical logarithms or native oracle.
-/

@[expose] public section
namespace DegreeInvariants.MixedLinear
open Finset

abbrev Z4 := ZMod 4
abbrev Sample := Z4 × Z4 × Z4

def output (u : Sample) : Label → Z4 × Z4 :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  ![(a,0),(b,0),(c,0),(b+c,0),(a+c,0),(a+b,0),(a+b+c,0),(a-b,c+c)]

def coordinate (i : Label) : Sample →+ Z4 × Z4 where
  toFun u := output u i
  map_zero' := by fin_cases i <;> simp [output]
  map_add' := by
    intro x y
    fin_cases i <;> apply Prod.ext <;> simp [output] <;> abel

def observed (i : Label) := (coordinate i).ker

def hits (S : Finset Label) : ℕ :=
  (univ.filter fun x : Sample ↦ ∀ i ∈ S, output x i = 0).card

theorem kernel_size (S : Finset Label) : Nat.card ↥(S.inf observed) = hits S := by
  have he : (fun x : Sample ↦ x ∈ S.inf observed) =
      (fun x : Sample ↦ ∀ i ∈ S, output x i = 0) := by
    funext x
    simp [Finset.inf_eq_iInf,AddSubgroup.mem_iInf,observed,AddMonoidHom.mem_ker,coordinate]
  rw [he,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem sample_size : Nat.card Sample = 2^6 := by
  rw [Nat.card_eq_fintype_card]
  simp [Sample,Z4,Fintype.card_prod,ZMod.card]

def bits (S : Finset Label) : ℤ := 6 - (Nat.log 2 (hits S) : ℤ)

theorem exactly_bits (S : Finset Label) : entropy observed S = (bits S : ℝ) := by
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((S.inf observed).card_addSubgroup_dvd_card.trans (dvd_of_eq sample_size))
  have e := (kernel_size S).symm.trans h
  have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [entropy,bits,sample_size,h,e,Nat.log_pow (by decide : 1 < 2)]
  push_cast
  rw [show (64:ℝ)=(2:ℝ)^6 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  field_simp

set_option maxHeartbeats 4000000 in
theorem one_bit : test (entropy observed) = 1 := by
  simp only [test,violation,overlap,oddCost,evenCost,evenError,oddError,common,excess,
    triangles,cmi,info,cond,exactly_bits]
  norm_cast

theorem abelian_member : entropy observed ∈ abelianCone :=
  cone_contains (show entropy observed ∈ abelianTables from
    ⟨Sample,inferInstance,inferInstance,observed,rfl⟩)

theorem outside_mixed : entropy observed ∉ mixedLinearCone := by
  intro hm
  have h := all_mixtures hm
  rw [one_bit] at h
  exact (by norm_num : ¬ (1:ℝ) ≤ 0) h

/-- Strictness in eight variables of the inclusion in Section V of
Khazaei, arXiv:2608.09543. Both sides are closed conical hulls. -/
theorem abelian_separation : mixedLinearCone ⊂ abelianCone :=
  (Set.ssubset_iff_of_subset contained).mpr ⟨_,abelian_member,outside_mixed⟩

end DegreeInvariants.MixedLinear
