module

public import DegreeInvariants.MarkedInputs

/-!
# A common positive sample for the two five-coordinate models

The ratio between consecutive entries is 200. The old samples remain
separate fixed-data experiments on the same labelled configurations.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

def separated (line : Bool) : Input :=
  { experiment line 1 with h := ![1600000000,8000000,40000,200,1] }

theorem separated_ring {K : Type*} [CommRing K] (ht : IsUnit (2:K)) (line : Bool) :
    (separated line).Valid K := by
  refine ⟨by cases line <;> rfl,by cases line <;> rfl,?_,marked_gale ht line 1⟩
  intro i
  fin_cases i <;> norm_num [separated]

theorem separated_valid (K : Type*) [Field K] [CharZero K] (line : Bool) :
    (separated line).Valid K :=
  separated_ring (isUnit_iff_ne_zero.mpr (by norm_num)) line

end DegreeInvariants.Eliminant
