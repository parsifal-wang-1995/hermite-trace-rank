module

public import DegreeInvariants.CoverPrices
public import DegreeInvariants.BalancedReadings

/-!
# Two marked sets of eight chambers in dimension five

The labels are 0,...,7, with coordinates given least significant bit
first. The last chamber is 28 or 29. One extra affine plane changes the
least cost from forty to sixteen. Prices and covers are verified directly.
-/

@[expose] public section
namespace DegreeInvariants.Chamber.Eight
open Finset

abbrev Sign := Fin 5 → Bit
abbrev Label := Fin 8

def sample (b : Bool) : Label → Sign :=
  ![![0,0,0,0,0],![1,0,0,0,0],![0,1,0,0,0],![1,1,0,0,0],
    ![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1],![if b then 1 else 0,0,1,1,1]]

def price (b : Bool) (i : Label) : ℕ := if b ∧ 4 ≤ i.val then 8 else 2
def top : Finset Label := {0,1,2,3}
def bottom : Finset Label := {4,5,6,7}
def chosen (b : Bool) : List (Finset Label) :=
  if b then [top,{4,5},{6,7}] else [top,bottom]
def expected (b : Bool) := if b then 40 else 16

local instance flat_test (b : Bool) (S : Finset Label) : Decidable (Flat (sample b) S) := by
  unfold Flat
  infer_instance

local instance plane_test (b : Bool) (S : Finset Label) : Decidable (Plane (sample b) S) := by
  unfold Plane
  infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem distinct : ∀ b : Bool, Function.Injective (sample b) := by
  unfold Function.Injective
  decide +kernel

theorem difference : ∀ S : Finset Label,
    (¬ (Plane (sample false) S ↔ Plane (sample true) S)) ↔ S = bottom := by
  decide +kernel

theorem covered (b : Bool) : Covers (sample b) univ (chosen b) := by
  cases b <;> constructor <;> decide +kernel

theorem dual (b : Bool) : DualBound (sample b) univ (price b) := by
  unfold DualBound
  cases b <;> decide +kernel

theorem paid (b : Bool) : ∑ i, price b i = bill Sign (chosen b) := by
  cases b <;> decide +kernel

theorem optimum (b : Bool) : minimum (sample b) univ = expected b := by
  rw [price_exact (dual b) (covered b) (paid b)]
  cases b <;> decide +kernel

theorem separation : minimum (sample false) univ = 16 ∧ minimum (sample true) univ = 40 :=
  ⟨optimum false,optimum true⟩

end DegreeInvariants.Chamber.Eight
