module

public import DegreeInvariants.CycleMoments
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# A four-dimensional isotropic space when the cycle has length two

A row is (x,z,y) in the first block followed by (x,z,y) in the second.
Use y₁, y₁ z₁ x₂, z₁ y₂, x₂ y₂. Every product fails the necessary
trace balance equations. The proof is linear integer arithmetic.
-/

@[expose] public section
namespace DegreeInvariants.QuadraticCycle

def words : Fin 4 → Bool → ℕ × ℕ × ℕ :=
  ![fun i ↦ if i then (0,0,0) else (0,0,1),
    fun i ↦ if i then (1,0,0) else (0,1,1),
    fun i ↦ if i then (0,0,1) else (0,1,0),
    fun i ↦ if i then (1,0,1) else (0,0,0)]

def combined (j k : Fin 4) (pr : ℕ × ℕ × ℕ → ℕ) (i : Bool) :=
    pr (words j i) + pr (words k i)

def Pairing (j k : Fin 4) := Balance Bool Bool.not (combined j k Prod.fst)
    (combined j k (fun a ↦ a.2.1)) (combined j k (fun a ↦ a.2.2))

set_option maxHeartbeats 2400000 in
theorem pair_obstruction (j k : Fin 4) : IsEmpty (Pairing j k) := by
  constructor
  intro B
  unfold Pairing at B
  have left := And.intro (B.emitted false) (And.intro (B.consumed false) (B.feedback false))
  have right := And.intro (B.emitted true) (And.intro (B.consumed true) (B.feedback true))
  have small (b : Bool) :
      B.w b = 0 ∨ B.w b = 1 ∨ B.w b = 2 ∨ B.w b = 3 ∨ B.w b = 4 := by
    have := B.bounds b
    have := B.feedback b
    have := B.max_feedback (!b)
    omega
  have lo := small false
  have hi := small true
  fin_cases j <;> fin_cases k <;> simp [combined,words] at left right <;> omega

end DegreeInvariants.QuadraticCycle
