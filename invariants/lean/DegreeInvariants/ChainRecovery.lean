module

public import DegreeInvariants.GapRecovery

/-!
# Unlabelled chain recovery

At entrance j, record separately the number of entering columns and
the rank jump. At the next available degree add the identity rows.
A single marked-center multiset reading recovers all joint profiles.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chains
open Gap

abbrev Jumps (l : ℕ) := Fin l → ℕ × ℕ

variable {l D : ℕ}

def encode (d D : ℕ) (a : Jumps l) : ListOfOrders D := fun i =>
  if h : (i : ℕ) < 2*l then
    let j : Fin l := ⟨(i : ℕ) / 2, by omega⟩
    if (i : ℕ) % 2 = 0 then (a j).1 else (a j).2
  else if (i : ℕ) = 2*l then d - (∑ j, ((a j).1 + (a j).2)) else 0

theorem even_entry (h : 2*l < D) (d : ℕ) (a : Jumps l) (j : Fin l) :
    encode d D a ⟨2*j.val,by omega⟩ = (a j).1 := by
  have hlt : 2*j.val < 2*l := by omega
  simp [encode,hlt]

theorem odd_entry (h : 2*l < D) (d : ℕ) (a : Jumps l) (j : Fin l) :
    encode d D a ⟨2*j.val+1,by omega⟩ = (a j).2 := by
  have hlt : 2*j.val+1 < 2*l := by omega
  have he : (2*j.val+1)/2 = j.val := by omega
  simp [encode,hlt,he,Nat.add_mod]

theorem encode_injective (h : 2*l < D) (d : ℕ) :
    Function.Injective (encode (l := l) d D) := by
  intro a b e
  funext j
  apply Prod.ext
  · rw [← even_entry h d a j,← even_entry h d b j,e]
  · rw [← odd_entry h d a j,← odd_entry h d b j,e]

def action (d D : ℕ) (L : Multiset (Jumps l)) : ℝ :=
  reading (Real.exp (-2)) (L.map (encode d D))

/-- The explicit scalar formula is injective on multisets of joint
size and rank jump lists. This includes repeated chains of the same type. -/
theorem chain_recovery (d : ℕ) (h : 2*l < D) :
    Function.Injective (action (l := l) d D) := by
  intro A B he
  exact Multiset.map_injective (encode_injective h d)
    (gap_midpoint (D := D) (by omega) he)

end DegreeInvariants.Chains
