module

public import DegreeInvariants.RationalPencils

/-!
# One-step separation of genus Tutte polynomials over ℚ

The result below is stated with two actual families of vectors in ℚ³.
Each rank is the dimension of the corresponding span. The ground set
has arbitrary large finite cardinality. No hypothesis on the existence
of representations or of tensor functionals occurs in this theorem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

def RationalWitness (I J : Type) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (d : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (u v : P → Fin 3 → ℚ),
    d < Fintype.card P ∧
    Plane (rationalRank u) ∧ Plane (rationalRank v) ∧
    tutte I (rationalRank u) = tutte I (rationalRank v) ∧
    tutte J (rationalRank u) ≠ tutte J (rationalRank v)

variable {L I J : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem rational_gap {d m : ℕ} (hl : 2 ≤ Fintype.card L)
    (ht : (Fintype.card I + 1).choose 2 ≤ Fintype.card L)
    (v : Profile J) (hm : 0 < m)
    (gap : freq (rank (L := L) (d := d) false) v =
      freq (rank (L := L) (d := d) true) v + m) :
    RationalWitness I J d := by
  obtain ⟨a,ha⟩ := rational_representation false d L
  obtain ⟨b,hb⟩ := rational_representation true d L
  have h₀ := plane hl d false
  have h₁ := plane hl d true
  have eq := h₀.three.trans h₁.three.symm
  refine ⟨Ground L d,inferInstance,inferInstance,a,b,lt_trans (by omega) (many_points hl d),?_⟩
  rw [ha,hb]
  refine ⟨h₀,h₁,(tutte_iff I h₀.matroid h₁.matroid eq).mpr (lower_genus d ht hl),?_⟩
  intro e
  have h := (tutte_iff J h₀.matroid h₁.matroid eq).mp e v
  omega

theorem rational_adjacent (d : ℕ) (h : 1 ≤ Fintype.card I)
    (hn : Fintype.card J = Fintype.card I + 1) :
    RationalWitness I J d := by
  by_cases h₂ : 2 ≤ Fintype.card I
  · have hc : 2 ≤ Fintype.card (Edge J) := by
      rw [edge_count,hn,Nat.choose_succ_succ,Nat.choose_one_right]
      omega
    exact rational_gap hc (by rw [edge_count,hn]) (target J)
      (Nat.factorial_pos _) (factorial_gap d (by omega))
  · have hj : Fintype.card J = 2 := by omega
    exact rational_gap (L := J) hj.ge (by rw [← hn,hj]; decide)
      (twoTarget J) (by decide : 0 < 2) (two_gap d hj)

/-- Conjecture 5.12 of arXiv:2402.06845, with rational representability,
rank three, simplicity, connectedness and sparse paving. -/
theorem rational_one_step (g : ℕ) (hg : 0 < g) (d : ℕ) :
    RationalWitness (Fin g) (Fin (g+1)) d :=
  rational_adjacent d (by rw [Fintype.card_fin]; omega) (by simp)

end DegreeInvariants.Genus
