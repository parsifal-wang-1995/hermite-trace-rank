module

public import DegreeInvariants.ConeCertificate
public import DegreeInvariants.MarkedConfiguration

/-!
# The two five-point experiments

Labels 0,...,4 below correspond to 1,...,5 in the paper.
The flag false denotes the parabola, true the collinear triple.
The matrix rows after applying the grades are precisely the
six quadratic evaluations on the moving points t p_i.
-/

@[expose] public section
namespace DegreeInvariants.Cone
open Diagonal Three Finset

abbrev Row := Fin 6

def degree : Row → ℕ := ![0,1,1,2,2,2]
def sample (line : Bool) : Matrix Row Label ℤ :=
  Matrix.of fun i j ↦
    let a := x line j
    let b := y line j
    ![1,a,b,a*a,a*b,b*b] i

def exceptional : Finset Label := {0,1,2}

def linear (line : Bool) (S : Finset Label) : ℕ :=
  if line ∧ S = exceptional then 2 else min S.card 3

def total (line : Bool) (S : Finset Label) : ℕ := 2 + S.card + linear line S

def sub (line : Bool) (L : List Label) := (sample line).submatrix id L.get

instance testable {n k : ℕ} (w : Witness Row (Fin n) (Fin k)) (A : Matrix Row (Fin n) ℤ)
    (C : ℕ) : Decidable (w.valid degree A C) := by
  unfold Witness.valid respects
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ |
    refine @Nat.decidableForallFin _ _ (fun _ ↦ ?_)
  all_goals infer_instance

noncomputable section
variable {O : Type} [CommRing O] {g : Integral O} {t z : O}

/-- Square of the exponential midpoint value on the actual restriction. -/
def square (p : Laws g z) (t : O) (line : Bool) (S : Finset Label) :=
  p.val (copy ((graded t degree (sample line)).submatrix id (fun j : ↥S ↦ j.val)))

def correct (p : Laws g z) (t : O) (line : Bool) (S : Finset Label) :=
  4 * square p t line S = (S.card:ℝ) * total line S

theorem relabel {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (p : Laws g z) (A : Matrix I K O) (e : J ≃ K) :
    p.val (copy (A.submatrix id e)) = p.val (copy A) := by
  have h : p.val (leftDiag (fun _ : Unit ↦ (1:O))) = 1 := by rw [p.first]; simp [g.one]
  have he : p.val (copy (A.submatrix id e)) =
      p.val (copy A) * p.val (leftDiag (fun _ : Unit ↦ (1:O))) := by
    apply p.product _ _ _ (Equiv.prodUnique I Unit)
      ((Equiv.prodUnique K Unit).trans e.symm) ((Equiv.prodUnique K Unit).trans e.symm)
    rintro ⟨i,_⟩ ⟨j,_⟩ ⟨k,_⟩
    by_cases he : j = k
    · subst j; simp [copy,leftDiag]
    simp [copy,leftDiag,he,e.symm.injective.ne he]
  rw [he,h,mul_one]

theorem from_list {line : Bool} {k : ℕ} [Nonempty (Fin k)] (p : Laws g z)
    (h : Half g t) (L : List Label) (hn : L.Nodup)
    (w : Witness Row (Fin L.length) (Fin k))
    (ok : w.valid degree (sub line L) (total line L.toFinset)) :
    correct p t line L.toFinset := by
  let f : Fin L.length → ↥L.toFinset := fun i ↦ ⟨L.get i,List.mem_toFinset.mpr (L.get_mem i)⟩
  have he : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ eq ↦ hn.injective_get (congrArg Subtype.val eq),by
        rw [Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup hn]⟩
  let e := Equiv.ofBijective f he
  unfold correct square
  rw [← relabel p _ e,List.toFinset_card_of_nodup hn]
  have hv := w.exact_value p h ok
  rw [Fintype.card_fin] at hv
  exact hv

end
end DegreeInvariants.Cone
