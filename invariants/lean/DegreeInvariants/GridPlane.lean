module

public import DegreeInvariants.RationalRank
public import DegreeInvariants.InvisibleLine

/-!
# A q by q rational grid, with its two directions at infinity

The rows through N are all the proper nonsingleton flats containing
N but not E. Transposing the grid interchanges the two directions.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reciprocal.Grid
open Genus Finset Submodule

abbrev Point (q : ℕ) := Bool ⊕ (Fin q × Fin q)

variable {q : ℕ}

abbrev N : Point q := .inl false
abbrev E : Point q := .inl true
abbrev cell (i j : Fin q) : Point q := .inr (i,j)

def v : Point q → Vector
  | .inl false => ![0,0,1]
  | .inl true => ![0,1,0]
  | .inr (i,j) => ![1,(i.val:ℚ),(j.val:ℚ)]

abbrev R := rationalRank (v (q := q))

theorem simple (q : ℕ) : SimpleColumns (v (q := q)) := by
  constructor
  · rintro (_|⟨i,j⟩) h
    · rename_i t
      cases t
      · simpa [v] using congrFun h 2
      · simpa [v] using congrFun h 1
    simpa [v] using congrFun h 0
  intro x y c h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases x with (t|⟨i,j⟩)
  · rcases y with (w|⟨k,l⟩)
    · cases t <;> cases w <;> simp [v] at h1 h2 ⊢
    cases t <;> simp [v] at h0
  rcases y with (w|⟨k,l⟩)
  · cases w <;> simp [v] at h1 h2 h0
    all_goals grind
  simp [v] at h0
  subst c
  simp [v] at h1 h2
  rw [Fin.ext h1,Fin.ext h2]

def mirror : Equiv.Perm (Point q) :=
  Equiv.sumCongr (Equiv.swap false true) (Equiv.prodComm _ _)

@[simp] theorem mirror_N : mirror (N (q := q)) = E := rfl
@[simp] theorem mirror_E : mirror (E (q := q)) = N := rfl
@[simp] theorem mirror_cell (i j : Fin q) : mirror (cell i j) = cell j i := rfl

theorem mirror_rank (S : Finset (Point q)) : R S = R (mirror.finsetCongr S) := by
  let l := LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (1 : Fin 3) 2)
  refine rational_change (l := l) (v := v) ?_ S
  rintro (t|⟨i,j⟩) <;> funext k
  · cases t <;> fin_cases k <;> rfl
  fin_cases k <;> rfl

def row (i : Fin q) := insert N (univ.image (cell i))

@[simp] theorem row_size (i : Fin q) : (row i).card = q+1 := by
  have hi : Function.Injective (cell i) := by intro j k; simp [cell]
  rw [row,card_insert_of_notMem (by simp [cell,N]),card_image_of_injective _ hi,
    card_univ,Fintype.card_fin]

@[simp] theorem mem_row (i k l : Fin q) : cell k l ∈ row i ↔ k = i := by
  simp [cell,row,N,eq_comm]

theorem along {S : Finset (Point q)} {i j : Fin q}
    (hn : N ∈ S) (hp : cell i j ∈ S) (l : Fin q) :
    v (cell i l) ∈ space v S := by
  have hh : v (cell i l) = v (cell i j) + ((l.val:ℚ)-j.val) • v (N (q := q)) := by
    funext k
    fin_cases k <;> simp [v]
  rw [hh]
  exact add_mem (vector_mem hp) (smul_mem _ _ (vector_mem hn))

theorem across {S : Finset (Point q)} {i k : Fin q} {j l : Fin q}
    (hn : N ∈ S) (hp : cell i j ∈ S) (hw : cell k l ∈ S) (hne : k ≠ i) :
    v (E (q := q)) ∈ space v S := by
  have ht : (k.val:ℚ) - i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hne))
  have hz : ((k.val:ℚ) - i.val) • v (E (q := q)) = v (cell k l) - v (cell i l) := by
    funext x
    fin_cases x <;> simp [v]
  have h : ((k.val:ℚ) - i.val) • v (E (q := q)) ∈ space v S :=
    hz.symm ▸ sub_mem (vector_mem hw) (along hn hp l)
  simpa only [inv_smul_smul₀ ht] using (space v S).smul_mem ((k.val:ℚ)-i.val)⁻¹ h

theorem row_uniform (i : Fin q) (S : Finset (Point q)) (hs : S ⊆ row i) :
    R S = min S.card 2 := by
  refine le_antisymm (le_min ((rational_axioms v).size _) ?_) (simple_lower (simple q) S)
  let T := ({N,cell i i} : Finset (Point q))
  have le : space v S ≤ space v T := by
    apply span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rcases mem_insert.mp (hs hp) with rfl|h
    · exact vector_mem (mem_insert_self _ _)
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    exact along (j := i) (by simp [T]) (by simp [T]) l
  exact (finrank_mono le).trans (((rational_axioms v).size T).trans (by simp [T,N,cell]))

theorem flat_row {S : Finset (Point q)} (hf : Flat R S)
    (hn : N ∈ S) (he : E ∉ S) (hs : S ≠ {N}) : ∃ i, S = row i := by
  have hx : ∃ i j, cell i j ∈ S := by
    by_contra! h
    apply hs
    ext x
    rcases x with (t|⟨i,j⟩)
    · cases t <;> simp [N,E] at hn he ⊢ <;> assumption
    simp [cell] at h
    simp [N,h]
  obtain ⟨i,j,hp⟩ := hx
  refine ⟨i,Subset.antisymm ?_ (insert_subset hn ?_)⟩
  · rintro (t|⟨k,l⟩) hw
    · cases t
      · exact mem_insert_self _ _
      exact (he hw).elim
    apply (mem_row i k l).mpr
    exact of_not_not fun h ↦ he (flat_of_spanned hf (across hn hp hw h))
  intro p hp'
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp'
  exact flat_of_spanned hf (along hn hp l)

end DegreeInvariants.Reciprocal.Grid
