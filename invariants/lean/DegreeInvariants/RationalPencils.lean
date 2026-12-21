module

public import DegreeInvariants.PencilCoordinates
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simultaneous rational representations

Pick one square minor for each independent set. The interpolation
lemma gives a specialization making that minor the identity. The
product of these nonzero polynomials is nonzero, so an assignment
over the infinite field of rationals works for all the sets at once.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset Matrix

variable {L : Type} [DecidableEq L] {d : ℕ} {s : Bool} {S : Finset (Ground L d)}

abbrev Param (L : Type) (d : ℕ) := Fin 3 × Ground L d

def vectors {R : Type} [Add R] (s : Bool) (z : Param L d → R)
    (p : Ground L d) (i : Fin 3) := coordinate s (fun q => z (i,q)) p

def minorAt {R : Type} [CommRing R] (s : Bool)
    (u : ↥S ↪ Fin 3) (z : Param L d → R) : Matrix (↥S) (↥S) R :=
  Matrix.of fun i j => vectors s z j.val (u i)

def condition (s : Bool) (u : ↥S ↪ Fin 3) : MvPolynomial (Param L d) ℚ :=
  (minorAt s u MvPolynomial.X).det

omit [DecidableEq L] in
private theorem coordinate_eval_aux {R : Type} [CommRing R] (s : Bool) [DecidableEq L]
    (f : Param L d → R) (p : Ground L d) (i : Fin 3) :
    MvPolynomial.eval f (vectors s MvPolynomial.X p i) = vectors s f p i := by
  rcases p with ⟨F,_|⟨e,b⟩|j⟩
  · simp [vectors,coordinate]
  · cases b
    · simp [vectors,coordinate]
    by_cases h : parity F = s ∧ e ∉ F
    · simp only [vectors,coordinate,ite_eq_left h,map_add,MvPolynomial.eval_X]
    simp only [vectors,coordinate,ite_eq_right h,MvPolynomial.eval_X]
  · simp [vectors,coordinate]

theorem condition_eval (s : Bool) (u : ↥S ↪ Fin 3) (f : Param L d → ℚ) :
    MvPolynomial.eval f (condition s u) = (minorAt s u f).det := by
  unfold condition
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact coordinate_eval_aux s f _ _

theorem condition_nonzero (h : rank s S = S.card) (u : ↥S ↪ Fin 3) :
    condition s u ≠ 0 := by
  have ex (i : ↥S) := interpolate h (fun p => if i.val = p then 1 else 0)
  choose b hb using ex
  let f := Function.extend u b (fun _ _ => (0 : ℚ))
  let z : Param L d → ℚ := fun x => f x.1 x.2
  have good : minorAt s u z = 1 := by
    ext i j
    change coordinate s (f (u i)) j.val = _
    rw [show f (u i) = b i from u.injective.extend_apply _ _ _,hb i j.val j.property]
    simp [Matrix.one_apply]
  intro hzero
  have e := condition_eval s u z
  rw [hzero,map_zero,good,det_one] at e
  exact zero_ne_one e

variable [Fintype L]

theorem all_independent (s : Bool) (d : ℕ) (L : Type) [Fintype L] [DecidableEq L] :
    ∃ z : Param L d → ℚ, ∀ S : Finset (Ground L d), rank s S = S.card →
      LinearIndependent ℚ (fun i : ↥S => vectors s z i.val) := by
  classical
  let good := (univ : Finset (Finset (Ground L d))).filter fun S => rank s S = S.card
  have eq (A : ↥good) : rank s A.val = A.val.card := (mem_filter.mp A.property).2
  have em (A : ↥good) : Nonempty (↥(A.val) ↪ Fin 3) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin,← eq A]
    exact (rank_bounds _ _).2.trans (min_le_right _ _)
  let e (A : ↥good) := Classical.choice (em A)
  let p := ∏ A : ↥good, condition s (e A)
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun i _ => condition_nonzero (eq i) _
  have exists_z : ∃ z, MvPolynomial.eval z p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext (fun z => by rw [h z,map_zero]))
  obtain ⟨z,hz⟩ := exists_z
  refine ⟨z,?_⟩
  intro S hs
  let A : ↥good := ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  unfold p at hz
  rw [map_prod] at hz
  have nz := (prod_ne_zero_iff.mp hz) A (mem_univ A)
  rw [condition_eval] at nz
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (e A))
  exact Matrix.linearIndependent_cols_of_det_ne_zero nz

/-- Rank over the rationals, defined as the dimension of the actual span. -/
def rationalRank {P : Type} (v : P → Fin 3 → ℚ) (S : Finset P) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (v '' (S : Set P)))

theorem rationalRank_mono {P : Type} (v : P → Fin 3 → ℚ) :
    Monotone (rationalRank v) := by
  intro S T hs
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (show (S : Set P) ⊆ T from hs)))

theorem rationalRank_bound {P : Type} (v : P → Fin 3 → ℚ) (S : Finset P) :
    rationalRank v S ≤ min S.card 3 := by
  apply le_min
  · rw [rationalRank,Set.image_eq_range]
    have h := finrank_range_le_card (R := ℚ) (fun i : ↥S => v i.val)
    rw [Fintype.card_coe] at h
    exact h
  exact (Submodule.finrank_le _).trans_eq
    ((Module.finrank_pi ℚ).trans (Fintype.card_fin 3))

omit [Fintype L] in
theorem line_bound (z : Param L d → ℚ) (hs : Hit s S) :
    rationalRank (vectors s z) S ≤ 2 := by
  obtain ⟨F,e,hf,he,rfl⟩ := hs
  let B := ({center d F,tip d F e false} : Finset (Ground L d))
  have dep : vectors s z (tip d F e true) =
      vectors s z (center d F) + vectors s z (tip d F e false) := by
    funext j
    simp [vectors,coordinate,tip,center,hf,he]
  have le : Submodule.span ℚ (vectors s z '' (line d F e : Set (Ground L d))) ≤
      Submodule.span ℚ (vectors s z '' (B : Set (Ground L d))) := by
    apply Submodule.span_le.mpr
    have hc : vectors s z (center d F) ∈ Submodule.span ℚ (vectors s z '' (B : Set _)) :=
      Submodule.subset_span (Set.mem_image_of_mem _ (by simp [B]))
    have ht : vectors s z (tip d F e false) ∈ Submodule.span ℚ (vectors s z '' (B : Set _)) :=
      Submodule.subset_span (Set.mem_image_of_mem _ (by simp [B]))
    rintro _ ⟨p,hp,rfl⟩
    simp only [mem_coe,line,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact hc
    · exact ht
    rw [dep]
    exact Submodule.add_mem _ hc ht
  have hb : B.card = 2 := by simp [B,center,tip]
  exact (Submodule.finrank_mono le).trans
    (((rationalRank_bound (vectors s z) B).trans (min_le_left _ _)).trans_eq hb)

/-- The displayed rank function agrees on *all* subsets with the
rational rank of one matrix. -/
theorem rational_representation (s : Bool) (d : ℕ) (L : Type) [Fintype L] [DecidableEq L] :
    ∃ v : Ground L d → Fin 3 → ℚ, rationalRank v = rank s := by
  obtain ⟨z,hz⟩ := all_independent s d L
  refine ⟨vectors s z,?_⟩
  funext S
  apply le_antisymm
  · by_cases h : Hit s S
    · rw [rank_of_hit h]
      exact line_bound z h
    rw [rank_of_miss h]
    exact rationalRank_bound _ _
  obtain ⟨B,hB,hi,he⟩ := (rank_axioms s).basis S
  apply le_trans _ (rationalRank_mono _ hB)
  rw [← he,hi,rationalRank,Set.image_eq_range]
  exact ((finrank_span_eq_card (hz B hi)).trans (Fintype.card_coe B)).ge

end DegreeInvariants.Genus
