module

public import DegreeInvariants.FoldedSigns

/-!
# Reconstructing all the sign vectors

Choose an anchor and match its neighbors to the coordinates. Single
coordinate distances determine every unbalanced point. In even dimension
the two-coordinate tests determine each balanced point up to reversal.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I] {f g : E → Finset I}

/-- A map of signs in which an independent reversal is allowed at each point. -/
def Aligned (f g : E → Finset I) (π : Equiv.Perm I) :=
  ∀ x, (f x).map π.toEmbedding = g x ∨ (f x).map π.toEmbedding = (g x)ᶜ

theorem isometry (hn : 5 ≤ Fintype.card I) (hf : Complete f)
    (he : ∀ x y, gap (f x) (f y) = gap (g x) (g y)) (o : E) :
    ∃ π : Equiv.Perm I, Aligned (center f o) (center g o) π := by
  have equal (x) : (center f o x).card = (center g o x).card := by
    rw [centered_size,centered_size,he]
  have metric (x y) :
      gap (center f o x) (center f o y) = gap (center g o x) (center g o y) := by
    rw [centered_gap,centered_gap,he]
  choose s hs using fun i : I ↦ hf.find o {i} (by simp; omega)
  have one (i : I) : (center g o (s i)).card = 1 := by
    rw [← equal,hs,card_singleton]
  choose w hw using fun i ↦ card_eq_one.mp (one i)
  have inj : Function.Injective w := by
    intro i j hij
    by_contra ne
    have h := metric (s i) (s j)
    rw [hs,hs,hw,hw,hij] at h
    have eq : ({i} : Finset I) ∆ {j} = {i,j} := by
      ext k
      simp only [mem_insert,mem_singleton,mem_symmDiff]
      grind
    rw [gap,gap,eq,card_pair ne,symmDiff_self,fold,fold] at h
    simp at h
    omega
  let π : Equiv.Perm I := Equiv.ofBijective w ⟨inj,Finite.surjective_of_injective inj⟩
  have coordinate (i : I) : center g o (s i) = {π i} := hw i
  have small (x) (h : 2*(center f o x).card < Fintype.card I) (i) :
      i ∈ center f o x ↔ π i ∈ center g o x := by
    have e := metric x (s i)
    rw [hs,coordinate] at e
    have h' := equal x
    rw [← closer h,← closer (show 2*(center g o x).card < _ by omega),e,h']
  refine ⟨π,fun x ↦ ?_⟩
  have h := centered_bound f o x
  rcases h.eq_or_lt with eq|lt
  · have pair (i j : I) (hij : i ≠ j) :
        (i ∈ center f o x ↔ j ∈ center f o x) ↔
          (π i ∈ center g o x ↔ π j ∈ center g o x) := by
      obtain ⟨y,hy⟩ := hf.find o {i,j} (by rw [card_pair hij]; omega)
      have e : center g o y = {π i,π j} := by
        ext k
        obtain ⟨l,rfl⟩ := π.surjective k
        rw [← small y (by rw [hy,card_pair hij]; omega),hy]
        simp
      have he' := metric x y
      rw [hy,e] at he'
      have eq' : 2*(center g o x).card = Fintype.card I := by rw [← equal,eq]
      rw [← closer_pair eq hij,← closer_pair eq' (π.injective.ne hij),he',equal]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have agree (j) : (i ∈ center f o x ↔ j ∈ center f o x) ↔
        (π i ∈ center g o x ↔ π j ∈ center g o x) := by
      by_cases h : i = j
      · rw [h]; simp
      exact pair i j h
    by_cases t : i ∈ center f o x ↔ π i ∈ center g o x
    · left
      ext k
      obtain ⟨j,rfl⟩ := π.surjective k
      rw [mem_map_equiv,Equiv.symm_apply_apply]
      have := agree j
      tauto
    right
    ext k
    obtain ⟨j,rfl⟩ := π.surjective k
    rw [mem_map_equiv,Equiv.symm_apply_apply,mem_compl]
    have := agree j
    tauto
  left
  ext k
  obtain ⟨i,rfl⟩ := π.surjective k
  rw [mem_map_equiv,Equiv.symm_apply_apply]
  exact small x lt i

end DegreeInvariants.Collision
