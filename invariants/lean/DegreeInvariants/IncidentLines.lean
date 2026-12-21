module

public import DegreeInvariants.Toggle
public import Mathlib.Data.Finset.Prod

/-!
# Configurations of incident lines

A vertex indexes one input set. Its incident edges supply pairs of
private points. When the labels are distinct their tips account for
all but one of the allowed points. That one point must be the common
center of all incident lines.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

variable {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L] {d : ℕ}

def incident (i : I) : Finset (Edge I) := univ.filter fun e => i ∈ e.val

@[simp] theorem mem_incident {i : I} {e : Edge I} : e ∈ incident i ↔ i ∈ e.val := by
  simp [incident]

theorem incident_card (i : I) : (incident i).card = Fintype.card I - 1 := by
  have he : (incident i).image Subtype.val =
      (univ.erase i).image (fun j => ({i,j} : Finset I)) := by
    ext S
    constructor
    · intro h
      obtain ⟨e,hmem,rfl⟩ := mem_image.mp h
      obtain ⟨a,b,hn,ha⟩ := edge_pair e
      rw [mem_incident,ha,mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl
      · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩,ha.symm⟩
      exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hn,mem_univ _⟩,(pair_comm _ _).trans ha.symm⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨edge i j (Ne.symm (mem_erase.mp hj).1),?_,rfl⟩
      simp [edge]
  have hi : Set.InjOn (fun j => ({i,j} : Finset I)) (univ.erase i : Finset I) := by
    intro j hj k _ e
    change ({i,j} : Finset I) = {i,k} at e
    have h : j ∈ ({i,k} : Finset I) := by rw [← e]; simp
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left (mem_erase.mp hj).1)
  have eq := congrArg card he
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injOn hi,
    card_erase_of_mem (mem_univ _),card_univ] at eq
  exact eq

theorem incident_exists (h : 2 ≤ Fintype.card I) (i : I) : ∃ e : Edge I, i ∈ e.val := by
  have hn : (incident i).Nonempty := card_pos.mp (by rw [incident_card]; omega)
  obtain ⟨e,he⟩ := hn
  exact ⟨e,mem_incident.mp he⟩

def tips (d : ℕ) (F : Edge I → Finset L) (a : Edge I → L) (i : I) :
    Finset (Ground L d) :=
  ((incident i) ×ˢ (univ : Finset Bool)).image (fun z => tip d (F z.1) (a z.1) z.2)

variable {F : Edge I → Finset L} {a : Edge I → L} {i : I}

theorem mem_tips {p : Ground L d} :
    p ∈ tips d F a i ↔ ∃ e : Edge I, i ∈ e.val ∧ ∃ b, tip d (F e) (a e) b = p := by
  simp [tips,mem_image,Prod.exists]

@[simp] theorem no_center (G : Finset L) : center d G ∉ tips d F a i := by
  simp [mem_tips,center,tip]

theorem tips_card (F : Edge I → Finset L) (ha : Function.Injective a) (i : I) (d : ℕ) :
    (tips d F a i).card = 2*(Fintype.card I - 1) := by
  have hin : Function.Injective (fun z : Edge I × Bool => tip d (F z.1) (a z.1) z.2) := by
    rintro ⟨e,b⟩ ⟨l,c⟩ eq
    simp [tip] at eq
    obtain ⟨_,h,h'⟩ := eq
    rw [ha h,h']
  rw [tips,card_image_of_injective _ hin,card_product,card_univ,Fintype.card_bool,
    incident_card,Nat.mul_comm]

variable [Fintype L] {A : Inputs I L d}

/-- A tuple whose pair intersections are the indicated lines. -/
structure Arrangement (A : Inputs I L d) (F : Edge I → Finset L) (a : Edge I → L) : Prop where
  size : ∀ i, (A i).card = 2*(Fintype.card I-1)+1
  meet : ∀ e, both A e = line d (F e) (a e)
  inj : Function.Injective a

omit [DecidableEq I] in
theorem Arrangement.contains (h : Arrangement A F a) {e : Edge I} (hi : i ∈ e.val) :
    line d (F e) (a e) ⊆ A i := by
  rw [← h.meet]
  exact both_subset _ hi

theorem Arrangement.shape (h : Arrangement A F a) {e : Edge I} (hi : i ∈ e.val) :
    A i = insert (center d (F e)) (tips d F a i) := by
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset
    · exact h.contains hi (by simp)
    intro p hp
    obtain ⟨j,hj,b,rfl⟩ := mem_tips.mp hp
    exact h.contains hj (by simp)
  rw [card_insert_of_notMem (no_center _),tips_card _ h.inj,h.size]

theorem Arrangement.common_incident (h : Arrangement A F a) {e e' : Edge I}
    (hi : i ∈ e.val) (hi' : i ∈ e'.val) : F e = F e' := by
  have hm : center d (F e) ∈ A i := h.contains hi (by simp)
  rw [h.shape hi'] at hm
  have hh := (mem_insert.mp hm).resolve_right (no_center _)
  exact congrArg Prod.fst hh

theorem Arrangement.common (h : Arrangement A F a) (e e' : Edge I) : F e = F e' := by
  obtain ⟨i,hi⟩ := card_pos.mp ((edge_size e).symm ▸ (by decide : 0 < 2))
  obtain ⟨j,hj⟩ := card_pos.mp ((edge_size e').symm ▸ (by decide : 0 < 2))
  by_cases he : i = j
  · subst j
    exact h.common_incident hi hj
  let b := edge i j he
  exact (h.common_incident hi (show i ∈ b.val by simp [b,edge])).trans
    (h.common_incident (show j ∈ b.val by simp [b,edge]) hj)

theorem Arrangement.empty (h : Arrangement A F a) (sur : Function.Surjective a)
    (act : ∀ e, a e ∉ F e) (e : Edge I) : F e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨e',rfl⟩ := sur x
  rw [h.common e e'] at hx
  exact act e' hx

end DegreeInvariants.Genus
