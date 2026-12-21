module

public import DegreeInvariants.ChamberOrbit

/-!
# Realizing an affine subspace and its exact cost by one finite orbit

Translate the marked set to a subgroup. The quotient is an elementary
abelian group. Take conjugation to be inversion followed by translation.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset

variable {H : Type} [AddCommGroup H] [Module Bit H] {S : Finset H} {x : H}

def Flat.direction (h : Flat id S) (hx : x ∈ S) : AddSubgroup H where
  carrier := {y | x+y ∈ S}
  zero_mem' := by change x+0 ∈ S; simpa
  add_mem' := by
    intro y z hy hz
    obtain ⟨w,hw,he⟩ := h.2 (x+y) hy x hx (x+z) hz
    change x + (y+z) ∈ S
    change x+y+x+(x+z) = w at he
    rwa [show x+(y+z) = w by
      rw [← he]
      have e := twice x
      calc
        x+(y+z) = x+(y+z)+(x+x) := by rw [e,add_zero]
        _ = _ := by abel]
  neg_mem' := by
    intro y hy
    change x + -y ∈ S
    rwa [← eq_neg_of_add_eq_zero_left (twice y)]

variable [Fintype H]

def Flat.orbit (h : Flat id S) (hx : x ∈ S) : Orbit H (H ⧸ h.direction hx) where
  b := QuotientAddGroup.mk' _ x
  turn := QuotientAddGroup.mk' _
  direction := (parity _).comp (QuotientAddGroup.mk' _)
  represents := fun _ ↦ rfl
  onto := (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)

omit [Fintype H] in
theorem Flat.double_zero (h : Flat id S) (hx : x ∈ S) (z : H ⧸ h.direction hx) : z+z = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (h.direction hx) z
  rw [← map_add,twice,map_zero]

theorem Flat.face (h : Flat id S) (hx : x ∈ S) : (h.orbit hx).face = S := by
  classical
  ext a
  rw [Orbit.solvable]
  let f := QuotientAddGroup.mk' (h.direction hx)
  have e : f x + f a = 0 ↔ a ∈ S := by
    rw [← map_add]
    change (↑(x+a) : H ⧸ h.direction hx) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    change x+(x+a) ∈ S ↔ _
    rw [← add_assoc,twice,zero_add]
  constructor
  · rintro ⟨y,hy⟩
    rw [Orbit.action,sub_eq_iff_eq_add,h.double_zero hx y] at hy
    exact e.mp hy
  intro ha
  refine ⟨0,?_⟩
  change f x + f a - 0 = 0
  simpa using e.mpr ha

theorem Flat.cost (h : Flat id S) (hx : x ∈ S) :
    Chamber.cost H S = Nat.card (H ⧸ h.direction hx) := by
  have e := (h.orbit hx).index
  rw [h.face,class_count] at e
  refine e.trans ?_
  have hz : (double (H ⧸ h.direction hx)).ker = ⊤ :=
    top_unique fun y _ ↦ AddMonoidHom.mem_ker.mpr (h.double_zero hx y)
  rw [hz,AddSubgroup.card_top]

theorem Flat.size (h : Flat id S) : S.card * Chamber.cost H S = Fintype.card H := by
  obtain ⟨x,hx⟩ := h.1
  have eq := (h.orbit hx).face_size
  rwa [← (h.orbit hx).index,h.face] at eq

end DegreeInvariants.Chamber
