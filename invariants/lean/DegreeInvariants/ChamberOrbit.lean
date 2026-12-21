module

public import DegreeInvariants.ChamberDegree
public import Mathlib.GroupTheory.Index

/-!
# One conjugation-stable orbit of a finite abelian monodromy group

In torsor coordinates, complex conjugation at s acts by
x ↦ b + τ(s) − x. The half-turn τ need only be additive modulo doubling.
The fixed count is the index of one affine subspace on that subspace
and zero elsewhere. Excess degree is even.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset

variable {D H : Type} [AddCommGroup D] [AddCommGroup H]

def double (D : Type) [AddCommGroup D] : D →+ D := AddMonoidHom.id D + AddMonoidHom.id D
abbrev Parity (D : Type) [AddCommGroup D] := D ⧸ (double D).range
def parity (D : Type) [AddCommGroup D] := QuotientAddGroup.mk' (double D).range

theorem double_apply (x : D) : double D x = x+x := rfl

theorem parity_eq_zero (x : D) : parity D x = 0 ↔ ∃ y, y+y = x := by
  rw [parity,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  rfl

theorem class_count [Finite D] :
    Nat.card (Parity D) = Nat.card (double D).ker := by
  rw [← AddSubgroup.index_eq_card]
  exact AddSubgroup.index_range

theorem fiber_size {M : Type} [AddCommGroup M] (f : D →+ M) (x : D) :
    Nat.card {y // f y = f x} = Nat.card f.ker := by
  let e : {y // f y = f x} ≃ f.ker := {
    toFun := fun y ↦ ⟨y.val-x,by rw [AddMonoidHom.mem_ker,map_sub,y.property,sub_self]⟩
    invFun := fun a ↦ ⟨a.val+x,by
      rw [map_add,AddMonoidHom.mem_ker.mp a.property,zero_add]⟩
    left_inv := fun y ↦ Subtype.ext (sub_add_cancel _ _)
    right_inv := fun a ↦ Subtype.ext (add_sub_cancel_right _ _) }
  exact Nat.card_congr e

structure Orbit (H D : Type) [AddCommGroup H] [AddCommGroup D] where
  b : D
  turn : H → D
  direction : H →+ Parity D
  represents : ∀ s, parity D (turn s) = direction s
  onto : Function.Surjective direction

namespace Orbit
variable (a : Orbit H D)

def action (s : H) (x : D) := a.b + a.turn s - x
def realCount (s : H) := Nat.card {x // a.action s x = x}

variable [Fintype H]

open scoped Classical in
def face := univ.filter (fun s ↦ a.direction s = -parity D a.b)

theorem member (s : H) : s ∈ a.face ↔ a.direction s = -parity D a.b := by
  classical
  simp [face]

theorem solvable (s : H) : s ∈ a.face ↔ ∃ x, a.action s x = x := by
  rw [member,eq_neg_iff_add_eq_zero,add_comm,← a.represents,← map_add,parity_eq_zero]
  apply exists_congr
  intro x
  rw [action,sub_eq_iff_eq_add,eq_comm]

theorem face_size : a.face.card * Nat.card (Parity D) = Fintype.card H := by
  classical
  obtain ⟨x,hx⟩ := a.onto (-parity D a.b)
  have hf : a.face.card = Nat.card a.direction.ker := by
    rw [← fiber_size a.direction x,hx,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  rw [hf,AddSubgroup.card_ker_mul_card_of_surjective a.onto,Nat.card_eq_fintype_card]

theorem flat [Module Bit H] : Flat id a.face := by
  obtain ⟨x,hx⟩ := a.onto (-parity D a.b)
  refine ⟨⟨x,(a.member x).mpr hx⟩,?_⟩
  intro u hu v hv w hw
  refine ⟨u+v+w,(a.member _).mpr ?_,rfl⟩
  rw [map_add,map_add,show a.direction v = a.direction u from
    ((a.member _).mp hv).trans ((a.member _).mp hu).symm,← map_add,twice,map_zero,zero_add]
  exact (a.member _).mp hw

theorem index : cost H a.face = Nat.card (Parity D) := by
  have n := a.face_size
  have hp : 0 < a.face.card := Nat.pos_of_mul_pos_right (n.symm ▸ Fintype.card_pos)
  rw [cost,← n,Nat.mul_div_cancel_left _ hp]

variable [Finite D]

open scoped Classical in
theorem exact_count (s : H) :
    a.realCount s = if s ∈ a.face then cost H a.face else 0 := by
  split
  next hs =>
    obtain ⟨x,hx⟩ := (a.solvable s).mp hs
    rw [a.index,class_count,← fiber_size (double D) x,realCount]
    apply congrArg Nat.card
    apply congrArg Subtype
    funext y
    rw [action,sub_eq_iff_eq_add] at hx
    rw [action,sub_eq_iff_eq_add,hx,double_apply,double_apply]
    exact propext eq_comm
  next hs =>
    have : IsEmpty {x // a.action s x = x} :=
      ⟨fun x ↦ hs ((a.solvable s).mpr ⟨x.val,x.property⟩)⟩
    exact Nat.card_of_isEmpty

theorem cost_le : cost H a.face ≤ Nat.card D := by
  rw [a.index,class_count]
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x ↦ x ∈ (double D).ker))

theorem even_excess : Even (Nat.card D - cost H a.face) := by
  classical
  let : Fintype D := Fintype.ofFinite _
  let T := univ.filter (fun x : D ↦ x ∉ (double D).ker)
  have h₁ : ∑ _x ∈ T, (1 : Bit) = 0 := by
    refine sum_involution (fun x _ ↦ -x) (by intros;decide) ?_ ?_ (by intros; simp)
    · intro x hx _ he
      exact (mem_filter.mp hx).2 (by rw [AddMonoidHom.mem_ker,double_apply,← neg_eq_iff_add_eq_zero]; exact he)
    · intro x hx
      simpa [T] using hx
  have he : T.card = Nat.card D - cost H a.face := by
    rw [a.index,class_count,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm.trans (Fintype.card_subtype_compl _)
  rw [← he,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  simpa [nsmul_eq_mul] using h₁

theorem tight (e : cost H a.face = Nat.card D) (x : D) : x+x = 0 := by
  rw [a.index,class_count] at e
  let k := (double D).ker
  have onto : Function.Surjective (Subtype.val : k → D) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,e⟩).2
  obtain ⟨z,rfl⟩ := onto x
  exact AddMonoidHom.mem_ker.mp z.property

end Orbit
end DegreeInvariants.Chamber
