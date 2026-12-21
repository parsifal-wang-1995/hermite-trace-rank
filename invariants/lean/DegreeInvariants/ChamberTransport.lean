module

public import DegreeInvariants.OrbitProfiles

/-!
# Transporting conjugation through half turns

The input is a finite permutation action by commuting loops, with an
involution reversing every loop. Half turns are additive and surjective
modulo twice the loop group. This file handles arbitrary stabilizers.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset AddAction

structure Transport (H G X : Type) [AddCommGroup H] [AddCommGroup G] [AddAction G X] where
  turn : H → G
  add : ∀ s t, ∃ g, turn (s+t) = turn s + turn t + (g+g)
  spans : ∀ g, ∃ s a, g = turn s + (a+a)
  conj : X → X
  inv : Function.Involutive conj
  reverse : ∀ (g : G) (x : X), conj (g +ᵥ x) = -g +ᵥ conj x

namespace Transport
variable {H G X : Type} [AddCommGroup H] [AddCommGroup G] [AddAction G X]
  (p : Transport H G X)

def reflection (s : H) (x : X) := p.turn s +ᵥ p.conj x

theorem reflection_twice (s : H) : Function.Involutive (p.reflection s) := by
  intro x
  rw [reflection,reflection,p.reverse,p.inv x,vadd_neg_vadd]

def turns {D : Type} [AddCommGroup D] (q : G →+ D) : H →+ Parity D := by
  let f := fun s ↦ parity D (q (p.turn s))
  have e (s t : H) : f (s+t) = f s + f t := by
    obtain ⟨g,hg⟩ := p.add s t
    have h := (parity_eq_zero (q g+q g)).mpr ⟨q g,rfl⟩
    unfold f
    rw [hg,map_add,map_add,map_add,map_add (parity D),map_add q g g,h,add_zero]
  exact { toFun := f, map_add' := e, map_zero' := by simpa using (e 0 0).symm }

theorem onto {D : Type} [AddCommGroup D] (q : G →+ D) (hq : Function.Surjective q) :
    Function.Surjective (p.turns q) := by
  intro y
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (double D).range y
  obtain ⟨g,rfl⟩ := hq a
  obtain ⟨s,z,hz⟩ := p.spans g
  refine ⟨s,?_⟩
  change parity D (q (p.turn s)) = parity D (q g)
  have e := (parity_eq_zero (q z + q z)).mpr ⟨q z,rfl⟩
  rw [hz,map_add,map_add,map_add,e,add_zero]

abbrev GroupAt (G : Type) [AddCommGroup G] {X : Type} [AddAction G X] (x : X) :=
  G ⧸ stabilizer G x

def component (x : X) (s₀ : H) : Orbit H (GroupAt G x) :=
  let q := QuotientAddGroup.mk' (stabilizer G x)
  ⟨-q (p.turn s₀),fun s ↦ q (p.turn s),p.turns q,fun _ ↦ rfl,
    p.onto q (QuotientAddGroup.mk'_surjective _)⟩

def sheet (G : Type) [AddCommGroup G] {X : Type} [AddAction G X] (x : X) :
    GroupAt G x ≃ orbit G x := (orbitEquivQuotientStabilizer G x).symm

theorem equivariant {x : X} {s₀ : H} (hx : p.reflection s₀ x = x)
    (s : H) (d : GroupAt G x) :
    (sheet G x ((p.component x s₀).action s d)).val =
      p.reflection s (sheet G x d).val := by
  let q := QuotientAddGroup.mk' (stabilizer G x)
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (stabilizer G x) d
  have hs (a : G) : (sheet G x (q a)).val = a +ᵥ x :=
    orbitEquivQuotientStabilizer_symm_apply G x a
  have hc : p.conj x = -p.turn s₀ +ᵥ x := (neg_vadd_eq_iff.mpr hx.symm).symm
  change (sheet G x (-q (p.turn s₀) + q (p.turn s) - q g)).val =
      p.turn s +ᵥ p.conj (sheet G x (q g)).val
  rw [← map_neg,← map_add,← map_sub,hs,hs,p.reverse,hc,← add_vadd,← add_vadd]
  congr 1
  abel

variable [Fintype X] [DecidableEq X]

open scoped Classical in
def part (G : Type) [AddCommGroup G] {X : Type} [Fintype X] [AddAction G X] (x : X) :=
  (orbit G x).toFinset

omit [DecidableEq X] in
theorem part_iff (x y : X) : y ∈ part G x ↔ ∃ g : G, g +ᵥ x = y := by
  classical
  rw [part,Set.mem_toFinset,mem_orbit_iff]

omit [DecidableEq X] in
theorem sheets (x : X) : (part G x).card = Nat.card (GroupAt G x) := by
  classical
  rw [Nat.card_congr (sheet G x),part,Set.toFinset_card,Nat.card_eq_fintype_card]

def count (U : Finset X) (s : H) := (U.filter fun x ↦ p.reflection s x = x).card

theorem count_part {x : X} {s₀ : H} (hx : p.reflection s₀ x = x) :
    p.count (part G x) = (p.component x s₀).realCount := by
  classical
  funext s
  let e := (sheet G x).subtypeEquiv (p := fun d ↦ (p.component x s₀).action s d = d)
    (q := fun y ↦ p.reflection s y.val = y.val) (fun d ↦ by
       rw [← p.equivariant hx,Subtype.val_inj,Equiv.apply_eq_iff_eq])
  rw [Orbit.realCount,Nat.card_congr e, Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold count
  apply card_bij (s := (part G x).filter fun y ↦ p.reflection s y = y) (fun y hy ↦ (⟨y,by
    exact mem_orbit_iff.mpr ((part_iff (G := G) x y).mp (mem_filter.mp hy).1)⟩ : orbit G x))
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ he ↦ congrArg Subtype.val he
  · intro y hy
    exact ⟨y.val,mem_filter.mpr ⟨(part_iff (G := G) _ _).mpr (mem_orbit_iff.mp y.property),
       (mem_filter.mp hy).2⟩,Subtype.ext rfl⟩

end Transport
end DegreeInvariants.Chamber
