module

public import DegreeInvariants.BaseChange
public import Mathlib.FieldTheory.Fixed

/-!
# Distinct torus points and the degree of the coordinate algebra
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets.Data
open Algebra Module

variable {K I : Type*} [Field K] [Fintype I] {J : I → Type*}
  [∀ i, Fintype (J i)] (D : Data K J)

/-- All marked coordinates belong to the torus. -/
def Roots := {x : I → K // (∀ i, x i ≠ 0) ∧ D.constantSystem x}

def root (f : D.Torus →ₐ[K] K) : D.Roots := by
  refine ⟨fun i => f (D.coord i),fun i => D.presentation.nz f.toRingHom i,fun i => ?_⟩
  have h := congrArg f (D.presentation.sol i)
  simpa only [over,map_sum,map_mul,map_prod,map_pow,map_zero,AlgHom.commutes,
    Algebra.algebraMap_self,RingHom.id_apply] using h

theorem root_bijective : Function.Bijective D.root := by
  constructor
  · intro f g h
    have same (i : I) : f (D.coord i) = g (D.coord i) := congrFun (congrArg Subtype.val h) i
    refine D.torus_ext same (fun i => ?_)
    apply mul_left_cancel₀ (D.presentation.nz f.toRingHom i)
    change f (D.coord i) * f (D.recip i) = f (D.coord i) * g (D.recip i)
    rw [← map_mul,D.presentation.inv,map_one,same,← map_mul,D.presentation.inv,map_one]
  · rintro ⟨x,nz,sol⟩
    have eq : (D.over (algebraMap K K)).constantSystem x := by
      intro i
      simpa only [over,Algebra.algebraMap_self,RingHom.id_apply] using sol i
    obtain ⟨f,hf,_⟩ := D.torus_hom (y := x) (u := fun i => (x i)⁻¹)
      (fun i => mul_inv_cancel₀ (nz i)) eq
    exact ⟨f,Subtype.ext (funext hf)⟩

private theorem count_split {A : Type*} [CommRing A] [Algebra K A] [Module.Finite K A]
    {L : Type*} (e : A ≃ₐ[K] (L → K)) :
    Nat.card (A →ₐ[K] K) = finrank K A := by
  classical
  let π (i : L) := (Pi.evalAlgHom K (fun _ => K) i).comp e.toAlgHom
  have inj : Function.Injective π := by
    intro i j h
    by_contra ne
    have c := DFunLike.congr_fun h (e.symm (Pi.single i 1))
    simp [π,Ne.symm ne] at c
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
  let : Fintype L := Fintype.ofInjective π inj
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · exact (linearIndependent_toLinearMap K A K).fintype_card_le_finrank.trans_eq
      (Module.finrank_linearMap_self K K A)
  · rw [e.toLinearEquiv.finrank_eq,finrank_pi]
    exact Fintype.card_le_of_injective _ inj

theorem count_roots [CharZero K] [IsAlgClosed K] [∀ i, Nonempty (J i)] (gen : D.generic) :
    Nat.card D.Roots = finrank K D.Torus := by
  have := D.presentation.finiteType
  have := D.presentation.finite gen
  have := D.presentation.etale gen
  let e := Equiv.ofBijective _ D.root_bijective
  exact (Nat.card_congr e.symm).trans
    (count_split (FormallyEtale.equivPiOfIsSepClosed K D.Torus))

end DegreeInvariants.Sheets.Data
