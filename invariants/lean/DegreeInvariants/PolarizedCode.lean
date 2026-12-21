module

public import DegreeInvariants.PairLoss
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A self-dual code recovers all projections from the middle

Mod out by the conductor. Over a power-series field, a Gorenstein
evaluation order gives a subspace equal to its perpendicular, for
a perfect blockwise pairing. The lengths of projected orders are the
codimensions after adjoining the omitted coordinate blocks.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Conductor
open Finset Module Submodule

variable {E K V : Type*} [Fintype E] [DecidableEq E]
  [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def projectedLoss (C : Submodule K V) (U : Finset E → Submodule K V) (S : Finset E) :=
    (finrank K V : ℤ) - finrank K (C ⊔ U Sᶜ : Submodule K V)

structure Polarized (C : Submodule K V) (U : Finset E → Submodule K V)
    (b : E → ℤ) (p : Module.Dual K V ≃ₗ[K] V) : Prop where
  empty : U ∅ = ⊥
  full : U univ = ⊤
  dims : ∀ S, (finrank K (U S) : ℤ) = ∑ i ∈ S, b i
  dualCode : C.dualAnnihilator.map p.toLinearMap = C
  dualBlock : ∀ S, (U S).dualAnnihilator.map p.toLinearMap = U Sᶜ

variable {C : Submodule K V} {U : Finset E → Submodule K V} {b : E → ℤ}
  {p : Module.Dual K V ≃ₗ[K] V}

theorem Polarized.reciprocity (h : Polarized C U b p) :
    Reciprocal (projectedLoss C U) b := by
  constructor
  · rw [projectedLoss,show (∅ : Finset E)ᶜ = univ by ext; simp,h.full,sup_top_eq,
      finrank_top,sub_self]
  intro S
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (C ⊔ U Sᶜ : Submodule K V)
  have he : (C ⊔ U Sᶜ : Submodule K V).dualAnnihilator.map p.toLinearMap = C ⊓ U S := by
    rw [dualAnnihilator_sup_eq,Submodule.map_inf _ p.injective,h.dualCode,h.dualBlock,
      compl_compl]
  rw [← p.finrank_map_eq ((C ⊔ U Sᶜ : Submodule K V).dualAnnihilator),he] at h1
  have h2 := finrank_sup_add_finrank_inf_eq C (U S)
  rw [projectedLoss,projectedLoss,projectedLoss,compl_univ,h.empty,sup_bot_eq,compl_compl,
    ← h.dims]
  omega

end DegreeInvariants.Conductor
