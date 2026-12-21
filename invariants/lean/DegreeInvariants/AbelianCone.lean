module

public import DegreeInvariants.MixedCone
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness

/-!
# Abelian and mixed-linear entropy cones on eight coordinates

For a finite abelian group with a uniform input the entropy in bits
of joint coset observations is log₂ |G| minus log₂ |⋂ Hᵢ|. For
a finite field take the subgroups to be vector subspaces. We prove
the closed-cone inclusion from these definitions and transport
the field inequality using annihilators.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.MixedLinear

def entropy {V : Type*} [AddCommGroup V] (H : Label → AddSubgroup V) : Table :=
  fun S ↦ (Real.log (Nat.card V) - Real.log (Nat.card ↥(S.inf H))) / Real.log 2

def abelianTables : Set Table :=
  {f | ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (H : Label → AddSubgroup V),
    f = entropy H}

def linearTables : Set Table :=
  {f | ∃ (K V : Type) (_ : Field K) (_ : Finite K)
    (_ : AddCommGroup V) (_ : Module K V) (_ : Finite V) (H : Label → Submodule K V),
    f = entropy (fun i ↦ (H i).toAddSubgroup)}

def mixedLinearCone := cone linearTables
def abelianCone := cone abelianTables

theorem contained : mixedLinearCone ⊆ abelianCone := by
  apply cone_mono
  rintro f ⟨K,V,_,_,_,_,_,H,rfl⟩
  exact ⟨V,inferInstance,inferInstance,fun i ↦ (H i).toAddSubgroup,rfl⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem inf_space (H : Label → Submodule K V) (S : Finset Label) :
    S.inf (fun i ↦ (H i).toAddSubgroup) = (S.inf H).toAddSubgroup := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty,Finset.inf_empty]; rfl
  | @insert i S _ ih => rw [Finset.inf_insert,Finset.inf_insert,ih]; rfl

theorem dual_inf (H : Label → Submodule K V) (S : Finset Label) :
    (S.inf H).dualAnnihilator = S.sup (fun i ↦ (H i).dualAnnihilator) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty,Finset.sup_empty,Submodule.dualAnnihilator_top]
  | @insert i S _ ih =>
    rw [Finset.inf_insert,Finset.sup_insert,Subspace.dualAnnihilator_inf_eq,ih]

variable [Finite K] [Finite V]

omit [Finite K] in
theorem entropy_as_rank (H : Label → Submodule K V) :
    entropy (fun i ↦ (H i).toAddSubgroup) = (Real.log (Nat.card K) / Real.log 2) •
      (fun S : Finset Label ↦ dimension (S.sup (fun i ↦ (H i).dualAnnihilator))) := by
  let _ := Module.Finite.of_finite (R := K) (M := V)
  funext S
  simp only [entropy,inf_space,Pi.smul_apply,smul_eq_mul,dimension]
  change (Real.log (Nat.card V) - Real.log (Nat.card ↥(S.inf H))) / Real.log 2 = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥(S.inf H)),Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,← Subspace.finrank_add_finrank_dualAnnihilator_eq (S.inf H),
    Nat.cast_add,dual_inf H S]
  ring

theorem linear_bound (H : Label → Submodule K V) :
    test (entropy (fun i ↦ (H i).toAddSubgroup)) ≤ 0 := by
  let _ := Module.Finite.of_finite (R := K) (M := V)
  rw [entropy_as_rank,test_scale]
  have hq : (1:ℝ) ≤ Nat.card K := by exact_mod_cast (Nat.card_pos (α := K))
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (Real.log_nonneg hq) (Real.log_nonneg (by norm_num))) (rank_bound _)

theorem all_mixtures {f : Table} (hf : f ∈ mixedLinearCone) : test f ≤ 0 := by
  refine cone_bound ?_ hf
  rintro _ ⟨K,V,_,_,_,_,_,H,rfl⟩
  exact linear_bound H

end DegreeInvariants.MixedLinear
