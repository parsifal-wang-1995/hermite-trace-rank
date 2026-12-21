module

public import DegreeInvariants.ProductCharacters
public import DegreeInvariants.TraceInertia
public import Mathlib.RingTheory.Artinian.Module

/-!
# Real characters, complex characters and the rank of multiplication

There is no polynomial presentation in the statements. They apply to
any finite-dimensional reduced commutative algebra over ℝ.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RealBlocks
open Module

variable (J L : Type)

def realFactor (j : J) : Σ i, Factor J L i →ₐ[ℝ] ℝ :=
  ⟨Sum.inl j,AlgHom.id ℝ ℝ⟩

theorem real_bijective : Function.Bijective (realFactor J L) := by
  constructor
  · intro i j he
    exact Sum.inl.inj (congrArg Sigma.fst he)
  rintro ⟨j|l,f⟩
  · change ℝ →ₐ[ℝ] ℝ at f
    have e : f = AlgHom.id ℝ ℝ := AlgHom.ext fun x ↦ f.commutes x
    subst f
    exact ⟨j,rfl⟩
  change ℂ →ₐ[ℝ] ℝ at f
  have h := congrArg f Complex.I_mul_I
  rw [map_mul,map_neg,map_one] at h
  have := mul_self_nonneg (f Complex.I)
  linarith

variable [Fintype J] [Fintype L]

def realCharacters : J ≃ (Blocks J L →ₐ[ℝ] ℝ) :=
  (Equiv.ofBijective _ (real_bijective J L)).trans
    (Characters.equiv.trans ((group J L).arrowCongr AlgEquiv.refl))

theorem complexCharacters :
    Nat.card (Blocks J L →ₐ[ℝ] ℂ) = finrank ℝ (Blocks J L) := by
  rw [← Nat.card_congr ((group J L).arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ)),
    ← (group J L).toLinearEquiv.finrank_eq]
  exact Characters.count

variable (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [IsReduced A]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
theorem decomposition :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V), Nonempty (A ≃ₐ[ℝ] Blocks U V) := by
  classical
  have : IsArtinianRing A := .of_finite ℝ A
  let E := fun i : MaximalSpectrum A ↦ A ⧸ i.asIdeal
  let P := fun i ↦ Nonempty (E i ≃ₐ[ℝ] ℝ)
  let U := {i // P i}
  let V := {i // ¬P i}
  let u := Equiv.sumCompl P
  have fin : Finite (MaximalSpectrum A) := inferInstance
  let : Fintype U := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  have split (i : U ⊕ V) : Nonempty (E (u i) ≃ₐ[ℝ] Factor U V i) := by
    cases i with
    | inl j => exact j.property
    | inr l =>
      have : FiniteDimensional ℝ (E l.val) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ l.val.asIdeal).toLinearMap
          (Ideal.Quotient.mkₐ_surjective ℝ l.val.asIdeal)
      exact (Real.nonempty_algEquiv_or (E l.val)).resolve_left l.property
  refine ⟨U,V,inferInstance,inferInstance,⟨?_⟩⟩
  exact ((IsArtinianRing.equivPi A).restrictScalars ℝ).trans
    ((AlgEquiv.piCongrLeft ℝ E u).symm.trans
      ((AlgEquiv.piCongrRight fun i ↦ (split i).some).trans (group U V)))

theorem invariants :
    Nat.card (A →ₐ[ℝ] ℂ) = finrank ℝ A ∧
    signature A = (Nat.card (A →ₐ[ℝ] ℝ) : ℤ) ∧
    ExactRank ℝ A (sigPos (hermite A) + 2 * sigNeg (hermite A)) := by
  obtain ⟨U,V,_,_,⟨e⟩⟩ := decomposition A
  obtain ⟨hp,hn⟩ := inertia e
  refine ⟨?_,?_,?_⟩
  · rw [Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ)),
      e.toLinearEquiv.finrank_eq,complexCharacters]
  · rw [Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)),
      ← Nat.card_congr (realCharacters U V),Nat.card_eq_fintype_card,signature,hp,hn]
    omega
  rw [hp,hn,show Fintype.card U + Fintype.card V + 2 * Fintype.card V =
    Fintype.card U + 3 * Fintype.card V by omega]
  exact (rank U V).transport e.symm

theorem recover {r : ℕ} (h : ExactRank ℝ A r) :
    signature A = 3*(finrank ℝ A:ℤ) - 2*r ∧
    Nat.card (A →ₐ[ℝ] ℝ) + 2*r = 3 * Nat.card (A →ₐ[ℝ] ℂ) := by
  obtain ⟨hc,hr,_⟩ := invariants A
  obtain ⟨U,V,_,_,⟨e⟩⟩ := decomposition A
  have hd := e.toLinearEquiv.finrank_eq.trans (dimension U V)
  obtain ⟨hp,hn⟩ := inertia e
  have hk := (rank U V).transport e.symm
  have he := le_antisymm (h.2 _ hk.1) (hk.2 _ h.1)
  unfold signature at *
  omega

end DegreeInvariants.RealBlocks
