module

public import DegreeInvariants.RealDirections

/-!
# Hermite inertia with nilpotents

An injection of a positive subspace gives the lower bound on the positive
index. A projection with nonpositive kernel gives the upper bound. Apply
the same argument to the negative form. The dimensions and weights of
nilpotent pieces do not have to be computed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open RealBlocks Module QuadraticMap

theorem index {A V : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ A)
    (p : A →ₗ[ℝ] V) (i : V →ₗ[ℝ] A)
    (hu : ∀ x, p x = 0 → Q x ≤ 0) (hl : ∀ y, y ≠ 0 → 0 < Q (i y)) :
    sigPos Q = finrank ℝ V := by
  apply le_antisymm
  · have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos
      (Q := Q) (V := LinearMap.ker p) (fun x hx ↦ hu x hx)
    have e := p.finrank_range_add_finrank_ker
    have b := (LinearMap.range p).finrank_le
    omega
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    by_contra ne
    have e := hl y ne
    simp [hy] at e
  rw [← LinearMap.finrank_range_of_inj hi]
  apply le_sigPos_of_posDef
  rintro ⟨x,⟨y,rfl⟩⟩ ne
  apply hl y
  intro ey
  apply ne
  apply Subtype.ext
  exact (congrArg i ey).trans (map_zero i)

variable {A J L : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype J] [Fintype L] {π : A →ₐ[ℝ] Blocks J L}

omit [FiniteDimensional ℝ A] [Fintype J] [Fintype L] in
theorem NilMap.formula (h : NilMap π) (x : A) :
    hermite A x = h.weight (π x * π x) := by
  rw [hermite_apply,← map_mul,h.eval]

theorem NilMap.inertia (h : NilMap π) :
    sigPos (hermite A) = Fintype.card J + Fintype.card L ∧
    sigNeg (hermite A) = Fintype.card L := by
  constructor
  · rw [← Fintype.card_sum,← finrank_pi ℝ]
    apply index _ ((rePart J L).comp π.toLinearMap) (h.sectionMap.comp (putReal J L))
    · intro x hx
      change rePart J L (π x) = 0 at hx
      rw [h.formula,← is_imag hx]
      by_cases he : imPart J L (π x) = 0
      · simp [he]
      exact (h.imag_neg he).le
    intro y hy
    rw [LinearMap.comp_apply,h.formula,h.right]
    exact h.real_pos hy
  rw [← sigPos_neg,← finrank_pi ℝ]
  apply index _ ((imPart J L).comp π.toLinearMap) (h.sectionMap.comp (putImag J L))
  · intro x hx
    change imPart J L (π x) = 0 at hx
    rw [neg_apply,h.formula,← is_real hx,neg_nonpos]
    by_cases he : rePart J L (π x) = 0
    · simp [he]
    exact (h.real_pos he).le
  intro y hy
  rw [LinearMap.comp_apply,neg_apply,h.formula,h.right,neg_pos]
  exact h.imag_neg hy

theorem real_identity (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] :
    signature A = (Nat.card (A →ₐ[ℝ] ℝ):ℤ) ∧
    Exact ℝ A (sigPos (hermite A) + 2 * sigNeg (hermite A)) ∧
    Nat.card (A →ₐ[ℝ] ℂ) = sigPos (hermite A) + sigNeg (hermite A) := by
  have : IsReduced (Red A) := red_reduced _
  have : FiniteDimensional ℝ (Red A) :=
    Module.Finite.of_surjective (quotient ℝ A).toLinearMap (reduction ℝ A).onto
  obtain ⟨U,V,_,_,⟨e⟩⟩ := RealBlocks.decomposition (Red A)
  let f := e.toAlgHom.comp (quotient ℝ A)
  have h : NilMap f := by
    refine ⟨e.surjective.comp (reduction ℝ A).onto,?_⟩
    intro x hx
    exact (reduction ℝ A).nil x (e.injective (hx.trans (map_zero e).symm))
  obtain ⟨hp,hn⟩ := h.inertia
  refine ⟨?_,?_,?_⟩
  · rw [signature,hp,hn,← Nat.card_congr (characters ℝ A ℝ),
      Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)),
      ← Nat.card_congr (realCharacters U V),Nat.card_eq_fintype_card]
    omega
  · rw [h.comparison,hp,hn,show Fintype.card U + Fintype.card V + 2 * Fintype.card V =
        Fintype.card U + 3 * Fintype.card V by omega]
    exact rank U V
  rw [← Nat.card_congr (characters ℝ A ℂ),
    Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ)),
    complexCharacters,dimension,hp,hn]
  omega

end DegreeInvariants.Cubic
