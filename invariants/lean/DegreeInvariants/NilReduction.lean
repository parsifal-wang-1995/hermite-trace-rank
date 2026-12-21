module

public import DegreeInvariants.RealCharacters
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Removing nilpotents without losing the trace weights

Descend the original trace as a linear functional. It need not equal the
regular trace of the quotient. Its value on a nonzero idempotent is the
positive integer dimension of the corresponding direct summand.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open Module

abbrev Red (A : Type) [CommRing A] := A ⧸ nilradical A

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem red_reduced (A : Type) [CommRing A] : IsReduced (Red A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (0 : Ideal A))

def quotient (K A : Type) [Field K] [CommRing A] [Algebra K A] : A →ₐ[K] Red A :=
  Ideal.Quotient.mkₐ K (nilradical A)

structure NilMap (π : A →ₐ[K] B) : Prop where
  onto : Function.Surjective π
  nil : ∀ x, π x = 0 → IsNilpotent x

theorem reduction (K A : Type) [Field K] [CommRing A] [Algebra K A] : NilMap (quotient K A) where
  onto := Ideal.Quotient.mkₐ_surjective K (nilradical A)
  nil _ h := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

variable {π : A →ₐ[K] B}

def NilMap.sectionMap (h : NilMap π) : B →ₗ[K] A :=
  (π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.onto)).choose

theorem NilMap.right (h : NilMap π) (x : B) : π (h.sectionMap x) = x :=
  DFunLike.congr_fun
    (π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.onto)).choose_spec x

def NilMap.weight (h : NilMap π) : Dual K B := (Algebra.trace K A).comp h.sectionMap

theorem NilMap.eval (h : NilMap π) (x : A) : h.weight (π x) = Algebra.trace K A x := by
  have hn := h.nil (h.sectionMap (π x)-x) (by rw [map_sub,h.right,sub_self])
  have ht : Algebra.trace K A (h.sectionMap (π x)-x) = 0 :=
    (Algebra.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [map_sub,sub_eq_zero] at ht
  exact ht

theorem NilMap.block [FiniteDimensional K A] (h : NilMap π) {e : B}
    (he : IsIdempotentElem e) (hn : e ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ h.weight e = (n:K) := by
  obtain ⟨x,hx,ex⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π.toRingHom
    (fun y hy ↦ h.nil y hy) e (h.onto e) he
  change π x = e at ex
  have hne : x ≠ 0 := by intro hz; exact hn (ex.symm.trans (by rw [hz,map_zero]))
  let f := Algebra.lmul K A x
  have hi : IsIdempotentElem f := by
    change Algebra.lmul K A x * Algebra.lmul K A x = Algebra.lmul K A x
    rw [← map_mul,hx.eq]
  have hnon : Nontrivial (LinearMap.range f) := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro bad
    have hf := LinearMap.range_eq_bot.mp bad
    have e' := DFunLike.congr_fun hf 1
    change x * 1 = 0 at e'
    exact hne (by simpa using e')
  refine ⟨finrank K (LinearMap.range f),Module.finrank_pos,?_⟩
  rw [← ex,h.eval,Algebra.trace_apply]
  exact (LinearMap.IsIdempotentElem.isProj_range f hi).trace

theorem NilMap.faithful [CharZero K] [FiniteDimensional K A] (h : NilMap π) {e : B}
    (he : IsIdempotentElem e) (hn : e ≠ 0) : h.weight e ≠ 0 := by
  obtain ⟨_,hn,he⟩ := h.block he hn
  exact he.symm ▸ Nat.cast_ne_zero.mpr hn.ne'

theorem NilMap.positive {A B : Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    [FiniteDimensional ℝ A] {π : A →ₐ[ℝ] B} (h : NilMap π) {e : B}
    (he : IsIdempotentElem e) (hn : e ≠ 0) : 0 < h.weight e := by
  obtain ⟨_,hn,he⟩ := h.block he hn
  rw [he]
  exact Nat.cast_pos.mpr hn

def characters (K A L : Type) [Field K] [CommRing A] [Algebra K A] [Field L] [Algebra K L] :
    (Red A →ₐ[K] L) ≃ (A →ₐ[K] L) := by
  refine Equiv.ofBijective (fun f ↦ f.comp (quotient K A)) ⟨?_,?_⟩
  · intro f g he
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := (reduction K A).onto z
    exact DFunLike.congr_fun he x
  intro f
  have vanish (x : A) (hx : x ∈ nilradical A) : f x = 0 :=
    ((mem_nilradical.mp hx).map f).eq_zero
  exact ⟨Ideal.Quotient.liftₐ _ f vanish,rfl⟩

end DegreeInvariants.Cubic
