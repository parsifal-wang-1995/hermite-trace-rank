module

public import DegreeInvariants.ScoreQuotient

/-!
# An algebra isomorphism, including scheme length

The certificate gives a surjection from the univariate quotient. Over
an algebraically closed extension every root is attained. Separability
then forces injectivity, without a prior bound on the scheme length.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

theorem dvd_vanishing (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {p q : K[X]} (hp : p ≠ 0) (hs : p.Separable)
    (h : ∀ z : L, aeval z p = 0 → aeval z q = 0) : p ∣ q := by
  by_cases hq : q = 0
  · rw [hq]; exact dvd_zero _
  let f := algebraMap K L
  apply (map_dvd_map' f).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero hp)
  rw [Multiset.le_iff_subset (nodup_roots hs.map)]
  intro z hz
  rw [mem_roots (Polynomial.map_ne_zero hp),IsRoot.def,eval_map] at hz
  rw [mem_roots (Polynomial.map_ne_zero hq),IsRoot.def,eval_map]
  exact h z hz

variable [CharZero K] [CharZero L] {s : Input} {d : Plan} {m : ℕ} [Fact (Nat.Prime m)]

theorem Certified.relations (h : Certified s d m) (hs : s.Valid (s.Quot K))
    (hl : s.Valid L) (q : K[X]) :
    aeval (s.universal K).project q = 0 ↔ poly K d.p ∣ q := by
  constructor
  · intro e
    refine dvd_vanishing L h.regular h.separable ?_
    intro z hz
    rw [val_aeval] at hz
    obtain ⟨P,hP,rfl⟩ := h.surjects hl hz
    rw [← Input.specialize_project K hP,aeval_algHom_apply,e,map_zero]
  rintro ⟨w,rfl⟩
  rw [map_mul,(h.monogenic hs).1,zero_mul]

def Certified.quotient (h : Certified s d m) (hs : s.Valid (s.Quot K))
    (hl : s.Valid L) : AdjoinRoot (poly K d.p) ≃ₐ[K] s.Quot K := by
  let f := AdjoinRoot.liftAlgHom (poly K d.p) (Algebra.ofId K (s.Quot K))
    (s.universal K).project ((aeval_def _ _).symm.trans (h.monogenic hs).1)
  have he (q : K[X]) :
      f (AdjoinRoot.mk _ q) = aeval (s.universal K).project q := rfl
  refine AlgEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr ?_,?_⟩
  · intro x
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [he,AdjoinRoot.mk_eq_zero,h.relations hs hl]
    exact id
  intro x
  obtain ⟨q,hq⟩ := (h.monogenic hs).2 x
  exact ⟨_,(he q).trans hq⟩

theorem Certified.dimension (h : Certified s d m) (hs : s.Valid (s.Quot K))
    (hl : s.Valid L) : Module.finrank K (s.Quot K) = d.p.length - 1 := by
  rw [← (h.quotient hs hl).toLinearEquiv.finrank_eq,(AdjoinRoot.powerBasis h.regular).finrank,
    AdjoinRoot.powerBasis_dim,poly,
    natDegree_map_eq_of_injective (f := Int.castRingHom K) Int.cast_injective,
    (poly_length h.leading).1]

end DegreeInvariants.Eliminant
