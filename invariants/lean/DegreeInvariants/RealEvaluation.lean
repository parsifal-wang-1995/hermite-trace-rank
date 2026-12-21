module

public import DegreeInvariants.RealOrbits
public import DegreeInvariants.RealBlocks

/-!
# The real algebra of a squarefree eliminant

Evaluation on the real roots and one representative of each nonreal
pair is injective by divisibility. The dimension count proves that
these evaluations realize the entire product as an algebra.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant.Orbits
open Polynomial Finset RealBlocks
open scoped ComplexConjugate

variable {p : ℝ[X]}

abbrev Product (p : ℝ[X]) := Blocks ↥p.roots.toFinset ↥(upper p)

def atReal (hp : p ≠ 0) (i : ↥p.roots.toFinset) : AdjoinRoot p →ₐ[ℝ] ℝ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℝ) i.val (by
    have h := (mem_roots hp).mp (Multiset.mem_toFinset.mp i.property)
    change eval₂ (RingHom.id ℝ) i.val p = 0
    simpa [IsRoot.def] using h)

def atUpper (hp : p ≠ 0) (i : ↥(upper p)) : AdjoinRoot p →ₐ[ℝ] ℂ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℂ) i.val
    ((mem hp).mp (mem_filter.mp i.property).1)

def evaluate (hp : p ≠ 0) : AdjoinRoot p →ₐ[ℝ] Product p :=
  (AlgHom.pi (atReal hp)).prod (AlgHom.pi (atUpper hp))

theorem vanish (hp : p ≠ 0) {q : ℝ[X]} (e : evaluate hp (AdjoinRoot.mk p q) = 0)
    (z : ℂ) (hz : aeval z p = 0) : aeval z q = 0 := by
  have up (x : ℂ) (hx : aeval x p = 0) (hi : 0 < x.im) : aeval x q = 0 := by
    let i : ↥(upper p) := ⟨x,mem_filter.mpr ⟨(mem hp).mpr hx,hi⟩⟩
    exact congrArg (fun a : Product p ↦ a.2 i) e
  rcases lt_trichotomy 0 z.im with hi|hi|hi
  · exact up z hz hi
  · have he := of_fixed hi.symm
    rw [← he,real_eval] at hz ⊢
    have ht := Complex.ofReal_injective (hz.trans Complex.ofReal_zero.symm)
    let i : ↥p.roots.toFinset :=
      ⟨z.re, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ht)⟩
    have h : eval₂ (RingHom.id ℝ) z.re q = 0 := congrArg (fun a : Product p ↦ a.1 i) e
    simpa using congrArg Complex.ofReal h
  have h := conjugate (up (conj z) (conjugate hz) (by rw [Complex.conj_im]; exact neg_pos.mpr hi))
  rwa [Complex.conj_conj] at h

theorem injective (hp : p ≠ 0) (hs : p.Separable) :
    Function.Injective (evaluate hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  intro he
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_vanishing ℂ hp hs (vanish hp he))

def split (hp : p ≠ 0) (hs : p.Separable) : AdjoinRoot p ≃ₐ[ℝ] Product p := by
  have : FiniteDimensional ℝ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  have hd : Module.finrank ℝ (AdjoinRoot p) = Module.finrank ℝ (Product p) := by
    rw [(AdjoinRoot.powerBasis hp).finrank,AdjoinRoot.powerBasis_dim,RealBlocks.dimension,
      Fintype.card_coe,Fintype.card_coe]
    exact dimension hp hs
  exact AlgEquiv.ofBijective _ ⟨injective hp hs,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (evaluate hp).toLinearMap)).mp (injective hp hs)⟩

theorem rank (hp : p ≠ 0) (hs : p.Separable) :
    ExactRank ℝ (AdjoinRoot p) (p.roots.toFinset.card + 3 * (upper p).card) := by
  have t := (RealBlocks.rank _ _).transport (split hp hs).symm
  rwa [Fintype.card_coe,Fintype.card_coe] at t

end DegreeInvariants.Eliminant.Orbits
