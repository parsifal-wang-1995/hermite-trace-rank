module

public import DegreeInvariants.ShapeAlgebra

/-!
# The three parts of a complex root set

Represent each conjugate pair by its member in the upper half-plane.
This gives concrete index types for the real factors of the algebra.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant.Orbits
open Polynomial Finset
open scoped ComplexConjugate

def allRoots (p : ℝ[X]) := (p.map (algebraMap ℝ ℂ)).roots.toFinset
def upper (p : ℝ[X]) := (allRoots p).filter (fun z ↦ 0 < z.im)
def lower (p : ℝ[X]) := (allRoots p).filter (fun z ↦ z.im < 0)
def fixed (p : ℝ[X]) := (allRoots p).filter (fun z ↦ z.im = 0)

variable {p : ℝ[X]}

theorem mem (hp : p ≠ 0) {z : ℂ} : z ∈ allRoots p ↔ aeval z p = 0 := by
  rw [allRoots,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hp),
    IsRoot.def,eval_map,aeval_def]

theorem conjugate {z : ℂ} (h : aeval z p = 0) : aeval (conj z) p = 0 := by
  change aeval (Complex.conjAe z) p = 0
  rw [aeval_algHom_apply,h,map_zero]

theorem real_eval (p : ℝ[X]) (x : ℝ) : aeval (x:ℂ) p = ((p.eval x : ℝ):ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x p

theorem of_fixed {z : ℂ} (hz : z.im = 0) : (z.re:ℂ) = z :=
  Complex.ext rfl hz.symm

theorem real_card (hp : p ≠ 0) : (fixed p).card = p.roots.toFinset.card := by
  symm
  apply card_bij (fun (x : ℝ) _ ↦ (x:ℂ))
  · intro x hx
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot.def] at hx
    rw [fixed,mem_filter,mem hp,real_eval,hx]
    exact ⟨Complex.ofReal_zero,rfl⟩
  · exact fun _ _ _ _ he ↦ Complex.ofReal_injective he
  intro z hz
  rw [fixed,mem_filter,mem hp] at hz
  refine ⟨z.re,?_,of_fixed hz.2⟩
  rw [Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
  apply Complex.ofReal_injective
  rw [← real_eval,of_fixed hz.2,hz.1,Complex.ofReal_zero]

theorem pairs (hp : p ≠ 0) : (upper p).card = (lower p).card := by
  apply card_bij (fun x _ ↦ conj x)
  · intro z hz
    rw [upper,mem_filter,mem hp] at hz
    rw [lower,mem_filter,mem hp,Complex.conj_im]
    exact ⟨conjugate hz.1,neg_neg_of_pos hz.2⟩
  · intro x _ y _ e
    simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) e
  intro z hz
  rw [lower,mem_filter,mem hp] at hz
  refine ⟨conj z,?_,Complex.conj_conj z⟩
  rw [upper,mem_filter,mem hp,Complex.conj_im]
  exact ⟨conjugate hz.1,neg_pos.mpr hz.2⟩

theorem dimension (hp : p ≠ 0) (hs : p.Separable) :
    p.natDegree = p.roots.toFinset.card + 2 * (upper p).card := by
  have h₁ := card_filter_add_card_filter_not (s := allRoots p) (fun z ↦ z.im = 0)
  have h₂ := card_filter_add_card_filter_not
    (s := (allRoots p).filter (fun z ↦ ¬ z.im = 0)) (fun z ↦ 0 < z.im)
  rw [filter_filter,filter_filter] at h₂
  have e₁ : (fun z : ℂ ↦ ¬z.im = 0 ∧ 0 < z.im) = (fun z ↦ 0 < z.im) :=
    funext fun _ ↦ propext ⟨And.right,fun h ↦ ⟨h.ne',h⟩⟩
  have e₂ : (fun z : ℂ ↦ ¬z.im = 0 ∧ ¬0 < z.im) = (fun z ↦ z.im < 0) :=
    funext fun _ ↦ propext ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) h.1,
      fun h ↦ ⟨h.ne,not_lt.mpr h.le⟩⟩
  simp only [e₁,e₂] at h₂
  have h₃ : (allRoots p).card = p.natDegree := by
    rw [allRoots,Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hf := real_card hp
  have hc := pairs hp
  unfold upper lower at hc
  unfold upper
  unfold fixed at hf
  omega

end DegreeInvariants.Eliminant.Orbits
