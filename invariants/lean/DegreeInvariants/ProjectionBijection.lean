module

public import DegreeInvariants.ReciprocalSystems
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From exact elimination identities to counts of the original system

The map X ↦ X.x 0 * X.v is bijective onto the set of roots of the
eliminant over every characteristic-zero field. Count distinct complex
and real solutions by separability and by Sturm's theorem, respectively.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Polynomial Mathlib.Tactic.RealRootCount

def Input.Solutions (s : Input) (K : Type*) [Field K] := {X : Raw K // s.raw X}

structure Certified (s : Input) (d : Plan) (m : ℕ) : Prop where
  forward : ∃ v : Forward, v.test s d
  backward : ∃ w : Backward, w.test m s d
  simple : ∃ u : Exclusion, u.test m d.p (coeffDerivative d.p)

variable {K : Type*} [Field K] [CharZero K] {s : Input} {d : Plan}
  {m : ℕ} [Fact (Nat.Prime m)]

theorem Certified.leading (h : Certified s d m) : coeffLead d.p ≠ 0 := by
  obtain ⟨w,hw⟩ := h.simple
  have hn := (Exclusion.modular hw).1
  intro e
  rw [e,Int.cast_zero] at hn
  exact hn rfl

theorem Certified.regular (h : Certified s d m) : poly K d.p ≠ 0 := by
  rw [poly,Polynomial.map_ne_zero_iff (f := Int.castRingHom K) Int.cast_injective,
    ← leadingCoeff_ne_zero,(poly_length h.leading).2]
  exact h.leading

theorem Certified.separable (h : Certified s d m) : (poly K d.p).Separable := by
  obtain ⟨w,hw⟩ := h.simple
  rw [Polynomial.Separable,← poly_deriv]
  exact Exclusion.coprime hw

omit [Fact (Nat.Prime m)] in
theorem Certified.projects (h : Certified s d m) (hs : s.Valid K) {X : Raw K} (hx : s.raw X) :
    val X.project d.p = 0 ∧ X.other * val X.project d.den = val X.project d.num := by
  obtain ⟨v,hv⟩ := h.forward
  obtain ⟨_,_,hf⟩ := hx.normalize hs
  exact Forward.force hv hf

theorem Certified.separates (h : Certified s d m) (hs : s.Valid K)
    {X Y : Raw K} (hx : s.raw X) (hy : s.raw Y) (he : X.project = Y.project) : X = Y := by
  obtain ⟨w,hw⟩ := h.backward
  obtain ⟨hz,hr⟩ := h.projects hs hx
  obtain ⟨_,hr'⟩ := h.projects hs hy
  obtain ⟨_,_,hf⟩ := hx.normalize hs
  obtain ⟨_,_,hf'⟩ := hy.normalize hs
  rw [← he] at hr' hf'
  obtain ⟨h₁,h₂⟩ := Backward.unique hw hz hr hf hr' hf'
  calc
    X = s.recover X.project X.other X.size := (hx.reconstruct hs).symm
    _ = s.recover Y.project Y.other Y.size := by rw [he,h₁,h₂]
    _ = Y := hy.reconstruct hs

theorem Certified.surjects (h : Certified s d m) (hs : s.Valid K) {z : K} (hz : val z d.p = 0) :
    ∃ X : Raw K, s.raw X ∧ X.project = z := by
  obtain ⟨w,hw⟩ := h.backward
  obtain ⟨r,t,_,_,ht,hf⟩ := Backward.lift hw hz
  exact ⟨_,hf.solution hs ht,Input.project_recover hs ht⟩

def Certified.equiv [DecidableEq K] (h : Certified s d m) (hs : s.Valid K) :
    s.Solutions K ≃ ↥(poly K d.p).roots.toFinset := by
  have iff_root (x : K) : x ∈ (poly K d.p).roots.toFinset ↔ val x d.p = 0 := by
    rw [Multiset.mem_toFinset,mem_roots h.regular]
    rfl
  refine Equiv.ofBijective
    (fun X ↦ ⟨X.val.project,(iff_root _).mpr (h.projects hs X.property).1⟩) ⟨?_,?_⟩
  · intro X Y he
    exact Subtype.ext (h.separates hs X.property Y.property (congrArg Subtype.val he))
  · intro z
    obtain ⟨X,hx,he⟩ := h.surjects hs ((iff_root _).mp z.property)
    exact ⟨⟨X,hx⟩,Subtype.ext he⟩

theorem Certified.finite (h : Certified s d m) (hs : s.Valid K) : Finite (s.Solutions K) := by
  classical
  exact Finite.of_equiv _ (h.equiv hs).symm

theorem Certified.count [DecidableEq K] (h : Certified s d m) (hs : s.Valid K) :
    Nat.card (s.Solutions K) = (poly K d.p).roots.toFinset.card := by
  rw [Nat.card_congr (h.equiv hs),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem Certified.complex (h : Certified s d m) (hs : s.Valid ℂ) :
    Nat.card (s.Solutions ℂ) = d.p.length - 1 := by
  rw [h.count hs,Multiset.toFinset_card_of_nodup (nodup_roots h.separable),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,poly,
    natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
    (poly_length h.leading).1]

theorem Certified.real (h : Certified s d m) (hs : s.Valid ℝ) {n : ℕ}
    (hr : realRootCount? (Sturm.certificate d.p) = some n) :
    Nat.card (s.Solutions ℝ) = n := by
  rw [h.count hs]
  change (Sturm.interpret d.p).roots.toFinset.card = n
  exact Sturm.sound (d := Sturm.certificate d.p) (n := n) hr

end DegreeInvariants.Eliminant
