module

public import DegreeInvariants.RingProjection

/-!
# A generator for the actual, possibly nonreduced, quotient

Given the certificates, each of the eight coordinates is a polynomial
in the single projection X.x 0 * X.v. Work over an arbitrary algebra of
a characteristic-zero field. No radical or smoothness assumption occurs.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Polynomial

variable {A : Type*} [CommRing A] {s : Input} {d : Plan} {z r t a b : A}
  {X : Raw A} {m : ℕ} [Fact (Nat.Prime m)]

theorem val_second (z : A) (a b c : Row U) :
    val z (uni.second a b c) = ops.second (a.send (val z)) (b.send (val z)) (c.send (val z)) := by
  simp only [Ops.second,Ops.det,uni,ops,Row.send,val_sub,val_add,val_mul]

theorem val_third (z : A) (a b c : Row U) :
    val z (uni.third a b c) = ops.third (a.send (val z)) (b.send (val z)) (c.send (val z)) := by
  simp only [Ops.third,Ops.det,uni,ops,Row.send,val_sub,val_add,val_mul]

variable (F : Type*) [Field F] [CharZero F] [Algebra F A]

theorem Backward.parameters {w : Backward} (hw : w.test m s d) (hz : val z d.p = 0)
    (hr : r * val z d.den = val z d.num) (h : s.fits z r t a b)
    {u : A} (hu : t*u = 1) :
    let S := (aeval (R := F) z).range
    r ∈ S ∧ u ∈ S ∧ a ∈ S ∧ b ∈ S := by
  let S := (aeval (R := F) z).range
  let Q := val z d.den
  have hQ : Q ∈ S := val_in F z d.den
  simp only [test,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨hd,hp⟩,hf⟩,_⟩,_⟩ := hw
  obtain ⟨v,hv,ev⟩ := Exclusion.inverse F hd hz
  obtain ⟨e,he,ee⟩ := Exclusion.inverse F hp hz
  obtain ⟨f,hf,ef⟩ := Exclusion.inverse F hf hz
  have h₀ := Plan.cleared_holds hr h ev
  obtain ⟨h₁,h₂,h₃⟩ := linear_cramer (h₀ 0) (h₀ 3) (h₀ 4)
  let g := d.cleared s
  have hh : val z (d.first s) = val z (d.pivot s) * (Q * t) := by
    rw [Plan.first,Plan.pivot,val_first,val_pivot]
    exact h₁
  have ha : a * v^s.j ∈ S := by
    apply cancel_in he ee (val_in F z (uni.second (g 0) (g 3) (g 4)))
    rw [Plan.pivot,val_pivot,val_second]
    exact h₂.symm
  have hb : b * v^s.j ∈ S := by
    apply cancel_in he ee (val_in F z (uni.third (g 0) (g 3) (g 4)))
    rw [Plan.pivot,val_pivot,val_third]
    exact h₃.symm
  have remove (x : A) (hx : x * v^s.j ∈ S) : x ∈ S := by
    have h' := S.mul_mem hx (S.pow_mem hQ s.j)
    change v * Q = 1 at ev
    rwa [mul_assoc,← mul_pow,ev,one_pow,mul_one] at h'
  refine ⟨cancel_in hv ev (val_in F z d.num) ((mul_comm _ _).trans hr),?_,
    remove a ha,remove b hb⟩
  apply cancel_in hf ef (S.mul_mem (val_in F z (d.pivot s)) hQ)
  rw [hh,mul_assoc,mul_assoc,hu,mul_one]

theorem Input.raw.coordinates (hs : s.Valid A) (h : s.raw X)
    {S : Subalgebra F A} (hz : X.project ∈ S) (hr : X.other ∈ S)
    (hu : X.u ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (fit : s.fits X.project X.other X.size a b) :
    (∀ i, X.x i ∈ S) ∧ X.u ∈ S ∧ X.v ∈ S ∧ X.w ∈ S := by
  have he (v : A) (hv : X.size * v ∈ S) : v ∈ S := by
    have e := S.mul_mem hu hv
    rwa [← mul_assoc,mul_comm X.u,h.base hs,one_mul] at e
  refine ⟨?_,hu,he X.v hz,he X.w hr⟩
  intro i
  let g := s.form X.project X.other i
  have hg : g ∈ S :=
    S.add_mem (S.add_mem S.one_mem (S.mul_mem hz (S.intCast_mem _))) (S.mul_mem hr (S.intCast_mem _))
  let y := X.x i * X.u
  have hy : g * y = 1 := by
    unfold y
    rw [← mul_assoc,mul_comm g,show X.x i * g = X.size from h.link hs i,h.base hs]
  specialize fit i
  simp only [Input.row,Row.holds] at fit
  apply divide_int (hs.high i)
    (S.sub_mem (S.intCast_mem (s.l i)) (S.mul_mem (S.add_mem
      (S.mul_mem (S.intCast_mem (s.c i)) ha) (S.mul_mem (S.intCast_mem (s.e i)) hb))
      (S.pow_mem hg s.j)))
  have eq : (s.h i : A) * X.x i * g = ((s.l i:A) - (s.c i*a + s.e i*b)*g^s.j)*g := by
    rw [mul_assoc,show X.x i * g = X.size from h.link hs i]
    unfold g
    linear_combination fit
  have hunit : IsUnit g := ⟨⟨g,y,hy,(mul_comm _ _).trans hy⟩,rfl⟩
  exact hunit.mul_right_cancel eq

theorem Certified.coordinates (h : Certified s d m) (hs : s.Valid A) (hx : s.raw X) :
    let S := (aeval (R := F) X.project).range
    val X.project d.p = 0 ∧ (∀ i, X.x i ∈ S) ∧ X.u ∈ S ∧ X.v ∈ S ∧ X.w ∈ S := by
  obtain ⟨a,b,fit⟩ := hx.normalizes hs
  obtain ⟨v,hv⟩ := h.forward
  obtain ⟨w,hw⟩ := h.backward
  obtain ⟨hz,hr⟩ := Forward.ring F hv fit
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Backward.parameters F hw hz hr fit (hx.base hs)
  exact ⟨hz,Input.raw.coordinates F hs hx ⟨Polynomial.X,aeval_X _⟩ h₁ h₂ h₃ h₄ fit⟩

end DegreeInvariants.Eliminant
