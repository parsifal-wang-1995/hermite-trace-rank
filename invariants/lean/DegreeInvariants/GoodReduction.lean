module

public import DegreeInvariants.IntegerLists
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Small certificates for excluding poles in characteristic zero

Check a Bézout identity at any one good prime. We require the leading
coefficient of the first polynomial to survive. The second polynomial
may drop degree. Nonvanishing of the padded resultant then lifts to
every characteristic-zero field. No finite-field root counts enter.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant
open Polynomial Mathlib.Tactic.RealRootCount

structure Exclusion where
  left : U
  right : U

def Exclusion.test (w : Exclusion) (m : ℕ) (p q : U) : Bool :=
  coeffLead p % (m : ℤ) != 0 &&
  (sub (add (mul w.left p) (mul w.right q)) [1]).all (fun k ↦ k % (m : ℤ) == 0)

noncomputable section
variable {p q : U} {m : ℕ} {w : Exclusion}

theorem vanish_mod {v : U} (h : v.all (fun k ↦ k % (m : ℤ) == 0)) :
    poly (ZMod m) v = 0 := by
  induction v with
  | nil => exact poly_nil
  | cons x p ih =>
    simp only [List.all_cons, Bool.and_eq_true,beq_iff_eq] at h
    have hx : (x : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mpr (Int.dvd_of_emod_eq_zero h.1)
    simp [poly_cons,hx,ih h.2]

theorem Exclusion.modular (h : w.test m p q) :
    ((coeffLead p : ℤ) : ZMod m) ≠ 0 ∧ IsCoprime (poly (ZMod m) p) (poly (ZMod m) q) := by
  simp only [test,Bool.and_eq_true,bne_iff_ne] at h
  constructor
  · intro e
    exact h.1 (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
  refine ⟨poly (ZMod m) w.left,poly (ZMod m) w.right,?_⟩
  have he := vanish_mod h.2
  simp only [sub,add,poly_scaled,poly_mul,Int.cast_one,Int.cast_neg,poly_cons,poly_nil,
    map_one,map_neg,mul_zero,add_zero,one_mul,neg_mul] at he
  exact (neg_add_eq_zero.mp he).symm

theorem lift_resultant {L : Type*} [Field L] (g : ℤ →+* L)
    {P Q : ℤ[X]} (hp : g P.leadingCoeff ≠ 0) (h : IsCoprime (P.map g) (Q.map g)) :
    P.resultant Q ≠ 0 := by
  have h₁ := natDegree_map_of_leadingCoeff_ne_zero g hp
  have h₂ : (Q.map g).natDegree ≤ Q.natDegree := natDegree_map_le
  have h₃ : (P.map g).coeff P.natDegree ≠ 0 := by rwa [coeff_map,coeff_natDegree]
  have h₄ := resultant_add_right_deg (P.map g) (Q.map g) P.natDegree (Q.map g).natDegree
    (Q.natDegree-(Q.map g).natDegree) le_rfl
  rw [Nat.add_sub_of_le h₂,resultant_map_map,← h₁] at h₄
  rw [← h₁] at h₃
  intro he
  rw [h₁,he,map_zero,← h₁] at h₄
  exact mul_ne_zero (pow_ne_zero _ h₃) (resultant_ne_zero _ _ h) h₄.symm

variable {K : Type*} [Field K] [CharZero K]

theorem Exclusion.coprime [Fact (Nat.Prime m)] (h : w.test m p q) :
    IsCoprime (poly K p) (poly K q) := by
  obtain ⟨hl,hc⟩ := modular h
  have h₁ : coeffLead p ≠ 0 := by intro e; rw [e,Int.cast_zero] at hl; exact hl rfl
  have h₂ : (Int.castRingHom (ZMod m)) (ofCoeffList p).leadingCoeff ≠ 0 := by
    rw [(poly_length h₁).2]
    exact hl
  have hn := lift_resultant (L := ZMod m) (P := ofCoeffList p) (Q := ofCoeffList q)
    (Int.castRingHom (ZMod m)) h₂ hc
  have deg (a : U) : (poly K a).natDegree = (ofCoeffList a).natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom K) (Int.cast_injective (α := K)) _
  by_contra e
  have h₃ : poly K p ≠ 0 := by
    have hh : (poly K p).coeff (ofCoeffList p).natDegree ≠ 0 := by
      simpa only [poly,coeff_map,coeff_natDegree,(poly_length h₁).2,Int.coe_castRingHom,
        Int.cast_ne_zero] using h₁
    intro hz
    rw [hz,coeff_zero] at hh
    exact hh rfl
  have he := (resultant_eq_zero_iff (f := poly K p) (g := poly K q)).mpr ⟨Or.inl h₃,e⟩
  rw [deg,deg,poly,poly,resultant_map_map] at he
  exact hn (Int.cast_eq_zero.mp he)

theorem Exclusion.nonzero [Fact (Nat.Prime m)] (h : w.test m p q) {z : K}
    (hz : val z p = 0) : val z q ≠ 0 := by
  obtain ⟨a,b,he⟩ := coprime (K := K) h
  intro hq
  have hv := congrArg (eval z) he
  simp only [val] at hz hq
  simp [hz,hq] at hv

end
end DegreeInvariants.Eliminant
