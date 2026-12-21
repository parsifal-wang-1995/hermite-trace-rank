module

public import DegreeInvariants.SturmRemainder

/-!
# Soundness of Mathlib's integer Sturm certificates

A successful check of realRootCount? proves a statement about the actual
finite set of distinct real roots. No squarefreeness hypothesis is used.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sturm
open Polynomial Mathlib.Tactic.RealRootCount SignType

variable {d : SturmCertificate ℤ} {ps : List (List ℤ)}

theorem variations (g : ℝ[X] → SignType) (f : List ℤ → ℤ)
    (link : ∀ t : List ℤ, coeffLead t ≠ 0 → ∀ x : ℝ, 0 < x →
             g (C x * interpret t) = sign (f t))
    (h : d.entries? = some ps) :
    sturmSignVariations (interpret d.p) (derivative (interpret d.p)) g =
       ((ps.map f).signVariations : ℤ) := by
  rw [SturmCertificate.entries?] at h
  split at h
  next hp =>
    have ht := transport g (sign ∘ f) link (bne_iff_ne.mp hp)
      (by exact zero_lt_one : (0:ℝ) < 1) (by exact zero_lt_one : (0:ℝ) < 1) h
    simp only [map_one,one_mul,diff,← List.map_map] at ht
    rw [sturmSignVariations,ht,List.signVariations_map_sign]
  next => contradiction

def minus (p : List ℤ) := if p.length % 2 = 0 then -coeffLead p else coeffLead p

theorem bot_sign (p : List ℤ) (hp : coeffLead p ≠ 0) (x : ℝ) (hx : 0 < x) :
    let v := C x * interpret p
    sign ((-1)^v.natDegree * v.leadingCoeff) = sign (minus p) := by
  have hl : 0 < p.length := by
    cases p
    · simp [coeffLead] at hp
    · simp
  dsimp only
  rw [scaled_height hp hx,scaled_lead hp]
  unfold minus
  split
  next he =>
    have h : Odd (p.length - 1) := Nat.odd_iff.mpr (by omega)
    rw [h.neg_one_pow,neg_one_mul,← mul_neg,← Int.cast_neg,
      sign_mul, sign_pos hx,one_mul,sign_intCast]
  next he =>
    have h : Even (p.length - 1) := Nat.even_iff.mpr (by omega)
    rw [h.neg_one_pow,one_mul,sign_mul,sign_pos hx,one_mul,sign_intCast]

theorem top_sign (p : List ℤ) (hp : coeffLead p ≠ 0) (x : ℝ) (hx : 0 < x) :
    sign (C x * interpret p).leadingCoeff = sign (coeffLead p) := by
  rw [scaled_lead hp,sign_mul,sign_pos hx,one_mul,sign_intCast]

theorem sound {n : ℕ} (h : realRootCount? d = some n) :
    (interpret d.p).roots.toFinset.card = n := by
  obtain ⟨ps,hps,rfl⟩ := Option.map_eq_some_iff.mp h
  have eq := congrArg Int.toNat (card_roots_univ_eq_sturmSignVariations_sub (interpret d.p))
  rw [Int.toNat_natCast,variations _ minus bot_sign hps,variations _ coeffLead top_sign hps,
    Int.toNat_sub] at eq
  exact eq

end DegreeInvariants.Sturm
