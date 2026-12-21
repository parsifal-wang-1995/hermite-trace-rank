module

public import DegreeInvariants.GenusData
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The actual genus polynomials

At each slot use the two exponents total rank minus rank, and size
minus rank. The Tutte form substitutes X - 1 in the Whitney form.
Both directions of the equivalence with the count table are proved.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset MvPolynomial

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

abbrev Vars (I : Type) [Fintype I] := Slot I × Bool

def exponents (R : ℕ) (v : Profile I) : Vars I →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (fun x => if x.2 then (v x.1).1 - (v x.1).2 else R - (v x.1).2)

def whitney (I : Type) [Fintype I] [DecidableEq I] (R : ℕ) (r : Finset P → ℕ) :
    MvPolynomial (Vars I) ℤ :=
  ∑ A : I → Finset P, monomial (exponents R (data r A)) 1

def tutte (I : Type) [Fintype I] [DecidableEq I] (r : Finset P → ℕ) :
    MvPolynomial (Vars I) ℤ :=
  aeval (fun x => X x - 1) (whitney I (r univ) r)

theorem unshift (I : Type) [Fintype I] [DecidableEq I] (r : Finset P → ℕ) :
    aeval (fun x => X x + 1) (tutte I r) = whitney I (r univ) r := by
  rw [tutte,comp_aeval_apply]
  simp
  exact aeval_X_left_apply _

def ValidProfile (R : ℕ) (v : Profile I) : Prop :=
  ∀ s, (v s).2 ≤ (v s).1 ∧ (v s).2 ≤ R

variable {r r' : Finset P → ℕ} {R : ℕ} {v w : Profile I}

omit [DecidableEq I] in
theorem exponents_injective (hv : ValidProfile R v) (hw : ValidProfile R w)
    (h : exponents R v = exponents R w) : v = w := by
  funext i
  have e₁ := DFunLike.congr_fun h (i,false)
  have e₂ := DFunLike.congr_fun h (i,true)
  simp only [exponents,Finsupp.equivFunOnFinite_symm_apply_apply,Bool.false_eq_true,
    ite_false, ite_true] at e₁ e₂
  have hx := hv i
  have hy := hw i
  apply Prod.ext <;> omega

omit [DecidableEq I] in
theorem valid_data (hr : ∀ S, r S ≤ S.card ∧ r S ≤ R) (A : I → Finset P) :
    ValidProfile R (data r A) :=
  fun i => hr (query A i)

theorem coefficient (hr : ∀ S, r S ≤ S.card ∧ r S ≤ R)
    (hv : ValidProfile R v) :
    (whitney I R r).coeff (exponents R v) = (freq r v : ℤ) := by
  classical
  rw [whitney,coeff_sum,freq]
  have he (A : I → Finset P) : exponents R v = exponents R (data r A) ↔ data r A = v :=
    ⟨fun e => (exponents_injective hv (valid_data hr A) e).symm,
      fun e => congrArg _ e.symm⟩
  simp only [coeff_monomial,he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem empty_coeff (hr : ∀ S, r S ≤ S.card ∧ r S ≤ R)
    (hv : ¬ValidProfile R v) : freq r v = 0 := by
  rw [freq,card_eq_zero,filter_eq_empty_iff]
  intro A _ he
  exact hv (he ▸ valid_data hr A)

theorem regroup (r : Finset P → ℕ) (R : ℕ) (T : Finset (Profile I))
    (h : ∀ A : I → Finset P, data r A ∈ T) :
    whitney I R r = ∑ v ∈ T, freq r v •
      (monomial (exponents R v) (1 : ℤ) : MvPolynomial (Vars I) ℤ) := by
  rw [whitney,← sum_fiberwise_of_maps_to' (s := univ) (t := T)
    (g := data r) (fun A _ => h A)
    (fun v => monomial (exponents R v) (1 : ℤ))]
  simp only [sum_const,freq]

theorem whitney_iff (hr : ∀ S, r S ≤ S.card ∧ r S ≤ R)
    (hr' : ∀ S, r' S ≤ S.card ∧ r' S ≤ R) :
    whitney I R r = whitney I R r' ↔ TableEq I r r' := by
  classical
  constructor
  · intro h v
    by_cases hv : ValidProfile R v
    · apply Nat.cast_injective (R := ℤ)
      rw [← coefficient hr hv, ← coefficient hr' hv, h]
    rw [empty_coeff hr hv,empty_coeff hr' hv]
  intro he
  let T : Finset (Profile I) := univ.image (data r) ∪ univ.image (data r')
  rw [regroup r R T (fun A => mem_union_left _ (mem_image.mpr ⟨A, mem_univ _,rfl⟩)),
      regroup r' R T (fun A => mem_union_right _ (mem_image.mpr ⟨A,mem_univ _,rfl⟩))]
  exact sum_congr rfl fun v _ => by rw [he v]

theorem tutte_iff (I : Type) [Fintype I] [DecidableEq I]
    (hr : RankAxioms r) (hr' : RankAxioms r') (eq : r univ = r' univ) :
    tutte I r = tutte I r' ↔ TableEq I r r' := by
  have hh := whitney_iff (I := I) (r := r) (r' := r') (R := r univ)
    (fun S => ⟨hr.size S,hr.mono (subset_univ _)⟩)
    (fun S => ⟨hr'.size S,(hr'.mono (subset_univ _)).trans_eq eq.symm⟩)
  constructor
  · intro h
    apply hh.mp
    have e := congrArg (aeval (fun x => X x + 1) :
      MvPolynomial (Vars I) ℤ →ₐ[ℤ] MvPolynomial (Vars I) ℤ) h
    rw [unshift,unshift,← eq] at e
    exact e
  intro h
  rw [tutte,tutte,← eq,hh.mpr h]

end DegreeInvariants.Genus
