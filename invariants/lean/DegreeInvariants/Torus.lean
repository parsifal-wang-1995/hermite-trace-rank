module

public import DegreeInvariants.Etale
public import DegreeInvariants.Rational

/-!
# The actual torus quotient

The two copies of I name variables and their inverses. For the parameter
system we also verify genericity after twisting, by specializing at z = 1.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open Algebra
variable {K A B I : Type*} [Field K] [CommRing A] [CommRing B]
  [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

theorem generated_image [Algebra K A] [Algebra K B] {s : Set A} (e : adjoin K s = ⊤)
    (f : A →ₐ[K] B) (onto : Function.Surjective f) : adjoin K (f '' s) = ⊤ := by
  rw [adjoin_image,e]
  apply _root_.eq_top_iff.mpr
  intro z _
  obtain ⟨x,hx⟩ := onto z
  exact ⟨x,trivial,hx⟩

theorem Generated.image [Algebra K A] [Algebra K B] {D : Data K J} {y u : I → A}
    (a : Generated D y u) (f : A →ₐ[K] B) (onto : Function.Surjective f) :
    Generated D (fun i => f (y i)) (fun i => f (u i)) where
  inv i := by rw [← map_mul,a.inv,map_one]
  sol i := by
    have h := congrArg f (a.sol i)
    simpa only [Data.over,map_sum,map_mul,map_prod,map_pow,map_zero,AlgHom.commutes] using h
  gen := by
    have h := generated_image a.gen f onto
    rw [Set.image_union,← Set.range_comp,← Set.range_comp] at h
    exact h

namespace Data
section Presentation
open MvPolynomial
variable (D : Data K J)

def row (i : I) : MvPolynomial (I ⊕ I) K :=
  ∑ j, C (D.c i j) * ∏ v, X (.inl v) ^ D.α i j v

def relations : Ideal (MvPolynomial (I ⊕ I) K) :=
  Ideal.span (Set.range D.row ∪ Set.range (fun i : I => X (.inl i) * X (.inr i) - 1))

/-- The Laurent quotient, in polynomial coordinates with formal inverses. -/
abbrev Torus := MvPolynomial (I ⊕ I) K ⧸ D.relations

def coord (i : I) : D.Torus := Ideal.Quotient.mk D.relations (X (.inl i))
def recip (i : I) : D.Torus := Ideal.Quotient.mk D.relations (X (.inr i))

theorem presentation : Generated D D.coord D.recip := by
  let π := Ideal.Quotient.mkₐ K D.relations
  constructor
  · intro i
    have h : X (.inl i) * X (.inr i) - 1 ∈ D.relations :=
      Ideal.subset_span (.inr ⟨i,rfl⟩)
    have zero := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub,map_mul,map_one,sub_eq_zero] at zero
    exact zero
  · intro i
    have h : D.row i ∈ D.relations := Ideal.subset_span (.inl ⟨i,rfl⟩)
    have zero : π (D.row i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    have hc : ∀ c : K, π (C c) = algebraMap K D.Torus c := fun c => π.commutes c
    simp only [row,map_sum,map_mul,hc,map_prod,map_pow] at zero
    exact zero
  · have all : Set.range D.coord ∪ Set.range D.recip =
        π '' Set.range (X : I ⊕ I → MvPolynomial (I ⊕ I) K) := by
      rw [← Set.range_comp]
      ext x
      constructor
      · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨.inl i,rfl⟩
        · exact ⟨.inr i,rfl⟩
      · rintro ⟨i|i,rfl⟩
        · exact .inl ⟨i,rfl⟩
        · exact .inr ⟨i,rfl⟩
    rw [all]
    exact generated_image adjoin_range_X π (Ideal.Quotient.mkₐ_surjective _ _)

end Presentation
section Twist
open Polynomial

variable (D : Data K J)

/-- Entrywise translated exponents and weights are nonnegative.
All row constants were absorbed into the torus equations. -/
def twist (w : ∀ i, J i → ℕ) (h : ℕ) : Data (RatFunc K) J where
  c i j := RatFunc.C (D.c i j) * (RatFunc.X ^ w i j) ^ h
  α i j v := D.α i j v * h
  d v := D.d v * h
  bound i j v := Nat.mul_le_mul_right h (D.bound i j v)

private def ratHom {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) : R →ₐ[ℚ] S :=
  { f with
    commutes' := fun q =>
      DFunLike.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) q }

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem twist_generic [CharZero K] (gen : D.generic) (w : ∀ i, J i → ℕ) (h : ℕ) :
    (D.twist w h).generic := by
  let a := fun t : Σ i, J i =>
    C (D.c t.1 t.2) * (X ^ w t.1 t.2) ^ h
  have pol : AlgebraicIndependent ℚ a := by
    apply AlgebraicIndependent.of_comp (ratHom (evalRingHom (1:K)))
    have eval : (ratHom (evalRingHom (1:K))) ∘ a =
        (fun t : Σ i, J i => D.c t.1 t.2) := by
      funext t
      change Polynomial.eval 1 (a t) = _
      simp [a]
    rw [eval]
    exact gen
  have ind := pol.map' (f := ratHom (algebraMap K[X] (RatFunc K)))
    (RatFunc.algebraMap_injective K)
  have e : ratHom (algebraMap K[X] (RatFunc K)) ∘ a =
      (fun t : Σ i, J i => (D.twist w h).c t.1 t.2) := by
    funext t
    change algebraMap K[X] (RatFunc K) (a t) = _
    simp [a,twist]
  rw [e] at ind
  exact ind

variable {D} {w : ∀ i, J i → ℕ} {h : ℕ} {E : Type*} [Field E]
  {y : I → E} {f : RatFunc K →+* E}

theorem untwist (nz : ∀ i, y i ≠ 0)
    (sys : ((D.twist w h).over f).constantSystem y) :
    D.point w h (f.comp RatFunc.C) (f RatFunc.X) y := by
  refine ⟨nz,fun i => Eq.trans (Finset.sum_congr rfl ?_) (sys i)⟩
  intro j _
  simp only [RingHom.comp_apply,over,twist,map_mul,map_pow,mul_pow,← Finset.prod_pow,pow_mul,
    mul_assoc]

end Twist
end Data
end DegreeInvariants.Sheets
