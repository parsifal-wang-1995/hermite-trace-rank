module

public import DegreeInvariants.OneGenerator
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The eight-variable quotient, with no passage to a radical

The five inverse relations already impose the torus condition.
The last three equations are the three weighted sums of scores.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open MvPolynomial

abbrev Var := I ⊕ Fin 3

variable {A R : Type*} [CommRing A] [CommRing R] {s : Input}

def Raw.atVars (f : Var → A) : Raw A :=
  ⟨fun i ↦ f (.inl i),f (.inr 0),f (.inr 1),f (.inr 2)⟩

def Raw.coords (P : Raw A) : Var → A :=
  Sum.elim P.x ![P.u,P.v,P.w]

omit [CommRing A] in
theorem Raw.at_coords (P : Raw A) : atVars P.coords = P := rfl

def Input.equation (s : Input) (P : Raw A) : Var → A
  | .inl i => P.x i * (P.u + P.v * s.x i + P.w * s.y i) - 1
  | .inr k => ![∑ i, s.score P i,∑ i, (s.x i:A)*s.score P i,
                    ∑ i, (s.y i:A)*s.score P i] k

theorem Input.equivalence (s : Input) (P : Raw A) :
    s.raw P ↔ ∀ v, s.equation P v = 0 := by
  constructor
  · rintro ⟨ha,h₀,h₁,h₂⟩ (i|i)
    · exact sub_eq_zero.mpr (ha i)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  intro h
  exact ⟨fun i ↦ sub_eq_zero.mp (h (.inl i)),h (.inr 0),h (.inr 1),h (.inr 2)⟩

theorem Input.map_equation (s : Input) (f : R →+* A) (g : Var → R) (v : Var) :
    f (s.equation (Raw.atVars g) v) = s.equation (Raw.atVars (f ∘ g)) v := by
  rcases v with i|i
  · simp [equation,Raw.atVars]
  fin_cases i <;> simp [equation,score,Raw.atVars]

namespace Input
variable (s) (F : Type*) [Field F]

def ideal : Ideal (MvPolynomial Var F) :=
  Ideal.span (Set.range (s.equation (Raw.atVars X)))

abbrev Quot := MvPolynomial Var F ⧸ s.ideal F

def generator (v : Var) : s.Quot F := Ideal.Quotient.mk (s.ideal F) (X v)
def universal : Raw (s.Quot F) := Raw.atVars (s.generator F)

theorem point : s.raw (s.universal F) := by
  rw [equivalence]
  intro v
  have hm : s.equation (Raw.atVars X) v ∈ s.ideal F := Ideal.subset_span ⟨v,rfl⟩
  have e := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_equation] at e
  exact e

theorem generates : Algebra.adjoin F (Set.range (s.generator F)) = ⊤ := by
  let π := Ideal.Quotient.mkₐ F (s.ideal F)
  change Algebra.adjoin F (Set.range (π ∘ X)) = ⊤
  rw [Set.range_comp,Algebra.adjoin_image,adjoin_range_X]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,hy⟩ := Ideal.Quotient.mkₐ_surjective F (s.ideal F) x
  exact ⟨y,trivial,hy⟩

variable {s} [Algebra F A] {P : Raw A}

theorem vanishes (h : s.raw P) : s.ideal F ≤ RingHom.ker (aeval P.coords).toRingHom := by
  rw [ideal,Ideal.span_le]
  rintro _ ⟨v,rfl⟩
  change (aeval P.coords : MvPolynomial Var F →ₐ[F] A).toRingHom
    (s.equation (Raw.atVars X) v) = 0
  rw [map_equation]
  have he : (aeval P.coords : MvPolynomial Var F →ₐ[F] A).toRingHom ∘ X = P.coords := by
    funext i
    exact aeval_X _ _
  rw [he,Raw.at_coords]
  exact (s.equivalence P).mp h v

def specialize (h : s.raw P) : s.Quot F →ₐ[F] A :=
  Ideal.Quotient.liftₐ (s.ideal F) (aeval P.coords) (fun _ hx ↦ vanishes F h hx)

theorem specialize_project (h : s.raw P) :
    specialize F h (s.universal F).project = P.project := by
  have hv (v : Var) : specialize F h (s.generator F v) = P.coords v := aeval_X _ _
  simp only [Raw.project,Raw.size,universal,Raw.atVars,map_mul,hv]
  rfl

end Input

variable {F : Type*} [Field F] [CharZero F] {d : Plan} {m : ℕ} [Fact (Nat.Prime m)]

theorem Certified.monogenic (h : Certified s d m) (hs : s.Valid (s.Quot F)) :
    Polynomial.aeval (s.universal F).project (poly F d.p) = 0 ∧
    Function.Surjective (Polynomial.aeval (R := F) (s.universal F).project) := by
  obtain ⟨hp,hx,hu,hv,hw⟩ := h.coordinates F hs (s.point F)
  refine ⟨(val_aeval F _ _).trans hp,?_⟩
  rw [← AlgHom.range_eq_top,eq_top_iff,← s.generates F,Algebra.adjoin_le_iff]
  rintro _ ⟨v,rfl⟩
  rcases v with i|i
  · exact hx i
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

end DegreeInvariants.Eliminant
