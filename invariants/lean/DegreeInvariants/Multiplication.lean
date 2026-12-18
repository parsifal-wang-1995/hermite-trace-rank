module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplication rank on products of fields

We prove the lower bound in the classical Alder–Strassen formula for this case
directly from an arbitrary bilinear decomposition. We use no rank-additivity
hypothesis. We also construct the matching algorithm in the split case.
-/

noncomputable section
open Module Submodule

namespace DegreeInvariants

/-- A length bound in the ordinary bilinear model over the ground field.
The vectors may repeat, and no symmetry is imposed. -/
def HasAlgorithm (K E : Type*) [Field K] [Ring E] [Algebra K E] (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (l m : J → Dual K E) (v : J → E),
    Fintype.card J ≤ r ∧ ∀ x y : E, x * y = ∑ j, (l j x * m j y) • v j

/-- Exact rank, defined without a default value for an empty set of witnesses. -/
def ExactRank (K E : Type*) [Field K] [Ring E] [Algebra K E] (r : ℕ) : Prop :=
  HasAlgorithm K E r ∧ ∀ r', HasAlgorithm K E r' → r ≤ r'

variable {K : Type*} [Field K] {I : Type} [Fintype I]
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]

/-- In a subspace whose projections are all nonzero, some vector is a unit. -/
private theorem unit_in_span [Infinite K] (v : I → (∀ i, F i))
    (hv : ∀ i, v i i ≠ 0) :
    ∃ u ∈ span K (Set.range v), ∀ i, u i ≠ 0 := by
  let W := span K (Set.range v)
  let f (i : I) : W →ₗ[K] F i := (LinearMap.proj i).domRestrict W
  have h (i : I) : (f i).ker ≠ ⊤ := by
    intro e
    let w : W := ⟨v i, subset_span (Set.mem_range_self i)⟩
    have hz : w ∈ (f i).ker := by rw [e]; exact mem_top
    exact hv i (LinearMap.mem_ker.mp hz)
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => (f i).ker) h
  exact ⟨w.val,w.property,fun i e => hw i (LinearMap.mem_ker.mpr e)⟩

variable [∀ i, FiniteDimensional K (F i)]

/-- At least 2N-r simple terms are required, where r is the number of factors. -/
theorem multiplication_lower [Infinite K] {R : ℕ} (alg : HasAlgorithm K (∀ i, F i) R) :
    2 * finrank K (∀ i, F i) ≤ R + Fintype.card I := by
  classical
  obtain ⟨J,inst,l,m,out,card,halg⟩ := alg
  -- The first input forms separate points, since there is a unit.
  have full : span K (Set.range l) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra hn
    have hz (j : J) : l j x = 0 := by
      by_contra h
      exact hn ⟨l j,Set.mem_range_self j,h⟩
    exact hx (by simpa [hz] using halg x 1)
  obtain ⟨T,a,inj,hs,hli⟩ := exists_linearIndependent' K l
  let _ : Fintype T := Fintype.ofInjective a inj
  let d : Basis T K (Dual K (∀ i, F i)) := Basis.mk hli (hs.trans full).ge
  let b := d.dualBasis.map (Module.evalEquiv K (∀ i, F i)).symm
  have db (j k : T) : l (a j) (b k) = if j = k then 1 else 0 := by
    have d_eq : d j = l (a j) := Basis.mk_apply hli (hs.trans full).ge j
    rw [← d_eq]
    dsimp only [b]
    rw [Basis.map_apply, Module.apply_evalEquiv_symm_apply, d.dualBasis_apply_self]
  -- Keep at most one basis vector per field factor.
  have hit (i : I) : ∃ j, b j i ≠ 0 := by
    by_contra! hn
    have h := congrFun (b.sum_repr (1 : ∀ i,F i)) i
    simp [Finset.sum_apply, hn] at h
  choose pick hhit using hit
  obtain ⟨u,hu,unit⟩ := unit_in_span (K := K) (fun i => b (pick i)) hhit
  let S := Finset.univ.image pick
  let D := (Finset.univ \ S).image a
  have van (j : J) (hj : j ∈ D) : l j u = 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have hn : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hle : span K (Set.range (fun i => b (pick i))) ≤ (l (a t)).ker := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      have ne : t ≠ pick i := fun e => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,e.symm⟩)
      apply LinearMap.mem_ker.mpr
      exact (db t (pick i)).trans (ite_eq_right ne)
    exact LinearMap.mem_ker.mp (hle hu)
  -- Multiplication by u is surjective. The output terms surviving at u span.
  let B := Finset.univ \ D
  have spans : span K (Set.range (fun j : B => out j)) = ⊤ := by
    apply top_unique
    intro x _
    have e : u * (x / u) = x := by
      funext i
      exact mul_div_cancel₀ _ (unit i)
    rw [← e, halg]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ D
    · rw [van j hj,zero_mul,zero_smul]
      exact zero_mem _
    · exact smul_mem _ _ (subset_span ⟨⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩,rfl⟩)
  have bound := finrank_le_of_span_eq_top spans
  rw [Fintype.card_coe] at bound
  have cardD : D.card + S.card = Fintype.card T := by
    dsimp only [D]
    rw [Finset.card_image_of_injective _ inj,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  have cardB : B.card + D.card = Fintype.card J :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)).trans (Finset.card_univ)
  have cardS : S.card ≤ Fintype.card I := Finset.card_image_le.trans (Finset.card_univ.le)
  have cardT := Module.finrank_eq_card_basis b
  omega

/-- If the number of factors equals the dimension, each factor is a copy
of the base field. Coordinatewise multiplication gives an optimal algorithm. -/
theorem split_exact_rank [Infinite K]
    (h : finrank K (∀ i, F i) = Fintype.card I) :
    ExactRank K (∀ i, F i) (finrank K (∀ i, F i)) := by
  classical
  have hi (i : I) : finrank K (F i) = 1 := by
    have hle : ∀ j ∈ (Finset.univ : Finset I), 1 ≤ finrank K (F j) :=
      fun _ _ => Module.finrank_pos
    have sum : ∑ _j : I, 1 = ∑ j : I, finrank K (F j) := by
      rw [← Module.finrank_pi_fintype, h]
      simp
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp sum i (Finset.mem_univ i)).symm
  let e (i : I) : K ≃ₐ[K] F i :=
    AlgEquiv.ofBijective (Algebra.ofId K (F i))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (hi i))
  let l (i : I) : Dual K (∀ i, F i) :=
    (e i).symm.toLinearMap.comp (LinearMap.proj i)
  let v (i : I) : ∀ j, F j := Pi.single i 1
  constructor
  · refine ⟨I,inferInstance,l,l,v,h.ge,?_⟩
    intro x y
    funext i
    rw [Finset.sum_apply, Fintype.sum_eq_single i]
    · rw [Pi.smul_apply, show v i i = 1 from Pi.single_eq_same i (1 : F i),
        Algebra.smul_def, mul_one]
      change x i * y i = e i ((e i).symm (x i) * (e i).symm (y i))
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    · intro j hn
      rw [Pi.smul_apply, show v j i = 0 from Pi.single_eq_of_ne hn.symm (1 : F j), smul_zero]
  · intro R a
    have := multiplication_lower a
    omega

/-- The rank gap does not require an upper bound on the nonsplit factors. -/
theorem nonsplit_gap [Infinite K] {R : ℕ} (alg : HasAlgorithm K (∀ i, F i) R)
    (hn : ∀ i, finrank K (F i) ≠ 1) :
    3 * finrank K (∀ i, F i) ≤ 2 * R := by
  have hle : 2 * Fintype.card I ≤ finrank K (∀ i,F i) := by
    rw [Module.finrank_pi_fintype, mul_comm]
    convert! Finset.sum_le_sum (s := Finset.univ) (f := fun _ : I => 2)
        (g := fun i => finrank K (F i)) (fun i _ => ?_) using 1
    · simp
    · have pos : 0 < finrank K (F i) := Module.finrank_pos
      specialize hn i
      omega
  have := multiplication_lower alg
  omega

end DegreeInvariants
