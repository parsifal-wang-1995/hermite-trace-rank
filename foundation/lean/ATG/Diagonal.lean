module

public import ATG.Residues

/-!
# Passing a subspace through a diagonal

We can kill fewer coordinates than the dimension of a projected
residue space *over the field*, primitive-normalizing coefficients to
retain a nonzero projection. This avoids assuming a basis simultaneously
adapted to the two reductions.
-/

@[expose] public section
noncomputable section
namespace ATG.Residue

open Finset IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {I J : Type*} (O : ValuationSubring K)

theorem liftVec_sum [Fintype J] (u : J → I → O) (x : J → O) :
    liftVec O (∑ j, x j • u j) = ∑ j, x j • liftVec O (u j) := by
  ext i
  simp only [liftVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    AddSubmonoidClass.coe_finsetSum]
  rfl

theorem red_sum [Fintype J] (u : J → I → O) (x : J → O) :
    red O (∑ j, x j • u j) = ∑ j, red O x j • red O (u j) := by
  ext i
  simp [red, Finset.sum_apply]

/-- Null vector equations on the selected coordinates, with coefficients in K. -/
def equations [Fintype J] (u : J → I → O) (s : Finset I) : (J → K) →ₗ[K] (s → K) where
  toFun x i := ∑ j, x j * (u j i : K)
  map_add' x y := by
    ext
    simp [add_mul,sum_add_distrib]
  map_smul' a x := by
    ext
    simp [mul_assoc,mul_sum]

theorem projected_kernel [Fintype I] (U : Submodule O (I → K)) (P : I → Prop)
    (s : Finset I) (h : s.card < Module.finrank (ResidueField O) (proj (reduce O U) P)) :
    ∃ x : I → O, liftVec O x ∈ U ∧ (∀ i ∈ s, x i = 0) ∧
      mask (ResidueField O) P (red O x) ≠ 0 := by
  let S := proj (reduce O U) P
  let b := Module.finBasis (ResidueField O) S
  have hb := b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot_of_injective S.subtype_injective)
  have hb' (j) : ∃ u : I → O, liftVec O u ∈ U ∧
      mask (ResidueField O) P (red O u) = (b j).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (b j).property
    obtain ⟨u,hu,rfl⟩ := (mem_reduce O U x).mp hx
    exact ⟨u,hu,he⟩
  choose u hu he using hb'
  have hk : LinearMap.ker (equations O u s) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    exact h
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨a,x,hx,hx'⟩ := primitive O v hv'
  refine ⟨∑ j, x j • u j, ?_, ?_, ?_⟩
  · rw [liftVec_sum]
    exact U.sum_mem (fun j _ ↦ U.smul_mem _ (hu j))
  · intro i hi
    have hh : (∑ j, v j * (u j i : K)) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) ⟨i,hi⟩
    apply Subtype.ext
    change liftVec O (∑ j, x j • u j) i = 0
    rw [liftVec_sum, Finset.sum_apply]
    change (∑ j, (x j:K) * (u j i:K)) = 0
    simp only [hx, mul_assoc, ← mul_sum, hh, mul_zero]
  · intro hz
    rw [red_sum, map_sum] at hz
    simp only [map_smul, he] at hz
    exact hx' (funext ((Fintype.linearIndependent_iff.mp hb) _ hz))

/-- The entries on P have absolute value at least one, the others
strictly less than one. Multiplication by the diagonal takes U into V.
It need not preserve the ambient integral lattice. -/
theorem diagonal_transfer [Fintype I] (U V : Submodule O (I → K)) (d : I → K)
    (P : I → Prop) (hp : ∀ i, P i ↔ 1 ≤ O.valuation (d i))
    (hm : ∀ x ∈ U, (fun i ↦ d i * x i) ∈ V) :
    dim (proj (reduce O U) P) ≤ dim (keep (reduce O V) P) := by
  obtain ⟨s,hs,ht⟩ := coordinate_test (keep (reduce O V) P)
  apply Nat.cast_le.mpr
  by_contra! h
  obtain ⟨x,hx,hz,hp'⟩ := projected_kernel O U P s (hs.trans_lt h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp'
  have hip : P i := by
    by_contra hn
    exact hi (by simp [mask_apply,hn])
  have hi' : residue O (x i) ≠ 0 := by
    simpa [mask_apply,hip,red] using hi
  have hv : O.valuation (x i) = 1 :=
    (O.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hi')
  let v : I → K := fun i ↦ d i * x i
  have hbig : 1 ≤ O.valuation (v i) := by
    simp only [v,map_mul,hv,mul_one]
    exact (hp i).mp hip
  have hn : v ≠ 0 := by
    intro h0
    rw [h0, Pi.zero_apply, map_zero] at hbig
    exact one_pos.not_ge hbig
  obtain ⟨c,y,hy,hnz⟩ := primitive O v hn
  have hc : c ∈ O := by
    apply (O.valuation_le_one_iff _).mp
    have hl := O.valuation_le_one (y i)
    rw [hy, map_mul] at hl
    exact (mul_one (O.valuation c)).ge.trans
      ((mul_le_mul_of_nonneg_left hbig zero_le).trans hl)
  have hVy : liftVec O y ∈ V := by
    have eq : liftVec O y = (⟨c,hc⟩ : O) • v := funext hy
    rw [eq]
    exact V.smul_mem _ (hm (liftVec O x) hx)
  have hkeep : red O y ∈ keep (reduce O V) P := by
    refine ⟨(mem_reduce _ _ _).mpr ⟨y,hVy,rfl⟩, fun k hk ↦ ?_⟩
    apply (residue_eq_zero_iff _).mpr
    apply (O.valuation_lt_one_iff _).mpr
    rw [hy, show v k = d k * (x k:K) from rfl, map_mul, map_mul]
    exact lt_of_le_of_lt
      ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hc)).trans
        (mul_le_of_le_one_right' (O.valuation_le_one (x k))))
      (lt_of_not_ge (fun h' ↦ hk ((hp k).mpr h')))
  apply hnz
  apply ht _ hkeep
  intro k hk
  have h0 : y k = 0 := by
    apply Subtype.ext
    change (y k : K) = 0
    rw [hy]
    simp [v,hz k hk]
  simp [red,h0]

end ATG.Residue
