module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independence of square roots

A short proof of the special case of the radical independence theorem needed
here. The summands absorb their integer coefficients. If all their squares
are in a base field and no pair product is in it, no nonempty sum vanishes.
-/

noncomputable section
namespace DegreeInvariants

section
variable {E ι : Type*} [Field E]

private theorem sign_of_square {F : Type*} [Field F] [Algebra F E] (σ : E ≃ₐ[F] E) {x : E}
    (hx : x^2 ∈ Set.range (algebraMap F E)) : σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  obtain ⟨c,hc⟩ := hx
  rw [← map_pow, ← hc, σ.commutes]

/-- A Galois automorphism separates any two terms. Adding the transformed
relation to the original restricts it to a smaller support. -/
theorem no_radical_sum (F : Type*) [Field F] [CharZero E] [Algebra F E] [IsGalois F E]
    (a : ι → E) (s : Finset ι)
    (hne : s.Nonempty)
    (hnz : ∀ i ∈ s, a i ≠ 0)
    (hsq : ∀ i ∈ s, (a i)^2 ∈ Set.range (algebraMap F E))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j ∉ Set.range (algebraMap F E)) :
    ∑ i ∈ s, a i ≠ 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i,hi⟩ := hne
    by_cases more : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,hji⟩ := more
      have notfixed := hsep j hj i hi hji
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at notfixed
      obtain ⟨σ,hm⟩ := not_forall.mp notfixed
      rw [map_mul] at hm
      let t := s.filter fun l => σ (a l) = a l
      have ht : t ⊆ s := Finset.filter_subset _ _
      have het : t.Nonempty ∧ t ⊂ s := by
        rw [Finset.ssubset_iff_of_subset ht]
        rcases sign_of_square σ (hsq i hi) with h | h
        · have hn : σ (a j) ≠ a j := fun e => hm (by rw [e,h])
          exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩, j,hj,
            fun e => hn (Finset.mem_filter.mp e).2⟩
        · have hn : σ (a i) ≠ a i := by
            intro e
            rw [e] at h
            exact hnz i hi (CharZero.neg_eq_self_iff.mp h.symm)
          rcases sign_of_square σ (hsq j hj) with g | g
          · exact ⟨⟨j, Finset.mem_filter.mpr ⟨hj,g⟩⟩, i,hi,
              fun e => hn (Finset.mem_filter.mp e).2⟩
          · exact (hm (by rw [g,h,neg_mul_neg])).elim
      intro zero
      have z : (2:E) * (∑ l ∈ t, a l) = 0 := by
        calc
          _ = ∑ l ∈ s, (σ (a l) + a l) := by
            rw [show t = s.filter (fun l => σ (a l) = a l) from rfl,
              Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            split_ifs with h
            · rw [h, two_mul]
            · rw [(sign_of_square σ (hsq l hl)).resolve_left h, mul_zero, neg_add_cancel]
          _ = 0 := by rw [Finset.sum_add_distrib, ← map_sum, zero, map_zero, add_zero]
      exact ih t het.2 het.1 (fun l hl => hnz l (ht hl))
        (fun l hl => hsq l (ht hl)) (fun l hl m hm' => hsep l (ht hl) m (ht hm'))
        ((mul_eq_zero.mp z).resolve_left two_ne_zero)
    · have hs : s = {i} := by
        ext j
        rw [Finset.mem_singleton]
        exact ⟨fun h => Classical.byContradiction fun h' => more ⟨j,h,h'⟩, fun e => e.symm ▸ hi⟩
      rw [hs, Finset.sum_singleton]
      exact hnz i hi
end

/-- The ambient field need not itself be algebraic over the base. -/
theorem no_radical_sum_closed {L ι : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (F : Type*) [Field F] [CharZero F] [Algebra F L]
    (a : ι → L) (s : Finset ι) (hne : s.Nonempty)
    (hnz : ∀ i ∈ s, a i ≠ 0)
    (hsq : ∀ i, (a i)^2 ∈ Set.range (algebraMap F L))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j ∉ Set.range (algebraMap F L)) :
    ∑ i ∈ s, a i ≠ 0 := by
  let E := algebraicClosure F L
  let b : ι → E := fun i => ⟨a i, mem_algebraicClosure_iff'.mpr (by
    apply IsIntegral.of_pow (n := 2) (by decide)
    obtain ⟨c,hc⟩ := hsq i
    rw [← hc]
    exact isIntegral_algebraMap)⟩
  have hb (i : ι) : E.val (b i) = a i := rfl
  let _ : CharZero E := (algebraMap E L).charZero
  intro he
  refine no_radical_sum F b s hne ?_ ?_ ?_ ?_
  · intro i hi e
    exact hnz i hi (by rw [← hb,e,map_zero])
  · intro i _
    obtain ⟨c,hc⟩ := hsq i
    refine ⟨c, E.val.injective ?_⟩
    change E.val (algebraMap F E c) = E.val (b i ^ 2)
    rw [E.val.commutes, map_pow, hb, hc]
  · rintro i hi j hj hij ⟨c,hc⟩
    exact hsep i hi j hj hij ⟨c, by rw [← E.val.commutes c, hc, map_mul, hb, hb]⟩
  · apply E.val.injective
    rw [map_sum, map_zero]
    exact he

end DegreeInvariants
