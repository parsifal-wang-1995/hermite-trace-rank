module

public import DegreeInvariants.Binary
public import DegreeInvariants.Radicals
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# One exact exponential sum separates multisets of blocks

This is the scalar inverse argument in Theorem 4. We first prove injectivity
over the values of any positive transcendental number. We then specialize to
the exponential dictated by the normalized valuation scale.
-/

noncomputable section
open Polynomial

namespace DegreeInvariants

/-- Contribution of one block to the exponentiated midpoint value. -/
def mass (x : ℝ) (b : Block) : ℝ :=
  Real.sqrt ((b.val.card : ℝ) * ∑ i ∈ b.val, x ^ i)

private theorem mass_pos {x : ℝ} (h : 0 < x) (b : Block) : 0 < mass x b := by
  have bn : b.val.Nonempty := ⟨0,b.property⟩
  exact Real.sqrt_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr bn))
    (Finset.sum_pos (fun i _ => pow_pos h i) bn))

private theorem mass_sq {x : ℝ} (h : 0 < x) (b : Block) :
    mass x b ^ 2 = (b.val.card : ℝ) * ∑ i ∈ b.val, x ^ i := by
  exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
    (fun i _ => pow_nonneg h.le i)))

private theorem eval_poly {x : ℂ} (b : Block) :
    (aeval x) (poly b) = ∑ i ∈ b.val, x ^ i := by
  simp [poly, map_sum]

theorem mass_sum_ne_zero {x : ℝ} (hx : 0 < x) (ht : Transcendental ℤ (x : ℂ))
    (s : Finset Block) (hne : s.Nonempty) (c : Block → ℤ)
    (hc : ∀ b ∈ s, c b ≠ 0) : ∑ b ∈ s, (c b : ℝ) * mass x b ≠ 0 := by
  let g : ℤ[X] →+* ℂ := (aeval (x : ℂ) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp ht
  let φ : Frac →+* ℂ := IsFractionRing.lift hg
  let _ : Algebra Frac ℂ := φ.toAlgebra
  let _ : CharZero Frac := φ.charZero
  have ev (P : ℤ[X]) : φ (inc P) = (aeval (x : ℂ)) P :=
    IsFractionRing.lift_algebraMap hg P
  let a : Block → ℂ := fun b => ((c b : ℝ) * mass x b : ℝ)
  let m : Block → ℤ := fun b => c b ^ 2 * b.val.card
  have hm (b : Block) (hb : b ∈ s) : m b ≠ 0 := by
    have hn : b.val.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0,b.property⟩
    exact mul_ne_zero (pow_ne_zero _ (hc b hb)) (by exact_mod_cast hn)
  have hsq (b : Block) : a b ^ 2 = φ (inc (C (m b) * poly b)) := by
    rw [ev, map_mul, aeval_C, eval_poly]
    dsimp only [a,m]
    rw [← Complex.ofReal_pow, mul_pow, mass_sq hx]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Complex.ofReal_sum, eq_intCast, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast]
    ring
  have hnz (b : Block) (hb : b ∈ s) : a b ≠ 0 := by
    have hmul := mul_ne_zero (Int.cast_ne_zero (α := ℝ) |>.mpr (hc b hb))
      (mass_pos hx b).ne'
    dsimp only [a]
    exact_mod_cast hmul
  have hsep (b : Block) (hb : b ∈ s) (d : Block) (hd : d ∈ s) (hbd : b ≠ d) :
      a b * a d ∉ Set.range (algebraMap Frac ℂ) := by
    rintro ⟨y,hy⟩
    change φ y = a b * a d at hy
    apply hbd
    apply weighted_square (m b * m d) (mul_ne_zero (hm b hb) (hm d hd)) y
    apply φ.injective
    rw [map_pow, hy, mul_pow, hsq, hsq, ← map_mul φ, ← map_mul inc,
      map_mul C (m b) (m d)]
    congr 2
    ring
  intro rel
  apply no_radical_sum_closed Frac a s hne hnz
    (fun b => ⟨inc (C (m b) * poly b), (hsq b).symm⟩) hsep
  change (∑ b ∈ s, (((c b : ℝ) * mass x b : ℝ) : ℂ)) = 0
  rw [← Complex.ofReal_sum, rel, Complex.ofReal_zero]

/-- Number of individual orders, with repeated blocks included. -/
def blockSize (L : Multiset Block) : ℕ := (L.map fun b => b.val.card).sum

/-- Cancel equal blocks on the two sides and bound the weighted size of
the remaining integral relation. -/
theorem relation_of_collision (x : ℝ) {A B : Multiset Block} (neAB : A ≠ B)
    (h : (A.map (mass x)).sum = (B.map (mass x)).sum) :
    ∃ (T : Finset Block) (c : Block → ℤ), T.Nonempty ∧ (∀ b ∈ T, c b ≠ 0) ∧
      (∑ b ∈ T, (c b).natAbs * b.val.card) ≤ blockSize A + blockSize B ∧
      (∑ b ∈ T, (c b:ℝ) * mass x b) = 0 := by
  classical
  let S := A.toFinset ∪ B.toFinset
  let c (b : Block) : ℤ := A.count b - (B.count b : ℤ)
  have count (L : Multiset Block) (hL : L.toFinset ⊆ S) :
      (L.map (mass x)).sum = ∑ b ∈ S, (L.count b : ℝ) * mass x b := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hL ?_
    intro b _ hb
    rw [Multiset.count_eq_zero.mpr (by simpa using hb), Nat.cast_zero, zero_mul]
  have sum0 : ∑ b ∈ S, (c b : ℝ) * mass x b = 0 := by
    simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [← count A Finset.subset_union_left, ← count B Finset.subset_union_right]
    exact sub_eq_zero.mpr h
  obtain ⟨b,ne⟩ := not_forall.mp (mt Multiset.ext.mpr neAB)
  have hb : b ∈ S := by
    by_contra nh
    simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at nh
    exact ne ((Multiset.count_eq_zero.mpr nh.1).trans (Multiset.count_eq_zero.mpr nh.2).symm)
  let T := S.filter fun i => c i ≠ 0
  have htne : T.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,sub_ne_zero.mpr (by exact_mod_cast ne)⟩⟩
  refine ⟨T,c,htne,fun i hi => (Finset.mem_filter.mp hi).2,?_,?_⟩
  · have size (L : Multiset Block) (hL : L.toFinset ⊆ S) :
        blockSize L = ∑ b ∈ S, L.count b * b.val.card := by
      rw [blockSize,Finset.sum_multiset_map_count]
      simp only [smul_eq_mul]
      refine Finset.sum_subset hL ?_
      intro b _ hb
      rw [Multiset.count_eq_zero.mpr (by simpa using hb),zero_mul]
    rw [size A Finset.subset_union_left, size B Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply (Finset.sum_le_sum_of_subset_of_nonneg (show T ⊆ S from Finset.filter_subset _ _)
      (by intros; exact Nat.zero_le _)).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    simpa [c] using Int.natAbs_sub_le (A.count i:ℤ) (B.count i:ℤ)
  rw [Finset.sum_subset (show T ⊆ S from Finset.filter_subset _ _) _]
  · exact sum0
  · intro j hj hnj
    have hz : c j = 0 := by
      by_contra nz
      exact hnj (Finset.mem_filter.mpr ⟨hj,nz⟩)
    rw [hz,Int.cast_zero,zero_mul]

/-- Exact recovery with multiplicities, given a positive transcendental base. -/
theorem recover_at_transcendental {x : ℝ} (hx : 0 < x)
    (ht : Transcendental ℤ (x : ℂ)) :
    Function.Injective (fun L : Multiset Block => (L.map (mass x)).sum) := by
  intro A B h
  by_contra ne
  obtain ⟨T,c,hT,hc,_,eq⟩ := relation_of_collision x ne h
  exact mass_sum_ne_zero hx ht T hT c hc eq

end DegreeInvariants
