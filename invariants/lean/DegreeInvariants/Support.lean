module

public import DegreeInvariants.Interpolation

@[expose] public section

/-!
# Inverting a rank profile on marked coefficient directions

The imported geometric input is specified by the predicate ComponentCount,
not by a new axiom. It is derived from Khovanskii's theorem in the paper.
The finite-algebra rank step, separation from the rational saturation, and
uniqueness up to a common integral change of basis are proved below.
-/

noncomputable section
open Module
namespace DegreeInvariants

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W]
  [Module ℤ U] [Module ℤ W]

/-- Numerical input from the component theorem for a lifted torus curve.
The full-span case uses the least positive denominator q of the weight.
In the other case the saturated mixed volume of the maximal tight family
is V/q and its dimension s is strictly smaller than n. -/
def ComponentCount (L : Submodule ℤ W) (w : W) (n h D r : ℕ) : Prop :=
  (∃ q : ℕ, 0 < q ∧ q • w ∈ L ∧ (∀ e : ℕ, 0 < e → e • w ∈ L → q ≤ e) ∧
    q * r = h ^ n * D) ∨
  ((∀ q : ℕ, 0 < q → q • w ∉ L) ∧
    ∃ s V q : ℕ, s < n ∧ V ≤ D ∧ 0 < q ∧ q * r = h ^ s * V)

/-- Arithmetic of the factor count, with no rank assumption. -/
theorem count_dichotomy {L : Submodule ℤ W} {w : W} {n h D r : ℕ}
    (hh : 2 ≤ h) (data : ComponentCount L w n h D r) :
    (w ∈ L ∧ r = h ^ n * D) ∨ (w ∉ L ∧ 2 * r ≤ h ^ n * D) := by
  rcases data with ⟨q,hq,multiple,least,count⟩ | ⟨outside,s,V,q,hs,hV,hq,count⟩
  · by_cases hw : w ∈ L
    · have hb := least 1 (by decide) (by simpa using hw)
      have eq : q = 1 := by omega
      exact .inl ⟨hw,by simpa [eq] using count⟩
    · have htwo : 2 ≤ q := by
        by_contra! hlt
        have eq : q = 1 := by omega
        exact hw (by simpa [eq] using multiple)
      exact .inr ⟨hw, (Nat.mul_le_mul_right r htwo).trans_eq count⟩
  · have hw : w ∉ L := by simpa using outside 1 (by decide)
    have bound : r ≤ h ^ s * V := by
      rw [← count]
      exact Nat.le_mul_of_pos_left r hq
    refine .inr ⟨hw, ?_⟩
    calc
      2 * r ≤ h * (h ^ s * V) := Nat.mul_le_mul hh bound
      _ = h ^ (s+1) * V := by rw [pow_succ]; ring
      _ ≤ h ^ n * D := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hs) hV

/-- Ordinary rank profile with a separately specified component input. -/
def RankData (L : Submodule ℤ W) (w : W) (n h D R : ℕ) : Prop :=
  ∃ r, ComponentCount L w n h D r ∧ R + r = 2 * (h ^ n * D)

/-- This step invokes the proved exact rank formula for separable field factors. -/
theorem rank_of_components {K : Type*} [Field K] [Infinite K]
    {I : Type} [Fintype I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
    [∀ i, FiniteDimensional K (F i)] [∀ i, Algebra.IsSeparable K (F i)]
    {L : Submodule ℤ W} {w : W} {n h D R : ℕ}
    (hdim : finrank K (∀ i,F i) = h ^ n * D)
    (count : ComponentCount L w n h D (Fintype.card I))
    (r : ExactRank K (∀ i, F i) R) :
    RankData L w n h D R := by
  have exact' := multiplication_exact K F
  have hi := r.2 _ exact'.1
  have lo := multiplication_lower r.1
  have le : Fintype.card I ≤ finrank K (∀ i,F i) := by
    rw [Module.finrank_pi_fintype]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (f := fun _i : I => 1) (g := fun i => finrank K (F i)) (fun _ _ => Module.finrank_pos)
  exact ⟨Fintype.card I,count,by omega⟩

theorem rank_dichotomy {L : Submodule ℤ W} {w : W} {n h D R : ℕ}
    (hh : 2 ≤ h) (a : RankData L w n h D R) :
    (w ∈ L ∧ R = h ^ n * D) ∨ (w ∉ L ∧ 3 * (h ^ n * D) ≤ 2 * R) := by
  obtain ⟨r,c,hR⟩ := a
  rcases count_dichotomy hh c with ⟨hw,he⟩ | ⟨hw,hg⟩
  · exact .inl ⟨hw,by omega⟩
  · exact .inr ⟨hw,by omega⟩

theorem inverse_support {L : Submodule ℤ W} {w : W} {n h D R : ℕ}
    (hh : 2 ≤ h) (hd : 0 < D) (a : RankData L w n h D R) :
    R = h ^ n * D ↔ w ∈ L := by
  have pos : 0 < h ^ n * D := Nat.mul_pos (pow_pos (by omega) _) hd
  rcases rank_dichotomy hh a with ⟨hw,he⟩ | ⟨hw,hg⟩
  · exact iff_of_true he hw
  · exact iff_of_false (by omega) hw

theorem minimum_iff {L : Submodule ℤ W} {n h D : ℕ} (hh : 2 ≤ h)
    (hd : 0 < D) {f : W → ℕ} (a : ∀ w, RankData L w n h D (f w)) (w : W) :
    f w = f 0 ↔ w ∈ L := by
  rw [(inverse_support hh hd (a 0)).mpr L.zero_mem]
  exact inverse_support hh hd (a w)

/-- Two injective exponent matrices presenting the same lattice differ by
an integral change of basis on the variable side. -/
theorem equal_ranges {M P : U →ₗ[ℤ] W} (hm : Function.Injective M)
    (hp : Function.Injective P) (r : M.range = P.range) :
    ∃ g : U ≃ₗ[ℤ] U, ∀ x, M (g x) = P x := by
  let e := LinearEquiv.ofInjective M hm
  let f := LinearEquiv.ofInjective P hp
  let i := LinearEquiv.ofEq P.range M.range r.symm
  refine ⟨(f.trans i).trans e.symm, fun x => ?_⟩
  change M (e.symm (i (f x))) = P x
  rw [← LinearEquiv.ofInjective_apply M (h := hm)]
  change ((e (e.symm (i (f x)))) : W) = P x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearEquiv.coe_ofEq_apply r.symm (f x)

/-- Even the marked minimum loci suffice. The two degrees can be different
in the hypotheses, and neither oracle has to supply the lattice itself. -/
theorem recover_supports {M P : U →ₗ[ℤ] W}
    (hm : Function.Injective M) (hp : Function.Injective P)
    {n h D D' : ℕ} (hh : 2 ≤ h) (hd : 0 < D) (hd' : 0 < D')
    {f g : W → ℕ} (af : ∀ w, RankData M.range w n h D (f w))
    (ag : ∀ w, RankData P.range w n h D' (g w))
    (same : ∀ w, f w = f 0 ↔ g w = g 0) :
    ∃ e : U ≃ₗ[ℤ] U, ∀ x, M (e x) = P x := by
  apply equal_ranges hm hp
  ext w
  exact (minimum_iff hh hd af w).symm.trans ((same w).trans (minimum_iff hh hd' ag w))

end DegreeInvariants
