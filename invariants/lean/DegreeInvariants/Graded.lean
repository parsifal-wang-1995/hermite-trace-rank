module

public import DegreeInvariants.LinearRadicals

/-!
# Grading by subset size

Radical separation holds over the rational function field. It therefore
recovers integer polynomials of multiplicities, including separate
coefficients for different restriction sizes. The rank table of the
Tutte polynomial is the special case with a constant slope r/k on a
block of size k.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Density
open Polynomial

private theorem independent_polys {q : ℝ} (hq : 0 < q)
    (ht : Transcendental ℚ (q : ℂ)) (s : Finset Slope) (hne : s.Nonempty)
    (c : Slope → ℚ[X]) (hc : ∀ b ∈ s, c b ≠ 0) :
    ∑ b ∈ s, (aeval (q : ℂ) (c b)) * (part q b : ℂ) ≠ 0 := by
  let g : ℚ[X] →+* ℂ := (aeval (q : ℂ) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp ht
  let φ : F →+* ℂ := IsFractionRing.lift hg
  let _ : Algebra F ℂ := φ.toAlgebra
  let _ : CharZero F := φ.charZero
  have ev (P : ℚ[X]) : φ (ι P) = (aeval (q : ℂ)) P :=
    IsFractionRing.lift_algebraMap hg P
  let a : Slope → ℂ := fun b => g (c b) * (part q b : ℂ)
  have hpart (b : Slope) : (part q b : ℂ)^2 = φ (ι (line b.val)) := by
    rw [ev,← Complex.ofReal_pow,part, Real.sq_sqrt (base_pos hq b).le]
    simp [line]
  have hn (b : Slope) (hb : b ∈ s) : g (c b) ≠ 0 := (map_ne_zero_iff g hg).mpr (hc b hb)
  have hnz (b : Slope) (hb : b ∈ s) : a b ≠ 0 := by
    apply mul_ne_zero (hn b hb)
    exact_mod_cast (show 0 < part q b from Real.sqrt_pos_of_pos (base_pos hq b)).ne'
  have hsq (b : Slope) : a b^2 ∈ Set.range (algebraMap F ℂ) := by
    refine ⟨(ι (c b))^2 * ι (line b.val),?_⟩
    change φ _ = (g (c b) * (part q b : ℂ))^2
    rw [map_mul,map_pow,ev,mul_pow,hpart]
    rfl
  have hsep (b : Slope) (hb : b ∈ s) (d : Slope) (hd : d ∈ s) (hbd : b ≠ d) :
      a b*a d ∉ Set.range (algebraMap F ℂ) := by
    rintro ⟨y,hy⟩
    change φ y = g (c b) * (part q b : ℂ) * (g (c d) * (part q d : ℂ)) at hy
    have he : φ (y / (ι (c b) * ι (c d))) = (part q b : ℂ) * (part q d : ℂ) := by
      rw [map_div₀, map_mul,hy,show φ (ι (c b)) = g (c b) from ev _,
        show φ (ι (c d)) = g (c d) from ev _]
      rw [div_eq_iff (mul_ne_zero (hn b hb) (hn d hd))]
      ring
    apply hbd
    apply Subtype.ext
    apply square_class (one_ne_zero : (1:ℚ) ≠ 0) (y / (ι (c b) * ι (c d)))
    apply φ.injective
    rw [map_pow,he,mul_pow,hpart,hpart,map_one,one_mul,map_mul ι,map_mul φ]
  exact no_radical_sum_closed F a s hne hnz hsq hsep

/-- Recover every polynomial coefficient, including multiplicities. -/
theorem polynomial_reading {q : ℝ} (hq : 0 < q) (ht : Transcendental ℚ (q : ℂ))
    (s : Finset Slope) (A B : Slope → ℚ[X])
    (h : (∑ b ∈ s, aeval (q : ℂ) (A b) * (part q b : ℂ)) =
          ∑ b ∈ s, aeval (q : ℂ) (B b) * (part q b : ℂ)) :
    ∀ b ∈ s, A b = B b := by
  classical
  intro b hb
  by_contra ne
  let T := s.filter (fun b => A b - B b ≠ 0)
  have hT : T.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,sub_ne_zero.mpr ne⟩⟩
  apply independent_polys hq ht T hT (fun b => A b - B b)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_subset (show T ⊆ s from Finset.filter_subset _ _) _]
  · simp only [map_sub,sub_mul,Finset.sum_sub_distrib,sub_eq_zero,h]
  · intro i hi hni
    have eq : A i - B i = 0 := by
      by_contra n
      exact hni (Finset.mem_filter.mpr ⟨hi,n⟩)
    rw [eq,map_zero,zero_mul]

def coefficients (K : Finset ℕ) (f : ℕ → Slope → ℕ) (b : Slope) : ℚ[X] :=
  ∑ k ∈ K, C (f k b : ℚ) * X^k

def graded (q : ℝ) (K : Finset ℕ) (s : Finset Slope) (f : ℕ → Slope → ℕ) : ℝ :=
  ∑ b ∈ s, (∑ k ∈ K, (f k b : ℝ) * q^k) * part q b

private theorem graded_complex (q : ℝ) (K : Finset ℕ) (s : Finset Slope)
    (f : ℕ → Slope → ℕ) :
    (graded q K s f : ℂ) =
      ∑ b ∈ s, aeval (q : ℂ) (coefficients K f b) * (part q b : ℂ) := by
  simp [graded,coefficients]

theorem graded_recovery (K : Finset ℕ) (s : Finset Slope) (f g : ℕ → Slope → ℕ)
    (h : graded (Real.exp (-2)) K s f = graded (Real.exp (-2)) K s g) :
    ∀ k ∈ K, ∀ b ∈ s, f k b = g k b := by
  have ht := scale_transcendental_rat
  have hc := congrArg Complex.ofReal h
  rw [graded_complex,graded_complex] at hc
  intro k hk b hb
  have eq := polynomial_reading (Real.exp_pos _) ht s _ _ hc b hb
  have key := congrArg (fun p : ℚ[X] => p.coeff k) eq
  simpa [coefficients,coeff_C_mul_X_pow,hk] using key

/-- Decoding after the uniformizing change of columns. The field
construction itself is separate from this exact inversion statement. -/
theorem rank_counts (K : Finset ℕ) (s : Finset Slope) (f g : ℕ → Slope → ℕ)
    (A B : ℕ → ℕ → ℕ)
    (h : graded (Real.exp (-2)) K s f = graded (Real.exp (-2)) K s g)
    {k r : ℕ} (hk : k ∈ K) (hp : 0 < k) {b : Slope} (hb : b ∈ s)
    (ef : f k b = k * A k r) (eg : g k b = k * B k r) :
    A k r = B k r :=
  Nat.mul_left_cancel hp (ef.symm.trans ((graded_recovery K s f g h k hk b hb).trans eg))

end DegreeInvariants.Density
