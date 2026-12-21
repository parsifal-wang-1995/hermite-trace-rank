module

public import DegreeInvariants.GapPolynomials
public import DegreeInvariants.ExactMultisets

/-!
# Exact recovery of a multiset of marked Smith polynomials

Each input is an array of multiplicities in degrees 0 through D-1.
The new sheet contributes one constant term. The square root has
the center size as its prefactor inside the radical.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Gap
open Polynomial

variable {D : ℕ}

def size (v : ListOfOrders D) := 1 + ∑ i, v i

def profile (q : ℝ) (v : ListOfOrders D) : ℝ :=
  1 + q^D * ∑ i, (v i : ℝ)*q^(i : ℕ)

def price (q : ℝ) (v : ListOfOrders D) := Real.sqrt ((size v : ℝ) * profile q v)

def reading (q : ℝ) (L : Multiset (ListOfOrders D)) : ℝ := (L.map (price q)).sum

theorem size_pos (v : ListOfOrders D) : 0 < size v := Nat.add_pos_left Nat.one_pos _

theorem profile_pos {q : ℝ} (hq : 0 < q) (v : ListOfOrders D) :
    0 < profile q v := by
  unfold profile
  positivity

theorem price_pos {q : ℝ} (hq : 0 < q) (v : ListOfOrders D) :
    0 < price q v :=
  Real.sqrt_pos_of_pos (mul_pos (Nat.cast_pos.mpr (size_pos _)) (profile_pos hq _))

private theorem eval_marked (q : ℝ) (v : ListOfOrders D) :
    aeval (q : ℂ) (marked v) = (profile q v : ℂ) := by
  simp [marked,series,profile]

theorem independent (hD : 0 < D) {q : ℝ} (hq : 0 < q)
    (ht : Transcendental ℤ (q : ℂ)) (s : Finset (ListOfOrders D)) (hne : s.Nonempty)
    (c : ListOfOrders D → ℤ) (hc : ∀ b ∈ s, c b ≠ 0) :
    ∑ b ∈ s, (c b : ℝ) * price q b ≠ 0 := by
  let g : ℤ[X] →+* ℂ := (aeval (q : ℂ) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp ht
  let φ : Frac →+* ℂ := IsFractionRing.lift hg
  let _ : Algebra Frac ℂ := φ.toAlgebra
  let _ : CharZero Frac := φ.charZero
  have ev (P : ℤ[X]) : φ (inc P) = (aeval (q : ℂ)) P :=
    IsFractionRing.lift_algebraMap hg P
  let a : ListOfOrders D → ℂ := fun b => ((c b : ℝ) * price q b : ℝ)
  let m : ListOfOrders D → ℤ := fun b => c b ^ 2 * size b
  have hm (b : ListOfOrders D) (hb : b ∈ s) : m b ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hc b hb)) (by exact_mod_cast (size_pos b).ne')
  have hsq (b : ListOfOrders D) : a b ^ 2 = φ (inc (C (m b) * marked b)) := by
    rw [ev, map_mul, aeval_C, eval_marked]
    dsimp only [a,m,price]
    rw [← Complex.ofReal_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (profile_pos hq b).le)]
    simp [mul_assoc]
  have hnz (b : ListOfOrders D) (hb : b ∈ s) : a b ≠ 0 := by
    have hmul := mul_ne_zero (Int.cast_ne_zero (α := ℝ) |>.mpr (hc b hb))
      (price_pos hq b).ne'
    dsimp only [a]
    exact_mod_cast hmul
  have hsep (b : ListOfOrders D) (hb : b ∈ s) (d : ListOfOrders D) (hd : d ∈ s)
      (hbd : b ≠ d) : a b*a d ∉ Set.range (algebraMap Frac ℂ) := by
    rintro ⟨y,hy⟩
    change φ y = a b*a d at hy
    apply hbd
    apply gap_separation hD (mul_ne_zero (hm b hb) (hm d hd)) y
    apply φ.injective
    rw [map_pow,hy,mul_pow,hsq,hsq,← map_mul φ,← map_mul inc,map_mul C (m b) (m d)]
    congr 2
    ring
  intro rel
  apply no_radical_sum_closed Frac a s hne hnz
    (fun b => ⟨inc (C (m b) * marked b),(hsq b).symm⟩) hsep
  change (∑ b ∈ s, (((c b : ℝ) * price q b : ℝ) : ℂ)) = 0
  rw [← Complex.ofReal_sum,rel,Complex.ofReal_zero]

theorem recover (hD : 0 < D) {q : ℝ} (hq : 0 < q) (ht : Transcendental ℤ (q : ℂ)) :
    Function.Injective (reading (D := D) q) := by
  intro A B
  exact exact_multisets (price q) (P := fun _ => True) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun T hn _ => independent hD hq ht T hn)

theorem gap_midpoint (hD : 0 < D) :
    Function.Injective (reading (D := D) (Real.exp (-2))) :=
  recover hD (Real.exp_pos _) scale_transcendental

end DegreeInvariants.Gap
