module

public import DegreeInvariants.PolynomialPrime
public import DegreeInvariants.LinearRadicals
public import Mathlib.RingTheory.IntegralDomain

/-!
# Square-class separation at the ordinary prime scale

For b = a/(a+c) the rational radicand at p is
(a+c)(a p²+c) divided by ((a+c)p)². Equality of square
classes forces a small common divisor. This is where the polynomial
prime bound enters.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Density
open Windows

private theorem split_square {x y : ℕ} (hx : 0 < x) (h : IsSquare (x*y)) :
    ∃ D : ℕ, 0 < D ∧ D ∣ x ∧ D ∣ y ∧ ∃ z, x = D*z^2 := by
  let D := x.gcd y
  have hd : 0 < D := Nat.gcd_pos_of_pos_left y hx
  have h₁ : D ∣ x := Nat.gcd_dvd_left _ _
  have h₂ : D ∣ y := Nat.gcd_dvd_right _ _
  refine ⟨D,hd,h₁,h₂,?_⟩
  obtain ⟨a,b,hc,ha,hb⟩ := Nat.exists_coprime x y
  change x = a*D at ha
  change y = b*D at hb
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have e : (a*b)*D^2 = z^2 := by rw [← hz,ha,hb]; ring
  have dv : D ∣ z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← e]; exact dvd_mul_left _ _)
  obtain ⟨t,ht⟩ := dv
  have h' : a*b = t^2 := by
    rw [ht,mul_pow,mul_comm (D^2)] at e
    exact Nat.mul_right_cancel (by positivity : 0 < D^2) e
  have hu : IsUnit (GCDMonoid.gcd a b) := Nat.isUnit_iff.mpr hc.gcd_eq_one
  obtain ⟨u,hu'⟩ := exists_eq_pow_of_mul_eq_pow hu h'
  exact ⟨u, by rw [ha,hu',mul_comm]⟩

variable {p n a b c d : ℕ}

def num (p a b : ℕ) : ℕ := (a+b)*(a*p^2+b)

private theorem divisor_bound {D : ℕ}
    (hm : a+b ≤ n) (hk : c+d ≤ n) (h : a*d ≠ c*b)
    (h₁ : D ∣ a*p^2+b) (h₂ : D ∣ ((a+b)*(c+d))*(c*p^2+d)) :
    D ≤ n^4 := by
  let m := (a+b)*(c+d)
  have h3 : D ∣ m*(a*d)+m*(a*c*p^2) := by
    convert dvd_mul_of_dvd_left h₂ a using 1
    unfold m
    ring
  have h4 : D ∣ m*(c*b)+m*(a*c*p^2) := by
    convert dvd_mul_of_dvd_left h₁ (m*c) using 1
    ring
  have hm' : 0 < m := Nat.mul_pos (by by_contra! e; simp_all) (by by_contra! e; simp_all)
  have hb : m ≤ n*n := Nat.mul_le_mul hm hk
  have bound {x y : ℕ} (hlt : x < y) (hy : y ≤ n*n)
      (hu : D ∣ m*y + m*(a*c*p^2)) (hv : D ∣ m*x + m*(a*c*p^2)) : D ≤ n^4 := by
    have hh := Nat.dvd_sub hu hv
    rw [Nat.add_sub_add_right] at hh
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hlt hm')) hh).trans
      ((Nat.sub_le _ _).trans ((Nat.mul_le_mul hb hy).trans_eq (by ring)))
  rcases lt_or_gt_of_ne h with lt|lt
  · exact bound lt (Nat.mul_le_mul (by omega) (by omega)) h4 h3
  · exact bound lt (Nat.mul_le_mul (by omega) (by omega)) h3 h4

theorem exceptional_of_square (ha : 0 < a) (hb : 0 < b) (hm : a+b ≤ n)
    (hk : c+d ≤ n) (h : a*d ≠ c*b) (hs : IsSquare (num p a b * num p c d)) :
    Exceptional n p := by
  have he : IsSquare ((a*p^2+b)*(((a+b)*(c+d))*(c*p^2+d))) := by
    convert hs using 1
    unfold num
    ring
  obtain ⟨D,hd,h₁,h₂,z,hz⟩ := split_square (by positivity : 0 < a*p^2+b) he
  exact ⟨a,Finset.mem_Icc.mpr ⟨ha,by omega⟩,b,Finset.mem_Icc.mpr ⟨hb,by omega⟩,
    D,Finset.mem_Icc.mpr ⟨hd,divisor_bound hm hk h h₁ h₂⟩,z,hz⟩

def Bounded (n : ℕ) (t : Slope) : Prop :=
  ∃ a b : ℕ, 0 < a+b ∧ a+b ≤ n ∧ t.val = (a : ℚ) / (a+b : ℕ)

def rad (p : ℕ) (t : Slope) : ℚ :=
  t.val + (1-t.val)/((p : ℚ)^2)

private theorem clear_rad {t : Slope} (hp : 0 < p) (hm : 0 < a+b)
    (ht : t.val = (a : ℚ) / (a+b : ℕ)) :
    (num p a b : ℚ) = rad p t * (((a+b : ℕ) : ℚ)*p)^2 := by
  have hm' : (0 : ℚ) < a + (b : ℚ) := by exact_mod_cast hm
  unfold rad num
  rw [ht]
  push_cast
  field_simp
  ring

private theorem interior_test {t v : Slope} (hp : 0 < p) (hgood : ¬Exceptional n p)
    (ht : Bounded n t) (hv : Bounded n v) (hpos : 0 < t.val) (hlt : t.val < 1)
    (hs : IsSquare (rad p t * rad p v)) : t = v := by
  obtain ⟨a,b,hm,h₁,ht⟩ := ht
  obtain ⟨c,d,hk,h₂,hv⟩ := hv
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => by simp [ht,e] at hpos
  have hb : 0 < b := Nat.pos_of_ne_zero fun e => by
    have a' : (a : ℚ) ≠ 0 := by positivity
    simp [ht,e,a'] at hlt
  by_contra h
  apply hgood
  apply exceptional_of_square ha hb h₁ h₂
  · intro e
    apply h
    apply Subtype.ext
    rw [ht,hv]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*(c+d) = c*(a+b) by linarith)
  · apply Rat.isSquare_natCast_iff.mp
    rw [Nat.cast_mul, clear_rad hp hm ht, clear_rad hp hk hv, mul_mul_mul_comm]
    exact hs.mul (IsSquare.mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)
      ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩))

/-- Distinct nonzero slopes have different square classes. The slope 1
is included as the representative of the rational class. -/
theorem separate {t v : Slope} (hp : 0 < p) (hgood : ¬ Exceptional n p)
    (ht : Bounded n t) (hv : Bounded n v) (hpos : 0 < t.val) (hvpos : 0 < v.val)
    (hs : IsSquare (rad p t * rad p v)) : t = v := by
  rcases t.property.2.eq_or_lt with h|h
  · rcases v.property.2.eq_or_lt with k|k
    · exact Subtype.ext (h.trans k.symm)
    · exact (interior_test hp hgood hv ht hvpos k (by rw [mul_comm]; exact hs)).symm
  exact interior_test hp hgood ht hv hpos h hs

end DegreeInvariants.Density
