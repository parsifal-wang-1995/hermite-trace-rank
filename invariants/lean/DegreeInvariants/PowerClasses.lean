module

public import DegreeInvariants.RootIndependence

/-!
# Classes of integer fiber sizes at a rational site

For coprime u,v the numbers k^(u/v), for distinct positive v-th
power-free k, are linearly independent over Q. We work with the
real powers themselves.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Finset

variable {k j u v : ℕ}

def Free (v k : ℕ) := 0 < k ∧ ∀ m : ℕ, m^v ∣ k → m = 1

def radical (v k : ℕ) : ℝ := (k:ℝ) ^ ((v:ℝ)⁻¹)

def weight (u v k : ℕ) : ℝ := radical v k ^ u

theorem weight_value (u v k : ℕ) : weight u v k = (k:ℝ) ^ ((u:ℝ) / v) := by
  rw [weight,radical,← Real.rpow_mul_natCast (by positivity),div_eq_mul_inv,mul_comm]

theorem radical_pos (hk : 0 < k) (v : ℕ) : 0 < radical v k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

theorem radical_pow (hv : 0 < v) (k : ℕ) : radical v k ^ v = k :=
  Real.rpow_inv_natCast_pow (by positivity) hv.ne'

theorem rational_coprime {x : ℝ} (hx : x ≠ 0) (hc : u.Coprime v)
    (hu : RationalValue (x^u)) (hv : RationalValue (x^v)) : RationalValue x := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a^(Nat.gcdA u v)*b^(Nat.gcdB u v),?_⟩
  rw [Rat.cast_mul,Rat.cast_zpow,Rat.cast_zpow,← ha,← hb,
    ← zpow_natCast,← zpow_natCast x v,← zpow_mul,← zpow_mul,← zpow_add₀ hx,
    ← Nat.gcd_eq_gcd_ab,hc.gcd_eq_one,Int.natCast_one,zpow_one]

theorem rational_quotient (hv : 0 < v) (hk : Free v k) (hj : Free v j)
    (h : RationalValue (radical v k / radical v j)) : k = j := by
  obtain ⟨q,hq⟩ := h
  have hp : 0 < q := (Rat.cast_pos (K := ℝ)).mp
    (hq ▸ div_pos (radical_pos hk.1 v) (radical_pos hj.1 v))
  have hrat : radical v k / radical v j = (q.num.natAbs : ℝ) / q.den := by
    rw [hq, Rat.cast_def,← Int.cast_natCast (R := ℝ) q.num.natAbs, Int.natCast_natAbs,
      abs_of_pos (Rat.num_pos.mpr hp)]
  have he : k*q.den^v = q.num.natAbs^v*j := by
    have h₁ := congrArg (fun x : ℝ ↦ x^v) hrat
    rw [div_pow,radical_pow hv,radical_pow hv,div_pow,div_eq_div_iff
      (by exact_mod_cast hj.1.ne') (pow_ne_zero _ (by exact_mod_cast q.den_nz))] at h₁
    exact_mod_cast h₁
  have hcop := q.reduced.pow v v
  have m := hk.2 q.num.natAbs (hcop.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _))
  have n := hj.2 q.den (hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _))
  simpa [m,n] using he

theorem weight_independent (hv : 0 < v) (hc : u.Coprime v) (S : Finset ℕ)
    (hf : ∀ i ∈ S, Free v i) :
    LinearIndependent ℚ (fun i : S ↦ weight u v i) := by
  apply power_independent hv
  · exact fun i ↦ pow_pos (radical_pos (hf i i.property).1 _) _
  · intro i
    refine ⟨(i.val:ℚ)^u,?_⟩
    rw [weight,← pow_mul,mul_comm,pow_mul,radical_pow hv,Rat.cast_pow,Rat.cast_natCast]
  intro i j hne h
  have hi := hf i i.property
  have hj := hf j j.property
  apply hne
  apply Subtype.ext
  apply rational_quotient hv hi hj
  apply rational_coprime (div_pos (radical_pos hi.1 v) (radical_pos hj.1 v)).ne' hc
  · rw [div_pow]
    exact h
  exact ⟨(i.val:ℚ)/j.val,by rw [div_pow,radical_pow hv,radical_pow hv,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast]⟩

theorem weight_class (hv : 0 < v) (u k m : ℕ) :
    weight u v (k*m^v) = weight u v k * (m:ℝ)^u := by
  have h : radical v (k*m^v) = radical v k * m := by
    apply (pow_left_inj₀ (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) hv.ne').mp
    rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hv.ne',
      Real.rpow_inv_natCast_pow (by positivity) hv.ne',Nat.cast_mul,Nat.cast_pow]
  rw [weight,h,mul_pow,weight]

end DegreeInvariants.FiberPowers
