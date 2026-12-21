module

public import DegreeInvariants.LatticeTests
public import DegreeInvariants.PowerClasses

/-!
# A single power sum records a histogram of bounded fractions

Use a positive q-th root with 2^q > D². Bounded positive fractions
are in distinct q-th power classes. The field trace then recovers
the sum of the integer coefficients at every ratio.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Dictionaries
open Finset FiberPowers
open scoped Classical

def Small (D : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a ≤ D ∧ 0 < b ∧ b ≤ D ∧ x = (a:ℝ)/b

def root (q : ℕ) (x : ℝ) : ℝ := x ^ ((q:ℝ)⁻¹)

variable {q D : ℕ} {x y : ℝ}

theorem small_free (hq : 0 < q) {k : ℕ} (hk : 0 < k) (hu : k < 2^q) : Free q k := by
  refine ⟨hk,fun m hd ↦ ?_⟩
  by_cases h : 2 ≤ m
  · exact False.elim (hu.not_ge ((Nat.pow_le_pow_left h q).trans (Nat.le_of_dvd hk hd)))
  have hp : 0 < m := by
    by_contra! h
    have hh := Nat.pos_of_dvd_of_pos hd hk
    simp [Nat.eq_zero_of_le_zero h,zero_pow hq.ne'] at hh
  omega

theorem Small.pos (hx : Small D x) : 0 < x := by
  obtain ⟨a,b,ha,_,hb,_,rfl⟩ := hx
  positivity

theorem root_pow (hq : 0 < q) {x : ℝ} (hx : 0 < x) : root q x ^ q = x :=
  Real.rpow_inv_natCast_pow hx.le hq.ne'

theorem roots_separate (hq : 0 < q) (hb : D^2 < 2^q) (hx : Small D x) (hy : Small D y)
    (h : RationalValue (root q x / root q y)) : x = y := by
  obtain ⟨a,b,ha,h₁,hb',h₂,rfl⟩ := hx
  obtain ⟨c,d,hc,h₃,hd,h₄,rfl⟩ := hy
  have hL := Nat.mul_pos ha hd
  have hR := Nat.mul_pos hc hb'
  rw [sq] at hb
  have ht : radical q (a*d) / radical q (c*b) =
      root q ((a:ℝ)/b) / root q ((c:ℝ)/d) := by
    have h₅ := radical_pos hL q
    have h₆ := radical_pos hR q
    have hr₁ : 0 < root q ((a:ℝ)/b) := Real.rpow_pos_of_pos (by positivity) _
    have hr₂ : 0 < root q ((c:ℝ)/d) := Real.rpow_pos_of_pos (by positivity) _
    apply (pow_left_inj₀ (div_pos h₅ h₆).le (div_pos hr₁ hr₂).le hq.ne').mp
    rw [div_pow,div_pow,radical_pow hq,radical_pow hq,root_pow hq (by positivity),
      root_pow hq (by positivity),Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast rational_quotient hq
    (small_free hq hL ((Nat.mul_le_mul h₁ h₄).trans_lt hb))
    (small_free hq hR ((Nat.mul_le_mul h₃ h₂).trans_lt hb)) (ht ▸ h)

variable {T : Type} [Fintype T]

def value (q : ℕ) (r : T → ℝ) (a : T → ℤ) : ℝ := ∑ t, (a t:ℝ)*root q (r t)

def atRatio (r : T → ℝ) (a : T → ℤ) (x : ℝ) := ∑ t, if r t = x then a t else 0

theorem collect (q : ℕ) (r : T → ℝ) (a : T → ℤ) :
    value q r a = ∑ t : ↥(univ.image r), (atRatio r a t : ℚ) • root q t := by
  change _ = ∑ t ∈ (univ.image r).attach, (atRatio r a t.val : ℚ) • root q t.val
  rw [sum_attach (univ.image r) (fun j ↦ (atRatio r a j : ℚ) • root q j)]
  simp only [Rat.smul_def,Rat.cast_intCast]
  simp only [atRatio,Int.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_eq_single_of_mem (r t) (mem_image_of_mem _ (mem_univ _))]
  · rw [ite_eq_left rfl]
  intro z _ he
  simp [Ne.symm he]

theorem ratio_recovery (hq : 0 < q) (hb : D^2 < 2^q) {r : T → ℝ}
    (hs : ∀ t, Small D (r t)) {a b : T → ℤ}
    (e : value q r a = value q r b) (x : ℝ) :
    atRatio r a x = atRatio r b x := by
  let S := univ.image r
  have hh (j : S) : Small D j := by
    obtain ⟨t,_,h⟩ := mem_image.mp j.property
    rw [← h]
    exact hs t
  have hi : LinearIndependent ℚ (fun j : S ↦ root q j) := by
    apply power_independent hq
    · exact fun i ↦ Real.rpow_pos_of_pos (hh i).pos _
    · intro i
      rw [root_pow hq (hh i).pos]
      obtain ⟨a,b,_,_,_,_,h⟩ := hh i
      exact ⟨(a:ℚ)/b,by rw [h]; push_cast; rfl⟩
    exact fun i j ne h ↦ ne (Subtype.ext (roots_separate hq hb (hh i) (hh j) h))
  rw [collect,collect] at e
  by_cases hx : x ∈ S
  · have he := Fintype.linearIndependent_iff.mp hi
      (fun j ↦ (atRatio r a j : ℚ) - (atRatio r b j : ℚ))
      (by simp only [sub_smul,sum_sub_distrib,e,sub_self,S]) ⟨x,hx⟩
    exact Int.cast_injective (sub_eq_zero.mp he)
  have hz (t : T) : r t ≠ x := fun h ↦ hx (mem_image.mpr ⟨t,mem_univ _,h⟩)
  simp [atRatio,hz]

end DegreeInvariants.Dictionaries
