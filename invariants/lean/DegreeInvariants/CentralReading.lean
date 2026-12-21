module

public import DegreeInvariants.GridFamily
public import DegreeInvariants.OddBounds

/-!
# The middle level and the value of the evaluation action

For general positive multiplicities the principal slope at the
middle level is the squared share per copy. For unit multiplicities
the exact sum of roots is identified with the placed tensor itself.
The continuous hypotheses are individually listed in Grid.Data.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [Fintype J] [DecidableEq J] {g : Integral O} {V : Matrix I J O}
  {Q : ℝ} {m y : J → ℝ} {D : ℕ}

namespace Data
variable (d : Data g V Q D m y)
include d

theorem test {α : ℝ} (hα : 0 < α) :
    ∃ k, LeastLevel (radius J D) (d.family.eval α) k ∧
      ∀ i, 1 ≤ k i ↔ (y i)⁻¹ ^ 2 < α := by
  obtain ⟨u,inside,box,supp⟩ := d.boxes α hα
  have hp := mul_pos hα (zero_lt_one.trans d.big)
  let c := Real.sqrt (α*Q)
  have hc : 0 < c := Real.sqrt_pos_of_pos hp
  have he : c^2 = α*Q := Real.sq_sqrt hp.le
  have minima : Minima (problem (quoteMass g V) (fees Q m α))
      (Q^(-radius J D)) (Q^(radius J D)) (fun i ↦ c * y i) u :=
    ⟨zpow_pos (zero_lt_one.trans d.big) _,fun i ↦ mul_pos hc (d.good i),
      d.scaled_best hα,inside,box⟩
  rw [d.fee_eq]
  refine central_test d.disc d.big (d.shape α hα) minima supp
    (x := fun i ↦ (y i)⁻¹ ^ 2) (fun i ↦ pow_pos (inv_pos.mpr (d.good i)) _) ?_
  intro i
  rw [mul_pow,he,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_pos (d.good i) 2).ne',mul_one]

/-- One chord of the lower envelope computes the squared per-copy
contribution of every coordinate crossing from zero to one. -/
theorem central {i : J} {a b : ℝ} {k l : J → ℤ}
    (left : d.family.Best (radius J D) a k)
    (right : d.family.Best (radius J D) b l) (hlt : k < l)
    (none : ∀ z, k ≤ z → z ≤ l →
      d.family.eval (d.family.slope k l) k ≤ d.family.eval (d.family.slope k l) z)
    (hk : k i < 1) (hl : 1 ≤ l i) : d.family.slope k l = (y i)⁻¹ ^ 2 := by
  obtain ⟨he,hf⟩ := d.family.leaf left right hlt none
  apply d.family.jump (pow_pos (inv_pos.mpr (d.good i)) 2) _ he hf hk hl
  intro α ha
  obtain ⟨z,hz,hz'⟩ := d.test ha
  exact ⟨z,hz,hz' i⟩

theorem balance [Nonempty J] : quoteMass g V y = demand m y := by
  let C := demand m y
  let M := quoteMass g V y
  have hc : 0 < C := sum_pos (fun i _ ↦ div_pos (d.counts i) (d.good i)) univ_nonempty
  have hs (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : M+C < t*M + C/t := by
    have ne : (fun i ↦ t * y i) ≠ y := by
      intro he
      obtain ⟨j⟩ := ‹Nonempty J›
      exact hne ((mul_right_cancel₀ (d.good j).ne') ((congrFun he j).trans (one_mul _).symm))
    have e := d.best _ (fun i ↦ mul_pos ht (d.good i)) ne
    have eq : (∑ i, m i / (t * y i)) = C/t := by
      change _ = (∑ i, m i / y i) / t
      conv => rhs; rw [div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl fun _ _ ↦ by rw [← div_eq_mul_inv,div_div,mul_comm]
    unfold problem at e
    rw [scaled_mass _ _ _ ht,eq] at e
    exact e
  have hm : 0 < M := by linarith [hs 2 (by norm_num) (by norm_num)]
  by_contra hn
  have lt := hs (C/M) (div_pos hc hm)
    (fun he ↦ hn ((div_eq_one_iff_eq hm.ne').mp he).symm)
  rw [div_mul_cancel₀ _ hm.ne',div_div_eq_mul_div,mul_div_cancel_left₀ _ hc.ne',add_comm C] at lt
  exact lt.false

end Data

variable {z : O}

/-- Identify the number from the continuous problem with the actual
placed value. The proof uses the price rule proved from the tensor laws. -/
theorem actual [Nonempty J] (d : Data g V Q D (fun _ ↦ 1) y) (p : Laws g z) :
    Real.sqrt (p.val (Three.copy V)) = ∑ i, (y i)⁻¹ := by
  let B := ∑ i, (y i)⁻¹
  have hb : 0 < B := sum_pos (fun i _ ↦ inv_pos.mpr (d.good i)) univ_nonempty
  have he : quoteMass g V y = B := by simpa only [B,demand,one_div] using d.balance
  have hl : p.val (Three.copy V) ≤ B^2 := by
    have hi := p.free V (d := fun i ↦ (y i)⁻¹) (fun i ↦ inv_pos.mpr (d.good i))
    change p.val (Three.copy V) ≤ quoteMass g V y * B at hi
    rwa [he,← sq] at hi
  have hu : B^2 ≤ p.val (Three.copy V) := by
    apply (p.price_rule V).2
    rintro _ ⟨s,hs,rfl⟩
    let v := fun i ↦ B⁻¹ * (s i)⁻¹
    have hv : pos v := fun i ↦ mul_pos (inv_pos.mpr hb) (inv_pos.mpr (hs.1 i (mem_univ _)))
    have comp : problem (quoteMass g V) (fun _ ↦ 1) y ≤
        problem (quoteMass g V) (fun _ ↦ 1) v := by
      by_cases h : v = y
      · rw [h]
      exact (d.best _ hv h).le
    have col : (∑ i, 1 / v i) = B := by
      simp only [v,one_div,mul_inv,inv_inv,← Finset.mul_sum,hs.2,mul_one]
    have mass : quoteMass g V v = B⁻¹ * cost g V s := by
      rw [show v = (fun i ↦ B⁻¹ * (s i)⁻¹) from rfl,scaled_mass _ _ _ (inv_pos.mpr hb)]
      simp only [quoteMass,inv_inv]
    unfold problem at comp
    rw [he,mass,col] at comp
    simp only [one_div] at comp
    change B+B ≤ B⁻¹ * cost g V s + B at comp
    have upper := le_of_add_le_add_right comp
    rw [le_inv_mul_iff₀ hb,← sq] at upper
    exact upper
  exact (congrArg Real.sqrt (le_antisymm hl hu)).trans (Real.sqrt_sq hb.le)

theorem principal_value [Nonempty J] (d : Data g V Q D (fun _ ↦ 1) y)
    (p : Laws g z) (slopes : J → ℝ)
    (leaf : ∀ i, ∃ (k l : J → ℤ) (a b : ℝ), d.family.Best (radius J D) a k ∧
      d.family.Best (radius J D) b l ∧ k < l ∧
      (∀ w, k ≤ w → w ≤ l →
        d.family.eval (d.family.slope k l) k ≤ d.family.eval (d.family.slope k l) w) ∧
      k i < 1 ∧ 1 ≤ l i ∧ slopes i = d.family.slope k l) :
    Real.sqrt (p.val (Three.copy V)) = ∑ i, Real.sqrt (slopes i) := by
  rw [actual d p]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k,l,a,b,hk,hl,hlt,none,hi,hi',e⟩ := leaf i
  rw [e,d.central hk hl hlt none hi hi',Real.sqrt_sq (inv_pos.mpr (d.good i)).le]

end DegreeInvariants.Grid
