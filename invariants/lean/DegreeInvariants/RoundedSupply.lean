module

public import DegreeInvariants.DiagonalRules
public import DegreeInvariants.PriceElimination

/-!
# Rounding only after taking tensor powers

Row and column budgets need not lie in the value group. Rounding
a whole word instead of each letter costs just one fixed factor
per side. The loss disappears on taking powers.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Restriction Finset
open scoped Classical

variable {O I J : Type} [CommRing O] {g : Integral O}

theorem round_up {t : O} (ht : g.val t < 1) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ z : O, x ≤ g.val z ∧ g.val t * g.val z ≤ x := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨0,by simp [g.zero,h.symm]⟩
  have small := exists_pow_lt_of_lt_one h ht
  have hn : Nat.find small ≠ 0 := by
    intro he
    have z := Nat.find_spec small
    rw [he,pow_zero] at z
    exact hu.not_gt z
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hleft := le_of_not_gt (Nat.find_min small (show n < Nat.find small by omega))
  have hright := Nat.find_spec small
  rw [he,pow_succ'] at hright
  exact ⟨t^n,by rw [g.pow]; exact ⟨hleft,hright.le⟩⟩

theorem words [Fintype I] (a : I → ℝ) (n : ℕ) :
    (∑ i, a i)^n = ∑ x : Fin n → I, ∏ l, a (x l) := by
  simpa using Fintype.prod_sum (ι := Fin n) (κ := fun _ ↦ I) (fun _ i ↦ a i)

theorem round_words [Fintype I] {t : O} (ht : g.val t < 1) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) :
    ∃ A : (Fin n → I) → O, (∀ x, (∏ l, a (x l)) ≤ g.val (A x)) ∧
      g.val t * (∑ x, g.val (A x)) ≤ (∑ i, a i)^n := by
  choose A hA using fun x : Fin n → I ↦ round_up ht
    (prod_nonneg (s := univ) (f := fun l ↦ a (x l)) fun l _ ↦ (ha _).1)
    (prod_le_one₀ (fun l _ ↦ (ha _).1) fun l _ ↦ (ha _).2)
  refine ⟨A,fun x ↦ (hA x).1,?_⟩
  rw [Finset.mul_sum,words]
  exact sum_le_sum fun x _ ↦ (hA x).2

theorem fixed_loss {x y e : ℝ} (hx : 0 ≤ x) (he : 0 < e)
    (h : ∀ n : ℕ, e * y^n ≤ x^n) : y ≤ x := by
  by_contra! hy
  have pos := hx.trans_lt hy
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one he ((div_lt_one pos).mpr hy)
  rw [div_pow,div_lt_iff₀ (pow_pos pos n)] at hlt
  exact (h n).not_gt hlt

namespace Laws
variable {π : O} (p : Laws g π) [Fintype I] [Fintype J]

theorem bounded_upper (V : Matrix I J O) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    (bound : ∀ i j, g.val (V i j) ≤ a i * b j) :
    p.val (copy V) ≤ (∑ i, a i) * ∑ j, b j := by
  obtain ⟨t,ht,h⟩ := g.small
  apply fixed_loss (mul_nonneg (sum_nonneg fun i _ ↦ (ha i).1)
    (sum_nonneg fun j _ ↦ (hb j).1)) (mul_pos ht ht)
  intro n
  obtain ⟨A,hA,hA'⟩ := round_words h a ha n
  obtain ⟨B,hB,hB'⟩ := round_words h b hb n
  have hprod (x : Fin n → I) (y : Fin n → J) :
      g.val (power V n x y) ≤ g.val (A x) * g.val (B y) := by
    rw [power,Matrix.of_apply,g.prod]
    refine le_trans (prod_le_prod₀ (fun l _ ↦ g.nonneg _) (fun l _ ↦ bound (x l) (y l))) ?_
    rw [prod_mul_distrib]
    exact mul_le_mul (hA x) (hB y) (prod_nonneg fun l _ ↦ (hb _).1) (g.nonneg _)
  rw [← p.power_price,mul_pow]
  refine (mul_le_mul_of_nonneg_left (p.integral_upper _ _ _ hprod)
    (mul_pos ht ht).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul hA' hB' (mul_nonneg ht.le (sum_nonneg fun _ _ ↦ g.nonneg _))
    (pow_nonneg (sum_nonneg fun i _ ↦ (ha i).1) _)

theorem scaled_upper (V : Matrix I J O) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    (bound : ∀ i j, g.val (V i j) ≤ a i * b j) :
    p.val (copy V) ≤ (∑ i, a i) * ∑ j, b j := by
  obtain ⟨t,ht,h⟩ := g.small
  have hn : 0 < (∑ i, a i)+1 := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ ↦ ha i) one_pos
  obtain ⟨n,hs⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hn) h
  rw [lt_div_iff₀ hn,← g.pow] at hs
  have hp : 0 < g.val (t^n) := by rw [g.pow]; exact pow_pos ht _
  have hp' (i) : 0 ≤ g.val (t^n) * a i ∧ g.val (t^n) * a i ≤ 1 :=
    ⟨mul_nonneg hp.le (ha i),(mul_le_mul_of_nonneg_left
      ((single_le_sum (f := a) (fun j _ ↦ ha j) (mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)) hp.le).trans hs.le⟩
  have hval (i j) : g.val (((t^n) • V) i j) ≤ g.val (t^n) * a i * b j := by
    rw [Matrix.smul_apply,smul_eq_mul,g.mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i j) hp.le
  have hle := p.bounded_upper _ _ b hp' hb hval
  rw [p.scalar_price,← Finset.mul_sum,mul_assoc] at hle
  exact (mul_le_mul_iff_right₀ hp).mp hle

theorem upper [Nonempty I] [DecidableEq J] (V : Matrix I J O)
    {d : J → ℝ} (hd : d ∈ simplex univ) :
    p.val (copy V) ≤ cost g V d := by
  have hp (j) := hd.1 j (mem_univ _)
  obtain ⟨U,hU⟩ := eliminate g V hp
  obtain ⟨A,ha⟩ := hU.back
  have h := p.scaled_upper U _ d (fun i ↦ div_nonneg (g.nonneg _) (hp i).le)
    (fun j ↦ ⟨(hp j).le,(single_le_sum (f := d) (fun k _ ↦ (hp k).le)
      (mem_univ j)).trans_eq hd.2⟩) hU.bound
  rw [hU.total,hd.2,mul_one] at h
  exact (show p.val (copy V) ≤ p.val (copy U) by rw [← ha]; exact p.rows _ _).trans h

end Laws
end DegreeInvariants.Diagonal
