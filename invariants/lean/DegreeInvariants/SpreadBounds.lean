module

public import DegreeInvariants.SpreadFlags

/-!
# A linear bound on every triangular diagonal from repetition

No majorization theorem is required. Repeat each column just above
a multiple of its diagonal weight times the square of its price.
All n chosen repetition counts are positive integers.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Three Finset
open scoped Classical

variable {O I J : Type} [CommRing O] [Fintype I] [Fintype J]
  {g : Integral O} {z : O} {V : Matrix I J O} {U : Matrix J J O}

theorem unrestricted_upper [Nonempty J] (p : Laws g z) (V : Matrix I J O)
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : pos b)
    (bound : ∀ i j, g.val (V i j) ≤ a i * b j) :
    p.val (copy V) ≤ (∑ i, a i) * ∑ j, b j := by
  let B := ∑ j, b j
  have hB : 0 < B := sum_pos (fun i _ ↦ hb i) univ_nonempty
  have hc (j : J) : 0 ≤ (B⁻¹ * b j) ∧ B⁻¹ * b j ≤ 1 := by
    rw [inv_mul_le_iff₀ hB,mul_one]
    exact ⟨(mul_pos (inv_pos.mpr hB) (hb j)).le,single_le_sum (f := b)
      (fun i _ ↦ (hb i).le) (mem_univ _)⟩
  have he (i j) : g.val (V i j) ≤ B * a i * (B⁻¹*b j) := by
    rw [mul_mul_mul_comm,mul_inv_cancel₀ hB.ne',one_mul]
    exact bound i j
  have h := p.scaled_upper V _ _ (fun i ↦ mul_nonneg hB.le (ha i)) hc he
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  change p.val (copy V) ≤ B * (∑ i, a i) * (B⁻¹ * B) at h
  rw [inv_mul_cancel₀ hB.ne',mul_one,mul_comm] at h
  exact h

variable [Nonempty I] [Nonempty J] [DecidableEq J]

theorem spread_upper (p : Laws g z) (V : Matrix I J O) (m : J → ℕ) (hm : ∀ j, 0 < m j)
    {y : J → ℝ} (hy : pos y) :
    p.val (copy (spread V m)) ≤ quoteMass g V y * ∑ i, (m i : ℝ) / y i := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have : Nonempty (Copies m) := ⟨⟨j,⟨0,hm j⟩⟩⟩
  obtain ⟨U,hU⟩ := eliminate g V (fun i ↦ inv_pos.mpr (hy i))
  obtain ⟨A,hA⟩ := hU.back
  have back : A * spread U m = spread V m := by
    rw [← hA]
    exact Matrix.submatrix_mul_equiv A U id (Equiv.refl J) Sigma.fst
  have hp : p.val (copy (spread V m)) ≤ p.val (copy (spread U m)) := by
    rw [← back]; exact p.rows _ _
  let a := fun i ↦ g.val (U i i) / (y i)⁻¹
  let b := fun j : Copies m ↦ (y j.1)⁻¹
  have hh := unrestricted_upper p (spread U m) a b
    (fun i ↦ div_nonneg (g.nonneg _) (inv_pos.mpr (hy i)).le)
    (fun j ↦ inv_pos.mpr (hy j.1)) (fun i j ↦ hU.bound i j.1)
  have ha : (∑ i, a i) = quoteMass g V y := hU.total
  have hb : (∑ j, b j) = ∑ i, (m i : ℝ) / y i := by
    simp only [b,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]
  rw [ha,hb] at hh
  exact hp.trans hh

omit [Nonempty J] in
theorem quote_nonneg (g : Integral O) (V : Matrix I J O) {y : J → ℝ} (hy : pos y) : 0 ≤ quoteMass g V y := by
  obtain ⟨U,hU⟩ := eliminate g V (fun i ↦ inv_pos.mpr (hy i))
  rw [quoteMass,← hU.total]
  exact sum_nonneg fun i _ ↦ div_nonneg (g.nonneg _) (inv_pos.mpr (hy i)).le

theorem support_bound (p : Laws g z) (h : Flag V U) {y : J → ℝ} (hy : pos y) :
    (∑ j, g.val (U j j) * y j) ≤ quoteMass g V y := by
  let c := fun i ↦ g.val (U i i)
  let S := ∑ j, c j * y j
  let M := quoteMass g V y
  let L := ∑ j, (y j)⁻¹
  have cm (j) : 0 ≤ c j := g.nonneg _
  have nn : 0 ≤ M := quote_nonneg g V hy
  have hp : 0 < L := sum_pos (fun j _ ↦ inv_pos.mpr (hy j)) univ_nonempty
  change S ≤ M
  by_contra! hd
  have posS := nn.trans_lt hd
  let e := S^2 - M*S
  have pe : 0 < e := by unfold e; nlinarith only [mul_lt_mul_of_pos_right hd posS]
  let t := (M*L+1) / e
  have pt : 0 < t := div_pos (add_pos_of_nonneg_of_pos (mul_nonneg nn hp.le) one_pos) pe
  let m := fun j ↦ ⌊t * c j * (y j)^2⌋₊ + 1
  have hm (j) : 0 < m j := Nat.zero_lt_succ _
  have hs : Real.sqrt t * S ≤ ∑ j, Real.sqrt ((m j:ℝ) * g.val (U j j)) := by
    unfold S
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ ↦ Real.le_sqrt_of_sq_le ?_
    have ht : t * c j * (y j)^2 ≤ (m j:ℝ) := by
      rw [show m j = Nat.floor (t*c j*(y j)^2)+1 from rfl,Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    rw [mul_pow,Real.sq_sqrt pt.le]
    exact le_trans (by change t*(c j*y j)^2 ≤ t*c j*(y j)^2*c j; apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_right ht (cm j))
  have hu : (∑ i, (m i:ℝ) / y i) ≤ t*S + L := by
    unfold S L
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have ht := Nat.floor_le (mul_nonneg (mul_nonneg pt.le (cm i)) (sq_nonneg (y i)))
    rw [div_le_iff₀ (hy i),show m i = Nat.floor (t*c i*(y i)^2)+1 from rfl,
      Nat.cast_succ,add_mul,inv_mul_cancel₀ (hy i).ne']
    exact (add_le_add_left ht 1).trans_eq (by ring)
  have lb := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg t) posS.le) hs 2
  rw [mul_pow,Real.sq_sqrt pt.le] at lb
  have he := lb.trans ((equal_copies p h m hm).trans
    ((spread_upper p V m hm hy).trans (mul_le_mul_of_nonneg_left hu nn)))
  have eq : t * (S^2-M*S) = M*L+1 := div_mul_cancel₀ _ pe.ne'
  change t * S^2 ≤ M*(t*S + L) at he
  nlinarith only [he,eq]

end DegreeInvariants.Grid
