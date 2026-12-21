module

public import DegreeInvariants.PrimeSeparation

/-!
# Simultaneous exact recovery at the ordinary prime normalization

The rational endpoints are handled by a base-p digit instead of a
false square-class independence claim. One prime suffices for *all*
lists of at most n slopes with denominators at most n.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Density
open Windows

def primeBase (p : ℕ) : ℝ := 1 / (p : ℝ)^2

variable {p n : ℕ}

theorem prime_independence (hp : 0 < p) (hgood : ¬Exceptional n p)
    (T : Finset Slope) (ht : T.Nonempty)
    (hs : ∀ b ∈ T, Bounded n b ∧ 0 < b.val)
    (c : Slope → ℤ) (hc : ∀ b ∈ T, c b ≠ 0) :
    ∑ b ∈ T, (c b : ℝ)*part (primeBase p) b ≠ 0 := by
  have hq : 0 < primeBase p := by unfold primeBase; positivity
  let a : Slope → ℂ := fun b => ((c b : ℝ)*part (primeBase p) b : ℝ)
  let k : Slope → ℚ := fun b => (c b : ℚ)^2 * rad p b
  have he (b : Slope) : a b ^ 2 = algebraMap ℚ ℂ (k b) := by
    dsimp only [a, k, part]
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (base_pos hq b).le, eq_ratCast]
    simp [rad,primeBase,div_eq_mul_inv]
  have hnz (b : Slope) (hb : b ∈ T) : a b ≠ 0 := by
    have hmul := mul_ne_zero (Int.cast_ne_zero (α := ℝ) |>.mpr (hc b hb))
      (show 0 < part (primeBase p) b from Real.sqrt_pos_of_pos (base_pos hq b)).ne'
    dsimp only [a]
    exact_mod_cast hmul
  have sep (b : Slope) (hb : b ∈ T) (d : Slope) (hd : d ∈ T) (hne : b ≠ d) :
      a b*a d ∉ Set.range (algebraMap ℚ ℂ) := by
    rintro ⟨y,hy⟩
    have e : y^2 = k b*k d := by
      apply (algebraMap ℚ ℂ).injective
      rw [map_pow,hy,mul_pow,he,he,← map_mul]
    have h₁ : (c b : ℚ) ≠ 0 := by exact_mod_cast hc b hb
    have h₂ : (c d : ℚ) ≠ 0 := by exact_mod_cast hc d hd
    apply hne
    apply separate hp hgood (hs b hb).1 (hs d hd).1 (hs b hb).2 (hs d hd).2
    rw [isSquare_iff_exists_sq]
    refine ⟨y / ((c b : ℚ)*c d),?_⟩
    rw [div_pow,e]
    dsimp only [k]
    field_simp
  intro h
  apply no_radical_sum_closed ℚ a T ht hnz (fun b => ⟨k b,(he b).symm⟩) sep
  change (∑ b ∈ T, (((c b : ℝ)*part (primeBase p) b : ℝ) : ℂ)) = 0
  rw [← Complex.ofReal_sum,h,Complex.ofReal_zero]

def lo : Slope := ⟨0,le_rfl,zero_le_one⟩
def hi : Slope := ⟨1,zero_le_one,le_rfl⟩

private theorem diff : hi ≠ lo :=
  fun e => (one_ne_zero : (1:ℚ) ≠ 0) (congrArg Subtype.val e)

def shift (p : ℕ) (L : Multiset Slope) : Multiset Slope :=
  L.bind fun b => if b = lo then {hi} else Multiset.replicate p b

theorem shift_reading (hp : 0 < p) (L : Multiset Slope) :
    reading (primeBase p) (shift p L) = (p : ℝ) * reading (primeBase p) L := by
  have elo : part (primeBase p) lo = (p : ℝ)⁻¹ := by
    simp [part,lo,primeBase,one_div,← inv_pow,Real.sqrt_sq (by positivity : 0 ≤ (p : ℝ)⁻¹)]
  have ehi : part (primeBase p) hi = 1 := by simp [part,hi]
  induction L using Multiset.induction_on with
  | empty => simp [shift,reading]
  | @cons b L ih =>
    by_cases h : b = lo
    · subst b
      simp only [shift,reading] at ih ⊢
      simp [ih,elo,ehi,mul_add, (by positivity : (p:ℝ) ≠ 0)]
    · simp only [shift,reading] at ih ⊢
      simp [h,ih,nsmul_eq_mul,mul_add]

theorem shift_support {L : Multiset Slope} (hn : 0 < n)
    (h : ∀ b ∈ L, Bounded n b) :
    ∀ b ∈ shift p L, Bounded n b ∧ 0 < b.val := by
  intro b hb
  obtain ⟨d,hd,hb⟩ := Multiset.mem_bind.mp hb
  split at hb
  · have e := Multiset.mem_singleton.mp hb
    subst b
    exact ⟨⟨1,0,by decide,by omega,by simp [hi]⟩,by simp [hi]⟩
  · rename_i nd
    have e := (Multiset.mem_replicate.mp hb).2
    subst b
    exact ⟨h d hd,lt_of_le_of_ne d.property.1 (fun e => nd (Subtype.ext e.symm))⟩

theorem shift_count (p : ℕ) {b : Slope} (hb : b ≠ lo) (L : Multiset Slope) :
    (shift p L).count b = p*L.count b + if b = hi then L.count lo else 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [shift]
  | @cons d L ih =>
    unfold shift at ih ⊢
    rw [Multiset.cons_bind,Multiset.count_add,ih,Multiset.count_cons,Multiset.count_cons]
    by_cases h : d = lo
    · subst d
      rw [ite_eq_left rfl,Multiset.count_singleton,ite_eq_right hb,ite_eq_left rfl,add_zero]
      by_cases e : b = hi
      · simp only [ite_eq_left e]; omega
      · simp only [ite_eq_right e]; omega
    · rw [ite_eq_right h,Multiset.count_replicate,ite_eq_right (Ne.symm h),add_zero]
      by_cases e : b = d
      · rw [ite_eq_left e,ite_eq_left e.symm,mul_add,mul_one]; omega
      · rw [ite_eq_right e,ite_eq_right (Ne.symm e),add_zero,zero_add]

theorem shift_injective {A B : Multiset Slope} (ha : A.card < p) (hb : B.card < p)
    (h : shift p A = shift p B) : A = B := by
  have e := congrArg (Multiset.count hi) h
  rw [shift_count p diff,shift_count p diff,ite_eq_left rfl,ite_eq_left rfl] at e
  have l := congrArg (fun i => i % p) e
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt
    ((Multiset.count_le_card lo A).trans_lt ha),
    Nat.mod_eq_of_lt ((Multiset.count_le_card lo B).trans_lt hb)] at l
  apply Multiset.ext.mpr
  intro b
  by_cases h₀ : b = lo
  · rwa [h₀]
  have he := congrArg (Multiset.count b) h
  rw [shift_count p h₀,shift_count p h₀,l] at he
  exact Nat.mul_left_cancel (by omega) (Nat.add_right_cancel he)

/-- An explicit polynomial-size prime, chosen before either input. -/
theorem polynomial_prime_recovery {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2^18*n^8 ∧ ∀ A B : Multiset Slope,
      A.card ≤ n → B.card ≤ n → (∀ b ∈ A, Bounded n b) → (∀ b ∈ B, Bounded n b) →
      reading (primeBase p) A = reading (primeBase p) B → A = B := by
  obtain ⟨p,hp,hbig,hbound,hgood⟩ := polynomial_prime hn
  refine ⟨p,hp,hbig,hbound,?_⟩
  intro A B ha hb hA hB e
  apply shift_injective (ha.trans_lt hbig) (hb.trans_lt hbig)
  apply recover_on (shift_support hn hA) (shift_support hn hB)
    (prime_independence hp.pos hgood)
  rw [shift_reading hp.pos,shift_reading hp.pos,e]

end DegreeInvariants.Density
