module

public import DegreeInvariants.RandomModulus

/-!
# Reading the rank from the prime-to-q denominator

We characterize the denominator without choosing a reduced fraction.
It is the least positive D (under divisibility) such that multiplying
by D and some power of q makes the probability integral.
-/

@[expose] public section
namespace DegreeInvariants.RandomModulus

variable {q n m : ℕ} {d e : ℕ → ℕ}

theorem constant_prob (hq : 2 ≤ q) (r n : ℕ) :
    prob q (fun _ ↦ r) n = base q r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prob]
    change next q r (prob q (fun _ ↦ r) n) = _
    rw [ih,← base_step hq]

theorem extend_prob (hq : 2 ≤ q) (hd : Stable d n) (h : n ≤ m) :
    prob q d n = prob q d m := by
  induction n generalizing d m with
  | zero =>
    have he : d = fun _ ↦ d 0 := funext fun j ↦ hd j (Nat.zero_le _)
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    exact (constant_prob hq _ _).trans (constant_prob hq _ _).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [prob,prob]
      exact congrArg _ (ih hd.shifted (Nat.le_of_succ_le_succ h))

theorem probability_iff (hq : 2 ≤ q) (hd : Stable d n) (he : Stable e m) :
    prob q d n = prob q e m ↔ d = e := by
  refine ⟨probability_injective hq hd he,?_⟩
  rintro rfl
  rcases le_total n m with h|h
  · exact extend_prob hq hd h
  exact (extend_prob hq he h).symm

theorem rep_coprime (q r : ℕ) : q.Coprime (rep q r) := by
  cases r with
  | zero => simp [rep]
  | succ r => rw [rep,Nat.coprime_add_mul_left_right]; simp

theorem rep_strict (hq : 2 ≤ q) : StrictMono (rep q) := by
  apply strictMono_nat_of_lt_succ
  intro r
  have h : 1 * rep q r ≤ q * rep q r := Nat.mul_le_mul_right _ (by omega)
  change rep q r < 1 + q * rep q r
  omega

def Clears (q : ℕ) (x : ℚ) (D : ℕ) : Prop :=
  ∃ A k : ℕ, x * ((q:ℚ)^k * D) = A

def PrimeToDen (q : ℕ) (x : ℚ) (D : ℕ) : Prop :=
  0 < D ∧ Clears q x D ∧ ∀ C, Clears q x C → D ∣ C

theorem numerator (hq : 2 ≤ q) (d : ℕ → ℕ) (n : ℕ) :
    ∃ A k : ℕ, prob q d n * ((q:ℚ)^k * rep q (d n)) = A ∧
      A.Coprime (rep q (d n)) := by
  have hp : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  induction n generalizing d with
  | zero =>
    refine ⟨q^(d 0),0,?_,(rep_coprime q (d 0)).pow_left _⟩
    have he : (0:ℚ) < rep q (d 0) := by exact_mod_cast rep_pos _ _
    rw [prob,base,pow_zero,one_mul,div_mul_cancel₀ _ he.ne',Nat.cast_pow]
  | succ n ih =>
    obtain ⟨A,k,h,hc⟩ := ih (shift d)
    simp only [shift] at h hc
    let D := rep q (d (n+1))
    refine ⟨A + D*((q-1)*q^(d 0+k)),d 0+1+k,?_,(Nat.coprime_add_mul_left_left _ _ _).mpr hc⟩
    rw [prob,next,unitMass,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
      Nat.cast_one,Nat.cast_pow,← h]
    simp only [pow_add,pow_one]
    change (((q:ℚ)-1)/q + prob q (shift d) n / ((q:ℚ)^(d 0) * q)) *
        ((q^(d 0) * (q:ℚ) * (q:ℚ)^k) * (D:ℚ)) =
      prob q (shift d) n * ((q:ℚ)^k * D) +
        D * (((q:ℚ)-1) * ((q:ℚ)^(d 0)*(q:ℚ)^k))
    field_simp
    ring

/-- For a prime power q this is exactly the part of the reduced
denominator coprime to the residue characteristic. -/
theorem rank_denominator (hq : 2 ≤ q) (d : ℕ → ℕ) (n : ℕ) :
    PrimeToDen q (prob q d n) (rep q (d n)) := by
  obtain ⟨A,k,h,hc⟩ := numerator hq d n
  refine ⟨rep_pos _ _,⟨A,k,h⟩,?_⟩
  rintro C ⟨B,j,hb⟩
  have hm : (A*q^j)*C = (B*q^k)*rep q (d n) := by
    have he : ((A:ℚ)*q^j)*C = ((B:ℚ)*q^k)*rep q (d n) := by
      rw [← h,← hb]
      ring
    exact_mod_cast he
  apply (hc.mul_left ((rep_coprime _ _).pow_left j)).symm.dvd_of_dvd_mul_left
  exact hm.symm ▸ dvd_mul_left _ _

theorem denominator_iff (hq : 2 ≤ q) (d : ℕ → ℕ) (n r : ℕ) :
    PrimeToDen q (prob q d n) (rep q r) ↔ d n = r := by
  have ht := rank_denominator hq d n
  constructor
  · intro h
    exact (rep_strict hq).injective (Nat.dvd_antisymm (ht.2.2 _ h.2.1) (h.2.2 _ ht.2.1))
  exact fun h ↦ h ▸ ht

end DegreeInvariants.RandomModulus
