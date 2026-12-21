module

public import DegreeInvariants.FaceQuadratics

/-!
# The data for a prescribed number of real and positive roots

For n observations, 0 ≤ m ≤ n−2 gives P=2n−3−2m positive directions.
The first r of the m quadratic faces give two real indefinite roots each.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Finset

def ratio (n r j : ℕ) : ℝ := if j ≤ r then smallRatio n else 1/j

def coeff (n m r : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => if j+1 ≤ m then
      (∏ i ∈ range j, (1+ratio n r (i+1))) * ratio n r (j+1) else 1

variable {n m r j : ℕ}

theorem ratio_pos (r : ℕ) (hn : 0 < n) (hj : 0 < j) : 0 < ratio n r j := by
  unfold ratio smallRatio
  split <;> positivity

theorem coeff_pos (m r : ℕ) (hn : 0 < n) (j : ℕ) : 0 < coeff n m r j := by
  cases j with
  | zero => simp [coeff]
  | succ j =>
    rw [coeff]
    split
    · apply mul_pos _ (ratio_pos _ hn (Nat.succ_pos _))
      exact prod_pos fun i _ ↦ add_pos one_pos (ratio_pos _ hn (Nat.succ_pos _))
    exact one_pos

theorem total_pos {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (hj : 0 < j) :
    0 < total c j :=
  sum_pos (fun i _ ↦ hc i) ⟨0,mem_range.mpr hj⟩

theorem left_pos {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (hj : m ≤ j) :
    0 < leftMass c m j := by
  apply sum_pos'
  · intro i _
    unfold mass
    split
    · exact (hc i).le
    exact le_rfl
  exact ⟨j,mem_range.mpr (Nat.lt_succ_self _),by simpa [mass,max_eq_left hj] using hc j⟩

theorem total_coeff (n r : ℕ) (hj : j ≤ m) :
    total (coeff n m r) (j+1) = ∏ i ∈ range j, (1+ratio n r (i+1)) := by
  induction j with
  | zero => simp [total,coeff]
  | succ j ih =>
    rw [total,sum_range_succ,← total,ih (by omega),prod_range_succ,
      coeff,ite_eq_left hj]
    ring

theorem coeff_ratio (n r : ℕ) (hj : 0 < j) (hm : j ≤ m) :
    coeff n m r j = total (coeff n m r) j * ratio n r j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [coeff,ite_eq_left hm,total_coeff n r (by omega)]

theorem ratio_pair (r : ℕ) (hj : 0 < j) (hn : j+1 < n) :
    Pair n j (ratio n r j) (j ≤ r) := by
  by_cases h : j ≤ r
  · simpa [ratio,h] using real_pair hj hn
  simpa [ratio,h] using complex_pair hj hn

private theorem quad_test {δ : ℝ} (hn : j+1 < n) (hδ : 0 < δ) :
    quadratic n j δ (-3) ≠ 0 := by
  have he : quadratic n j δ (-3) =
      ((4 * ((n:ℝ)-j) - 6 + δ * (9*((n:ℝ)-j-1)+3*j) : ℝ) : ℂ) := by
    unfold quadratic
    push_cast
    ring
  rw [he,Complex.ofReal_ne_zero]
  have : (j:ℝ)+2 ≤ n := by exact_mod_cast (by omega : j+2 ≤ n)
  have hp : 0 ≤ (j:ℝ) := by positivity
  apply ne_of_gt
  nlinarith [mul_pos hδ (show 0 < 9*((n:ℝ)-j-1)+3*j by linarith)]

def Leading (n m r k : ℕ) (x : ℂ) : Prop :=
  x ≠ 0 ∧ x+1 ≠ 0 ∧ initial n m k (coeff n m r) x = 0 ∧
    initial n m k (coeff n m r) (-3) ≠ 0

/-- Two distinct leading terms at the same scale. -/
theorem two_inner (r : ℕ) (hj : 0 < j) (hm : j ≤ m) (hn : m+1 < n) :
    ∃ x y, x ≠ y ∧ kind (j ≤ r) x ∧ kind (j ≤ r) y ∧
      Leading n m r (2*j) x ∧ Leading n m r (2*j) y := by
  have hc := coeff_ratio n r hj hm
  have h := ratio_pos r (by omega : 0 < n) hj
  have he := total_pos (coeff_pos m r (by omega : 0 < n)) hj
  obtain ⟨x,y,hxy,hx,hy,hx',hy'⟩ := ratio_pair r hj (by omega : j+1 < n)
  have hl (z : ℂ) (hz : kind (j ≤ r) z) (hz' : quadratic n j (ratio n r j) z = 0) :
      Leading n m r (2*j) z := by
    refine ⟨hz.1,hz.2.1,?_,?_⟩
    · rw [inner_formula hm (by omega) hc hz.1 hz.2.1,hz',mul_zero,zero_div]
    rw [inner_formula hm (by omega) hc (by norm_num) (by norm_num)]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne')
      (quad_test (by omega) h)) (by norm_num)
  exact ⟨x,y,hxy,hx,hy,hl x hx hx',hl y hy hy'⟩

private theorem linear_pos {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ x : ℂ, 0 < x.re ∧ x.im = 0 ∧ x ≠ 0 ∧ x+1 ≠ 0 ∧ (A:ℂ) * x = B ∧
      (A:ℂ) * (-3) ≠ B := by
  have hx := div_pos hb ha
  refine ⟨↑(B/A),by simpa,by simp,Complex.ofReal_ne_zero.mpr hx.ne',?_,?_,?_⟩
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · exact_mod_cast mul_div_cancel₀ B ha.ne'
  intro h
  have e : A * (-3) = B := by exact_mod_cast h
  linarith

/-- The positive critical point at a scale between consecutive poles. -/
theorem at_gap (r : ℕ) (hm : m ≤ j) (hn : j+1 < n) :
    ∃ x, Leading n m r (2*j+1) x ∧ 0 < x.re ∧ x.im = 0 := by
  let c := coeff n m r
  have hc := coeff_pos m r (by omega : 0 < n)
  have hj : (j:ℝ)+1 < n := by exact_mod_cast hn
  have ha : 0 < ((j:ℝ)+1)*c (j+1) := mul_pos (by positivity) (hc _)
  have hb : 0 < ((n:ℝ)-j-1)*leftMass c m j := mul_pos (by linarith) (left_pos hc hm)
  obtain ⟨x,hx,hi,hne,hne',hroot,hbad⟩ := linear_pos ha hb
  push_cast at hroot hbad
  refine ⟨x,⟨hne,hne',?_,?_⟩,hx,hi⟩
  · rw [gap_formula hm hn hne,← hroot, sub_self,zero_div]
  rw [gap_formula hm hn (by norm_num)]
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hbad)) (by norm_num)

/-- The positive critical point at a pole scale after the cluster. -/
theorem at_outer (r : ℕ) (hm : m < j) (hn : j+1 < n) :
    ∃ x, Leading n m r (2*j) x ∧ 0 < x.re ∧ x.im = 0 := by
  have hc := coeff_pos m r (by omega : 0 < n) j
  have hj : (j:ℝ)+1 < n := by exact_mod_cast hn
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨x,hx,hi,hne,hne',hroot,hbad⟩ :=
    linear_pos (show 0 < (n:ℝ)-j-1 by linarith) hp
  push_cast at hroot hbad
  refine ⟨x,⟨hne,hne',?_,?_⟩,hx,hi⟩
  · rw [outer_formula hm (by omega) hne hne',hroot,sub_self,mul_zero,zero_div]
  rw [outer_formula hm (by omega) (by norm_num) (by norm_num)]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (sub_ne_zero.mpr hbad))
    (by norm_num)

end DegreeInvariants.Covariance
