module

public import DegreeInvariants.VarianceStationary

/-!
# Classification at a moving fourth sample

A repeated coordinate and the exceptional coordinate determine a ratio x.
For T = 7 + 2x + 6/x the two possible ratios are x and 3/x.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant

def data (x : ℝ) := 7 + 2*x + 6/x
def flat (T : ℝ) : Direction := fun _ ↦ (T+9)/12
def branch (x : ℝ) (i : Fin 3) : Direction :=
  fun j ↦ if j = i then 1+x else 1+1/x

variable {x : ℝ} {z : Direction}

theorem data_pos (hx : 0 < x) : 1 ≤ data x := by
  unfold data
  have : 0 < 6/x := by positivity
  linarith

theorem flat_critical (hx : 0 < x) :
    positive (flat (data x)) ∧ Critical (data x) (flat (data x)) := by
  let a := (data x+9)/12
  have ha : 0 < a := by unfold a; linarith [data_pos hx]
  refine ⟨feasible_iff.mpr (fun _ ↦ ha), (a-1)/a^2,?_,?_⟩
  · exact fun _ ↦ div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')
  change (a-1)/a^2 * (a+a+a)^2 = data x - (a+a+a)
  have h : 12*a = data x+9 := by unfold a; ring
  rw [show a+a+a = 3*a by ring,mul_pow,← mul_assoc,mul_right_comm,div_mul_cancel₀ _
    (pow_ne_zero 2 ha.ne')]
  linarith

theorem sum_branch (x : ℝ) (i : Fin 3) :
    total (branch x i) = 1+x+2*(1+1/x) := by
  fin_cases i <;> simp [total,branch] <;> ring

theorem branch_critical (hx : 0 < x) (i : Fin 3) :
    positive (branch x i) ∧ Critical (data x) (branch x i) := by
  refine ⟨feasible_iff.mpr ?_,x/(1+x)^2,?_,?_⟩
  · intro j
    unfold branch
    split <;> positivity
  · intro j
    unfold branch
    split <;> field_simp <;> ring
  rw [sum_branch,data]
  field_simp
  ring

private theorem pair_options {l u v : ℝ} (hx : 0 < x) (hu : l*u^2 = u-1)
    (hv : l*v^2 = v-1) (hs : l*(u+u+v)^2 = data x-(u+u+v)) (hne : u ≠ v) :
    (u = 1+1/x ∧ v = 1+x) ∨ (u = 1+1/(3/x) ∧ v = 1+3/x) := by
  obtain ⟨h,e⟩ := valid_pair hu hv hne
  have h₁ : 2*v+6*u=data x+1 := by
    linear_combination hs - 4*hu - hv - 4*l*e - 4*h
  have h₂ : 2*x*v+6*x*u=8*x+2*x^2+6 := by
    unfold data at h₁
    field_simp at h₁
    linarith
  have hp : (v-1-x)*(x*(v-1)-3)=0 := by
    linear_combination (v-1)*h₂/2 - 3*x*e
  have shape (w : ℝ) (h : v = 1+w) (hw : 0 < w) : u = 1+1/w := by
    rw [h] at e
    field_simp
    linarith
  rcases mul_eq_zero.mp hp with h₃|h₃
  · have hb : v = 1+x := by linarith
    exact Or.inl ⟨shape x hb hx,hb⟩
  have hb : v = 1+3/x := by field_simp; linarith
  exact Or.inr ⟨shape _ hb (by positivity),hb⟩

theorem classify (hx : 0 < x) (hz : Critical (data x) z) :
    z = flat (data x) ∨ (∃ i, z = branch x i) ∨ ∃ i, z = branch (3/x) i := by
  obtain ⟨l,h,e⟩ := hz
  unfold total at e
  by_cases h₁ : z 0 = z 1
  · rw [← h₁] at e
    by_cases h₂ : z 0 = z 2
    · rw [← h₂] at e
      have hz : z 0 = (data x+9)/12 := by
        apply (eq_div_iff (by norm_num : (12:ℝ) ≠ 0)).mpr
        linear_combination e - 9 * h 0
      exact Or.inl (by funext i; fin_cases i <;> simp [flat,← h₁,← h₂,hz])
    right
    rcases pair_options hx (h 0) (h 2) e h₂ with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨2,by funext i; fin_cases i <;> simp [branch,← h₁,a,b]⟩
    exact Or.inr ⟨2,by funext i; fin_cases i <;> simp [branch,← h₁,a,b]⟩
  right
  by_cases h₂ : z 0 = z 2
  · rw [← h₂,add_right_comm] at e
    rcases pair_options hx (h 0) (h 1) e h₁ with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨1,by funext i; fin_cases i <;> simp [branch,← h₂,a,b]⟩
    exact Or.inr ⟨1,by funext i; fin_cases i <;> simp [branch,← h₂,a,b]⟩
  have h₃ : z 1 = z 2 := by
    have a := (valid_pair (h 0) (h 1) h₁).1
    have b := (valid_pair (h 0) (h 2) h₂).1
    exact add_left_cancel (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one a) (a.trans b.symm))
  rw [← h₃,add_comm (z 0),add_right_comm] at e
  rcases pair_options hx (h 1) (h 0) e (Ne.symm h₁) with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨0,by funext i; fin_cases i <;> simp [branch,← h₃,a,b]⟩
  exact Or.inr ⟨0,by funext i; fin_cases i <;> simp [branch,← h₃,a,b]⟩

end DegreeInvariants.Variance
