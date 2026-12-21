module

public import DegreeInvariants.VarianceExistence

/-!
# All global optima obey one scalar multiplier equation

At any feasible stationary point the trace part equals four.
Consequently the ordering of objective values is the ordering of
the four-coordinate determinants.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant Filter Real
open scoped Topology

def Critical (T : ℝ) (x : Direction) :=
  ∃ l : ℝ, (∀ i, l * (x i)^2 = x i - 1) ∧ l*(total x)^2 = T - total x

def volume (x : Direction) := x 0 * x 1 * x 2 * total x

variable {x : Direction} {T : ℝ}

private def move (x : Direction) (i : Fin 3) (t : ℝ) : Direction :=
  fun j ↦ x j + t * if i = j then 1 else 0

private theorem variation {a b : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun t ↦ phi s (a+t*b)) (b*((a-s)/a^2)) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ a+t*b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  have hn : a+(0:ℝ)*b ≠ 0 := by simpa using ha.ne'
  unfold phi
  convert (h.log hn).fun_add ((h.fun_inv hn).const_mul s) using 1
  rw [zero_mul,add_zero]
  field_simp
  ring

theorem Best.critical (h : Best T x) : Critical T x := by
  have hp := feasible_iff.mp h.1
  have ht : 0 < total x := h.1 3
  refine ⟨(T-total x)/(total x)^2,?_,div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')⟩
  intro i
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), positive (move x i t) := by
    simp only [feasible_iff]
    apply eventually_all.mpr
    intro j
    have cont : Continuous (fun t ↦ move x i t j) := by unfold move; fun_prop
    exact cont.continuousAt.eventually (lt_mem_nhds (by simpa [move] using hp j))
  have hm : IsLocalMin (fun t ↦ loss T (move x i t)) 0 := by
    have he : move x i 0 = x := by funext j; simp [move]
    exact hc.mono fun _ h' ↦ by dsimp; rw [he]; exact h.2 _ h'
  have htotal (t : ℝ) : total (move x i t) = total x+t*1 := by
    fin_cases i <;> simp [move,total] <;> ring
  let a (j : Fin 3) := if i = j then (1:ℝ) else 0
  have h₀ (j) := variation (b := a j) (hp j) 1
  have hd := (((h₀ 0).fun_add (h₀ 1)).fun_add (h₀ 2)).fun_add (variation (b := 1) ht T)
  unfold loss at hm
  simp_rw [htotal] at hm
  have he := hm.hasDerivAt_eq_zero hd
  have eq : (x i-1)/(x i)^2 + (total x-T)/(total x)^2 = 0 := by
    fin_cases i <;> simpa [a] using he
  apply Eq.symm
  apply (div_eq_iff (pow_ne_zero 2 (hp i).ne')).mp
  rw [← neg_sub (total x) T, neg_div]
  linarith

theorem volume_pos (h : positive x) : 0 < volume x := by
  have he := feasible_iff.mp h
  exact mul_pos (mul_pos (mul_pos (he 0) (he 1)) (he 2)) (h 3)

theorem Critical.formula (c : Critical T x) (hx : positive x) :
    loss T x = log (volume x) + 4 := by
  obtain ⟨l,h,ht⟩ := c
  have hp := feasible_iff.mp hx
  have hn : total x ≠ 0 := (hx 3).ne'
  have e (i) : (x i)⁻¹ = 1-l*x i := by
    apply (mul_left_cancel₀ (hp i).ne')
    rw [mul_inv_cancel₀ (hp i).ne']
    linear_combination h i
  have es : T*(total x)⁻¹ = 1+l*total x := by
    apply (mul_right_cancel₀ hn)
    rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]
    linear_combination -ht
  have hlog : log (volume x) = log (x 0)+log (x 1)+log (x 2)+log (total x) := by
    rw [volume,log_mul (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)).ne' hn,
      log_mul (mul_pos (hp 0) (hp 1)).ne' (hp 2).ne',log_mul (hp 0).ne' (hp 1).ne']
  rw [loss,hlog]
  simp only [phi,e,es]
  unfold total
  ring

theorem Critical.compare {z : Direction} (c : Critical T x) (d : Critical T z)
    (hx : positive x) (hz : positive z) : loss T x ≤ loss T z ↔ volume x ≤ volume z := by
  rw [c.formula hx,d.formula hz,add_le_add_iff_right,log_le_log_iff (volume_pos hx) (volume_pos hz)]

end DegreeInvariants.Variance
