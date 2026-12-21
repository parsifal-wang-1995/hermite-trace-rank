module

public import DegreeInvariants.SmallRows

/-!
# Sharp uniqueness of the entire fiber histogram

Below 2(2^v + 2^u) we combine the field-trace calculation with
a two-row argument. This is an exact equality theorem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Finset

variable {u v k : ℕ} {S M : Finset ℕ} {x y : Counts}

private theorem exceptional {A B P Q a b c d e f g h i j : ℕ} (ha : A < B)
    (he : (A=2 ∧ B=4 ∧ P=3 ∧ Q=9) ∨ (c=0 ∧ h=0))
    (e₁ : a+A*b+P*c=f+A*g+P*h) (e₂ : d+A*e=i+A*j)
    (e₃ : a+B*b+Q*c+2*(d+B*e)=f+B*g+Q*h+2*(i+B*j))
    (hn : a+B*b+Q*c+2*(d+B*e)<2*(B+A)) :
    a=f ∧ b=g ∧ c=h ∧ d=i ∧ e=j := by
  rcases he with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact midpoint_rows e₁ e₂ e₃ hn
  simp only [mul_zero,add_zero] at e₁ e₃ hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := two_rows ha e₁ e₂ e₃ hn
  exact ⟨h₁,h₂,rfl,h₃,h₄⟩

private theorem special_rows (F : Frame v S M) (hu : 0 < u) (hv : u < v)
    (hn : size v S M x < threshold u v) (hs : size v S M x = size v S M y)
    (hr : ∀ k ∈ S, row u M x k = row u M y k) :
    x 1 1 = y 1 1 ∧ x 1 2 = y 1 2 ∧ x 1 3 = y 1 3 ∧
      x 2 1 = y 2 1 ∧ x 2 2 = y 2 2 := by
  have hm := hs ▸ hn
  have h₁ := hr 1 F.one
  have h₂ := hr 2 F.two
  have ht : ∑ k ∈ S \ {1,2}, k*row v M x k = ∑ k ∈ S \ {1,2}, k*row v M y k := by
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hj,ne⟩ := mem_sdiff.mp hk
    simp at ne
    have hp := (F.classes _ hj).1
    have hb : 3 ≤ k := by omega
    have he := hr k hj
    rw [ordinary_row F hv hn hj hb,ordinary_row F hv hm hj hb] at he ⊢
    rw [he]
  unfold size at hn hs
  rw [← sum_sdiff F.basic] at hn
  rw [← sum_sdiff F.basic,← sum_sdiff F.basic (f := fun k ↦ k*row v M y k),ht] at hs
  have he := Nat.add_left_cancel hs
  have hb := lt_of_le_of_lt (Nat.le_add_left _ _) hn
  have hx := large_vanish hu hv (show size v S M x < _ from by
    rw [size,← sum_sdiff F.basic]; exact hn) F.two (by decide) F.third le_rfl (by omega)
  have hy := large_vanish hu hv hm F.two (by decide) F.third le_rfl (by omega)
  have hn' : size v S M x < threshold u v := by rw [size,← sum_sdiff F.basic]; exact hn
  have hcase : (2^u=2 ∧ 2^v=4 ∧ 3^u=3 ∧ 3^v=9) ∨ (x 1 3=0 ∧ y 1 3=0) := by
    by_cases h : 3 ≤ v
    · exact .inr ⟨large_vanish hu hv hn' F.one (by decide) F.third le_rfl (.inl h),
        large_vanish hu hv hm F.one (by decide) F.third le_rfl (.inl h)⟩
    have h₃ : v = 2 := by omega
    have h₄ : u = 1 := by omega
    rw [h₃,h₄]
    exact .inl (by decide)
  simp only [sum_insert (show (1:ℕ) ∉ ({2}:Finset ℕ) by decide),sum_singleton,one_mul,
    small_row F hu hv hn' F.one,small_row F hu hv hn' F.two,
    small_row F hu hv hm F.one,small_row F hu hv hm F.two,
    hx,hy,mul_zero,add_zero,threshold] at he hb h₁ h₂
  exact exceptional (Nat.pow_lt_pow_right (by decide) hv) hcase h₁ h₂ he hb

theorem below_threshold (F : Frame v S M) (hu : 0 < u) (hv : u < v) (hc : u.Coprime v)
    (hn : size v S M x < threshold u v) (hs : size v S M x = size v S M y)
    (h : reading u v S M x = reading u v S M y) :
    ∀ k ∈ S, ∀ m ∈ M, x k m = y k m := by
  have hr := (rows_iff (hu.trans hv) hc F.classes).mp h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := special_rows F hu hv hn hs hr
  have hm : size v S M y < threshold u v := hs ▸ hn
  intro k hk m hM
  have hkp := (F.classes _ hk).1
  have hp := F.positive m hM
  by_cases h₆ : 3 ≤ k
  · by_cases e : m=1
    · subst m
      have hh := hr k hk
      rwa [ordinary_row F hv hn hk h₆,ordinary_row F hv hm hk h₆] at hh
    rw [ordinary hv hn hk h₆ hM (by omega),ordinary hv hm hk h₆ hM (by omega)]
  by_cases e : 3 ≤ m ∧ (2 ≤ k ∨ 4 ≤ m)
  · rw [large_vanish hu hv hn hk hkp hM e.1 (.inr e.2),
      large_vanish hu hv hm hk hkp hM e.1 (.inr e.2)]
  have hh : (k=1 ∧ (m=1 ∨ m=2 ∨ m=3)) ∨ (k=2 ∧ (m=1 ∨ m=2)) := by omega
  rcases hh with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> assumption

end DegreeInvariants.FiberPowers
