module

public import DegreeInvariants.ConeCases

/-!
# All the observed values and the three characteristic-polynomial evaluations

This computes the rank function by affine minors and recovers it from
the actual tensor readings at the midpoint. The geometric degree
theorems identifying these evaluations with critical counts are
separate inputs, cited in the study guide.
-/

@[expose] public section
namespace DegreeInvariants.Cone
open Finset Diagonal

def area (b : Bool) (i j k : Label) :=
  (x b j-x b i)*(y b k-y b i) - (y b j-y b i)*(x b k-x b i)

/-- Rank of the homogenized columns by the largest nonzero minor. -/
def byMinors (b : Bool) (S : Finset Label) : ℕ :=
  if ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, area b i j k ≠ 0 then 3
  else if ∃ i ∈ S, ∃ j ∈ S, x b i ≠ x b j ∨ y b i ≠ y b j then 2
  else if S = ∅ then 0 else 1

theorem ranks : ∀ b : Bool, ∀ S : Finset Label, byMinors b S = linear b S :=
  by decide +kernel

def critical (r : Finset Label → ℕ) (b d : ℕ) : ℤ :=
  ∑ S : Finset Label, (-1:ℤ)^(3+S.card) * (d:ℤ)^(r S) * (b:ℤ)^(3-r S)

def three (r : Finset Label → ℕ) : ℤ × ℤ × ℤ :=
  (critical r 0 1,critical r 1 2,critical r 2 3)

theorem computations : three (linear false) = (6,17,34) ∧
    three (linear true) = (5,13,25) := by decide +kernel

theorem difference (b d : ℕ) :
    critical (linear false) b d - critical (linear true) b d =
      (d:ℤ)^2 * ((d:ℤ)-b) := by
  unfold critical
  rw [← sum_sub_distrib,Fintype.sum_eq_single exceptional]
  · have hn : exceptional.card = 3 := by decide
    norm_num [linear,hn]
    ring
  intro S hs
  simp [linear,hs]

noncomputable section
variable {O : Type} [CommRing O] {g : Integral O} {t z : O}

def recover (Z2 : Finset Label → ℝ) (S : Finset Label) : ℕ :=
  if S = ∅ then 0 else ⌊4*Z2 S/S.card - S.card - 2⌋₊

theorem readings (p : Laws g z) (h : Half g t) (b : Bool) (S : Finset Label) :
    4 * square p t b S = (S.card:ℝ) * (2 + S.card + byMinors b S) := by
  by_cases hs : S = ∅
  · subst S
    let V := (graded t degree (sample b)).submatrix id
      (fun j : ↥(∅ : Finset Label) ↦ j.val)
    have hv : ∀ i j, V i j = 0 := fun i j ↦ (notMem_empty j.val j.property).elim
    have he : p.val (Three.copy V) = 0 := by
      have hr := p.bounded_upper V (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ ⟨le_rfl,zero_le_one⟩) (fun _ ↦ ⟨zero_le_one,le_rfl⟩)
        (by intro i j; simp [hv,g.zero])
      exact le_antisymm (by simpa using hr) (p.nonneg _)
    change 4*p.val (Three.copy V) = _
    simp [he]
  have hh := all_subsets p h b S (ne_empty_iff_nonempty.mp hs)
  simpa only [correct,total,Nat.cast_add,Nat.cast_ofNat,ranks] using hh

theorem recovered_rank (p : Laws g z) (h : Half g t) (b : Bool) :
    recover (square p t b) = byMinors b := by
  funext S
  by_cases hs : S = ∅
  · subst S
    simp [recover,byMinors]
  have hn : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp hs))
  rw [recover,ite_eq_right hs,readings p h,mul_div_cancel_left₀ _ hn.ne',
    show (2 + (S.card:ℝ) + byMinors b S) - S.card - 2 = (byMinors b S:ℝ) by ring,
    Nat.floor_natCast]

theorem only_triple (p : Laws g z) (h : Half g t) (S : Finset Label) :
    square p t false S ≠ square p t true S ↔ S = exceptional := by
  have left := readings p h false S
  have right := readings p h true S
  by_cases hs : S = exceptional
  · subst S
    have hn : exceptional.card = 3 := by decide
    norm_num [ranks,linear,hn] at left right
    exact iff_of_true (by linarith) rfl
  have e : byMinors false S = byMinors true S := by simp [ranks,linear,hs]
  rw [e] at left
  exact iff_of_false (not_not.mpr (by linarith)) hs

theorem reading_values (p : Laws g z) (h : Half g t) :
    square p t false exceptional = 6 ∧ square p t true exceptional = 21/4 ∧
    square p t false univ = 25/2 ∧ square p t true univ = 25/2 := by
  have a := readings p h false exceptional
  have b := readings p h true exceptional
  have c := readings p h false univ
  have d := readings p h true univ
  have hn : exceptional.card = 3 := by decide
  have he : (univ : Finset Label) ≠ exceptional := by decide
  norm_num [ranks,linear,hn,he,Label] at a b c d
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem three_from_readings (p : Laws g z) (h : Half g t) :
    three (recover (square p t false)) = (6,17,34) ∧
    three (recover (square p t true)) = (5,13,25) := by
  have e (b) : recover (square p t b) = linear b :=
    (recovered_rank p h b).trans (funext (ranks b))
  rw [e false,e true]
  exact computations

theorem loss (p : Laws g z) (h : Half g t) (d : ℕ) :
    critical (recover (square p t false)) d (d+1) -
      critical (recover (square p t true)) d (d+1) = ((d:ℤ)+1)^2 := by
  have e (b) : recover (square p t b) = linear b :=
    (recovered_rank p h b).trans (funext (ranks b))
  rw [e false,e true,difference,Nat.cast_add,Nat.cast_one]
  ring

end
end DegreeInvariants.Cone
