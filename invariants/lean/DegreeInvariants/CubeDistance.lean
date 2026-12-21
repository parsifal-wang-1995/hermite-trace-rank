module

public import DegreeInvariants.CubeCompletions

/-!
# Recovering folded Hamming distance from the four-point incidence table

An unknown bijection of the labels with all projective sign vectors is
allowed. The number of possible third corners determines the distance.
The formulas also recover the two negative indices of an unramified
branch when the symmetric branch is marked.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff Classical

def shape (p d : ℕ) := 2^d+2^(p-d)
def fold (p d : ℕ) := min d (p-d)

theorem strict {p x y : ℕ} (h : x < y) (hy : 2*y ≤ p) :
    shape p y < shape p x := by
  induction y with
  | zero => omega
  | succ m ih =>
    have he : p-m = p-(m+1)+1 := by omega
    have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (show m < p-(m+1) by omega)
    have hs : shape p (m+1) < shape p m := by
      rw [shape,shape,he,pow_succ,pow_succ]
      omega
    rcases (show x ≤ m by omega).eq_or_lt with rfl|hl
    · exact hs
    exact hs.trans (ih hl (by omega))

theorem shape_fold {p d : ℕ} (hd : d ≤ p) : shape p (fold p d) = shape p d := by
  unfold fold
  rcases le_total d (p-d) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,shape,shape,Nat.sub_sub_self hd,add_comm]

theorem shape_unique {p d e : ℕ} (hd : d ≤ p) (he : e ≤ p) (h : shape p d = shape p e) :
    fold p d = fold p e := by
  rw [← shape_fold hd,← shape_fold he] at h
  have bound (a) : 2*fold p a ≤ p := by unfold fold; omega
  rcases lt_trichotomy (fold p d) (fold p e) with hl|hl|hl
  · exact ((strict hl (bound _)).ne h.symm).elim
  · exact hl
  exact ((strict hl (bound _)).ne h).elim

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]

def dist (f : E ≃ Finset I) (a b : E) :=
  fold (Fintype.card I+1) (f a ∆ f b).card

def thirds (K : Type) [Field K] (f : E ≃ Finset I) (a b : E) :=
  univ.filter fun c ↦ ∃ d, Rect K (f a) (f b) (f c) (f d)

theorem tally (K : Type) [Field K] [CharZero K] (f : E ≃ Finset I) {a b : E} (h : a ≠ b) :
    (thirds K f a b).card + 4 = shape (Fintype.card I+1) (f a ∆ f b).card := by
  let D := f a ∆ f b
  have ne : D.Nonempty := ne_empty_iff_nonempty.mp
    fun he ↦ h (f.injective (Finset.symmDiff_eq_empty.mp he))
  have mem (c) : c ∈ thirds K f a b ↔ f a ∆ f c ∈ smaller D ∪ outer D ∪ larger D := by
    rw [thirds,mem_filter,and_iff_right (mem_univ _),corners ne,← completion K]
    exact f.surjective.exists.symm
  refine Eq.trans (congrArg (· + 4) ?_) (count ne)
  apply card_bij (fun c _ ↦ f a ∆ f c)
  · exact fun c hc ↦ (mem c).mp hc
  · intro c _ d _ he
    have h' := congrArg (fun x ↦ f a ∆ x) he
    simp only [symmDiff_symmDiff_cancel_left] at h'
    exact f.injective h'
  intro s hs
  have e : f a ∆ f (f.symm (f a ∆ s)) = s := by
    rw [Equiv.apply_symm_apply,symmDiff_symmDiff_cancel_left]
  exact ⟨_,(mem _).mpr (e.symm ▸ hs),e⟩

theorem folded_recovery (K : Type) [Field K] [CharZero K] (f g : E ≃ Finset I)
    (h : ∀ a b c d, Rect K (f a) (f b) (f c) (f d) ↔
                      Rect K (g a) (g b) (g c) (g d)) (a b : E) :
    dist f a b = dist g a b := by
  by_cases he : a = b
  · simp [dist,he]
  have hs : thirds K f a b = thirds K g a b := by
    ext c
    simp only [thirds,mem_filter,h]
  apply shape_unique ((card_le_univ _).trans (Nat.le_succ _))
    ((card_le_univ _).trans (Nat.le_succ _))
  rw [← tally K f he,← tally K g he,hs]

end DegreeInvariants.Collision
