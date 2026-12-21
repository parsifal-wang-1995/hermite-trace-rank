module

public import DegreeInvariants.DyadicBox
public import DegreeInvariants.ProjectionBijection

/-!
# Using a list of sign changes as an index set for the original solutions

The existence for each bracket is an application of the intermediate
value theorem. Completeness uses the previously certified root count.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant
namespace Box

def bracket (a : Box) (p : U) : Bool :=
  let l := (point a.lo).horner p
  let h := (point a.hi).horner p
  decide (a.lo ≤ a.hi) && l.apart && h.apart && (l.positive != h.positive)

def ordered {n : ℕ} (b : Fin n → Box) : Bool :=
  decide (∀ i j, i < j → (b i).hi < (b j).lo)

theorem root {a : Box} {p : U} (hb : a.bracket p) : ∃ z, a.holds z ∧ val z p = 0 := by
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hb
  obtain ⟨⟨⟨hne,hl⟩,hh⟩,hn⟩ := hb
  have he : real a.lo ≤ real a.hi :=
    div_le_div_of_nonneg_right (by exact_mod_cast hne) grid_pos.le
  have c : Continuous (fun x : ℝ ↦ val x p) := (poly ℝ p).continuous
  have l := (at_point a.lo).horner p
  have h := (at_point a.hi).horner p
  have ex : 0 ∈ (fun x : ℝ ↦ val x p) '' Set.Icc (real a.lo) (real a.hi) := by
    by_cases e : ((point a.lo).horner p).positive
    · have h' : ¬ ((point a.hi).horner p).positive := fun t ↦ hn (e.trans t.symm)
      exact intermediate_value_Icc' he c.continuousOn ⟨(h.neg hh h').le,(l.pos e).le⟩
    have h' : ((point a.hi).horner p).positive := by
      by_contra t
      exact hn ((Bool.eq_false_iff.mpr e).trans (Bool.eq_false_iff.mpr t).symm)
    exact intermediate_value_Icc he c.continuousOn ⟨(l.neg hl e).le,(h.pos h').le⟩
  obtain ⟨z,hz,hp⟩ := ex
  exact ⟨z,inside hz,hp⟩

theorem no_overlap {n : ℕ} {b : Fin n → Box} (h : ordered b) {i j : Fin n} {z : ℝ}
    (hi : (b i).holds z) (hj : (b j).holds z) : i = j := by
  have h₀ : ∀ a c, a < c → (b a).hi < (b c).lo := of_decide_eq_true h
  rcases lt_trichotomy i j with h'|h'|h'
  · have h₁ : (b j).lo ≤ (b i).hi := by exact_mod_cast hj.1.trans hi.2
    exact absurd h₁ (not_le.mpr (h₀ _ _ h'))
  · exact h'
  have h₁ : (b i).lo ≤ (b j).hi := by exact_mod_cast hi.1.trans hj.2
  exact absurd h₁ (not_le.mpr (h₀ _ _ h'))

end Box

variable {s : Input} {d : Plan} {m n : ℕ} [Fact (Nat.Prime m)]

theorem Certified.enumerate (h : Certified s d m) (hs : s.Valid ℝ)
    (hc : Nat.card (s.Solutions ℝ) = n)
    (b : Fin n → Box) (ho : Box.ordered b) (hb : ∀ i, (b i).bracket d.p) :
    ∃ f : Fin n ≃ s.Solutions ℝ, ∀ i, (b i).holds (f i).val.project := by
  classical
  choose z hz hp using fun i ↦ Box.root (hb i)
  choose X hX he using fun i ↦ h.surjects hs (hp i)
  let f : Fin n → s.Solutions ℝ := fun i ↦ ⟨X i,hX i⟩
  have hf (i : Fin n) : (b i).holds (f i).val.project := by
    change (b i).holds (X i).project
    rw [he]
    exact hz i
  have : Finite (s.Solutions ℝ) := h.finite hs
  let _ := Fintype.ofFinite (s.Solutions ℝ)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,hc]
    refine ⟨?_,rfl⟩
    intro i j e
    exact Box.no_overlap ho (hf i) (by rw [e]; exact hf j)
  exact ⟨Equiv.ofBijective f bij,hf⟩

end DegreeInvariants.Eliminant
