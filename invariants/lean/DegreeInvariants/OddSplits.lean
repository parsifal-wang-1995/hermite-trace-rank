module

public import DegreeInvariants.ComplementaryOrders
public import Mathlib.Basic.Real.Basic

/-!
# The splits forced by three-term valuation relations

A solution has no unique maximum on any offset triple. For two
solutions, compare the coordinates of their difference. Every cut
between successive levels is either a lower set relative to a chosen
reference, or the complement of one. The candidate sets at that
reference are nested whenever they meet.
-/

@[expose] public section
namespace DegreeInvariants.Conductor.Splits

def Repeat (x y z : ℝ) : Prop :=
  x ≤ max y z ∧ y ≤ max x z ∧ z ≤ max x y

theorem Repeat.turn {x y z : ℝ} (h : Repeat x y z) : Repeat y z x := by
  exact ⟨by rw [max_comm]; exact h.2.1,by rw [max_comm]; exact h.2.2,h.1⟩

theorem Repeat.swap {x y z : ℝ} (h : Repeat x y z) : Repeat y x z := by
  exact ⟨h.2.1,h.1,by rw [max_comm]; exact h.2.2⟩

theorem outside {x y z a b c : ℝ} (h : Repeat x y z) (g : Repeat a b c)
    (hy : x-a < z-c) (hz : y-b < z-c) : a = b ∧ c < a := by
  simp only [Repeat,le_max_iff] at h g
  rcases g with ⟨g₁,g₂,g₃⟩
  have ca : c < a := by
    by_contra! he
    rcases h.2.2 with h|h <;> rcases g₂ with g|g <;> linarith
  have cb : c < b := by
    by_contra! he
    rcases h.2.2 with h|h <;> rcases g₁ with g|g <;> linarith
  rcases g₁ with g|g <;> rcases g₂ with u|u <;> constructor <;> linarith

variable {I : Type*}
abbrev Offset (I : Type*) := I → I → I → I → ℝ

def Feasible (w : Offset I) (b : I → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    Repeat (b i-w i j k i) (b j-w i j k j) (b k-w i j k k)

def Lower (A : Set I) (b c : I → ℝ) : Prop :=
  ∀ i ∈ A, ∀ k ∉ A, b i-c i < b k-c k

/-- Superset of the candidate clusters computable just from w and z. -/
def Cluster (w : Offset I) (z : I → ℝ) (A : Set I) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ k ∉ A, i ≠ j →
    z i-w i j k i = z j-w i j k j ∧ z k-w i j k k < z i-w i j k i

variable {w : Offset I} {b c z : I → ℝ} {A D : Set I}

theorem cluster (hb : Feasible w b) (hz : Feasible w z)
    (h : Lower A b z) : Cluster w z A := by
  intro i hi j hj k hk hij
  have hik : i ≠ k := by rintro rfl; exact hk hi
  have hjk : j ≠ k := by rintro rfl; exact hk hj
  exact outside (hb i j k hij hik hjk) (hz i j k hij hik hjk)
    (by linarith [h i hi k hk]) (by linarith [h j hj k hk])

/-- The chosen offset array is symmetric in the three input labels. -/
def Symmetric (w : Offset I) := ∀ i j k, w i j k = w i k j

theorem laminar (hw : Symmetric w) (hA : Cluster w z A) (hD : Cluster w z D)
    (hi : ∃ i, i ∈ A ∧ i ∈ D) : A ⊆ D ∨ D ⊆ A := by
  obtain ⟨i,h₁,h₂⟩ := hi
  by_contra! h
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp h.1
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp h.2
  have ha := hA i h₁ j hj k hk' (by rintro rfl; exact hj' h₂)
  have hd := hD i h₂ k hk j hj' (by rintro rfl; exact hk' h₁)
  rw [hw i k j] at hd
  exact (ne_of_lt ha.2) hd.1.symm

theorem orient (hb : Feasible w b) (hc : Feasible w c) (hz : Feasible w z)
    (h : Lower A b c) : Lower A b z ∨ Lower Aᶜ c z := by
  by_cases hA : Lower A b z
  · exact Or.inl hA
  right
  unfold Lower at hA
  push Not at hA
  obtain ⟨i,hi,k,hk,hik⟩ := hA
  have ik : i ≠ k := by rintro rfl; contradiction
  have hi' (l : I) (hl : l ∉ A) : c l - z l < c i - z i := by
    by_cases hkl : k = l
    · subst l
      linarith [h i hi k hk]
    have il : i ≠ l := by rintro rfl; contradiction
    have hh := outside (hc k l i hkl ik.symm il.symm) (hb k l i hkl ik.symm il.symm)
      (by linarith [h i hi k hk]) (by linarith [h i hi l hl])
    have hh' := (hz k l i hkl ik.symm il.symm).1
    rw [le_max_iff] at hh'
    rcases hh' with H|H <;> linarith [h i hi l hl]
  intro l hl j hj
  have hl' : l ∉ A := hl
  have hj' : j ∈ A := not_not.mp hj
  by_cases ij : i = j
  · subst j
    exact hi' l hl'
  have il : i ≠ l := by rintro rfl; contradiction
  have jl : j ≠ l := by rintro rfl; contradiction
  have hh := outside (hb i j l ij il jl) (hc i j l ij il jl)
    (by linarith [h i hi l hl']) (by linarith [h j hj' l hl'])
  have hh' := (hz i j l ij il jl).2.1
  rw [le_max_iff] at hh'
  rcases hh' with H|H <;> linarith [hi' l hl']

theorem dichotomy (hb : Feasible w b) (hc : Feasible w c) (hz : Feasible w z)
    (h : Lower A b c) : Cluster w z A ∨ Cluster w z Aᶜ := by
  rcases orient hb hc hz h with H|H
  · exact Or.inl (cluster hb hz H)
  · exact Or.inr (cluster hc hz H)

/-- With a minimum i and any larger j of the change, the third
adjusted order equals the larger of the first two. -/
theorem endpoints (hb : Feasible w b) (hz : Feasible w z)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hne : b i-z i < b j-z j)
    (lo : b i-z i ≤ b k-z k) :
    b k-w i j k k = max (b i-w i j k i) (b j-w i j k j) := by
  have h := hb i j k hij hik hjk
  have g := hz i j k hij hik hjk
  rcases lo.eq_or_lt with eq|lt
  · have hh := outside (h.turn.turn) (g.turn.turn) (by linarith) (by linarith)
    have he := h.2.1
    rw [le_max_iff] at he
    rw [max_eq_left (by rcases he with H|H <;> linarith)]
    linarith
  have hh := outside (g.turn) (h.turn) (by linarith) (by linarith)
  rw [max_eq_right hh.2.le,hh.1]

end DegreeInvariants.Conductor.Splits
