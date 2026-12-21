module

public import DegreeInvariants.MorseRanks

/-!
# The largest minimum order is the least label of a closure

The comparison is expressed by thresholds. It includes the empty subset
and works both on the entire spectrum and on the full flags alone.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [LinearOrder E] {U S : Finset E}
  {r : Finset E → ℕ} {p : E → E} {b i : E}

def Hit (r : Finset E → ℕ) (S : Finset E) (i : E) :=
  ∃ b, b ≤ i ∧ r (insert b S) = r S

def Below (L : Multiset (E → E)) (S : Finset E) (i : E) :=
  ∀ p ∈ L, ∃ j ∈ S, p j ≤ i

theorem supports (hr : RankAxioms r) (hp : p ∈ sheets r U) (hs : S ⊆ U)
    (hb : b ∈ U) (hd : r (insert b S) = r S) :
    ∃ j ∈ S, p j ≤ p b := by
  induction U using Finset.strongInductionOn generalizing p
  rename_i U ih
  have hn : U.Nonempty := ⟨b,hb⟩
  obtain ⟨F,hF,he,hm,a,ha,rfl⟩ := (member hn).mp hp
  by_cases h : S ⊆ F
  · have h' : b ∈ F := by
      by_contra no
      exact (beta_closed hr hm b hb no).ne' (dependent_mono hr hd h)
    have hf : F ⊂ U := ⟨hF,fun ht ↦ he (ht (min'_mem _ hn))⟩
    obtain ⟨j,hj,hle⟩ := ih _ hf ha h h'
    exact ⟨j,hj,by simpa only [join,ite_eq_left h',ite_eq_left (h hj)]⟩
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  refine ⟨j,hj,?_⟩
  rw [join,ite_eq_right hj']
  exact min'_le _ _ (leader hp _ hb).1

theorem avoid (hr : RankAxioms r) (hl : Loopless r) (hs : S ⊆ U)
    (h : ¬Hit r S i) :
    ∃ p ∈ sheets r U, levels U p = r U ∧ ∀ j ∈ S, i < p j := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  rcases U.eq_empty_or_nonempty with rfl|hn
  · have hS : S = ∅ := by simpa using hs
    exact ⟨id,by simp,by simp [levels,hr.empty],by simp [hS]⟩
  have he := min'_mem U hn
  by_cases le : U.min' hn ≤ i
  · have hg : r S < r (insert (U.min' hn) S) := by
      apply lt_of_le_of_ne (hr.mono (subset_insert _ _))
      exact fun eq ↦ h ⟨_,le,eq.symm⟩
    obtain ⟨F,hSF,hF,_,heF,hc,hb⟩ := largest hr hs hg
    have ht : F ⊂ U := ⟨hF,fun a ↦ heF (a he)⟩
    have eq : r F + 1 = r U := le_antisymm (closed_lt hr hc hF he heF) hb
    obtain ⟨a,ha,hk,hi⟩ := ih F ht hSF
    have hm : mass r U F ≠ 0 := by simp [mass,beta_one hr hF hc eq]
    refine ⟨join _ F a,(member hn).mpr ⟨F,hF,heF,hm,a,ha,rfl⟩,?_,?_⟩
    · rw [levels_join hF he heF ha,hk,eq]
    intro j hj
    rw [join,ite_eq_left (hSF hj)]
    exact hi j hj
  obtain ⟨a,ha,hk,_⟩ := attain hr hl hs
  exact ⟨a,ha,hk,fun j hj ↦ (lt_of_not_ge le).trans_le
    (min'_le U _ (leader ha j (hs hj)).1)⟩

variable [Fintype E]

theorem threshold (hr : RankAxioms r) (hl : Loopless r) (S : Finset E) (i : E) :
    Below (sheets r univ) S i ↔ Hit r S i := by
  constructor
  · intro h
    by_contra no
    obtain ⟨p,hp,_,hi⟩ := avoid hr hl (subset_univ S) no
    obtain ⟨j,hj,he⟩ := h p hp
    exact (hi j hj).not_ge he
  rintro ⟨b,hb,hd⟩ p hp
  obtain ⟨j,hj,hk⟩ := supports hr hp (subset_univ S) (mem_univ b) hd
  exact ⟨j,hj,hk.trans ((leader hp b (mem_univ _)).2.trans hb)⟩

theorem minima (hr : RankAxioms r) (hl : Loopless r) (S : Finset E) (i : E) :
    (∀ p ∈ sheets r univ, levels univ p = r univ → ∃ j ∈ S, p j ≤ i) ↔ Hit r S i := by
  constructor
  · intro h
    by_contra no
    obtain ⟨p,hp,hk,hi⟩ := avoid hr hl (subset_univ S) no
    obtain ⟨j,hj,he⟩ := h p hp hk
    exact (hi j hj).not_ge he
  intro h p hp _
  exact (threshold hr hl _ _).mpr h p hp

end DegreeInvariants.Morse
