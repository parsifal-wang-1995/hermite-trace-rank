module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Ten distinct positive roots of the degree-ten eliminant

The test points are rational. Sign evaluation is by exact
arithmetic in the kernel. The intermediate value theorem gives
one real root in each of ten disjoint open intervals.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.LocalSparse

def decic (u : ℝ) : ℝ :=
  u^10 - 420*u^9 + 61620*u^8 - 4097800*u^7 + 133737450*u^6 -
  2155431600*u^5 + 15529708000*u^4 - 36758148000*u^3 +
  33899340000*u^2 - 11201680000*u + 399600000

def cuts : Fin 11 → ℝ := ![0,1/10,4/5,1,2,15,24,25,60,101,200]

theorem increasing : StrictMono cuts := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [cuts,Fin.succ,Fin.castSucc]

set_option maxHeartbeats 1800000 in
theorem alternation (i : Fin 10) :
    (decic (cuts i.castSucc) < 0 ∧ 0 < decic (cuts i.succ)) ∨
    (decic (cuts i.succ) < 0 ∧ 0 < decic (cuts i.castSucc)) := by
  fin_cases i <;> norm_num [cuts,decic,Fin.succ,Fin.castSucc]

theorem interval_root (i : Fin 10) :
    ∃ u ∈ Set.Ioo (cuts i.castSucc) (cuts i.succ), decic u = 0 := by
  have hd : Continuous decic := by unfold decic; fun_prop
  have h := (increasing (Fin.castSucc_lt_succ (i := i))).le
  rcases alternation i with he|he
  · exact intermediate_value_Ioo h hd.continuousOn he
  exact intermediate_value_Ioo' h hd.continuousOn he

theorem ten_positive :
    ∃ u : Fin 10 → ℝ, StrictMono u ∧ ∀ i, 0 < u i ∧ decic (u i) = 0 := by
  choose u hu he using interval_root
  refine ⟨u,?_,fun i ↦ ⟨?_,he i⟩⟩
  · intro i j hij
    exact (hu i).2.trans_le ((increasing.monotone
      (Fin.succ_le_castSucc_iff.mpr hij)).trans (hu j).1.le)
  exact lt_of_le_of_lt (show 0 ≤ cuts i.castSucc from
    increasing.monotone (Fin.zero_le i.castSucc)) (hu i).1

end DegreeInvariants.LocalSparse
