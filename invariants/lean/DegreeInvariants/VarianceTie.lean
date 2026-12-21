module

public import DegreeInvariants.VarianceBranches

/-!
# An exact four-way tie for the global likelihood maximum

The fourth sample entry is an explicit rational function of a root
of a quartic. The comparison concerns all feasible parameters. The
compactness and first derivative arguments are in the two prior files.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant

def quartic (x : ℝ) := x^4+32*x^3-30*x^2-72*x-27

theorem crossing :
    ∃ x : ℝ, x ∈ Set.Icc (207948543303/100000000000) (207948543304/100000000000) ∧
      quartic x = 0 := by
  have h : Continuous quartic := by unfold quartic; fun_prop
  exact intermediate_value_Icc (by norm_num : (207948543303:ℝ)/100000000000 ≤
    207948543304/100000000000) h.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨by norm_num [quartic],by norm_num [quartic]⟩)

variable {x : ℝ} {z : Direction}

private theorem volume_branch (hx : 0 < x) (i : Fin 3) :
    volume (branch x i) = ((1+x)^4 * (2+x))/x^3 := by
  rw [volume,sum_branch]
  fin_cases i <;> simp only [branch] <;> norm_num <;> field_simp <;> ring

theorem tie (hx : 0 < x) (hq : quartic x = 0) (i : Fin 3) :
    volume (branch x i) = volume (flat (data x)) := by
  have h : volume (branch x i) - volume (flat (data x)) =
      - (x-1)^3*(x+3)*quartic x / (432*x^4) := by
    rw [volume_branch hx]
    unfold volume flat total data quartic
    field_simp
    ring
  rw [hq,mul_zero,zero_div] at h
  exact sub_eq_zero.mp h

theorem higher (hx : 2 < x) (i j : Fin 3) :
    volume (branch x i) < volume (branch (3/x) j) := by
  have hp : 0 < x := by linarith
  have h : volume (branch (3/x) j) - volume (branch x i) =
      2*(x^2-3)^3/(27*x^3) := by
    rw [volume_branch hp,volume_branch (by positivity : 0 < 3/x)]
    field_simp
    ring
  have hsq : 0 < x^2-3 := by nlinarith
  apply sub_pos.mp
  rw [h]
  positivity

theorem best_iff (hx : 2 < x) (hq : quartic x = 0) :
    Best (data x) z ↔ z = flat (data x) ∨ ∃ i, z = branch x i := by
  have hp : 0 < x := by linarith
  have hf := flat_critical hp
  have eq (u : Direction) (hu : Best (data x) u) :
      u = flat (data x) ∨ ∃ i, u = branch x i := by
    rcases classify hp hu.critical with e|e|⟨i,rfl⟩
    · exact Or.inl e
    · exact Or.inr e
    have h' := (hu.critical.compare hf.2 hu.1 hf.1).mp (hu.2 _ hf.1)
    exact ((higher hx 0 i).not_ge (h'.trans_eq (tie hp hq 0).symm)).elim
  refine ⟨eq z,fun hz ↦ ?_⟩
  obtain ⟨u,hu⟩ := exists_best (data_pos hp)
  have same (y : Direction) (h : y = flat (data x) ∨ ∃ i, y = branch x i) :
      positive y ∧ Critical (data x) y ∧ volume y = volume (flat (data x)) := by
    rcases h with rfl|⟨i,rfl⟩
    · exact ⟨hf.1,hf.2,rfl⟩
    exact ⟨(branch_critical hp i).1,(branch_critical hp i).2,tie hp hq i⟩
  obtain ⟨hzp,hzc,hzv⟩ := same _ hz
  have huv := (same _ (eq u hu)).2.2
  have le := (hzc.compare hu.critical hzp hu.1).mpr (hzv.trans huv.symm).le
  exact ⟨hzp, fun _ h ↦ le.trans (hu.2 _ h)⟩

def winner (x : ℝ) : Option (Fin 3) → Direction
  | none => flat (data x)
  | some i => branch x i

theorem four (hx : 2 < x) (hq : quartic x = 0) :
    Nat.card {z : Direction // Best (data x) z} = 4 := by
  have h : 1+1/x < 1+x := by
    have hp : 0 < x := by linarith
    exact add_lt_add_right ((div_lt_iff₀ hp).mpr (by nlinarith)) _
  have d (i : Fin 3) : flat (data x) ≠ branch x i := by
    intro e
    have eq := congrFun e i
    have eq' := congrFun e (i+1)
    have hn : i+1 ≠ i := by fin_cases i <;> decide
    simp only [flat,branch,ite_eq_right hn] at eq eq'
    exact h.ne (eq'.symm.trans eq)
  have inj : Function.Injective (winner x) := by
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (d j e).elim
    | some i =>
      cases j with
      | none => exact (d i e.symm).elim
      | some j =>
        by_cases eq : i = j
        · rw [eq]
        have hi := congrFun e i
        simp only [winner,branch,ite_eq_right eq] at hi
        exact (h.ne hi.symm).elim
  have good (i) : Best (data x) (winner x i) := by
    apply (best_iff hx hq).mpr
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i,rfl⟩
  let f : Option (Fin 3) → {z : Direction // Best (data x) z} := fun i ↦ ⟨_,good i⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ he ↦ inj (congrArg Subtype.val he),?_⟩
    intro z
    rcases (best_iff hx hq).mp z.property with h|⟨i,h⟩
    · exact ⟨none,Subtype.ext h.symm⟩
    exact ⟨some i,Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
      Fintype.card_option,Fintype.card_fin]

theorem four_optima :
    ∃ T : ℝ, 14.044300046 < T ∧ T < 14.044300047 ∧
      Nat.card {z : Direction // Best T z} = 4 := by
  obtain ⟨x,⟨hl,hr⟩,hq⟩ := crossing
  have hx : 2 < x := by linarith
  have hp : 0 < x := by linarith
  refine ⟨_,?_,?_,four hx hq⟩
  · have h : (6:ℝ)/(207948543304/100000000000) ≤ 6/x :=
      div_le_div_of_nonneg_left (by norm_num) hp hr
    unfold data
    linarith
  have h : 6/x ≤ (6:ℝ)/(207948543303/100000000000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  unfold data
  linarith

end DegreeInvariants.Variance
