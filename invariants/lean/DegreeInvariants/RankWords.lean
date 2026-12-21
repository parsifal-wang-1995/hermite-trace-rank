module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Abel

/-!
# An integral difference of permutation rank-word distributions

Words are stored in reverse order so push b appends the last symbol.
The free abelian group retains multiplicity and sign. The recursion G
on freedom matroid words appends a coloop by insertion and appends a
free element by insertion followed by truncation.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chains
open FreeAddCommGroup

abbrev Word := List Bool
abbrev Formal := FreeAddCommGroup Word

def push (b : Bool) : Formal →+ Formal := lift (fun w => of (b :: w))

@[simp] theorem push_of (b : Bool) (w : Word) : push b (of w) = of (b :: w) := by
  simp [push]

def insertAll : Word → Formal
  | [] => of [true]
  | b :: w => push b (insertAll w) + of (true :: b :: w)

def killLast : Word → Word
  | [] => []
  | true :: w => false :: w
  | false :: w => false :: killLast w

def ins : Formal →+ Formal := lift insertAll
def trunc : Formal →+ Formal := lift (fun w => of (killLast w))
def free : Formal →+ Formal := trunc.comp ins

def expansion : Word → Formal
  | [] => of []
  | true :: w => ins (expansion w)
  | false :: w => free (expansion w)

def G : Formal →+ Formal := lift expansion

def dif : Formal →+ Formal :=
  (push false).comp (push true) - (push true).comp (push false)

theorem dif_apply (x : Formal) :
    dif x = push false (push true x) - push true (push false x) := rfl

def comm : Formal →+ Formal := free.comp ins - ins.comp free

theorem comm_apply (x : Formal) : comm x = free (ins x) - ins (free x) := rfl

theorem ins_push (b : Bool) (x : Formal) :
    ins (push b x) = push b (ins x) + push true (push b x) := by
  have he : ins.comp (push b) = (push b).comp ins + (push true).comp (push b) := by
    apply lift_ext
    intro w
    simp [ins,insertAll]
  exact DFunLike.congr_fun he x

theorem trunc_true (x : Formal) : trunc (push true x) = push false x := by
  have he : trunc.comp (push true) = push false := by
    apply lift_ext
    intro w
    simp [trunc,killLast]
  exact DFunLike.congr_fun he x

theorem trunc_false (x : Formal) : trunc (push false x) = push false (trunc x) := by
  have he : trunc.comp (push false) = (push false).comp trunc := by
    apply lift_ext
    intro w
    simp [trunc,killLast]
  exact DFunLike.congr_fun he x

theorem expand_one (x : Formal) : G (push true x) = ins (G x) := by
  have he : G.comp (push true) = ins.comp G := by
    apply lift_ext
    intro w
    simp [G,expansion]
  exact DFunLike.congr_fun he x

theorem expand_zero (x : Formal) : G (push false x) = free (G x) := by
  have he : G.comp (push false) = free.comp G := by
    apply lift_ext
    intro w
    simp [G,expansion]
  exact DFunLike.congr_fun he x

theorem expand_dif (x : Formal) : G (dif x) = comm (G x) := by
  rw [dif_apply,map_sub,expand_zero,expand_one,expand_one,expand_zero,comm_apply]

theorem end_swap (x : Formal) :
    free (push true x) - ins (push false x) = dif x := by
  simp only [free,AddMonoidHom.comp_apply,ins_push,map_add,trunc_true,dif_apply]
  abel

theorem comm_true (x : Formal) :
    comm (push true x) = dif (ins x + push true x) := by
  rw [comm_apply]
  simp only [free,AddMonoidHom.comp_apply,ins_push,map_add,trunc_true,
    dif_apply]
  abel

theorem insert_dif (x : Formal) :
    ins (dif x) - comm (push true x) = 2 • push true (dif x) := by
  rw [comm_true]
  simp only [dif_apply,map_sub,ins_push,map_add]
  abel

theorem free_dif (x : Formal) : free (dif x) = 2 • push false (dif x) := by
  change trunc (ins (dif x)) = _
  rw [sub_eq_iff_eq_add.mp (insert_dif x),comm_true]
  simp only [map_add,map_nsmul,trunc_true,dif_apply,map_sub,trunc_false,sub_self,add_zero]

def ones (h : ℕ) : Formal := of (List.replicate h true)

theorem ones_succ (h : ℕ) : ones (h+1) = push true (ones h) := by
  simp [ones,List.replicate_succ]

theorem ins_ones (h : ℕ) : ins (ones h) = (h+1) • ones (h+1) := by
  induction h with
  | zero => simp [ins,ones,insertAll]
  | succ h ih =>
    rw [ones_succ (h+1),ones_succ h,ins_push,ih,ones_succ h,map_nsmul,add_smul (h+1) 1,one_smul]

theorem expand_ones (h : ℕ) : G (ones h) = h.factorial • ones h := by
  induction h with
  | zero => simp [G,ones,expansion]
  | succ h ih =>
    rw [ones_succ h,expand_one,ih,map_nsmul,ins_ones,smul_smul,Nat.factorial_succ,
      Nat.mul_comm,ones_succ h]

theorem comm_ones (h : ℕ) : comm (ones h) = (h+1) • dif (ones h) := by
  rw [comm_apply]
  have hfree : free (ones h) = (h+1) • push false (ones h) := by
    change trunc (ins (ones h)) = _
    rw [ins_ones,ones_succ,map_nsmul,trunc_true]
  rw [hfree,ins_ones,ones_succ,map_nsmul,map_nsmul,← smul_sub,end_swap]

/-- The first coordinate is F, the second is the auxiliary B. -/
def pair (h : ℕ) : ℕ → Formal × Formal
  | 0 => (ones h,0)
  | j+1 =>
    let (f,b) := pair h j
    let next := push true f - dif b
    (push false next - push true (push false f), next)

def F (h j : ℕ) := (pair h j).1
def B (h j : ℕ) := (pair h j).2

theorem B_succ (h j : ℕ) : B h (j+1) = push true (F h j) - dif (B h j) := by
  simp [F,B,pair]

theorem F_succ (h j : ℕ) :
    F h (j+1) = push false (B h (j+1)) - push true (push false (F h j)) := by
  simp [F,B,pair]

def alternating (h : ℕ) : ℕ → Formal
  | 0 => ones h
  | j+1 => dif (alternating h j)

theorem step_B (h j : ℕ) : G (B h (j+1)) = ins (G (F h j)) - comm (G (B h j)) := by
  rw [B_succ,map_sub,expand_one,expand_dif]

theorem step_F (h j : ℕ) : G (F h (j+1)) = free (G (B h (j+1))) - ins (free (G (F h j))) := by
  rw [F_succ,map_sub,expand_zero,expand_one,expand_zero]

/-- Exact coefficients, including the factorial needed for a one-flag gap. -/
theorem rank_difference (h j : ℕ) :
    G (F h (j+1)) = ((h+1).factorial * 2^j) • alternating h (j+1) ∧
    G (B h (j+1)) = ((h+1).factorial * 2^j) • push true (alternating h j) := by
  induction j with
  | zero =>
    have hb : G (B h 1) = (h+1).factorial • push true (ones h) := by
      rw [step_B,show F h 0 = ones h from rfl,show B h 0 = 0 from rfl,
        map_zero,map_zero,sub_zero,expand_ones,map_nsmul,ins_ones,ones_succ,
        smul_smul,Nat.factorial_succ,Nat.mul_comm]
    simp only [pow_zero,mul_one,alternating]
    refine ⟨?_,hb⟩
    rw [step_F,hb,show F h 0 = ones h from rfl,expand_ones]
    have hfree : free (ones h) = (h+1) • push false (ones h) := by
      change trunc (ins (ones h)) = _
      rw [ins_ones,ones_succ,map_nsmul,trunc_true]
    rw [map_nsmul,map_nsmul,hfree,map_nsmul,map_nsmul,smul_smul,Nat.mul_comm h.factorial,
      ← Nat.factorial_succ,← smul_sub,end_swap]
  | succ j ih =>
    have hb : G (B h (j+1+1)) =
        ((h+1).factorial * 2^(j+1)) • push true (alternating h (j+1)) := by
      rw [step_B,ih.1,ih.2,map_nsmul,map_nsmul,← smul_sub,alternating,insert_dif,
        smul_smul,pow_succ,mul_assoc]
    refine ⟨?_,hb⟩
    rw [step_F,hb,ih.1,show alternating h (j+1) = dif (alternating h j) from rfl,
      map_nsmul,map_nsmul,free_dif,
      map_nsmul,map_nsmul,smul_smul,pow_succ,mul_assoc,← smul_sub,end_swap]
    rfl

end DegreeInvariants.Chains
