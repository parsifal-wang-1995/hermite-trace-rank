module

public import DegreeInvariants.IndexCertificates
public import DegreeInvariants.RankSignature
public import DegreeInvariants.MarkedInputs

/-!
# Nine positive samples on one pencil of a fixed real model

A homogeneous parameter (a,b) denotes the data a u + b v. The nine
stages are ordered by increasing b/a. Each certificate uses the same
auxiliary prime for checking coprimality.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant.Pencil
open Mathlib.Tactic.RealRootCount

abbrev Stage := Fin 9
def u : I → ℤ := ![101,102,103,101,109]
def v : I → ℤ := ![1600000000,8000000,40000,200,1]
def a : Stage → ℤ := ![1,150000,102000,101000,99000,80000,50000,20000,1000]
def b (i : Stage) : ℤ := if i = 0 then 0 else 1

def model (i : Stage) : Input :=
  { experiment false 1 with h := fun j ↦ a i * u j + b i * v j }

theorem increasing : ∀ i j, i < j → b i * a j < b j * a i := by decide +kernel

theorem positive : ∀ i j, 0 < (model i).h j := by decide +kernel

theorem valid {K : Type*} [CommRing K] (ht : IsUnit (2:K)) (i : Stage) :
    (model i).Valid K :=
  ⟨rfl,rfl,fun j ↦ (positive i j).ne',marked_gale ht false 1⟩

theorem sample_valid (K : Type*) [Field K] [CharZero K] (i : Stage) :
    (model i).Valid K := valid (isUnit_iff_ne_zero.mpr (by norm_num)) i

theorem quotient_valid (i : Stage) :
    (model i).Valid ((model i).Quot ℝ) := by
  have h : IsUnit (2:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h' := h.map (algebraMap ℝ ((model i).Quot ℝ))
  rw [map_ofNat] at h'
  exact valid h' i

def points (i : Stage) := 2*i.val+1
def minima (i : Stage) := min (i.val+1) 6
def last (i : Stage) := i.val-5
def middle (i : Stage) := points i - minima i - last i
def pd (i : Stage) := min i.val 2

structure Certificate (i : Stage) where
  plan : Plan
  go : Forward
  back : Backward
  simple : Exclusion
  rows : Fin (points i) → IndexRow

variable {i : Stage} (c : Certificate i)

def Certificate.ok :=
  c.go.test (model i) c.plan && c.back.test 107 (model i) c.plan &&
    c.simple.test 107 c.plan.p (coeffDerivative c.plan.p) &&
    decide (c.plan.p.length - 1 = 17) &&
    decide (realRootCount? (Sturm.certificate c.plan.p) = some (points i)) &&
    IndexRow.checkAll (model i) c.plan c.rows &&
    decide (IndexRow.tally c.rows false 0 = minima i ∧
      IndexRow.tally c.rows false 1 = middle i ∧ IndexRow.tally c.rows false 2 = last i ∧
      IndexRow.tally c.rows true 0 = pd i+1 ∧ IndexRow.tally c.rows true 1 = pd i ∧
      IndexRow.tally c.rows true 2 = 0)

structure Outcome (i : Stage) : Prop where
  counts : Report (model i) 17 (points i) (25-i.val)
  indices : (model i).morseCount false 0 = minima i ∧
    (model i).morseCount false 1 = middle i ∧ (model i).morseCount false 2 = last i
  positive : (model i).morseCount true 0 = pd i + 1 ∧
    (model i).morseCount true 1 = pd i ∧ (model i).morseCount true 2 = 0

theorem Certificate.prove (h : c.ok) : Outcome i := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg,hb⟩,hs⟩,hn⟩,hr⟩,ha⟩,hv⟩ := h
  let : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hc : Certified (model i) c.plan 107 :=
    ⟨⟨_,hg⟩,⟨_,hb⟩,⟨_,hs⟩⟩
  have cpx := (hc.complex (sample_valid ℂ _)).trans hn
  have rl := hc.real (sample_valid ℝ _) hr
  have e := (hc.audit (sample_valid ℝ _)
    ⟨rfl,by intro j; fin_cases j <;> rfl⟩ rl ha).2
  rw [← e] at hv
  obtain ⟨p,q,r,t⟩ := hv
  refine ⟨hc.report (quotient_valid i) (sample_valid ℂ _) (sample_valid ℝ _) cpx rl ?_,
    ⟨p,q,r⟩,t⟩
  unfold points
  omega

end DegreeInvariants.Eliminant.Pencil
