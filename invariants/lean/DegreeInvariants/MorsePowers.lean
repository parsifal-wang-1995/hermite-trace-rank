module

public import DegreeInvariants.MorseBeta
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The homogeneous degree satisfies the ordered recursion

For rank h this is (-d)^h χ(b/d), written without division and with
d = x+y and b = y. One step peels off a block of rank k and contributes
one factor x and k-1 factors y per unit of beta.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E R : Type} [DecidableEq E] [CommRing R] {r : Finset E → ℕ}
  {U F S : Finset E} {e : E} (x y : R)

def term (r : Finset E → ℕ) (U S : Finset E) :=
  (-1:R)^r U * (-1:R)^S.card * (x+y)^r S * y^(r U-r S)

def degree (r : Finset E → ℕ) (U : Finset E) :=
  ∑ S ∈ U.powerset, term x y r U S

def headFactor (r : Finset E → ℕ) (U F : Finset E) :=
  x*y^(r U-r F-1)*(mass r U F : R)

private def common (r : Finset E → ℕ) (U S : Finset E) :=
  (-1:R)^r U * (-1:R)^S.card * (x+y)^r S * x * y^(r U-r S-1)

private theorem cast_mass (hr : RankAxioms r) (hs : F ⊆ U) :
    (mass r U F : R) =
      (-1:R)^(r U+r F) * difference (fun T ↦ (r T : R)) U F := by
  have h := congrArg (fun m : ℤ ↦ (m : R)) (mass_cast hr hs)
  simp only [betaZ,difference,Int.cast_natCast,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_sum] at h
  exact h

private theorem distribute (hr : RankAxioms r) (hf : F ⊆ U)
    (he : e ∈ U) (hn : e ∉ F) (hs : S ⊆ F) :
    headFactor x y r U F * term x y r F S =
      common x y r U S * difference (fun T ↦ (r T : R)) U F := by
  have hle := hr.mono hs
  by_cases hk : r F < r U
  · have heq : r U - r S - 1 = (r U - r F - 1) + (r F - r S) := by omega
    have hp : (-1:R)^r F * (-1:R)^r F = 1 := by rw [← mul_pow]; simp
    rw [headFactor,cast_mass hr hf,term,common,heq,pow_add,pow_add]
    linear_combination x * y^(r U-r F-1) * (-1:R)^r U *
      difference (fun T ↦ (r T : R)) U F * (-1:R)^S.card *
      (x+y)^r S * y^(r F-r S) * hp
  have hz : mass r U F = 0 := by
    by_contra h
    exact hk (closed_lt hr (beta_closed hr h) hf he hn)
  have hd : difference (fun T ↦ (r T : R)) U F = 0 := by
    have h : ((-1:R)^(r U+r F)) * (-1:R)^(r U+r F) = 1 := by rw [← mul_pow]; simp
    rw [← one_mul (difference _ _ _),← h,mul_assoc,← cast_mass hr hf,hz]
    simp
  rw [headFactor,hz,hd]
  simp

private theorem pair (hr : RankAxioms r) (he : e ∉ U) (hs : S ⊆ U) :
    term x y r (insert e U) S + term x y r (insert e U) (insert e S) =
      common x y r (insert e U) S * ((r S : R) - r (insert e S)) := by
  have hn : e ∉ S := fun h ↦ he (hs h)
  have h₁ := hr.mono (subset_insert e S)
  have h₂ := gain_le hr e S
  have h₃ := hr.mono (insert_subset_insert e hs)
  rw [term,term,card_insert_of_notMem hn,pow_succ]
  rcases h₁.eq_or_lt with h|h
  · rw [← h]
    ring
  have heq : r (insert e S) = r S + 1 := by omega
  have hp : y^(r (insert e U) - r S) = y^(r (insert e U) - r S - 1) * y := by
    rw [← pow_succ]
    congr 1
    omega
  rw [common,heq,hp,pow_succ,Nat.cast_add,Nat.cast_one,← Nat.sub_sub]
  ring

private theorem above (hr : RankAxioms r) (he : e ∉ U) (hs : S ⊆ U) :
    ∑ F ∈ U.powerset, (if S ⊆ F then
      headFactor x y r (insert e U) F * term x y r F S else 0) =
      term x y r (insert e U) S + term x y r (insert e U) (insert e S) := by
  rw [pair _ _ hr he hs,← difference_gain (fun T ↦ (r T : R)) he hs,mul_sum]
  refine sum_congr rfl fun F hF ↦ ?_
  have hf := mem_powerset.mp hF
  split
  next h =>
    exact distribute x y hr (hf.trans (subset_insert e U)) (mem_insert_self _ _)
      (fun h' ↦ he (hf h')) h
  rw [mul_zero]

theorem degree_step (hr : RankAxioms r) (he : e ∉ U) :
    degree x y r (insert e U) =
      ∑ F ∈ U.powerset, headFactor x y r (insert e U) F * degree x y r F := by
  rw [degree,sum_powerset_insert he,← sum_add_distrib]
  calc
    _ = ∑ S ∈ U.powerset, ∑ F ∈ U.powerset, (if S ⊆ F then
          headFactor x y r (insert e U) F * term x y r F S else 0) :=
      sum_congr rfl fun _ hS ↦ (above _ _ hr he (mem_powerset.mp hS)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun F hF ↦ ?_
      have h : U.powerset.filter (fun S ↦ S ⊆ F) = F.powerset := by
        ext S
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun hs ↦ ⟨hs.trans (mem_powerset.mp hF),hs⟩⟩
      rw [← sum_filter,h,degree,mul_sum]

theorem degree_rec (hr : RankAxioms r) (he : e ∈ U) :
    degree x y r U =
      ∑ F ∈ (U.erase e).powerset, headFactor x y r U F * degree x y r F := by
  have h := degree_step x y hr (notMem_erase e U)
  rwa [insert_erase he] at h

end DegreeInvariants.Morse
