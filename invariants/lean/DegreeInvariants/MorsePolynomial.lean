module

public import DegreeInvariants.MorseRanks
public import DegreeInvariants.MorsePowers

/-!
# The real flag polynomial and its polar specialization

A path with l distinct orders has formal index h-l in rank h. Count
these paths with all beta multiplicities. The theorem identifies the
whole two-variable enumerator with the homogeneous degree transform.
The algebra works over any commutative ring.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus

variable {E R : Type} [LinearOrder E] [CommRing R] {r : Finset E → ℕ}
  {U F : Finset E} {e : E} (x y : R)

def monomial (r : Finset E → ℕ) (U : Finset E) (p : E → E) :=
  x^(levels U p) * y^(r U - levels U p)

def enumerator (r : Finset E → ℕ) (U : Finset E) :=
  ((sheets r U).map (monomial x y r U)).sum

private theorem block_sum (hr : RankAxioms r) (he : e ∈ U) (hn : e ∉ F) (hf : F ⊆ U) :
    ((mass r U F • (sheets r F).map (join e F)).map (monomial x y r U)).sum =
      headFactor x y r U F * enumerator x y r F := by
  rw [headFactor,enumerator,Multiset.map_nsmul,Multiset.sum_nsmul,Multiset.map_map,nsmul_eq_mul]
  by_cases h : mass r U F = 0
  · simp [h]
  have hk := closed_lt hr (beta_closed hr h) hf he hn
  rw [mul_comm _ (mass r U F : R),mul_assoc,← Multiset.sum_map_mul_left (a := x*y^(r U-r F-1))]
  refine congrArg (fun m : Multiset R ↦ (mass r U F : R) * m.sum)
    (Multiset.map_congr rfl ?_)
  intro p hp
  have hl := bound hr hp (S := F) subset_rfl
  rw [Function.comp_apply,monomial,levels_join hf he hn hp,monomial,pow_succ,
    show r U - (levels F p + 1) = (r U - r F - 1) + (r F - levels F p) by omega,pow_add]
  ring

theorem enumerator_rec (hr : RankAxioms r) (hu : U.Nonempty) :
    enumerator x y r U =
      ∑ F ∈ (U.erase (U.min' hu)).powerset,
        headFactor x y r U F * enumerator x y r F := by
  let A : Multiset (E → E) →+ R :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (monomial x y r U))
  change A (sheets r U) = _
  rw [sheets_rec _ hu,map_sum]
  refine sum_congr rfl fun F hF ↦ ?_
  obtain ⟨hf,hn⟩ := subset_erase.mp (mem_powerset.mp hF)
  exact block_sum x y hr (min'_mem _ hu) hn hf

theorem polynomial (hr : RankAxioms r) (U : Finset E) :
    enumerator x y r U = degree x y r U := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp [enumerator,monomial,levels,degree,term,hr.empty]
  rw [enumerator_rec x y hr hu,degree_rec x y hr (min'_mem _ hu)]
  refine sum_congr rfl fun F hF ↦ ?_
  obtain ⟨hf,hn⟩ := subset_erase.mp (mem_powerset.mp hF)
  rw [ih F ⟨hf,fun h ↦ hn (h (min'_mem _ hu))⟩]

def morse (r : Finset E → ℕ) (U : Finset E) :=
  ((sheets r U).map (fun p ↦ x^(r U - levels U p))).sum

private theorem at_one (r : Finset E → ℕ) (U : Finset E) :
    monomial (1:R) x r U = fun p ↦ x^(r U-levels U p) := by
  funext
  simp [monomial]

theorem specialization (hr : RankAxioms r) (U : Finset E) :
    morse x r U =
      ∑ S ∈ U.powerset,
        (-1:R)^r U * (-1:R)^S.card * (1+x)^r S * x^(r U-r S) := by
  simpa [morse,enumerator,at_one,degree,term] using polynomial (1:R) x hr U

theorem polar (hr : RankAxioms r) (U : Finset E) :
    ((sheets r U).map (fun p ↦ (2:R)^(r U - levels U p) * x^(r U - levels U p))).sum =
      degree 1 (2*x) r U := by
  simpa [enumerator,at_one,mul_pow] using polynomial (1:R) (2*x) hr U

theorem count (hr : RankAxioms r) (U : Finset E) :
    ((sheets r U).card : ℤ) = degree 1 1 r U := by
  simpa [enumerator,at_one] using polynomial (1:ℤ) 1 hr U

end DegreeInvariants.Morse
