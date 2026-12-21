module

public import DegreeInvariants.RealEvaluation
public import DegreeInvariants.TraceInertia

/-!
# From reciprocal score equations to both tensor rank and trace signature

All conclusions concern the original ideal with the five inverse equations.
They include injectivity of projection, reducedness, both point counts,
the two inertia indices, and the minimal real bilinear length.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Module RealBlocks

variable {s : Input} {d : Plan} {m : ℕ} [Fact (Nat.Prime m)]

def Certified.realAlgebra (h : Certified s d m) (hs : s.Valid (s.Quot ℝ))
    (hc : s.Valid ℂ) : s.Quot ℝ ≃ₐ[ℝ] Orbits.Product (poly ℝ d.p) :=
  (h.quotient hs hc).symm.trans (Orbits.split h.regular h.separable)

/-- Counts, inertia and a minimal number of rank-one tensors. -/
structure Report (s : Input) (n r k : ℕ) : Prop where
  reduced : IsReduced (s.Quot ℝ)
  finite : FiniteDimensional ℝ (s.Quot ℝ)
  size : finrank ℝ (s.Quot ℝ) = n
  complex : Nat.card (s.Solutions ℂ) = n
  real : Nat.card (s.Solutions ℝ) = r
  positive : sigPos (hermite (s.Quot ℝ)) = (n+r)/2
  negative : sigNeg (hermite (s.Quot ℝ)) = (n-r)/2
  trace : signature (s.Quot ℝ) = (r:ℤ)
  rank : ExactRank ℝ (s.Quot ℝ) k
  relation : r + 2*k = 3*n

theorem Certified.report (h : Certified s d m) (hs : s.Valid (s.Quot ℝ)) (hc : s.Valid ℂ)
    (hr : s.Valid ℝ) {n r k : ℕ} (hn : Nat.card (s.Solutions ℂ) = n)
    (hrt : Nat.card (s.Solutions ℝ) = r) (hk : r + 2*k = 3*n) : Report s n r k := by
  let e := h.realAlgebra hs hc
  have hd : finrank ℝ (s.Quot ℝ) = n := (h.dimension hs hc).trans ((h.complex hc).symm.trans hn)
  have hf := e.toLinearEquiv.finrank_eq
  rw [hd,RealBlocks.dimension,Fintype.card_coe,Fintype.card_coe] at hf
  have ha := (h.count hr).symm.trans hrt
  obtain ⟨h₁,h₂⟩ := inertia e
  rw [Fintype.card_coe,Fintype.card_coe] at h₁
  rw [Fintype.card_coe] at h₂
  refine ⟨isReduced_of_injective e e.injective,
    Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective,
    hd,hn,hrt,by omega,by omega,?_,?_,hk⟩
  · unfold signature
    omega
  have h₃ := (RealBlocks.rank _ _).transport e.symm
  rw [Fintype.card_coe,Fintype.card_coe] at h₃
  convert h₃ using 1
  omega

theorem Report.signature_of_rank {n r k : ℕ} (h : Report s n r k) :
    signature (s.Quot ℝ) = 3*(finrank ℝ (s.Quot ℝ):ℤ) - 2*k := by
  rw [h.trace,h.size]
  have := h.relation
  omega

end DegreeInvariants.Eliminant
