module

public import DegreeInvariants.JointValue
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mixed moments of degrees over submodels

One marker records the retained set S. Each additional slot A can
test A ⊆ S or S ⊆ A and contribute any function of sizes and ranks.
This handles simultaneous Whitney sums on M|S and M/S. In particular,
with the cardinality and rank signs below it gives restriction moments
of the uniform two-end degrees, including the likelihood specializations.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset Reconstruction

variable {I E F R : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [CommSemiring R]

abbrev Probe (R : Type) := ℕ → ℕ → ℕ → ℕ → ℕ → R

def probeSum (w : Probe R) (r : Finset E → ℕ) (S : Finset E) : R :=
  ∑ A : Finset E, w S.card (r S) A.card (r A) (S ∩ A).card

def moments (w : I → Probe R) (a : ℕ → ℕ → R) (r : Finset E → ℕ) : R :=
  ∑ S : Finset E, a S.card (r S) * ∏ i, probeSum (w i) r S

def test (w : I → Probe R) (a : ℕ → ℕ → R) (r : Finset E → ℕ)
    (A : Option I → Finset E) : R :=
  a (A none).card (r (A none)) * ∏ i, w i (A none).card (r (A none))
    (A (some i)).card (r (A (some i))) (A none ∩ A (some i)).card

theorem expand_moments (w : I → Probe R) (a : ℕ → ℕ → R) (r : Finset E → ℕ) :
    moments w a r = ∑ A : Option I → Finset E, test w a r A := by
  let e : (Option I → Finset E) ≃ Finset E × (I → Finset E) :=
    Equiv.piOptionEquivProd
  have ht := e.symm.sum_comp (test w a r)
  rw [← ht,Fintype.sum_prod_type,moments]
  refine sum_congr rfl fun S _ ↦ ?_
  unfold probeSum
  rw [Fintype.prod_sum,mul_sum]
  rfl

/-- Only size, rank and intersection size are used in this result. -/
theorem marker_moments (w : I → Probe R) (a : ℕ → ℕ → R)
    {r : Finset E → ℕ} {s : Finset F → ℕ} (h : Match (Option I) r s) :
    moments w a r = moments w a s := by
  obtain ⟨e,he⟩ := h
  rw [expand_moments,expand_moments]
  refine Fintype.sum_equiv e _ _ fun A ↦ ?_
  simp only [test,(he A).size,(he A).rank,(he A).meet]

theorem joint_moments (w : I → Probe R) (a : ℕ → ℕ → R)
    {r : Finset E → ℕ} {s : Finset F → ℕ} {d : ℕ}
    (h : jointValue (Option I) d r = jointValue (Option I) d s) :
    moments w a r = moments w a s := by
  rw [joint_iff_observations,observations_iff] at h
  obtain ⟨e,he⟩ := h
  exact marker_moments w a ⟨e,fun A ↦ align_data (he A)⟩

def endpoints (b d : ℤ) (r : Finset E → ℕ) (S : Finset E) : ℤ :=
  ∑ A ∈ S.powerset, (-1:ℤ)^(r S + A.card) * d^(r A) * b^(r S - r A)

def endpointProbe (b d : ℤ) : Probe ℤ :=
  fun _ h j k c ↦ if c = j then (-1:ℤ)^(h+j) * d^k * b^(h-k) else 0

theorem endpoints_probe (b d : ℤ) (r : Finset E → ℕ) (S : Finset E) :
    probeSum (endpointProbe b d) r S = endpoints b d r S := by
  simp only [probeSum,endpointProbe,endpoints]
  rw [← sum_filter]
  congr 1
  ext A
  simp only [mem_filter,mem_univ,true_and,mem_powerset]
  exact ⟨fun h ↦ inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge),
    fun h ↦ by rw [inter_eq_right.mpr h]⟩

/-- An exact conditional moment on every size and rank stratum. -/
theorem degree_moments (b t : I → ℤ) (a : ℕ → ℕ → ℤ)
    {r : Finset E → ℕ} {s : Finset F → ℕ} {d : ℕ}
    (h : jointValue (Option I) d r = jointValue (Option I) d s) :
    (∑ S : Finset E, a S.card (r S) * ∏ i, endpoints (b i) (t i) r S) =
    (∑ T : Finset F, a T.card (s T) * ∏ i, endpoints (b i) (t i) s T) := by
  simpa only [moments,endpoints_probe] using
    joint_moments (fun i ↦ endpointProbe (b i) (t i)) a h

end DegreeInvariants.Genus
