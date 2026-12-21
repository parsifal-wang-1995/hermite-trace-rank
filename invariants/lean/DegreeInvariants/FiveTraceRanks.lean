module

public import DegreeInvariants.FiveSystems
public import DegreeInvariants.RootRanks

/-!
# Complex and real ranks of the same trace tensor on the six systems

The complex rank is the evaluation of the marked three-site restriction
table. The real rank includes the additional conjugate-pair count.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open RealBlocks
open scoped TensorProduct

theorem Report.cubic {s : Input} {n r k : ℕ} (h : Report s n r k) :
    Cubic.Exact ℝ (s.Quot ℝ) k ∧ Cubic.Exact ℂ (ℂ ⊗[ℝ] s.Quot ℝ) n := by
  have := h.reduced
  have := h.finite
  have hc := Cubic.complex_identity (s.Quot ℝ)
  rw [(RealBlocks.invariants _).1,h.size] at hc
  exact ⟨Cubic.reduced_iff.mpr h.rank,hc⟩

theorem all_six (line : Bool) (j : ℕ) (hj : j ≤ 2) :
    let s := experiment line j
    ∃ k, Report s (Nat.card (s.Solutions ℂ)) (Nat.card (s.Solutions ℝ)) k := by
  have use_report {s : Input} {n r k : ℕ} (h : Report s n r k) :
      ∃ l, Report s (Nat.card (s.Solutions ℂ)) (Nat.card (s.Solutions ℝ)) l := by
    rw [h.complex,h.real]
    exact ⟨k,h⟩
  obtain ⟨a,b,c,d,e,f⟩ := six
  cases line <;> interval_cases j
  · exact use_report a
  · exact use_report b
  · exact use_report c
  · exact use_report d
  · exact use_report e
  · exact use_report f

theorem bridge {O : Type} [CommRing O] {g : Diagonal.Integral O} {t z : O}
    (p : Diagonal.Laws g z) (h : Cone.Half g t) (line : Bool) (j : ℕ) (hj : j ≤ 2) :
    let s := experiment line j
    let D := Cone.critical (Cone.recover (Cone.square p t line)) j (j+1)
    D = (Nat.card (s.Solutions ℂ):ℤ) ∧
    Cubic.Exact ℂ (ℂ ⊗[ℝ] s.Quot ℝ) D.toNat ∧
    ∃ k, Cubic.Exact ℝ (s.Quot ℝ) k ∧
      signature (s.Quot ℝ) = (Nat.card (s.Solutions ℝ):ℤ) ∧
      (Nat.card (s.Solutions ℝ):ℤ) = 3*D-2*k := by
  obtain ⟨k,hk⟩ := all_six line j hj
  obtain ⟨hR,hC⟩ := hk.cubic
  dsimp only
  rw [from_tensor p h line j hj,Int.toNat_natCast]
  exact ⟨rfl,hC,k,hR,hk.trace,by have := hk.relation; omega⟩

end DegreeInvariants.Eliminant
