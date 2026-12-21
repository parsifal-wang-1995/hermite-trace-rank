module

public import DegreeInvariants.JointValue
public import DegreeInvariants.OneStep
public import DegreeInvariants.Sublinear

/-!
# The three statements of the unlabelled hierarchy

At fixed genus use the same padding dimension on both sides. Equality
descends to every smaller genus, each step is strict already on
rational planes, and a sublinear genus suffices for isomorphism.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset Reconstruction

variable {I J E F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}

omit [DecidableEq I] in
theorem restrict_data (f : J ↪ I) {A : I → Finset E} {B : I → Finset F}
    (h : data r A = data s B) : data r (A ∘ f) = data s (B ∘ f) := by
  classical
  funext q
  rcases q with i|⟨b,p⟩
  · exact congrFun h (.inl (f i))
  obtain ⟨i,j,hij,hp⟩ := edge_pair p
  let t := edge (f i) (f j) (f.injective.ne hij)
  have ht : t.val = {f i,f j} := rfl
  have e := congrFun h (.inr (b,t))
  cases b
  · simpa only [data,query,both_pair _ hp,both_pair _ ht,Function.comp_apply] using e
  · simpa only [data,query,either_pair _ hp,either_pair _ ht,Function.comp_apply] using e

theorem joint_down [Nonempty I] {d : ℕ} (d' : ℕ)
    (hn : Fintype.card J ≤ Fintype.card I)
    (h : jointValue I d r = jointValue I d s) :
    jointValue J d' r = jointValue J d' s := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  rw [joint_iff_observations,observations_iff] at h ⊢
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := restrict_match f e (fun A ↦ align_data (he A))
  refine ⟨g,fun A ↦ ?_⟩
  obtain ⟨C,hc,hb⟩ := hg A
  have ha := restrict_data f (he C)
  rwa [hc,hb] at ha

/-- The padding in the concrete rank-three construction of One more set. -/
def dimension (n g : ℕ) := g^2 * (n+3)

def planeValue (g : ℕ) (u : E → Fin 3 → ℚ) : ℝ :=
  jointValue (Fin g) (dimension (Fintype.card E) g) (rationalRank u)

theorem joint_strict (g : ℕ) (hg : 0 < g) (n : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (u v : P → Fin 3 → ℚ),
      n < Fintype.card P ∧
      Plane (rationalRank u) ∧ Plane (rationalRank v) ∧
      planeValue g u = planeValue g v ∧
      planeValue (g+1) u ≠ planeValue (g+1) v := by
  let : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  obtain ⟨P,_,_,u,v,hn,hu,hv,he,hne⟩ := rational_one_step g hg n
  refine ⟨P,‹_›,‹_›,u,v,hn,hu,hv,?_,?_⟩
  · exact (joint_iff_tutte _ hu.matroid hv.matroid).mpr he
  · exact fun e ↦ hne ((joint_iff_tutte _ hu.matroid hv.matroid).mp e)

theorem joint_reconstruction (hr : RankAxioms r) (hs : RankAxioms s)
    {g d : ℕ} (hg : bound (bases r).card ≤ g)
    (h : jointValue (Fin g) d r = jointValue (Fin g) d s) : Isomorphic r s := by
  have hp : 0 < g := by unfold bound at hg; omega
  let : Nonempty (Fin g) := ⟨⟨0,hp⟩⟩
  exact reconstruction hr hs hg ((joint_iff_tutte _ hr hs).mp h)

end DegreeInvariants.Genus
