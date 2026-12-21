module

public import DegreeInvariants.SturmRoots

/-!
# A small producer for signed remainder certificates

Only the consecutive-degree case is needed here. Normalize by the
square of the preceding leading coefficient to control bit growth.
The producer is untrusted. The integer equalities and positive factors
in each returned list are checked by realRootCount? inside the kernel.
-/

@[expose] public section
namespace DegreeInvariants.Sturm
open Mathlib.Tactic.RealRootCount

def next (p q : List ℤ) (h : ℤ) : SturmStep ℤ :=
  let y := coeffLead q
  let x := coeffLead p
  let a := y*y
  let b := [x*coeffLead (q.dropLast)-y*coeffLead (p.dropLast), -x*y]
  let r := (coeffAddSmul a p (coeffMul b q)).take (q.length-1)
  ⟨a,b,h,r.map (fun z ↦ (-z)/h)⟩

def makeSteps : ℕ → List ℤ → List ℤ → ℤ → List (SturmStep ℤ)
  | 0, _, _, _ => []
  | k+1, p, q, h =>
    let s := next p q h
    s :: makeSteps k q s.r s.a

def certificate (p : List ℤ) : SturmCertificate ℤ :=
  ⟨p, makeSteps (p.length-1) p (coeffDerivative p) 1⟩

end DegreeInvariants.Sturm
