module

public import DegreeInvariants.Uncrossing

/-!
# Five minima in the Ingleton inequality

The five left-side increments are ab, ac, ad, bc, bd. The five on
the other side are a, b, cd, abc, abd. Base and Full are Ingleton
before and after adjoining an auxiliary set everywhere. A to D adjoin
it to a single argument. The remaining hypotheses are diminishing
returns, and upper bounds on the five capped negative increments.
-/

@[expose] public section
namespace DegreeInvariants.Ingleton

set_option maxHeartbeats 2400000 in
theorem five_minima {z t ab ac ad bc bd a b cd abc abd : ℝ}
    (Base : 0 ≤ z)
    (Full : a+b+cd+abc+abd ≤ z+ab+ac+ad+bc+bd)
    (A : a+abc+abd ≤ z+ab+ac+ad)
    (B : b+abc+abd ≤ z+ab+bc+bd)
    (C : cd+abc ≤ z+ac+bc) (D : cd+abd ≤ z+ad+bd)
    (habc : abc ≤ ab) (hac : abc ≤ ac) (hbc : abc ≤ bc)
    (habd : abd ≤ ab) (had : abd ≤ ad) (hbd : abd ≤ bd)
    (aab : ab ≤ a) (aac : ac ≤ a) (aad : ad ≤ a)
    (bbc : bc ≤ b) (bbd : bd ≤ b)
    {u v w x y : ℝ}
    (ua : u ≤ a) (ut : u ≤ t) (vb : v ≤ b) (vt : v ≤ t)
    (wc : w ≤ cd) (wt : w ≤ t) (xc : x ≤ abc) (xt : x ≤ t)
    (yd : y ≤ abd) (yt : y ≤ t) :
    u+v+w+x+y ≤ z + min ab t + min ac t + min ad t + min bc t + min bd t := by
  simp only [min_def]
  split_ifs <;> linarith only [Base,Full,A,B,C,D,habc,hac,hbc,habd,had,hbd,
    aab,aac,aad,bbc,bbd,ua,ut,vb,vt,wc,wt,xc,xt,yd,yt]

end DegreeInvariants.Ingleton
