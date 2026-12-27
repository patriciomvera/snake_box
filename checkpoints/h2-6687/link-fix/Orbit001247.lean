import ModelProof
import FourLink001247
import Refutation

namespace Q7.Orbit001247
open SnakeAllCrossings SnakeCross45Parallel OrbitCert

-- This exclusion applies to every ordered witness with the specified
-- facing columns, independently of the numerical split on the other side.
theorem ordered_excluded (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : Ports p a b c d e len = [0,36,40,48]) : False := by
  have h := physical len ord sh hb hc hd he
  obtain ⟨_,eight,_,center,many⟩ := bridge p a b c d e len ord sh hb hc hd he
  exact refutes (assign p) (linkRoots (h.model eight center many))

-- Exact budget-22 specialization, with no catalogue or solver assumption.
theorem budget22_001247 :
    ¬ ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d=22 ∧
      Ports p a b c d e len = [0,36,40,48] := by
  rintro ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,_,he⟩
  exact ordered_excluded p a b c d e len ord sh hb hc hd he

-- Keep all other branches available to a subsequent four-crossing proof.
theorem case4_after_001247 (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      ¬(b+d=22 ∧ Ports p a b c d e len = [0,36,40,48]) := by
  obtain ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,_⟩ := case4_facing hw
  exact ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,fun bad =>
    budget22_001247 ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,bad.1,bad.2⟩⟩

#print axioms ordered_excluded
#print axioms budget22_001247
#print axioms case4_after_001247
end Q7.Orbit001247
