import Z012556Reuse
namespace Q7.Orbit012556
theorem budget24_ordered :
    ¬ ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d=24 ∧
      Ports p a b c d e len = [0,26,36,56] := by
  rintro ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,_,he⟩
  exact ordered_excluded p a b c d e len ord sh hb hc hd he

#print axioms budget24_ordered
end Q7.Orbit012556
