import Bridge
namespace Q7.Orbit001247
open SnakeAllCrossings SnakeCross45Parallel

theorem facing001247 (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
      (hb : 2≤b) (hc : 2≤c) (hd : 2≤d),
      Good p ∧ Shape p a b c d e ∧ b+d ≤ 26 ∧
      (b+d = 22 → Ports p a b c d e len = [0,36,40,48] →
        let w := walk (cutsOf a b c d e len hb hc hd) p
        (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧
        (holes w).length = 8 ∧
        (∀ x ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent x)) ∧
        32 ∈ holes w ∧ 5 ≤ (holes w).countP shared.contains) := by
  obtain ⟨p,a,b,c,d,e,len,ord,sh,hb,hc,hd,cap,_⟩ := case4_facing hw
  exact ⟨p,a,b,c,d,e,len,hb,hc,hd,ord,sh,cap,fun _ => bridge p a b c d e len ord sh hb hc hd⟩

#print axioms facing001247
end Q7.Orbit001247
