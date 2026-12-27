import Total25
import ExcludeA
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
theorem excludedSite : RoutedChart 2147483649 2 := by
  intro z _ p E hE l h x hx hd hl
  exact (excludeA x hx E hE hd l h hl).elim

theorem chartUnion
    (cap : ∀ w : Fin 15 → W, Function.Injective w →
      (∀ i j, edge (w i) (w j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (routes : ∀ k : ℤ, 1 ≤ k → k ≤ 4 → ∀ d ∈ charts k, RoutedChart d k)
    (z : X) (hz : Middle z) : HasChart z := by
  obtain ⟨p,hx,lo,hi,_,d,hd,E,hE,db,l,mem,holes⟩ := cover25 z hz.1 hz.2 cap
  exact routes _ lo hi d hd z hz p E hE l mem hx db holes
#print axioms excludedSite
#print axioms chartUnion
end Q6TwoAxis.Mid25
