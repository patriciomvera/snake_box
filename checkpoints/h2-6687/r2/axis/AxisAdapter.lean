import Root
import CountTransport

open SnakeAllCrossings
namespace AxisAdapter
theorem low (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3) (c4 : ¬ CaseWitness 4) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨p, ordered, _, _, lo, hi⟩
  let k := (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 0 != t.2 0)
  have w : CaseWitness k := (portable_cases k).mpr ⟨0, p, ordered, rfl⟩
  change 2 ≤ k at lo
  change k ≤ 4 at hi
  have range : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases range with e | e | e
  · exact c2 (e ▸ w)
  · exact c3 (e ▸ w)
  · exact c4 (e ▸ w)

theorem high (c5 : ¬ CaseWitness 5) (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨p, ordered, _, _, lo, hi, _⟩
  let k := (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 0 != t.2 0)
  have w : CaseWitness k := (portable_cases k).mpr ⟨0, p, ordered, rfl⟩
  change 5 ≤ k at lo
  change k ≤ 7 at hi
  have range : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases range with e | e | e
  · exact c5 (e ▸ w)
  · exact c6 (e ▸ w)
  · exact c7 (e ▸ w)
end AxisAdapter

#check AxisAdapter.low
#print axioms AxisAdapter.low
#check AxisAdapter.high
#print axioms AxisAdapter.high
