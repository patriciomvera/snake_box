import Both
import Routes
namespace Census
open Batch SnakeAllCrossings SnakeCross45Parallel Q7.Orbit012347

theorem oldAll (B : Nat → Prop) : ∀ u ∈ retained, Excluded u B := by
  apply reduction
  intro u hu
  by_cases h : u ∈ newClosed
  · exact batch B u h
  apply last45 B
  rw [←reconciliation.2.2.2.2.1,List.mem_filter]
  simp [hu,h]

theorem allEven : PhysicalBudgetExcluded (fun n => n%2=0) := by
  intro p a b c d e len ord sh hb hc hd bd
  have pw := facingIndependent p a b c d e len ord sh hb hc hd
  obtain ⟨f,_,g,s,m⟩ := evenCover p a b c d e len ord sh hb hc hd bd pw
  exact oldAll (fun _ => True) _ m _ a b c d e len g s hb hc hd trivial rfl

theorem remaining_of_nine
    (donors : ∀ v ∈ targets, SetClosed v (fun n => 4 ≤ n ∧ n ≤ 26 ∧ n%2=1)) :
    PhysicalBudgetExcluded (fun n => 4 ≤ n ∧ n ≤ 26 ∧ n ≠ 22 ∧ n ≠ 24) := by
  intro p a b c d e len ord sh hb hc hd bd
  by_cases par : (b+d)%2=0
  · exact allEven p a b c d e len ord sh hb hc hd par
  have pw := facingIndependent p a b c d e len ord sh hb hc hd
  obtain ⟨f,_,g,s,m⟩ := oddCover p a b c d e len ord sh hb hc hd (by omega) pw
  exact routeOdd _ donors _ m _ a b c d e len g s hb hc hd ⟨bd.1,bd.2.1,by omega⟩ rfl
#print axioms allEven
#print axioms remaining_of_nine
