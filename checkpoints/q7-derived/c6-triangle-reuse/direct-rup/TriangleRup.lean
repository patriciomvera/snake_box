import SeedRules
import RupReplay5
namespace TriangleRup
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
def checked (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) (rows : List (Rule × Nat)) : Bool :=
  rows.all fun t => decide (t.1.good fixed root support ps k bindings) && (t.1.val support == Q7Rup.val t.2)
theorem sound {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (rows : List (Rule × Nat)) (ok : checked fixed root support ps k bindings rows = true) :
    ∀ u ∈ rows.map Prod.snd, Q7Rup.Sat (model p d w) (Q7Rup.val u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp ok t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact Rule.sound h c sub sub4 rootND rootLen fit lim0 assigned t.1 (of_decide_eq_true good)
end TriangleRup
#print axioms TriangleRup.sound
