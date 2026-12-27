import Wide
import U4
import Small
import Rotate
namespace Q6TwoAxis.Pair26
open Area
def charts (k : ℤ) : List Nat := if k=1 then [1] else if k=2 then [9,129,2147483649] else if k=3 then [22,8201,268435465] else charts4
def perColor (k : ℤ) : ℤ := if k = 1 then 3 else if k ≤ 3 then 4 else 5
theorem atlasMid (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4) :
    ∃ D ∈ charts (count u x), ∃ E : N ≃ W,
      (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) ∧
      Wide.Shape (count u x) D (fun i => hole x (E i)) ∧
      (∀ c, score (fun i => hole x (E i)) (side c) ≤ perColor (count u x)) ∧
      ∀ i : N, D.testBit i.val → score (fun i => hole x (E i)) (neighbors i) ≤ 4 := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  have hk : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 := by omega
  have chart : ∃ E : N ≃ W, (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
      ∃ D ∈ charts (count u x), ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1 := by
    by_cases sm : count u x ≤ 2
    · obtain ⟨E,e,D,d,b⟩ := smallPorts u x hx (by omega) cap need indep
      refine ⟨E,e,D,?_,b⟩
      unfold charts
      split_ifs at * <;> first | assumption | omega
    by_cases four : count u x = 4
    · rw [four]
      exact portChart4 u x hx four cap need indep
    have ht : count u x = 3 := by omega
    obtain ⟨a,b,c,ab,ac,bc,same,found⟩ := ports3 u x hx ht
    have ha := (found a).mpr (.inl rfl)
    have hb := (found b).mpr (.inr (.inl rfl))
    have hc := (found c).mpr (.inr (.inr rfl))
    obtain ⟨E,hE,D,hd,ports⟩ := portChart u x hx a b c ab ac bc same
      (indep a c ha hc) (indep b c hb hc) cap (need a ha) (need b hb) (need c hc)
    rw [ht]
    exact ⟨E,hE,D,hd,fun i => (ports i).trans (found (E i)).symm⟩
  obtain ⟨E,hE,D,hd,db⟩ := chart
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  refine ⟨D,hd,E,hE,db,hw,?_,?_⟩
  · intro c
    rw [side,score_filter]
    have t := ch (color (E 0) ^^ c)
    rw [← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simp only [beq_iff_eq,same] at t ⊢
    unfold perColor
    split_ifs at * <;> omega
  · intro i h
    rw [neighbors,score_filter]
    change stencil (fun j => hole x (E j)) i ≤ 4
    rw [stencil_transport E hE (hole x) i]
    exact four x (hu ▸ hx) _ ((db i).mp h)
#print axioms atlasMid
end Q6TwoAxis.Pair26
