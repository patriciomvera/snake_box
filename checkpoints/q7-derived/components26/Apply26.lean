import Masks26
import Definitions
import Restore26
import Test26
open C3Rows C3Sat LeftToSolvePilot SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert SnakeForestExtremalFast SnakePairLiteral SnakePairProgram C3Banks
namespace Bank26
private theorem unpacked {p : Nat} (hp : p<64) : ∃ w : Word 6, pack w=p := by
  let w : Word 6 := fun i => p.testBit i.val
  refine ⟨w,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i<6
  · exact pack_bit w ⟨i,hi⟩
  have le : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp le)]

theorem limit {a b : Nat} (H : Separate (@wordAdj 6) a (b+1))
    (pos : 1 ≤ a) (total : a+(b+1)=26) : a ≤ 13 := by
  obtain ⟨f,m,iso,supp,hm⟩ := Q7Extend.restore H total Q7Extend.allTests
  have inside (v : Word 6) (hv : (∃ i, v=f (H.left i)) ∨ ∃ i, v=f (H.right i)) :
      pack v ∈ Component26.sites m :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt v),(supp v).mpr hv⟩
  have nb {n : Nat} (pn : 1 ≤ n) (i : Fin (n+1)) :
      ∃ j : Fin (n+1), i.val+1=j.val ∨ j.val+1=i.val := by
    by_cases h : i.val=0
    · exact ⟨⟨1,by omega⟩,.inl (by simp [h])⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp; omega)⟩
  refine Component26.small m hm ?_ a (fun i => pack (f (H.left i))) ?_ ?_ ?_
  · intro z lt hz
    obtain ⟨v,rfl⟩ := unpacked lt
    rcases (supp v).mp hz with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨j,ij⟩ := nb pos i
      exact ⟨_,inside _ (.inl ⟨j,rfl⟩),(packAdj _ _).mpr ((iso.2 _ _).mpr ((H.leftOrdered.2 i j).mpr ij))⟩
    · obtain ⟨j,ij⟩ := nb (by omega) i
      exact ⟨_,inside _ (.inr ⟨j,rfl⟩),(packAdj _ _).mpr ((iso.2 _ _).mpr ((H.rightOrdered.2 i j).mpr ij))⟩
  · intro i j e
    exact H.leftOrdered.1 (iso.1 (pack_injective e))
  · exact fun i => inside _ (.inl ⟨i,rfl⟩)
  · exact fun i j e => (packAdj _ _).mpr ((iso.2 _ _).mpr ((H.leftOrdered.2 i j).mpr (.inl e)))

#print axioms limit
theorem C2_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro u v sum lim
  rintro ⟨x,y,_,hx,hy,sep⟩
  cases v with
  | zero => omega
  | succ n =>
    have := limit (a:=u) (b:=n) ⟨x,y,hx,hy,sep⟩ (by omega) sum
    omega
#print axioms C2_H2_H1
theorem C3_H1_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  exact C2_H2_H1
#print axioms C3_H1_H1
theorem C3_H2_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  exact C2_H2_H1
#print axioms C3_H2_H1
theorem C3_H3_H1 : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H1 := by
  exact C2_H2_H1
#print axioms C3_H3_H1
end Bank26
