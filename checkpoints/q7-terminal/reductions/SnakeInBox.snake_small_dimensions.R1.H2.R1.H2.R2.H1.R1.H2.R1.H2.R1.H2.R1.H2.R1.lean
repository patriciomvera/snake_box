import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  let budget := fun m i : Nat => if m.testBit i then 1 else 2
  ∀ p ∈ ([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177)] : List (Nat × Nat)),
    ∀ (v : Nat → Bool) (a : Nat),
      (∀ i, v i → i < 64) → ((List.range 64).filter v).length = 25 →
      (∀ i, v i → ((adj i).filter v).length ≤ budget p.2 i) →
      (∀ i, v i → budget p.2 i ≤ ((adj i).filter v).length + if i = a then 1 else 0) →
      (∀ i, p.2.testBit i → v i) → (∀ i, v i → (((2^64-1) ^^^ p.1) ||| p.2).testBit i) → False
def H2 : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  let budget := fun m i : Nat => if m.testBit i then 1 else 2
  ∀ p ∈ ([(9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857)] : List (Nat × Nat)),
    ∀ (v : Nat → Bool) (a : Nat),
      (∀ i, v i → i < 64) → ((List.range 64).filter v).length = 25 →
      (∀ i, v i → ((adj i).filter v).length ≤ budget p.2 i) →
      (∀ i, v i → budget p.2 i ≤ ((adj i).filter v).length + if i = a then 1 else 0) →
      (∀ i, p.2.testBit i → v i) → (∀ i, v i → (((2^64-1) ^^^ p.1) ||| p.2).testBit i) → False
def H3 : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  let budget := fun m i : Nat => if m.testBit i then 1 else 2
  ∀ p ∈ ([(9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)] : List (Nat × Nat)),
    ∀ (v : Nat → Bool) (a : Nat),
      (∀ i, v i → i < 64) → ((List.range 64).filter v).length = 25 →
      (∀ i, v i → ((adj i).filter v).length ≤ budget p.2 i) →
      (∀ i, v i → budget p.2 i ≤ ((adj i).filter v).length + if i = a then 1 else 0) →
      (∀ i, p.2.testBit i → v i) → (∀ i, v i → (((2^64-1) ^^^ p.1) ||| p.2).testBit i) → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro l m r p hp
  change p ∈ ([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177)] : List (Nat × Nat)) ++ [(9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857)] ++ [(9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)] at hp
  rw [List.mem_append,List.mem_append] at hp
  rcases hp with (h|h)|h
  · exact l p h
  · exact m p h
  · exact r p h
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
