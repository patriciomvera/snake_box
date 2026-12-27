import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
def H1 : Prop :=
  let edge := fun x y:Fin 6→Bool =>
    ∃ i, x i≠y i ∧ ∀ j, j≠i→x j=y j
  ∀ z:Fin 27→Fin 6→Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val+1=j.val ∧ i.val≠25)∨(j.val+1=i.val ∧ j.val≠25)) →
 (  let q := fun (i:Fin 27) (j:Fin 5) => z i j.succ
  let k := ∑ i:Fin 26, if i.val≠25 ∧ z i.castSucc 0≠z i.succ 0 then (1:ℤ) else 0
  ∃ D∈([22, 8201, 268435465]:List Nat), ∃ E:Fin 32 ≃ (Fin 5→Bool),
  (∀ i j, [1, 2, 4, 8, 16].contains (i.val^^^j.val)=true↔∃ a, E i a≠E j a ∧ ∀ b, b≠a→E i b=E j b) ∧
  k=3 ∧ (([0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30]:List (Fin 32)).filter fun i => ((1:ℤ)-(if ∃ j, q j=E i then 1 else 0)) == 1).length=4 ∧
  ∀ i:Fin 32, D.testBit i.val=true ↔
    (∑ j, if q j=E i then (1:ℤ) else 0) - (if ∃ j, q j=E i then 1 else 0)=1) →
  ∃ p∈([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177), (9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857), (9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)]:List (Nat × Nat)), ∃ f: (Fin 6→Bool)→Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j∈[f i^^^1, f i^^^2, f i^^^4, f i^^^8, f i^^^16, f i^^^32]↔edge i j) ∧
    (∀ b, p.1.testBit (f b)=true↔∃ i, z i=b) ∧
    ∀ i, p.2.testBit i=true↔i=f (z 26)∨i=f (z 0)∨i=f (z 25)

def H2 : Prop :=
  let edge := fun x y:Fin 6→Bool =>
    ∃ i, x i≠y i ∧ ∀ j, j≠i→x j=y j
  ∀ z:Fin 27→Fin 6→Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val+1=j.val ∧ i.val≠25)∨(j.val+1=i.val ∧ j.val≠25)) →
 (  let q := fun (i:Fin 27) (j:Fin 5) => z i j.succ
  let k := ∑ i:Fin 26, if i.val≠25 ∧ z i.castSucc 0≠z i.succ 0 then (1:ℤ) else 0
  ∃ D∈([22, 8201, 268435465]:List Nat), ∃ E:Fin 32 ≃ (Fin 5→Bool),
  (∀ i j, [1, 2, 4, 8, 16].contains (i.val^^^j.val)=true↔∃ a, E i a≠E j a ∧ ∀ b, b≠a→E i b=E j b) ∧
  k=3 ∧ (([0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30]:List (Fin 32)).filter fun i => ((1:ℤ)-(if ∃ j, q j=E i then 1 else 0)) == 1).length≠4 ∧
  ∀ i:Fin 32, D.testBit i.val=true ↔
    (∑ j, if q j=E i then (1:ℤ) else 0) - (if ∃ j, q j=E i then 1 else 0)=1) →
  ∃ p∈([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177), (9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857), (9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)]:List (Nat × Nat)), ∃ f: (Fin 6→Bool)→Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j∈[f i^^^1, f i^^^2, f i^^^4, f i^^^8, f i^^^16, f i^^^32]↔edge i j) ∧
    (∀ b, p.1.testBit (f b)=true↔∃ i, z i=b) ∧
    ∀ i, p.2.testBit i=true↔i=f (z 26)∨i=f (z 0)∨i=f (z 25)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro a b z inj link frame
  obtain ⟨D,h,E,hE,eq,db⟩ := frame
  let q := fun (i : Fin 27) (j : Fin 5) => z i j.succ
  by_cases hq : (([0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] : List (Fin 32)).filter fun i => ((1:ℤ)-(if ∃ j, q j=E i then 1 else 0)) == 1).length = 4
  · exact a z inj link ⟨D,h,E,hE,eq,hq,db⟩
  · exact b z inj link ⟨D,h,E,hE,eq,hq,db⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
