import Coverage
import Rows112346
import Rows123355
import Rows123556
namespace Census
open Batch SnakeAllCrossings SnakeCross45Parallel Q7.Orbit012347
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def newClosed : List (List Nat) := [[0, 5, 38, 56], [0, 11, 44, 48], [0, 17, 38, 56], [0, 19, 36, 56], [0, 35, 50, 60], [0, 36, 55, 56], [0, 37, 6, 56], [0, 40, 49, 62], [0, 41, 14, 48], [0, 41, 48, 62], [0, 50, 35, 60], [0, 52, 39, 56], [0, 6, 55, 56], [0, 12, 49, 62], [0, 13, 48, 62], [0, 13, 62, 48], [0, 35, 59, 60], [0, 55, 6, 56], [0, 59, 35, 60], [0, 61, 14, 48], [0, 11, 50, 60], [0, 13, 54, 56], [0, 22, 39, 56], [0, 23, 38, 56], [0, 26, 35, 60], [0, 29, 38, 56], [0, 37, 57, 62], [0, 45, 49, 62]]
def remaining : List (List Nat) := [[0, 24, 40, 48], [0, 20, 40, 48], [0, 12, 40, 48], [0, 40, 12, 48], [0, 60, 12, 48], [0, 12, 60, 48], [0, 40, 48, 60], [0, 12, 48, 60], [0, 26, 44, 48], [0, 22, 36, 56], [0, 20, 38, 56], [0, 30, 38, 56], [0, 14, 54, 56], [0, 42, 50, 60], [0, 14, 50, 60], [0, 35, 44, 48], [0, 19, 44, 48], [0, 35, 36, 56], [0, 7, 36, 56], [0, 33, 38, 56], [0, 53, 38, 56], [0, 37, 54, 56], [0, 49, 50, 60], [0, 41, 50, 60], [0, 13, 50, 60], [0, 7, 54, 56], [0, 28, 47, 48], [0, 36, 7, 56], [0, 28, 39, 56], [0, 12, 55, 56], [0, 54, 7, 56], [0, 63, 7, 56], [0, 31, 39, 56], [0, 15, 55, 56], [0, 7, 63, 56], [0, 19, 35, 60], [0, 31, 35, 60], [0, 7, 59, 60], [0, 25, 33, 62], [0, 9, 49, 62], [0, 15, 49, 62], [0, 7, 57, 62], [0, 52, 56, 63], [0, 38, 56, 63], [0, 7, 56, 63]]
theorem reconciliation :
    residual.length = 73 ∧ newClosed.length = 28 ∧ newClosed.Nodup ∧
    (∀ u ∈ newClosed, u ∈ residual) ∧
    residual.filter (fun u => !newClosed.contains u) = remaining ∧
    remaining.Nodup ∧ remaining.length = 45 := by decide +kernel
theorem batch (B : Nat → Prop) : ∀ u ∈ newClosed, Excluded u B :=
  (consAll (New112346.row0_5_38_56 B) (consAll (New112346.row0_11_44_48 B) (consAll (New112346.row0_17_38_56 B) (consAll (New112346.row0_19_36_56 B) (consAll (New112346.row0_35_50_60 B) (consAll (New112346.row0_36_55_56 B) (consAll (New112346.row0_37_6_56 B) (consAll (New112346.row0_40_49_62 B) (consAll (New112346.row0_41_14_48 B) (consAll (New112346.row0_41_48_62 B) (consAll (New112346.row0_50_35_60 B) (consAll (New112346.row0_52_39_56 B) (consAll (New123355.row0_6_55_56 B) (consAll (New123355.row0_12_49_62 B) (consAll (New123355.row0_13_48_62 B) (consAll (New123355.row0_13_62_48 B) (consAll (New123355.row0_35_59_60 B) (consAll (New123355.row0_55_6_56 B) (consAll (New123355.row0_59_35_60 B) (consAll (New123355.row0_61_14_48 B) (consAll (New123556.row0_11_50_60 B) (consAll (New123556.row0_13_54_56 B) (consAll (New123556.row0_22_39_56 B) (consAll (New123556.row0_23_38_56 B) (consAll (New123556.row0_26_35_60 B) (consAll (New123556.row0_29_38_56 B) (consAll (New123556.row0_37_57_62 B) (consAll (New123556.row0_45_49_62 B) (by simp)))))))))))))))))))))))))))))

theorem subtractBatch (n : Nat) (w : ∃ u ∈ residual, Realized u n) :
    ∃ u ∈ remaining, Realized u n := by
  obtain ⟨u,hu,r⟩ := w
  have no : u ∉ newClosed := fun h => (iff_realized _ _).mpr (batch (· = n) _ h) r
  refine ⟨u,?_,r⟩
  rw [← reconciliation.2.2.2.2.1,List.mem_filter]
  simp [hu,no]

theorem updated_case4 (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      (Ports p a b c d e len).Pairwise IndependentPorts ∧
      (b+d=22 ∨ b+d=24 → ∃ u ∈ remaining, Realized u (b+d)) := by
  obtain ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,cap,pw,m⟩ := case4_coverage hw
  exact ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,cap,pw,fun bd => subtractBatch _ (m bd)⟩
#print axioms reconciliation
#print axioms batch
#print axioms updated_case4
theorem updated22 (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=22) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ u ∈ remaining, Realized u 22 :=
  subtractBatch _ (cover22 p a b c d e len ord sh hb hc hd bd pw)
#print axioms updated22
theorem updated24 (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=24) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ u ∈ remaining, Realized u 24 :=
  subtractBatch _ (cover24 p a b c d e len ord sh hb hc hd bd pw)
#print axioms updated24
