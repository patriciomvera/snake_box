import Route
import Donor001247
import Donor003356
import Donor012347
import Donor333356
import Donor012556
import Donor033355
import Donor112466
import Donor123555
namespace Census
open Batch SnakeAllCrossings SnakeCross45Parallel Q7.Orbit012347
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem discharged (B : Nat → Prop) : ∀ u ∈ sealed, Excluded u B := by
  exact (consAll (entry0_36_40_48 B) (consAll (entry0_28_44_48 B) (consAll (entry0_28_36_56 B) (consAll (entry0_12_52_56 B) (consAll (entry0_42_44_48 B) (consAll (entry0_50_36_56 B) (consAll (entry0_34_52_56 B) (consAll (entry0_26_36_56 B) (consAll (entry0_10_52_56 B) (consAll (entry0_14_44_48 B) (consAll (entry0_62_44_48 B) (consAll (entry0_6_52_56 B) (consAll (entry0_62_36_56 B) (consAll (entry0_44_14_48 B) (consAll (entry0_44_62_48 B) (consAll (entry0_52_6_56 B) (consAll (entry0_36_62_56 B) (consAll (entry0_62_14_48 B) (consAll (entry0_14_62_48 B) (consAll (entry0_62_6_56 B) (consAll (entry0_6_62_56 B) (consAll (entry0_44_48_62 B) (consAll (entry0_36_56_62 B) (consAll (entry0_14_48_62 B) (consAll (entry0_6_56_62 B) (consAll (entry0_3_52_56 B) (consAll (entry0_59_36_56 B) (consAll (entry0_47_44_48 B) (consAll (entry0_49_6_56 B) (consAll (entry0_33_62_56 B) (consAll (entry0_13_14_48 B) (consAll (entry0_61_62_48 B) (consAll (entry0_61_6_56 B) (consAll (entry0_5_62_56 B) (consAll (entry0_47_14_48 B) (consAll (entry0_47_62_48 B) (consAll (entry0_33_56_62 B) (consAll (entry0_61_48_62 B) (consAll (entry0_5_56_62 B) (consAll (entry0_47_48_62 B) (consAll (entry0_44_47_48 B) (consAll (entry0_14_47_48 B) (consAll (entry0_62_47_48 B) (consAll (entry0_56_33_62 B) (consAll (entry0_28_33_62 B) (consAll (entry0_48_61_62 B) (consAll (entry0_34_61_62 B) (consAll (entry0_31_47_48 B) (consAll (entry0_61_33_62 B) (consAll (entry0_33_61_62 B) (consAll (entry0_31_33_62 B) (consAll (entry0_3_61_62 B) (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem reduction (B : Nat → Prop) (h : ∀ u ∈ residual, Excluded u B) :
    ∀ u ∈ retained, Excluded u B := route B (discharged B) h

theorem reduce_realized (n : Nat) (w : ∃ u ∈ retained, Realized u n) :
    ∃ u ∈ residual, Realized u n := by
  apply Classical.byContradiction
  intro none
  have h : ∀ u ∈ residual, Excluded u (· = n) :=
    fun u hu => (iff_realized u n).mp (fun r => none ⟨u,hu,r⟩)
  obtain ⟨u,hu,r⟩ := w
  exact (iff_realized u n).mpr (reduction _ h u hu) r

theorem budget_cover (n : Nat) (budget : n=22 ∨ n=24)
    (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=n) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ u ∈ residual, Realized u n := by
  subst n
  obtain ⟨f,_,g,s,m⟩ := ordered_cover p a b c d e len ord sh hb hc hd budget pw
  exact reduce_realized _ ⟨_,m,_,a,b,c,d,e,len,g,s,hb,hc,hd,rfl,rfl⟩

theorem case4_coverage (hw : CaseWitness 4) :
    ∃ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
      Good p ∧ Shape p a b c d e ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      (Ports p a b c d e len).Pairwise IndependentPorts ∧
      (b+d=22 ∨ b+d=24 → ∃ u ∈ residual, Realized u (b+d)) := by
  obtain ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,cap,pw,m⟩ := facing hw
  exact ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,cap,pw,fun bd => reduce_realized _ (m bd)⟩
#print axioms discharged
#print axioms budget_cover
#print axioms case4_coverage

theorem cover22
    (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=22) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ u ∈ residual, Realized u 22 :=
  budget_cover 22 (Or.inl rfl) p a b c d e len ord sh hb hc hd bd pw
theorem cover24
    (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : b+d=24) (pw : (Ports p a b c d e len).Pairwise IndependentPorts) :
    ∃ u ∈ residual, Realized u 24 :=
  budget_cover 24 (Or.inr rfl) p a b c d e len ord sh hb hc hd bd pw
#print axioms cover22
#print axioms cover24
