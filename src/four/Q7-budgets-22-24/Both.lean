import Updated
import EndPorts
import Rows112256
import Rows125566
import Rows333555
import Rows333556
import Rows113356
import Rows001256
import Rows003355
import Rows033556
import Rows012356
import Rows000356
import Rows112247
import Rows123457
namespace Census
open Batch SnakeAllCrossings SnakeCross45Parallel Q7.Orbit012347
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
theorem last45 (B : Nat → Prop) : ∀ u ∈ remaining, Excluded u B :=
  (consAll (New000356.row0_24_40_48 B) (consAll (New001256.row0_20_40_48 B) (consAll (New001256.row0_12_40_48 B) (consAll (New001256.row0_40_12_48 B) (consAll (New003355.row0_60_12_48 B) (consAll (New003355.row0_12_60_48 B) (consAll (New001256.row0_40_48_60 B) (consAll (New003355.row0_12_48_60 B) (consAll (New012356.row0_26_44_48 B) (consAll (New012356.row0_22_36_56 B) (consAll (New012356.row0_20_38_56 B) (consAll (New033556.row0_30_38_56 B) (consAll (New033556.row0_14_54_56 B) (consAll (New012356.row0_42_50_60 B) (consAll (New033556.row0_14_50_60 B) (consAll (New112247.row0_35_44_48 B) (consAll (New112256.row0_19_44_48 B) (consAll (New112247.row0_35_36_56 B) (consAll (New112256.row0_7_36_56 B) (consAll (New112247.row0_33_38_56 B) (consAll (New123457.row0_53_38_56 B) (consAll (New123457.row0_37_54_56 B) (consAll (New112247.row0_49_50_60 B) (consAll (New123457.row0_41_50_60 B) (consAll (New125566.row0_13_50_60 B) (consAll (New125566.row0_7_54_56 B) (consAll (New113356.row0_28_47_48 B) (consAll (New112256.row0_36_7_56 B) (consAll (New113356.row0_28_39_56 B) (consAll (New113356.row0_12_55_56 B) (consAll (New125566.row0_54_7_56 B) (consAll (New333555.row0_63_7_56 B) (consAll (New333556.row0_31_39_56 B) (consAll (New333556.row0_15_55_56 B) (consAll (New333555.row0_7_63_56 B) (consAll (New113356.row0_19_35_60 B) (consAll (New333556.row0_31_35_60 B) (consAll (New333556.row0_7_59_60 B) (consAll (New113356.row0_25_33_62 B) (consAll (New113356.row0_9_49_62 B) (consAll (New333556.row0_15_49_62 B) (consAll (New333556.row0_7_57_62 B) (consAll (New112256.row0_52_56_63 B) (consAll (New125566.row0_38_56_63 B) (consAll (New333555.row0_7_56_63 B) (by simp))))))))))))))))))))))))))))))))))))))))))))))

theorem finalEmpty (n : Nat) : ¬ ∃ u ∈ remaining, Realized u n := by
  rintro ⟨u,hu,r⟩
  exact (iff_realized u n).mpr (last45 (· = n) _ hu) r

theorem budget22 : PhysicalBudgetExcluded (· = 22) := by
  intro p a b c d e len ord sh hb hc hd bd
  exact finalEmpty 22 (updated22 p a b c d e len ord sh hb hc hd bd
    (facingIndependent p a b c d e len ord sh hb hc hd))

theorem budget24 : PhysicalBudgetExcluded (· = 24) := by
  intro p a b c d e len ord sh hb hc hd bd
  exact finalEmpty 24 (updated24 p a b c d e len ord sh hb hc hd bd
    (facingIndependent p a b c d e len ord sh hb hc hd))

theorem four_of_other_budgets
    (other : PhysicalBudgetExcluded (fun n => 4 ≤ n ∧ n ≤ 26 ∧ n ≠ 22 ∧ n ≠ 24)) :
    ¬ CaseWitness 4 := by
  intro hw
  obtain ⟨p,a,b,c,d,e,len,g,s,hb,hc,hd,cap,_⟩ := case4_facing hw
  by_cases h : b+d = 22
  · exact budget22 p a b c d e len g s hb hc hd h
  by_cases k : b+d = 24
  · exact budget24 p a b c d e len g s hb hc hd k
  exact other p a b c d e len g s hb hc hd ⟨by omega,cap,h,k⟩

#print PhysicalBudgetExcluded
#check budget22
#check budget24
#print axioms last45
#print axioms budget22
#print axioms budget24
#print axioms four_of_other_budgets

