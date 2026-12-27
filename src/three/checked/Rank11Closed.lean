import ParentClosed
import Front11
import Stem11_00
import Stem11_01
import Stem11_02
import Stem11_03
import Stem11_04
import Stem11_05
import Stem11_06
import Stem11_07
import Stem11_08
import Stem11_09
import Stem11_10
import Stem11_11
import Stem11_12
import Stem11_13
import Stem11_14
import Stem11_15
import Stem11_16
import Stem11_17
import Stem11_18
import Stem11_19
import Stem11_20
import Stem11_21
import Stem11_22
import Stem11_23
import Stem11_24
import Stem11_25
import Stem11_26
import Stem11_27
import Stem11_28
import Stem11_29
import Stem11_30
import Stem11_31
import Stem11_32

namespace C3Rank11
open C3Rows C3Stem SnakeCross3PortColor
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

def table : List (Node × List Nat) := [
  (root00,list00),
  (root01,list01),
  (root02,list02),
  (root03,list03),
  (root04,list04),
  (root05,list05),
  (root06,list06),
  (root07,list07),
  (root08,list08),
  (root09,list09),
  (root10,list10),
  (root11,list11),
  (root12,list12),
  (root13,list13),
  (root14,list14),
  (root15,list15),
  (root16,list16),
  (root17,list17),
  (root18,list18),
  (root19,list19),
  (root20,list20),
  (root21,list21),
  (root22,list22),
  (root23,list23),
  (root24,list24),
  (root25,list25),
  (root26,list26),
  (root27,list27),
  (root28,list28),
  (root29,list29),
  (root30,list30),
  (root31,list31),
  (root32,list32)]

theorem root_list : stems.length = 33 ∧
    stems.all (fun v => (table.map Prod.fst).contains v) = true := by
  decide +kernel

theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    cover00, cover01, cover02, cover03, cover04, cover05, cover06, cover07, cover08, cover09, cover10, cover11, cover12, cover13, cover14, cover15, cover16, cover17, cover18, cover19, cover20, cover21, cover22, cover23, cover24, cover25, cover26, cover27, cover28, cover29, cover30, cover31, cover32]

theorem routed : table.all (fun p => p.2.all bank.contains) = true := by
  decide +kernel

theorem rank11_outside : Outside25 11 := by
  intro m hm absent x y z mark _
  exfalso
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact (show m ∉ bank from absent) (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem))

theorem rank11_remaining : Remaining 25 11 :=
  remaining25_of_outside rank11_outside

theorem rank11_closed : C3Banks.Ranked 25 11 :=
  ranked_of_rows (rows_of_remaining rank11_remaining)

end C3Rank11
