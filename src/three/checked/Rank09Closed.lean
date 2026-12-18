import ParentClosed
import Front09
import Stem09_00
import Stem09_01
import Stem09_02
import Stem09_03
import Stem09_04
import Stem09_05
import Stem09_06
import Stem09_07
import Stem09_08
import Stem09_09
import Stem09_10
import Stem09_11
import Stem09_12
import Stem09_13
import Stem09_14
import Stem09_15
import Stem09_16
import Stem09_17
import Stem09_18
import Stem09_19
import Stem09_20
import Stem09_21
import Stem09_22
import Stem09_23
import Stem09_24
import Stem09_25
import Stem09_26
import Stem09_27
import Stem09_28
import Stem09_29
import Stem09_30
import Stem09_31
import Stem09_32

namespace C3Rank09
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

theorem rank09_outside : Outside25 9 := by
  intro m hm absent x y z mark _
  exfalso
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact (show m ∉ bank from absent) (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem))

theorem rank09_remaining : Remaining 25 9 :=
  remaining25_of_outside rank09_outside

theorem rank09_closed : C3Banks.Ranked 25 9 :=
  ranked_of_rows (rows_of_remaining rank09_remaining)

end C3Rank09
