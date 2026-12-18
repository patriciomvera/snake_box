import AffineClosed
import RankFront
import Stem12_00
import Stem12_01
import Stem12_02
import Stem12_03
import Stem12_04
import Stem12_05
import Stem12_06
import Stem12_07
import Stem12_08
import Stem12_09
import Stem12_10
import Stem12_11
import Stem12_12
import Stem12_13
import Stem12_14
import Stem12_15
import Stem12_16
import Stem12_17
import Stem12_18
import Stem12_19
import Stem12_20
import Stem12_21
import Stem12_22
import Stem12_23
import Stem12_24
import Stem12_25
import Stem12_26
import Stem12_27
import Stem12_28
import Stem12_29
import Stem12_30
import Stem12_31

namespace C3Rank12
open C3Rows C3Stem C3Affine SnakeCross3PortColor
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
  (root31,list31)]

theorem root_list : stems.length = 33 ∧
    stems.all (fun v => ((parent,av) :: table.map Prod.fst).contains v) = true := by
  decide +kernel

theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    cover00, cover01, cover02, cover03, cover04, cover05, cover06, cover07, cover08, cover09, cover10, cover11, cover12, cover13, cover14, cover15, cover16, cover17, cover18, cover19, cover20, cover21, cover22, cover23, cover24, cover25, cover26, cover27, cover28, cover29, cover30, cover31]

theorem routed : table.all (fun p => p.2.all available.contains) = true := by
  decide +kernel

theorem rank12_outside : Outside25 12 := by
  intro m hm _ x y z mark _
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  rcases List.mem_cons.mp hit with rfl|h
  · exact parent_closed mem mark
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp h
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  have inBank : m ∈ available := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem)
  exact covered inBank mark

theorem rank12_remaining : Remaining 25 12 :=
  remaining25_of_outside rank12_outside

theorem rank12_closed : C3Banks.Ranked 25 12 :=
  ranked_of_rows (rows_of_remaining rank12_remaining)

theorem lower25 (rest : ∀ s, s < 12 → Gap s) :
    SnakeCross3Completion.LowerTotalBlocked 25 := by
  apply lower25_of_outside
  intro s hs
  by_cases eq : s = 12
  · subst s; exact rank12_outside
  exact outside (rest s (by omega))

end C3Rank12
