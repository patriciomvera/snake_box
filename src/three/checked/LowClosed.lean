import LowBank
import SharedLow
import LowStem00
import LowStem01
import LowStem02
import LowStem03
import LowStem04
import LowStem05
import LowStem06
import LowStem07
import LowStem08
import LowStem09
import LowStem10
import LowStem11
import LowStem12
import LowStem13
import LowStem14
import LowStem15
import LowStem16
import LowStem17
import LowStem18
import LowStem19
import LowStem20
import LowStem21
import LowStem22
import LowStem23
import LowStem24
import LowStem25
import LowStem26
import LowStem27
import LowStem28
import LowStem29
import LowStem30
import LowStem31
import LowStem32

namespace C3Low
open C3Rank12 (Node stems)
open C3Rows C3Stem SnakeCross3PortColor
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

def below (v : Node) := collect 18 v.1 v.2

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

theorem routed : table.all (fun p => p.2.all available.contains) = true := by
  decide +kernel

theorem low_covered {r m : Nat} (hr : r ≤ 8) (hm : m ∈ masks 25 r) : m ∈ available := by
  obtain ⟨v,hv,mem⟩ := low_front hr hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem)

theorem low_outside {r : Nat} (hr : r ≤ 8) : Outside25 r := by
  intro m hm _ x y z mark _
  exact covered (low_covered hr hm) mark

end C3Low
