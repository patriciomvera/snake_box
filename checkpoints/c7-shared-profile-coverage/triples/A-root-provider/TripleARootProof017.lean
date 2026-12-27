import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R04352Words : List Nat := [0x1654b0c584, 0x165cb10298, 0x165cb10586, 0x53606a, 0x5360ea, 0x167cb2029a, 0x1684b2429a, 0x168cb2829a, 0x1694b2c29a, 0x53a06c, 0x53a0ec, 0x16b4b3c29c, 0x16bcb4029c, 0x16c4b4429c, 0x16ccb4829c, 0x53e06e, 0x53e0ee, 0x16f4b5c29e, 0x16f4b5c5ac, 0x16fcb6029e, 0x16fcb605ae, 0x1704b6429e, 0x1704b645b0, 0x542070, 0x5420f0, 0x172cb782a0, 0x1734b7c2a0, 0x1734b7c5bc, 0x173cb802a0, 0x173cb805be, 0x546072, 0x1764b942a2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04352Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04352Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04352Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 51 6 (by decide))
  · exact (inc h 51 7 (by decide))
  · exact (prev h 51 7 (by decide))
  · exact (pinD h 52 0 (by decide))
  · exact (pinD h 52 1 (by decide))
  · exact (inc h 52 4 (by decide))
  · exact (inc h 52 5 (by decide))
  · exact (inc h 52 6 (by decide))
  · exact (inc h 52 7 (by decide))
  · exact (pinD h 53 0 (by decide))
  · exact (pinD h 53 1 (by decide))
  · exact (inc h 53 4 (by decide))
  · exact (inc h 53 5 (by decide))
  · exact (inc h 53 6 (by decide))
  · exact (inc h 53 7 (by decide))
  · exact (pinD h 54 0 (by decide))
  · exact (pinD h 54 1 (by decide))
  · exact (inc h 54 5 (by decide))
  · exact (prev h 54 5 (by decide))
  · exact (inc h 54 6 (by decide))
  · exact (prev h 54 6 (by decide))
  · exact (inc h 54 7 (by decide))
  · exact (prev h 54 7 (by decide))
  · exact (pinD h 55 0 (by decide))
  · exact (pinD h 55 1 (by decide))
  · exact (inc h 55 5 (by decide))
  · exact (inc h 55 6 (by decide))
  · exact (prev h 55 6 (by decide))
  · exact (inc h 55 7 (by decide))
  · exact (prev h 55 7 (by decide))
  · exact (pinD h 56 0 (by decide))
  · exact (inc h 56 5 (by decide))
def R04384Words : List Nat := [0x176cb982a2, 0x1774b9c2a2, 0x54a074, 0x54a0f4, 0x179cbb02a4, 0x17a4bb42a4, 0x17acbb82a4, 0x54e076, 0x54e0f6, 0x17d4bcc2a6, 0x17dcbd02a6, 0x17e4bd42a6, 0x552078, 0x5520f8, 0x180cbe82a8, 0x1814bec2a8, 0x1814bec5f4, 0x181cbf02a8, 0x181cbf05f6, 0x55607a, 0x5560fa, 0x1844c042aa, 0x184cc082aa, 0x1854c0c2aa, 0x55a07c, 0x55a0fc, 0x1884c242ac, 0x1884c24610, 0x188cc282ac, 0x188cc28612, 0x55e07e, 0x55e0fe]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04384Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04384Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04384Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 56 6 (by decide))
  · exact (inc h 56 7 (by decide))
  · exact (pinD h 57 0 (by decide))
  · exact (pinD h 57 1 (by decide))
  · exact (inc h 57 5 (by decide))
  · exact (inc h 57 6 (by decide))
  · exact (inc h 57 7 (by decide))
  · exact (pinD h 58 0 (by decide))
  · exact (pinD h 58 1 (by decide))
  · exact (inc h 58 5 (by decide))
  · exact (inc h 58 6 (by decide))
  · exact (inc h 58 7 (by decide))
  · exact (pinD h 59 0 (by decide))
  · exact (pinD h 59 1 (by decide))
  · exact (inc h 59 5 (by decide))
  · exact (inc h 59 6 (by decide))
  · exact (prev h 59 6 (by decide))
  · exact (inc h 59 7 (by decide))
  · exact (prev h 59 7 (by decide))
  · exact (pinD h 60 0 (by decide))
  · exact (pinD h 60 1 (by decide))
  · exact (inc h 60 5 (by decide))
  · exact (inc h 60 6 (by decide))
  · exact (inc h 60 7 (by decide))
  · exact (pinD h 61 0 (by decide))
  · exact (pinD h 61 1 (by decide))
  · exact (inc h 61 6 (by decide))
  · exact (prev h 61 6 (by decide))
  · exact (inc h 61 7 (by decide))
  · exact (prev h 61 7 (by decide))
  · exact (pinD h 62 0 (by decide))
  · exact (pinD h 62 1 (by decide))
def R04416Words : List Nat := [0x18bcc402ae, 0x18c4c442ae, 0x18c4c44620, 0x562080, 0x562100, 0x18fcc602b0, 0x18fcc6062e, 0x2b3, 0x2b5, 0x2b7, 0x2b9, 0x2bb, 0x2bd, 0x2bf, 0x63e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04416Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04416Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04416Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 62 6 (by decide))
  · exact (inc h 62 7 (by decide))
  · exact (prev h 62 7 (by decide))
  · exact (pinD h 63 0 (by decide))
  · exact (pinD h 63 1 (by decide))
  · exact (inc h 63 7 (by decide))
  · exact (prev h 63 7 (by decide))
  · exact (start h 1 (by decide))
  · exact (start h 2 (by decide))
  · exact (start h 3 (by decide))
  · exact (start h 4 (by decide))
  · exact (start h 5 (by decide))
  · exact (start h 6 (by decide))
  · exact (start h 7 (by decide))
  · exact (finish h)
end TripleARoot
