import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R01792Words : List Nat := [0x8082040f2041, 0x4081c40c2041, 0x8082040e2041, 0x8082040c2041, 0xc0040010207c03c01c00c0040, 0xc0040010207e03c01c00c0040, 0xc0040010207e03e01c00c0040, 0xc0040010207e03e01e00c0040, 0xc0040010207e03e01e00e0040, 0xc0040010207e03e01e00e0060, 0x408181, 0x410181, 0x418181, 0x420181, 0x428181, 0x430181, 0x49821c10a083, 0x51821c10a083, 0x438214106003, 0x49822c10a083, 0x51822c10a083, 0x458214106003, 0x51824c10a083, 0x498214106003, 0x518214106003, 0x51824c10e083, 0x49821c106003, 0x51821c106003, 0x51824c116083, 0x49822c106003, 0x51822c106003, 0x51824c106003]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01792Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01792Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01792Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 64 [60, 32, 128] (by decide))
  · exact (up h 64 [56, 48, 32] (by decide))
  · exact (up h 64 [56, 32, 128] (by decide))
  · exact (up h 64 [48, 32, 128] (by decide))
  · exact (low h 64 [62, 60, 56, 48, 32, 128] (by decide))
  · exact (low h 64 [63, 60, 56, 48, 32, 128] (by decide))
  · exact (low h 64 [63, 62, 56, 48, 32, 128] (by decide))
  · exact (low h 64 [63, 62, 60, 48, 32, 128] (by decide))
  · exact (low h 64 [63, 62, 60, 56, 32, 128] (by decide))
  · exact (low h 64 [63, 62, 60, 56, 48, 128] (by decide))
  · exact (bitC h 63 0 0 (by decide))
  · exact (bitC h 63 0 1 (by decide))
  · exact (bitC h 63 0 2 (by decide))
  · exact (bitC h 63 0 3 (by decide))
  · exact (bitC h 63 0 4 (by decide))
  · exact (bitC h 63 0 5 (by decide))
  · exact (up h 65 [66, 67, 73] (by decide))
  · exact (up h 65 [66, 67, 81] (by decide))
  · exact (up h 65 [66, 67, 1] (by decide))
  · exact (up h 65 [66, 69, 73] (by decide))
  · exact (up h 65 [66, 69, 81] (by decide))
  · exact (up h 65 [66, 69, 1] (by decide))
  · exact (up h 65 [66, 73, 81] (by decide))
  · exact (up h 65 [66, 73, 1] (by decide))
  · exact (up h 65 [66, 81, 1] (by decide))
  · exact (up h 65 [67, 73, 81] (by decide))
  · exact (up h 65 [67, 73, 1] (by decide))
  · exact (up h 65 [67, 81, 1] (by decide))
  · exact (up h 65 [69, 73, 81] (by decide))
  · exact (up h 65 [69, 73, 1] (by decide))
  · exact (up h 65 [69, 81, 1] (by decide))
  · exact (up h 65 [73, 81, 1] (by decide))
def R01824Words : List Nat := [0xc103081440920450218106002, 0xc1030812408a0430210106002, 0xc103081440920450218108083, 0x434183, 0x43a21b, 0x43c183, 0x44221f, 0x444183, 0x44a223, 0x44c183, 0x452227, 0x454183, 0x45a22b, 0x45c183, 0x46822410a083, 0x4a822410a083, 0x52822410a083, 0x62822410a083, 0x448214106005, 0x4a823410a083, 0x52823410a083, 0x62823410a083, 0x468214106005, 0x52825410a083, 0x62825410a083, 0x62829410a083, 0x628214106005, 0x4a8234112085, 0x528234112085, 0x628234112085, 0x46822410a005, 0x528254112085]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01824Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01824Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01824Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 65 [67, 69, 73, 81, 97, 1] (by decide))
  · exact (low h 65 [66, 67, 69, 73, 97, 1] (by decide))
  · exact (low h 65 [66, 67, 69, 73, 81, 97] (by decide))
  · exact (bitC h 0 1 0 (by decide))
  · exact (conC h 6 (by decide))
  · exact (bitC h 0 1 1 (by decide))
  · exact (conC h 7 (by decide))
  · exact (bitC h 0 1 2 (by decide))
  · exact (conC h 8 (by decide))
  · exact (bitC h 0 1 3 (by decide))
  · exact (conC h 9 (by decide))
  · exact (bitC h 0 1 4 (by decide))
  · exact (conC h 10 (by decide))
  · exact (bitC h 0 1 5 (by decide))
  · exact (up h 66 [65, 68, 70] (by decide))
  · exact (up h 66 [65, 68, 74] (by decide))
  · exact (up h 66 [65, 68, 82] (by decide))
  · exact (up h 66 [65, 68, 98] (by decide))
  · exact (up h 66 [65, 68, 2] (by decide))
  · exact (up h 66 [65, 70, 74] (by decide))
  · exact (up h 66 [65, 70, 82] (by decide))
  · exact (up h 66 [65, 70, 98] (by decide))
  · exact (up h 66 [65, 70, 2] (by decide))
  · exact (up h 66 [65, 74, 82] (by decide))
  · exact (up h 66 [65, 74, 98] (by decide))
  · exact (up h 66 [65, 82, 98] (by decide))
  · exact (up h 66 [65, 98, 2] (by decide))
  · exact (up h 66 [68, 70, 74] (by decide))
  · exact (up h 66 [68, 70, 82] (by decide))
  · exact (up h 66 [68, 70, 98] (by decide))
  · exact (up h 66 [68, 70, 2] (by decide))
  · exact (up h 66 [68, 74, 82] (by decide))
def R01856Words : List Nat := [0x628254112085, 0x4a822410a005, 0x628294112085, 0x52822410a005, 0x62822410a005, 0x52825411a085, 0x62825411a085, 0x4a823410a005, 0x62829411a085, 0x52823410a005, 0x62823410a005, 0x62829412a085, 0x52825410a005, 0x62825410a005, 0x62829410a005, 0x310148094046022010a004, 0x3101480940460214104004, 0x3101480940440214104004, 0x31014808c0440214104004, 0x31012808c0440214104004, 0x29012808c0440214104004, 0x310148094046022010a082, 0x47822410e083, 0x4b823c112087, 0x53823c112087, 0x63823c112087, 0x4b823c10e083, 0x53823c10e083, 0x63823c10e083, 0x53825c11e087, 0x63825c11e087, 0x63829c11e087]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01856Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01856Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01856Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 66 [68, 74, 98] (by decide))
  · exact (up h 66 [68, 74, 2] (by decide))
  · exact (up h 66 [68, 82, 98] (by decide))
  · exact (up h 66 [68, 82, 2] (by decide))
  · exact (up h 66 [68, 98, 2] (by decide))
  · exact (up h 66 [70, 74, 82] (by decide))
  · exact (up h 66 [70, 74, 98] (by decide))
  · exact (up h 66 [70, 74, 2] (by decide))
  · exact (up h 66 [70, 82, 98] (by decide))
  · exact (up h 66 [70, 82, 2] (by decide))
  · exact (up h 66 [70, 98, 2] (by decide))
  · exact (up h 66 [74, 82, 98] (by decide))
  · exact (up h 66 [74, 82, 2] (by decide))
  · exact (up h 66 [74, 98, 2] (by decide))
  · exact (up h 66 [82, 98, 2] (by decide))
  · exact (low h 66 [68, 70, 74, 82, 98, 2] (by decide))
  · exact (low h 66 [65, 70, 74, 82, 98, 2] (by decide))
  · exact (low h 66 [65, 68, 74, 82, 98, 2] (by decide))
  · exact (low h 66 [65, 68, 70, 82, 98, 2] (by decide))
  · exact (low h 66 [65, 68, 70, 74, 98, 2] (by decide))
  · exact (low h 66 [65, 68, 70, 74, 82, 2] (by decide))
  · exact (low h 66 [65, 68, 70, 74, 82, 98] (by decide))
  · exact (up h 67 [68, 65, 71] (by decide))
  · exact (up h 67 [68, 71, 75] (by decide))
  · exact (up h 67 [68, 71, 83] (by decide))
  · exact (up h 67 [68, 71, 99] (by decide))
  · exact (up h 67 [65, 71, 75] (by decide))
  · exact (up h 67 [65, 71, 83] (by decide))
  · exact (up h 67 [65, 71, 99] (by decide))
  · exact (up h 67 [71, 75, 83] (by decide))
  · exact (up h 67 [71, 75, 99] (by decide))
  · exact (up h 67 [71, 83, 99] (by decide))
def R01888Words : List Nat := [0x31814c096044021c104006, 0x4c822410e085, 0x54822410e085, 0x64822410e085, 0x548264112087, 0x648264112087, 0x6482a4112087, 0x54822410e009, 0x4c8244112085, 0x548244112085, 0x648244112085, 0x548264112085, 0x648264112085, 0x4c822410a009, 0x6482a4112085, 0x54822410a009, 0x64822410a009, 0x548264122089, 0x648264122089, 0x6482a4122089, 0x6482a4132089, 0x548264112009, 0x648264112009, 0x6482a4112009, 0xc40320150098048022410c008, 0xc403201500900448218108008, 0xc403201300900448218108008, 0xc402a01300900448218108008, 0x438189, 0x440189, 0x444189, 0x44c189]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01888Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01888Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01888Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 67 [68, 65, 75, 83, 99, 3] (by decide))
  · exact (up h 68 [67, 66, 76] (by decide))
  · exact (up h 68 [67, 66, 84] (by decide))
  · exact (up h 68 [67, 66, 100] (by decide))
  · exact (up h 68 [67, 76, 84] (by decide))
  · exact (up h 68 [67, 76, 100] (by decide))
  · exact (up h 68 [67, 84, 100] (by decide))
  · exact (up h 68 [67, 84, 4] (by decide))
  · exact (up h 68 [66, 72, 76] (by decide))
  · exact (up h 68 [66, 72, 84] (by decide))
  · exact (up h 68 [66, 72, 100] (by decide))
  · exact (up h 68 [66, 76, 84] (by decide))
  · exact (up h 68 [66, 76, 100] (by decide))
  · exact (up h 68 [66, 76, 4] (by decide))
  · exact (up h 68 [66, 84, 100] (by decide))
  · exact (up h 68 [66, 84, 4] (by decide))
  · exact (up h 68 [66, 100, 4] (by decide))
  · exact (up h 68 [72, 76, 84] (by decide))
  · exact (up h 68 [72, 76, 100] (by decide))
  · exact (up h 68 [72, 84, 100] (by decide))
  · exact (up h 68 [76, 84, 100] (by decide))
  · exact (up h 68 [76, 84, 4] (by decide))
  · exact (up h 68 [76, 100, 4] (by decide))
  · exact (up h 68 [84, 100, 4] (by decide))
  · exact (low h 68 [67, 72, 76, 84, 100, 4] (by decide))
  · exact (low h 68 [67, 66, 72, 84, 100, 4] (by decide))
  · exact (low h 68 [67, 66, 72, 76, 100, 4] (by decide))
  · exact (low h 68 [67, 66, 72, 76, 84, 4] (by decide))
  · exact (bitC h 3 1 0 (by decide))
  · exact (bitC h 3 1 1 (by decide))
  · exact (bitC h 3 1 2 (by decide))
  · exact (bitC h 3 1 3 (by decide))
def R01920Words : List Nat := [0x454189, 0x45c189, 0x478234116083, 0x4d823c11a08b, 0x55823c11a08b, 0x65823c11a08b, 0x4d823c116083, 0x55823c116083, 0x65823c116083, 0x55826c11e08b, 0x65826c11e08b, 0x6582ac11e08b, 0x32815409a046022c10400a, 0x4e8234116085, 0x568234116085, 0x668234116085, 0x56827411a08b, 0x66827411a08b, 0x6682b411a08b, 0x4e824411a085, 0x56824411a085, 0x66824411a085, 0x56827412208d, 0x66827412208d, 0x6682b412208d, 0x56827411a085, 0x66827411a085, 0x4e823410a00d, 0x6682b411a085, 0x56823410a00d, 0x6682b413a08d, 0x56827411a00d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01920Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01920Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01920Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 3 1 4 (by decide))
  · exact (bitC h 3 1 5 (by decide))
  · exact (up h 69 [70, 71, 65] (by decide))
  · exact (up h 69 [70, 71, 77] (by decide))
  · exact (up h 69 [70, 71, 85] (by decide))
  · exact (up h 69 [70, 71, 101] (by decide))
  · exact (up h 69 [71, 65, 77] (by decide))
  · exact (up h 69 [71, 65, 85] (by decide))
  · exact (up h 69 [71, 65, 101] (by decide))
  · exact (up h 69 [71, 77, 85] (by decide))
  · exact (up h 69 [71, 77, 101] (by decide))
  · exact (up h 69 [71, 85, 101] (by decide))
  · exact (low h 69 [70, 65, 77, 85, 101, 5] (by decide))
  · exact (up h 70 [69, 66, 78] (by decide))
  · exact (up h 70 [69, 66, 86] (by decide))
  · exact (up h 70 [69, 66, 102] (by decide))
  · exact (up h 70 [69, 78, 86] (by decide))
  · exact (up h 70 [69, 78, 102] (by decide))
  · exact (up h 70 [69, 86, 102] (by decide))
  · exact (up h 70 [72, 66, 78] (by decide))
  · exact (up h 70 [72, 66, 86] (by decide))
  · exact (up h 70 [72, 66, 102] (by decide))
  · exact (up h 70 [72, 78, 86] (by decide))
  · exact (up h 70 [72, 78, 102] (by decide))
  · exact (up h 70 [72, 86, 102] (by decide))
  · exact (up h 70 [66, 78, 86] (by decide))
  · exact (up h 70 [66, 78, 102] (by decide))
  · exact (up h 70 [66, 78, 6] (by decide))
  · exact (up h 70 [66, 86, 102] (by decide))
  · exact (up h 70 [66, 86, 6] (by decide))
  · exact (up h 70 [78, 86, 102] (by decide))
  · exact (up h 70 [78, 86, 6] (by decide))
def R01952Words : List Nat := [0xc6033015809c048023411400c, 0xc60330158090046822810800c, 0xc60330138090046822810800c, 0xc602b0138090046822810800c, 0x43818d, 0x43c18d, 0x44818d, 0x44c18d, 0x45418d, 0x45c18d, 0x48823c11600f, 0x48823c10e00f, 0x4f824411e00f, 0x57824411e00f, 0x67824411e00f, 0x47822c10e00f, 0x4f823c11600f, 0x57823c11600f, 0x67823c11600f, 0x4f823c10e00f, 0x57823c10e00f, 0x67823c10e00f, 0x57827c11e00f, 0x67827c11e00f, 0x6782bc11e00f, 0x48823c11a089, 0x50824411e08d, 0x58824411e08d, 0x68824411e08d, 0x50824411e089, 0x58824411e089, 0x68824411e089]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01952Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01952Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01952Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 70 [69, 72, 78, 86, 102, 6] (by decide))
  · exact (low h 70 [69, 72, 66, 86, 102, 6] (by decide))
  · exact (low h 70 [69, 72, 66, 78, 102, 6] (by decide))
  · exact (low h 70 [69, 72, 66, 78, 86, 6] (by decide))
  · exact (bitC h 5 1 0 (by decide))
  · exact (bitC h 5 1 1 (by decide))
  · exact (bitC h 5 1 2 (by decide))
  · exact (bitC h 5 1 3 (by decide))
  · exact (bitC h 5 1 4 (by decide))
  · exact (bitC h 5 1 5 (by decide))
  · exact (up h 71 [72, 69, 7] (by decide))
  · exact (up h 71 [72, 67, 7] (by decide))
  · exact (up h 71 [72, 79, 7] (by decide))
  · exact (up h 71 [72, 87, 7] (by decide))
  · exact (up h 71 [72, 103, 7] (by decide))
  · exact (up h 71 [69, 67, 7] (by decide))
  · exact (up h 71 [69, 79, 7] (by decide))
  · exact (up h 71 [69, 87, 7] (by decide))
  · exact (up h 71 [69, 103, 7] (by decide))
  · exact (up h 71 [67, 79, 7] (by decide))
  · exact (up h 71 [67, 87, 7] (by decide))
  · exact (up h 71 [67, 103, 7] (by decide))
  · exact (up h 71 [79, 87, 7] (by decide))
  · exact (up h 71 [79, 103, 7] (by decide))
  · exact (up h 71 [87, 103, 7] (by decide))
  · exact (up h 72 [71, 70, 68] (by decide))
  · exact (up h 72 [71, 70, 80] (by decide))
  · exact (up h 72 [71, 70, 88] (by decide))
  · exact (up h 72 [71, 70, 104] (by decide))
  · exact (up h 72 [71, 68, 80] (by decide))
  · exact (up h 72 [71, 68, 88] (by decide))
  · exact (up h 72 [71, 68, 104] (by decide))
def R01984Words : List Nat := [0x58828412208f, 0x68828412208f, 0x6882c412208f, 0x3401600a00488230110010, 0x69825c12a093, 0x69826c12a093, 0x698254126083, 0x6982cc12a093, 0x69826c12e093, 0x69825c126083, 0x6982cc12e093, 0x69826c126083, 0x6982cc136093, 0x6982cc126083, 0x2c813409604a024c104012, 0x4e826412a093, 0x4c8254126085, 0x5a826412a093, 0x4e8254126085, 0x5a827412a093, 0x5a8254126085, 0x4e826412a085, 0x5a8274132095, 0x6a8274132095, 0x4e826412a015, 0x5a826412a085, 0x6a826412a085, 0x4c825410a015, 0x6a82d4132095, 0x5a827412a085, 0x6a827412a085, 0x4e825410a015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01984Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01984Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01984Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 72 [71, 80, 88] (by decide))
  · exact (up h 72 [71, 80, 104] (by decide))
  · exact (up h 72 [71, 88, 104] (by decide))
  · exact (low h 72 [70, 68, 80, 88, 104, 8] (by decide))
  · exact (up h 73 [74, 75, 105] (by decide))
  · exact (up h 73 [74, 77, 105] (by decide))
  · exact (up h 73 [74, 65, 105] (by decide))
  · exact (up h 73 [74, 89, 105] (by decide))
  · exact (up h 73 [75, 77, 105] (by decide))
  · exact (up h 73 [75, 65, 105] (by decide))
  · exact (up h 73 [75, 89, 105] (by decide))
  · exact (up h 73 [77, 65, 105] (by decide))
  · exact (up h 73 [77, 89, 105] (by decide))
  · exact (up h 73 [65, 89, 105] (by decide))
  · exact (low h 73 [74, 75, 77, 65, 89, 9] (by decide))
  · exact (up h 74 [73, 76, 78] (by decide))
  · exact (up h 74 [73, 76, 66] (by decide))
  · exact (up h 74 [73, 76, 90] (by decide))
  · exact (up h 74 [73, 78, 66] (by decide))
  · exact (up h 74 [73, 78, 90] (by decide))
  · exact (up h 74 [73, 66, 90] (by decide))
  · exact (up h 74 [76, 78, 66] (by decide))
  · exact (up h 74 [76, 78, 90] (by decide))
  · exact (up h 74 [76, 78, 106] (by decide))
  · exact (up h 74 [76, 78, 10] (by decide))
  · exact (up h 74 [76, 66, 90] (by decide))
  · exact (up h 74 [76, 66, 106] (by decide))
  · exact (up h 74 [76, 66, 10] (by decide))
  · exact (up h 74 [76, 90, 106] (by decide))
  · exact (up h 74 [78, 66, 90] (by decide))
  · exact (up h 74 [78, 66, 106] (by decide))
  · exact (up h 74 [78, 66, 10] (by decide))
def R02016Words : List Nat := [0x6a82d413a095, 0x6a82d412a085, 0xca035016809c04c0254108014, 0xca035016809c04a8248108014, 0xca035016809804a8248108014, 0xca035016809c04c0254124014, 0xca035013809804a8248108014, 0xca02d013809804a8248108014, 0x438195, 0x43c195, 0x444195, 0x450195, 0x454195, 0x45c195, 0x4f826412e093, 0x4c825c126087, 0x5b826412e093, 0x4c825c126017, 0x5b827c132097, 0x6b827c132097, 0x4f826412e017, 0x5b826412e087, 0x6b826412e087, 0x4c825c10e017, 0x6b82dc132097, 0x5b826412e017, 0x6b826412e017, 0x5b827c12e093, 0x4f825c126017, 0x5b825c126087, 0x4b824c10e017, 0x5b825c126017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02016Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02016Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02016Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 74 [78, 90, 106] (by decide))
  · exact (up h 74 [66, 90, 106] (by decide))
  · exact (low h 74 [76, 78, 66, 90, 106, 10] (by decide))
  · exact (low h 74 [73, 78, 66, 90, 106, 10] (by decide))
  · exact (low h 74 [73, 76, 66, 90, 106, 10] (by decide))
  · exact (low h 74 [73, 76, 78, 90, 106, 10] (by decide))
  · exact (low h 74 [73, 76, 78, 66, 106, 10] (by decide))
  · exact (low h 74 [73, 76, 78, 66, 90, 10] (by decide))
  · exact (bitC h 9 1 0 (by decide))
  · exact (bitC h 9 1 1 (by decide))
  · exact (bitC h 9 1 2 (by decide))
  · exact (bitC h 9 1 3 (by decide))
  · exact (bitC h 9 1 4 (by decide))
  · exact (bitC h 9 1 5 (by decide))
  · exact (up h 75 [76, 73, 79] (by decide))
  · exact (up h 75 [76, 73, 67] (by decide))
  · exact (up h 75 [76, 73, 91] (by decide))
  · exact (up h 75 [76, 73, 11] (by decide))
  · exact (up h 75 [76, 79, 91] (by decide))
  · exact (up h 75 [76, 79, 107] (by decide))
  · exact (up h 75 [76, 79, 11] (by decide))
  · exact (up h 75 [76, 67, 91] (by decide))
  · exact (up h 75 [76, 67, 107] (by decide))
  · exact (up h 75 [76, 67, 11] (by decide))
  · exact (up h 75 [76, 91, 107] (by decide))
  · exact (up h 75 [76, 91, 11] (by decide))
  · exact (up h 75 [76, 107, 11] (by decide))
  · exact (up h 75 [73, 79, 91] (by decide))
  · exact (up h 75 [73, 79, 11] (by decide))
  · exact (up h 75 [73, 67, 91] (by decide))
  · exact (up h 75 [73, 67, 11] (by decide))
  · exact (up h 75 [73, 91, 11] (by decide))
end TripleARoot
