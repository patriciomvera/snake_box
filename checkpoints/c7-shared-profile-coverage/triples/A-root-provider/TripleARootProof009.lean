import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R02304Words : List Nat := [0x4581a7, 0x45c1a7, 0x5882a414e0a5, 0x5c82a414e0a5, 0x54829c14a089, 0x7482a414e0a5, 0x54829c14a029, 0x5c82c41520a7, 0x5882a414e089, 0x7482c41520a7, 0x5882a414e029, 0x5c82a414e089, 0x7482e41520a7, 0x5c82a414e029, 0x7482a414e089, 0x54829c112029, 0x7482a414e029, 0x5c82c41520a5, 0x5882a414a089, 0x7482c41520a5, 0x5882a414a029, 0x5c82a414a089, 0x7482e41520a5, 0x5c82a414a029, 0x7482a414a089, 0x548294112029, 0x7482a414a029, 0x5c82c4152089, 0x7482e41620a9, 0x5c82c4152029, 0x7482c4152089, 0x5882a4112029]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02304Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02304Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02304Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 18 1 4 (by decide))
  · exact (bitC h 18 1 5 (by decide))
  · exact (up h 84 [83, 82, 88] (by decide))
  · exact (up h 84 [83, 82, 92] (by decide))
  · exact (up h 84 [83, 82, 68] (by decide))
  · exact (up h 84 [83, 82, 116] (by decide))
  · exact (up h 84 [83, 82, 20] (by decide))
  · exact (up h 84 [83, 88, 92] (by decide))
  · exact (up h 84 [83, 88, 68] (by decide))
  · exact (up h 84 [83, 88, 116] (by decide))
  · exact (up h 84 [83, 88, 20] (by decide))
  · exact (up h 84 [83, 92, 68] (by decide))
  · exact (up h 84 [83, 92, 116] (by decide))
  · exact (up h 84 [83, 92, 20] (by decide))
  · exact (up h 84 [83, 68, 116] (by decide))
  · exact (up h 84 [83, 68, 20] (by decide))
  · exact (up h 84 [83, 116, 20] (by decide))
  · exact (up h 84 [82, 88, 92] (by decide))
  · exact (up h 84 [82, 88, 68] (by decide))
  · exact (up h 84 [82, 88, 116] (by decide))
  · exact (up h 84 [82, 88, 20] (by decide))
  · exact (up h 84 [82, 92, 68] (by decide))
  · exact (up h 84 [82, 92, 116] (by decide))
  · exact (up h 84 [82, 92, 20] (by decide))
  · exact (up h 84 [82, 68, 116] (by decide))
  · exact (up h 84 [82, 68, 20] (by decide))
  · exact (up h 84 [82, 116, 20] (by decide))
  · exact (up h 84 [88, 92, 68] (by decide))
  · exact (up h 84 [88, 92, 116] (by decide))
  · exact (up h 84 [88, 92, 20] (by decide))
  · exact (up h 84 [88, 68, 116] (by decide))
  · exact (up h 84 [88, 68, 20] (by decide))
def R02336Words : List Nat := [0x7482c4152029, 0x7482e4152089, 0x5c82a4112029, 0x7482e4152029, 0x7482a4112029, 0x3a01700b00548290110028, 0x3a01700b00548298110028, 0x3a01700a90530290110028, 0x3a01600a90530290110028, 0x3a01700b00548298148028, 0x2e01600a90530290110028, 0x3a01700b00548298148088, 0x5782b41560a3, 0x5d82bc15a0ab, 0x7582bc15a0ab, 0x5782b415602b, 0x5d82b41560a3, 0x5682ac14608b, 0x5682ac14602b, 0x5d82b415608b, 0x7582ec15a0ab, 0x5d82b415602b, 0x7582b415608b, 0x5682ac11602b, 0x7582b415602b, 0x5d82bc1560a3, 0x7582ec15e0ab, 0x5d82bc15602b, 0x5d82ac14608b, 0x5d82ac14602b, 0x55828c11602b, 0x7582ec15608b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02336Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02336Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02336Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 84 [88, 116, 20] (by decide))
  · exact (up h 84 [92, 68, 116] (by decide))
  · exact (up h 84 [92, 68, 20] (by decide))
  · exact (up h 84 [92, 116, 20] (by decide))
  · exact (up h 84 [68, 116, 20] (by decide))
  · exact (low h 84 [82, 88, 92, 68, 116, 20] (by decide))
  · exact (low h 84 [83, 88, 92, 68, 116, 20] (by decide))
  · exact (low h 84 [83, 82, 92, 68, 116, 20] (by decide))
  · exact (low h 84 [83, 82, 88, 68, 116, 20] (by decide))
  · exact (low h 84 [83, 82, 88, 92, 116, 20] (by decide))
  · exact (low h 84 [83, 82, 88, 92, 68, 20] (by decide))
  · exact (low h 84 [83, 82, 88, 92, 68, 116] (by decide))
  · exact (up h 85 [86, 87, 81] (by decide))
  · exact (up h 85 [86, 87, 93] (by decide))
  · exact (up h 85 [86, 87, 117] (by decide))
  · exact (up h 85 [86, 87, 21] (by decide))
  · exact (up h 85 [86, 81, 93] (by decide))
  · exact (up h 85 [86, 81, 69] (by decide))
  · exact (up h 85 [86, 81, 21] (by decide))
  · exact (up h 85 [86, 93, 69] (by decide))
  · exact (up h 85 [86, 93, 117] (by decide))
  · exact (up h 85 [86, 93, 21] (by decide))
  · exact (up h 85 [86, 69, 117] (by decide))
  · exact (up h 85 [86, 69, 21] (by decide))
  · exact (up h 85 [86, 117, 21] (by decide))
  · exact (up h 85 [87, 81, 93] (by decide))
  · exact (up h 85 [87, 93, 117] (by decide))
  · exact (up h 85 [87, 93, 21] (by decide))
  · exact (up h 85 [81, 93, 69] (by decide))
  · exact (up h 85 [81, 93, 21] (by decide))
  · exact (up h 85 [81, 69, 21] (by decide))
  · exact (up h 85 [93, 69, 117] (by decide))
def R02368Words : List Nat := [0x5d82ac11602b, 0x7582ec15602b, 0x7582ac11602b, 0xd503a81740ae055828811402a, 0xd503a81740ae05602ac11402a, 0xd503a815c0ac055828811402a, 0xd503a81740ae05602ac14402a, 0xd502e815c0ac055828811402a, 0x4341ab, 0x43c1ab, 0x4481ab, 0x44c1ab, 0x4581ab, 0x45c1ab, 0x5882b41560a5, 0x5e82c415a0ab, 0x5882b415608d, 0x7682c415a0ab, 0x5882b415602d, 0x5e82b41560a5, 0x5682ac14a08d, 0x7682b41560a5, 0x5682ac14a02d, 0x5e82b415608d, 0x7682f415a0ab, 0x5e82b415602d, 0x7682b415608d, 0x5682ac11a02d, 0x7682b415602d, 0x5e82c415a0a5, 0x5882b414a08d, 0x7682c415a0a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02368Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02368Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02368Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 85 [93, 69, 21] (by decide))
  · exact (up h 85 [93, 117, 21] (by decide))
  · exact (up h 85 [69, 117, 21] (by decide))
  · exact (low h 85 [87, 81, 93, 69, 117, 21] (by decide))
  · exact (low h 85 [86, 87, 93, 69, 117, 21] (by decide))
  · exact (low h 85 [86, 87, 81, 69, 117, 21] (by decide))
  · exact (low h 85 [86, 87, 81, 93, 117, 21] (by decide))
  · exact (low h 85 [86, 87, 81, 93, 69, 21] (by decide))
  · exact (bitC h 20 1 0 (by decide))
  · exact (bitC h 20 1 1 (by decide))
  · exact (bitC h 20 1 2 (by decide))
  · exact (bitC h 20 1 3 (by decide))
  · exact (bitC h 20 1 4 (by decide))
  · exact (bitC h 20 1 5 (by decide))
  · exact (up h 86 [85, 88, 82] (by decide))
  · exact (up h 86 [85, 88, 94] (by decide))
  · exact (up h 86 [85, 88, 70] (by decide))
  · exact (up h 86 [85, 88, 118] (by decide))
  · exact (up h 86 [85, 88, 22] (by decide))
  · exact (up h 86 [85, 82, 94] (by decide))
  · exact (up h 86 [85, 82, 70] (by decide))
  · exact (up h 86 [85, 82, 118] (by decide))
  · exact (up h 86 [85, 82, 22] (by decide))
  · exact (up h 86 [85, 94, 70] (by decide))
  · exact (up h 86 [85, 94, 118] (by decide))
  · exact (up h 86 [85, 94, 22] (by decide))
  · exact (up h 86 [85, 70, 118] (by decide))
  · exact (up h 86 [85, 70, 22] (by decide))
  · exact (up h 86 [85, 118, 22] (by decide))
  · exact (up h 86 [88, 82, 94] (by decide))
  · exact (up h 86 [88, 82, 70] (by decide))
  · exact (up h 86 [88, 82, 118] (by decide))
def R02400Words : List Nat := [0x5882b414a02d, 0x5e82c415a08d, 0x7682f41620ad, 0x5e82c415a02d, 0x7682c415a08d, 0x5882b411a02d, 0x7682c415a02d, 0x5e82b414a08d, 0x7682f415a0a5, 0x5e82b414a02d, 0x7682b414a08d, 0x56829411a02d, 0x7682b414a02d, 0x7682f415a08d, 0x5e82b411a02d, 0x7682f415a02d, 0x7682b411a02d, 0x3b01780b0056829011802c, 0x3b01780ad055029011802c, 0x3b01780b005682a811802c, 0x3b01600ad055029011802c, 0x3b01780b005682a814802c, 0x2f01600ad055029011802c, 0x3b01780b005682a814808c, 0x5882bc15608f, 0x5882bc14e08f, 0x5f82c415e08f, 0x7782c415e08f, 0x5782ac14e08f, 0x5f82bc15608f, 0x7782bc15608f, 0x5f82bc14e08f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02400Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02400Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02400Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 86 [88, 82, 22] (by decide))
  · exact (up h 86 [88, 94, 70] (by decide))
  · exact (up h 86 [88, 94, 118] (by decide))
  · exact (up h 86 [88, 94, 22] (by decide))
  · exact (up h 86 [88, 70, 118] (by decide))
  · exact (up h 86 [88, 70, 22] (by decide))
  · exact (up h 86 [88, 118, 22] (by decide))
  · exact (up h 86 [82, 94, 70] (by decide))
  · exact (up h 86 [82, 94, 118] (by decide))
  · exact (up h 86 [82, 94, 22] (by decide))
  · exact (up h 86 [82, 70, 118] (by decide))
  · exact (up h 86 [82, 70, 22] (by decide))
  · exact (up h 86 [82, 118, 22] (by decide))
  · exact (up h 86 [94, 70, 118] (by decide))
  · exact (up h 86 [94, 70, 22] (by decide))
  · exact (up h 86 [94, 118, 22] (by decide))
  · exact (up h 86 [70, 118, 22] (by decide))
  · exact (low h 86 [88, 82, 94, 70, 118, 22] (by decide))
  · exact (low h 86 [85, 82, 94, 70, 118, 22] (by decide))
  · exact (low h 86 [85, 88, 94, 70, 118, 22] (by decide))
  · exact (low h 86 [85, 88, 82, 70, 118, 22] (by decide))
  · exact (low h 86 [85, 88, 82, 94, 118, 22] (by decide))
  · exact (low h 86 [85, 88, 82, 94, 70, 22] (by decide))
  · exact (low h 86 [85, 88, 82, 94, 70, 118] (by decide))
  · exact (up h 87 [88, 85, 71] (by decide))
  · exact (up h 87 [88, 83, 71] (by decide))
  · exact (up h 87 [88, 95, 71] (by decide))
  · exact (up h 87 [88, 71, 119] (by decide))
  · exact (up h 87 [85, 83, 71] (by decide))
  · exact (up h 87 [85, 95, 71] (by decide))
  · exact (up h 87 [85, 71, 119] (by decide))
  · exact (up h 87 [83, 95, 71] (by decide))
def R02432Words : List Nat := [0x7782bc14e08f, 0x7782fc15e08f, 0x3b817c0b005782a814c02e, 0x5882bc15a0a9, 0x6082c415e0ad, 0x7882c415e0ad, 0x6082c415e0a9, 0x7882c415e0a9, 0x7883041620af, 0x6082c415a0a9, 0x5882b4152091, 0x7882c415a0a9, 0x5882b4152031, 0x6082c415a091, 0x7883041620ad, 0x6082c415a031, 0x7882c415a091, 0x7882c415a031, 0x6082c4152091, 0x7883041620a9, 0x6082c4152031, 0x7882c4152091, 0x7882c4152031, 0x788304162091, 0x788304162031, 0xd803c01800b105602a0120030, 0xd803c01800b105702a0120030, 0xd803c01800b105702b0120030, 0xd803c01620ae05602a0120030, 0xd803001620ae05602a0120030, 0x4381b1, 0x4401b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02432Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02432Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02432Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 87 [83, 71, 119] (by decide))
  · exact (up h 87 [95, 71, 119] (by decide))
  · exact (low h 87 [88, 85, 83, 95, 119, 23] (by decide))
  · exact (up h 88 [87, 86, 84] (by decide))
  · exact (up h 88 [87, 86, 96] (by decide))
  · exact (up h 88 [87, 86, 120] (by decide))
  · exact (up h 88 [87, 84, 96] (by decide))
  · exact (up h 88 [87, 84, 120] (by decide))
  · exact (up h 88 [87, 96, 120] (by decide))
  · exact (up h 88 [86, 84, 96] (by decide))
  · exact (up h 88 [86, 84, 72] (by decide))
  · exact (up h 88 [86, 84, 120] (by decide))
  · exact (up h 88 [86, 84, 24] (by decide))
  · exact (up h 88 [86, 96, 72] (by decide))
  · exact (up h 88 [86, 96, 120] (by decide))
  · exact (up h 88 [86, 96, 24] (by decide))
  · exact (up h 88 [86, 72, 120] (by decide))
  · exact (up h 88 [86, 120, 24] (by decide))
  · exact (up h 88 [84, 96, 72] (by decide))
  · exact (up h 88 [84, 96, 120] (by decide))
  · exact (up h 88 [84, 96, 24] (by decide))
  · exact (up h 88 [84, 72, 120] (by decide))
  · exact (up h 88 [84, 120, 24] (by decide))
  · exact (up h 88 [96, 72, 120] (by decide))
  · exact (up h 88 [96, 120, 24] (by decide))
  · exact (low h 88 [86, 84, 96, 72, 120, 24] (by decide))
  · exact (low h 88 [87, 84, 96, 72, 120, 24] (by decide))
  · exact (low h 88 [87, 86, 96, 72, 120, 24] (by decide))
  · exact (low h 88 [87, 86, 84, 72, 120, 24] (by decide))
  · exact (low h 88 [87, 86, 84, 96, 72, 24] (by decide))
  · exact (bitC h 23 1 0 (by decide))
  · exact (bitC h 23 1 1 (by decide))
def R02464Words : List Nat := [0x4481b1, 0x44c1b1, 0x4581b1, 0x45c1b1, 0x5d82dc16a0b3, 0x5b82d41660a3, 0x5b82d4166093, 0x5b82d4166033, 0x5d82d41660a3, 0x5d82d4166093, 0x5d82d4166033, 0x5a82cc146093, 0x5a82cc146033, 0x5a82cc126033, 0x5d82dc1660a3, 0x5d82dc166093, 0x5d82dc166033, 0x5b82cc146093, 0x5b82cc146033, 0x5b82cc126033, 0x5d82cc146093, 0x5d82cc146033, 0x59828c126033, 0xd903c81740b60598288124032, 0xd903c81740b40598288124032, 0xd903c816c0b40598288124032, 0xd903c81740b605a02cc124032, 0xd903c81740b605a02cc144032, 0x4341b3, 0x43c1b3, 0x4441b3, 0x4501b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02464Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02464Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02464Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 23 1 2 (by decide))
  · exact (bitC h 23 1 3 (by decide))
  · exact (bitC h 23 1 4 (by decide))
  · exact (bitC h 23 1 5 (by decide))
  · exact (up h 89 [90, 91, 93] (by decide))
  · exact (up h 89 [90, 91, 81] (by decide))
  · exact (up h 89 [90, 91, 73] (by decide))
  · exact (up h 89 [90, 91, 25] (by decide))
  · exact (up h 89 [90, 93, 81] (by decide))
  · exact (up h 89 [90, 93, 73] (by decide))
  · exact (up h 89 [90, 93, 25] (by decide))
  · exact (up h 89 [90, 81, 73] (by decide))
  · exact (up h 89 [90, 81, 25] (by decide))
  · exact (up h 89 [90, 73, 25] (by decide))
  · exact (up h 89 [91, 93, 81] (by decide))
  · exact (up h 89 [91, 93, 73] (by decide))
  · exact (up h 89 [91, 93, 25] (by decide))
  · exact (up h 89 [91, 81, 73] (by decide))
  · exact (up h 89 [91, 81, 25] (by decide))
  · exact (up h 89 [91, 73, 25] (by decide))
  · exact (up h 89 [93, 81, 73] (by decide))
  · exact (up h 89 [93, 81, 25] (by decide))
  · exact (up h 89 [81, 73, 25] (by decide))
  · exact (low h 89 [91, 93, 81, 73, 121, 25] (by decide))
  · exact (low h 89 [90, 93, 81, 73, 121, 25] (by decide))
  · exact (low h 89 [90, 91, 81, 73, 121, 25] (by decide))
  · exact (low h 89 [90, 91, 93, 73, 121, 25] (by decide))
  · exact (low h 89 [90, 91, 93, 81, 121, 25] (by decide))
  · exact (bitC h 24 1 0 (by decide))
  · exact (bitC h 24 1 1 (by decide))
  · exact (bitC h 24 1 2 (by decide))
  · exact (bitC h 24 1 3 (by decide))
def R02496Words : List Nat := [0x4581b3, 0x45c1b3, 0x5e82e416a0b3, 0x5c82d41660a5, 0x5c82d4166095, 0x7a82e416a0b3, 0x5c82d4166035, 0x5e82d41660a5, 0x5e82d4166095, 0x7a82f416a0b3, 0x5e82d4166035, 0x5a82cc14a095, 0x7a82d41660a5, 0x5a82cc14a035, 0x7a82d4166095, 0x5a82cc12a035, 0x7a82d4166035, 0x5e82e416a0a5, 0x5e82e416a095, 0x7a82f41720b5, 0x5e82e416a035, 0x5c82d414a095, 0x7a82e416a0a5, 0x5c82d414a035, 0x7a82e416a095, 0x5c82d412a035, 0x7a82e416a035, 0x5e82d414a095, 0x7a82f416a0a5, 0x5e82d414a035, 0x7a82f416a095, 0x5e82d412a035]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02496Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02496Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02496Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 24 1 4 (by decide))
  · exact (bitC h 24 1 5 (by decide))
  · exact (up h 90 [89, 92, 94] (by decide))
  · exact (up h 90 [89, 92, 82] (by decide))
  · exact (up h 90 [89, 92, 74] (by decide))
  · exact (up h 90 [89, 92, 122] (by decide))
  · exact (up h 90 [89, 92, 26] (by decide))
  · exact (up h 90 [89, 94, 82] (by decide))
  · exact (up h 90 [89, 94, 74] (by decide))
  · exact (up h 90 [89, 94, 122] (by decide))
  · exact (up h 90 [89, 94, 26] (by decide))
  · exact (up h 90 [89, 82, 74] (by decide))
  · exact (up h 90 [89, 82, 122] (by decide))
  · exact (up h 90 [89, 82, 26] (by decide))
  · exact (up h 90 [89, 74, 122] (by decide))
  · exact (up h 90 [89, 74, 26] (by decide))
  · exact (up h 90 [89, 122, 26] (by decide))
  · exact (up h 90 [92, 94, 82] (by decide))
  · exact (up h 90 [92, 94, 74] (by decide))
  · exact (up h 90 [92, 94, 122] (by decide))
  · exact (up h 90 [92, 94, 26] (by decide))
  · exact (up h 90 [92, 82, 74] (by decide))
  · exact (up h 90 [92, 82, 122] (by decide))
  · exact (up h 90 [92, 82, 26] (by decide))
  · exact (up h 90 [92, 74, 122] (by decide))
  · exact (up h 90 [92, 74, 26] (by decide))
  · exact (up h 90 [92, 122, 26] (by decide))
  · exact (up h 90 [94, 82, 74] (by decide))
  · exact (up h 90 [94, 82, 122] (by decide))
  · exact (up h 90 [94, 82, 26] (by decide))
  · exact (up h 90 [94, 74, 122] (by decide))
  · exact (up h 90 [94, 74, 26] (by decide))
def R02528Words : List Nat := [0x7a82f416a035, 0x7a82d414a095, 0x5a829412a035, 0x7a82d414a035, 0x7a82d412a035, 0x3d01780b805a8290128034, 0x3d01780b50590290128034, 0x3d01700b50590290128034, 0x3d01780b805a82c8128034, 0x3d01780b805a82c8148034, 0x2f01700b50590290128034, 0x3d01780b805a82c8148094, 0x5f82e416e0b3, 0x5c82dc1660a7, 0x5c82dc166097, 0x7b82e416e0b3, 0x5c82dc166037, 0x5f82e416e0a7, 0x5f82e416e097, 0x5f82e416e037, 0x5c82dc14e097, 0x7b82e416e0a7, 0x5c82dc14e037, 0x7b82e416e097, 0x5c82dc12e037, 0x7b82e416e037, 0x5f82dc1660a7, 0x5f82dc166097, 0x7b82fc16e0b3, 0x5f82dc166037, 0x5b82cc14e097, 0x7b82dc1660a7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02528Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02528Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02528Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 90 [94, 122, 26] (by decide))
  · exact (up h 90 [82, 74, 122] (by decide))
  · exact (up h 90 [82, 74, 26] (by decide))
  · exact (up h 90 [82, 122, 26] (by decide))
  · exact (up h 90 [74, 122, 26] (by decide))
  · exact (low h 90 [92, 94, 82, 74, 122, 26] (by decide))
  · exact (low h 90 [89, 94, 82, 74, 122, 26] (by decide))
  · exact (low h 90 [89, 92, 82, 74, 122, 26] (by decide))
  · exact (low h 90 [89, 92, 94, 74, 122, 26] (by decide))
  · exact (low h 90 [89, 92, 94, 82, 122, 26] (by decide))
  · exact (low h 90 [89, 92, 94, 82, 74, 26] (by decide))
  · exact (low h 90 [89, 92, 94, 82, 74, 122] (by decide))
  · exact (up h 91 [92, 89, 95] (by decide))
  · exact (up h 91 [92, 89, 83] (by decide))
  · exact (up h 91 [92, 89, 75] (by decide))
  · exact (up h 91 [92, 89, 123] (by decide))
  · exact (up h 91 [92, 89, 27] (by decide))
  · exact (up h 91 [92, 95, 83] (by decide))
  · exact (up h 91 [92, 95, 75] (by decide))
  · exact (up h 91 [92, 95, 27] (by decide))
  · exact (up h 91 [92, 83, 75] (by decide))
  · exact (up h 91 [92, 83, 123] (by decide))
  · exact (up h 91 [92, 83, 27] (by decide))
  · exact (up h 91 [92, 75, 123] (by decide))
  · exact (up h 91 [92, 75, 27] (by decide))
  · exact (up h 91 [92, 123, 27] (by decide))
  · exact (up h 91 [89, 95, 83] (by decide))
  · exact (up h 91 [89, 95, 75] (by decide))
  · exact (up h 91 [89, 95, 123] (by decide))
  · exact (up h 91 [89, 95, 27] (by decide))
  · exact (up h 91 [89, 83, 75] (by decide))
  · exact (up h 91 [89, 83, 123] (by decide))
end TripleARoot
