import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R00256Words : List Nat := [0x8b02580ac03600f005c024006, 0x8b02580ac03600f006002e006, 0x8b02580ac03600c005c024006, 0x8b02580ac03600f006002e012, 0x8b02580ac01e00c005c024006, 0x8b025806c01e00c005c024006, 0x404117, 0x410117, 0x414117, 0x420117, 0x424117, 0x42c117, 0x10806402e015, 0xc805c02a009, 0x1c806402e015, 0x2c806402e015, 0x4c806402e015, 0x10806402e009, 0x1c8084032017, 0x2c8084032017, 0x4c8084032017, 0x1c806402e009, 0x2c806402e009, 0x4c806402e009, 0x2c80e4032017, 0x4c80e4032017, 0x4c8164032017, 0x10806402a009, 0x1c8084032015, 0x2c8084032015, 0x4c8084032015, 0x1c806402a009]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00256Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00256Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00256Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 11 [9, 15, 3, 27, 43, 75] (by decide))
  · exact (low h 11 [12, 15, 3, 27, 43, 75] (by decide))
  · exact (low h 11 [12, 9, 3, 27, 43, 75] (by decide))
  · exact (low h 11 [12, 9, 15, 27, 43, 75] (by decide))
  · exact (low h 11 [12, 9, 15, 3, 43, 75] (by decide))
  · exact (low h 11 [12, 9, 15, 3, 27, 75] (by decide))
  · exact (bitC h 10 0 0 (by decide))
  · exact (bitC h 10 0 1 (by decide))
  · exact (bitC h 10 0 2 (by decide))
  · exact (bitC h 10 0 3 (by decide))
  · exact (bitC h 10 0 4 (by decide))
  · exact (bitC h 10 0 5 (by decide))
  · exact (up h 12 [11, 10, 16] (by decide))
  · exact (up h 12 [11, 10, 4] (by decide))
  · exact (up h 12 [11, 10, 28] (by decide))
  · exact (up h 12 [11, 10, 44] (by decide))
  · exact (up h 12 [11, 10, 76] (by decide))
  · exact (up h 12 [11, 16, 4] (by decide))
  · exact (up h 12 [11, 16, 28] (by decide))
  · exact (up h 12 [11, 16, 44] (by decide))
  · exact (up h 12 [11, 16, 76] (by decide))
  · exact (up h 12 [11, 4, 28] (by decide))
  · exact (up h 12 [11, 4, 44] (by decide))
  · exact (up h 12 [11, 4, 76] (by decide))
  · exact (up h 12 [11, 28, 44] (by decide))
  · exact (up h 12 [11, 28, 76] (by decide))
  · exact (up h 12 [11, 44, 76] (by decide))
  · exact (up h 12 [10, 16, 4] (by decide))
  · exact (up h 12 [10, 16, 28] (by decide))
  · exact (up h 12 [10, 16, 44] (by decide))
  · exact (up h 12 [10, 16, 76] (by decide))
  · exact (up h 12 [10, 4, 28] (by decide))
def R00288Words : List Nat := [0x2c806402a009, 0x4c806402a009, 0x2c80e4032015, 0x4c80e4032015, 0x4c8164032015, 0x1c8084032009, 0x2c8084032009, 0x4c8084032009, 0x2c80e4042019, 0x4c80e4042019, 0x4c8164042019, 0x2c80e4032009, 0x4c80e4032009, 0x4c8164032009, 0x4c8164072019, 0x2600b00380100064028008, 0x2600b0038010006402c008, 0x2600b003800c8058028008, 0x2600b0038010006402c014, 0x2600b002000c8058028008, 0x26007002000c8058028008, 0x16007002000c8058028008, 0xf8074036013, 0x1d807c03a01b, 0x2d807c03a01b, 0x4d807c03a01b, 0xe806c02600b, 0x1d8074036013, 0x4d8074036013, 0x1d807403600b, 0x2d807403600b, 0x4d807403600b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00288Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00288Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00288Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 12 [10, 4, 44] (by decide))
  · exact (up h 12 [10, 4, 76] (by decide))
  · exact (up h 12 [10, 28, 44] (by decide))
  · exact (up h 12 [10, 28, 76] (by decide))
  · exact (up h 12 [10, 44, 76] (by decide))
  · exact (up h 12 [16, 4, 28] (by decide))
  · exact (up h 12 [16, 4, 44] (by decide))
  · exact (up h 12 [16, 4, 76] (by decide))
  · exact (up h 12 [16, 28, 44] (by decide))
  · exact (up h 12 [16, 28, 76] (by decide))
  · exact (up h 12 [16, 44, 76] (by decide))
  · exact (up h 12 [4, 28, 44] (by decide))
  · exact (up h 12 [4, 28, 76] (by decide))
  · exact (up h 12 [4, 44, 76] (by decide))
  · exact (up h 12 [28, 44, 76] (by decide))
  · exact (low h 12 [10, 16, 4, 28, 44, 76] (by decide))
  · exact (low h 12 [11, 16, 4, 28, 44, 76] (by decide))
  · exact (low h 12 [11, 10, 4, 28, 44, 76] (by decide))
  · exact (low h 12 [11, 10, 16, 28, 44, 76] (by decide))
  · exact (low h 12 [11, 10, 16, 4, 44, 76] (by decide))
  · exact (low h 12 [11, 10, 16, 4, 28, 76] (by decide))
  · exact (low h 12 [11, 10, 16, 4, 28, 44] (by decide))
  · exact (up h 13 [14, 15, 9] (by decide))
  · exact (up h 13 [14, 15, 29] (by decide))
  · exact (up h 13 [14, 15, 45] (by decide))
  · exact (up h 13 [14, 15, 77] (by decide))
  · exact (up h 13 [14, 9, 5] (by decide))
  · exact (up h 13 [14, 9, 29] (by decide))
  · exact (up h 13 [14, 9, 77] (by decide))
  · exact (up h 13 [14, 5, 29] (by decide))
  · exact (up h 13 [14, 5, 45] (by decide))
  · exact (up h 13 [14, 5, 77] (by decide))
def R00320Words : List Nat := [0x2d80ec03a01b, 0x4d80ec03a01b, 0x4d816c03a01b, 0x1d807c036013, 0x4d807c036013, 0x2d80ec03e01b, 0x4d80ec03e01b, 0x4d816c03e01b, 0x1d806c02600b, 0x4d806c02600b, 0x4d80ec036013, 0x2d80ec03600b, 0x4d80ec03600b, 0x4d816c07601b, 0x8d02680b403a00f006c02400a, 0x8d02680b403a00f007003600a, 0x8d02680b401e00e006c02400a, 0x8d026807401e00e006c02400a, 0x40411b, 0x40c11b, 0x41811b, 0x42011b, 0x42411b, 0x42c11b, 0x108074036015, 0x10807403600d, 0x1e808403a01b, 0x2e808403a01b, 0x4e808403a01b, 0xe806c02a00d, 0x1e8074036015, 0x2e8074036015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00320Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00320Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00320Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 13 [14, 29, 45] (by decide))
  · exact (up h 13 [14, 29, 77] (by decide))
  · exact (up h 13 [14, 45, 77] (by decide))
  · exact (up h 13 [15, 9, 29] (by decide))
  · exact (up h 13 [15, 9, 77] (by decide))
  · exact (up h 13 [15, 29, 45] (by decide))
  · exact (up h 13 [15, 29, 77] (by decide))
  · exact (up h 13 [15, 45, 77] (by decide))
  · exact (up h 13 [9, 5, 29] (by decide))
  · exact (up h 13 [9, 5, 77] (by decide))
  · exact (up h 13 [9, 29, 77] (by decide))
  · exact (up h 13 [5, 29, 45] (by decide))
  · exact (up h 13 [5, 29, 77] (by decide))
  · exact (up h 13 [29, 45, 77] (by decide))
  · exact (low h 13 [15, 9, 5, 29, 45, 77] (by decide))
  · exact (low h 13 [14, 15, 5, 29, 45, 77] (by decide))
  · exact (low h 13 [14, 15, 9, 5, 45, 77] (by decide))
  · exact (low h 13 [14, 15, 9, 5, 29, 77] (by decide))
  · exact (bitC h 12 0 0 (by decide))
  · exact (bitC h 12 0 1 (by decide))
  · exact (bitC h 12 0 2 (by decide))
  · exact (bitC h 12 0 3 (by decide))
  · exact (bitC h 12 0 4 (by decide))
  · exact (bitC h 12 0 5 (by decide))
  · exact (up h 14 [13, 16, 10] (by decide))
  · exact (up h 14 [13, 16, 6] (by decide))
  · exact (up h 14 [13, 16, 30] (by decide))
  · exact (up h 14 [13, 16, 46] (by decide))
  · exact (up h 14 [13, 16, 78] (by decide))
  · exact (up h 14 [13, 10, 6] (by decide))
  · exact (up h 14 [13, 10, 30] (by decide))
  · exact (up h 14 [13, 10, 46] (by decide))
def R00352Words : List Nat := [0x4e8074036015, 0x1e807403600d, 0x2e807403600d, 0x4e807403600d, 0x2e80f403a01b, 0x4e80f403a01b, 0x4e817403a01b, 0x10807402a00d, 0x1e808403a015, 0x2e808403a015, 0x4e808403a015, 0x1e808403a00d, 0x2e808403a00d, 0x4e808403a00d, 0x2e80f404201d, 0x4e80f404201d, 0x4e817404201d, 0x1e807402a00d, 0x2e807402a00d, 0x4e807402a00d, 0x2e80f403a015, 0x4e80f403a015, 0x4e817403a015, 0x2e80f403a00d, 0x4e80f403a00d, 0x4e817403a00d, 0x4e817407a01d, 0x2700b803c010007402800c, 0x2700b803c00e806802800c, 0x2700b803c010007403400c, 0x2700b803c0100074034014, 0x2700b802000e806802800c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00352Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00352Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00352Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 14 [13, 10, 78] (by decide))
  · exact (up h 14 [13, 6, 30] (by decide))
  · exact (up h 14 [13, 6, 46] (by decide))
  · exact (up h 14 [13, 6, 78] (by decide))
  · exact (up h 14 [13, 30, 46] (by decide))
  · exact (up h 14 [13, 30, 78] (by decide))
  · exact (up h 14 [13, 46, 78] (by decide))
  · exact (up h 14 [16, 10, 6] (by decide))
  · exact (up h 14 [16, 10, 30] (by decide))
  · exact (up h 14 [16, 10, 46] (by decide))
  · exact (up h 14 [16, 10, 78] (by decide))
  · exact (up h 14 [16, 6, 30] (by decide))
  · exact (up h 14 [16, 6, 46] (by decide))
  · exact (up h 14 [16, 6, 78] (by decide))
  · exact (up h 14 [16, 30, 46] (by decide))
  · exact (up h 14 [16, 30, 78] (by decide))
  · exact (up h 14 [16, 46, 78] (by decide))
  · exact (up h 14 [10, 6, 30] (by decide))
  · exact (up h 14 [10, 6, 46] (by decide))
  · exact (up h 14 [10, 6, 78] (by decide))
  · exact (up h 14 [10, 30, 46] (by decide))
  · exact (up h 14 [10, 30, 78] (by decide))
  · exact (up h 14 [10, 46, 78] (by decide))
  · exact (up h 14 [6, 30, 46] (by decide))
  · exact (up h 14 [6, 30, 78] (by decide))
  · exact (up h 14 [6, 46, 78] (by decide))
  · exact (up h 14 [30, 46, 78] (by decide))
  · exact (low h 14 [16, 10, 6, 30, 46, 78] (by decide))
  · exact (low h 14 [13, 10, 6, 30, 46, 78] (by decide))
  · exact (low h 14 [13, 16, 6, 30, 46, 78] (by decide))
  · exact (low h 14 [13, 16, 10, 30, 46, 78] (by decide))
  · exact (low h 14 [13, 16, 10, 6, 46, 78] (by decide))
def R00384Words : List Nat := [0x27007802000e806802800c, 0x17007802000e806802800c, 0x10807c03600f, 0x10807c02e00f, 0x1f808403e00f, 0x2f808403e00f, 0xf806c02e00f, 0x1f807c03600f, 0x2f807c03600f, 0x1f807c02e00f, 0x2f807c02e00f, 0x2f80fc03e00f, 0x2780bc03e010007c034016, 0x10807c03a019, 0x20808403e01d, 0x30808403e01d, 0x20808403e019, 0x30808403e019, 0x30810404201f, 0x50818404201f, 0x108074032011, 0x20808403a019, 0x30808403a019, 0x50808403a019, 0x20808403a011, 0x30808403a011, 0x30810404201d, 0x50810404201d, 0x50818404201d, 0x208084032011, 0x308084032011, 0x308104042019]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00384Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00384Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00384Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 14 [13, 16, 10, 6, 30, 78] (by decide))
  · exact (low h 14 [13, 16, 10, 6, 30, 46] (by decide))
  · exact (up h 15 [16, 13, 7] (by decide))
  · exact (up h 15 [16, 11, 7] (by decide))
  · exact (up h 15 [16, 7, 31] (by decide))
  · exact (up h 15 [16, 7, 47] (by decide))
  · exact (up h 15 [13, 11, 7] (by decide))
  · exact (up h 15 [13, 7, 31] (by decide))
  · exact (up h 15 [13, 7, 47] (by decide))
  · exact (up h 15 [11, 7, 31] (by decide))
  · exact (up h 15 [11, 7, 47] (by decide))
  · exact (up h 15 [7, 31, 47] (by decide))
  · exact (low h 15 [16, 13, 11, 31, 47, 79] (by decide))
  · exact (up h 16 [15, 14, 12] (by decide))
  · exact (up h 16 [15, 14, 32] (by decide))
  · exact (up h 16 [15, 14, 48] (by decide))
  · exact (up h 16 [15, 12, 32] (by decide))
  · exact (up h 16 [15, 12, 48] (by decide))
  · exact (up h 16 [15, 32, 48] (by decide))
  · exact (up h 16 [15, 48, 80] (by decide))
  · exact (up h 16 [14, 12, 8] (by decide))
  · exact (up h 16 [14, 12, 32] (by decide))
  · exact (up h 16 [14, 12, 48] (by decide))
  · exact (up h 16 [14, 12, 80] (by decide))
  · exact (up h 16 [14, 8, 32] (by decide))
  · exact (up h 16 [14, 8, 48] (by decide))
  · exact (up h 16 [14, 32, 48] (by decide))
  · exact (up h 16 [14, 32, 80] (by decide))
  · exact (up h 16 [14, 48, 80] (by decide))
  · exact (up h 16 [12, 8, 32] (by decide))
  · exact (up h 16 [12, 8, 48] (by decide))
  · exact (up h 16 [12, 32, 48] (by decide))
def R00416Words : List Nat := [0x508104042019, 0x508184042019, 0x308104042011, 0x508184082021, 0x9002800c00400108070030010, 0x9002800c00400108078030010, 0x9002800c00400108078038010, 0x9002800c00400108078038018, 0x9002800c002100f0070030010, 0x90028008002100f0070030010, 0x408121, 0x410121, 0x418121, 0x420121, 0x424121, 0x42c121, 0x31809c04a023, 0x3180ac04a023, 0x3180cc04a023, 0x318094046003, 0x3180ac04e023, 0x3180cc04e023, 0x31809c046003, 0x3180cc056023, 0x3180ac046003, 0x3180cc046003, 0x28806402a0130090046002, 0x1680a404a023, 0x1a80a404a023, 0x148094046005, 0x1a80b404a023, 0x168094046005]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00416Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00416Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00416Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 16 [12, 32, 80] (by decide))
  · exact (up h 16 [12, 48, 80] (by decide))
  · exact (up h 16 [8, 32, 48] (by decide))
  · exact (up h 16 [32, 48, 80] (by decide))
  · exact (low h 16 [14, 12, 8, 32, 48, 80] (by decide))
  · exact (low h 16 [15, 12, 8, 32, 48, 80] (by decide))
  · exact (low h 16 [15, 14, 8, 32, 48, 80] (by decide))
  · exact (low h 16 [15, 14, 12, 32, 48, 80] (by decide))
  · exact (low h 16 [15, 14, 12, 8, 48, 80] (by decide))
  · exact (low h 16 [15, 14, 12, 8, 32, 80] (by decide))
  · exact (bitC h 15 0 0 (by decide))
  · exact (bitC h 15 0 1 (by decide))
  · exact (bitC h 15 0 2 (by decide))
  · exact (bitC h 15 0 3 (by decide))
  · exact (bitC h 15 0 4 (by decide))
  · exact (bitC h 15 0 5 (by decide))
  · exact (up h 17 [18, 19, 49] (by decide))
  · exact (up h 17 [18, 21, 49] (by decide))
  · exact (up h 17 [18, 25, 49] (by decide))
  · exact (up h 17 [18, 1, 49] (by decide))
  · exact (up h 17 [19, 21, 49] (by decide))
  · exact (up h 17 [19, 25, 49] (by decide))
  · exact (up h 17 [19, 1, 49] (by decide))
  · exact (up h 17 [21, 25, 49] (by decide))
  · exact (up h 17 [21, 1, 49] (by decide))
  · exact (up h 17 [25, 1, 49] (by decide))
  · exact (low h 17 [18, 19, 21, 25, 1, 81] (by decide))
  · exact (up h 18 [17, 20, 22] (by decide))
  · exact (up h 18 [17, 20, 26] (by decide))
  · exact (up h 18 [17, 20, 2] (by decide))
  · exact (up h 18 [17, 22, 26] (by decide))
  · exact (up h 18 [17, 22, 2] (by decide))
def R00448Words : List Nat := [0x5280b404a023, 0x1a8094046005, 0x5280d404a023, 0x1a80b4052025, 0x1680a404a005, 0x3280b4052025, 0x5280b4052025, 0x1a80a404a005, 0x3280d4052025, 0x5280d4052025, 0x3280a404a005, 0x5280a404a005, 0x1a80b404a005, 0x3280d405a025, 0x5280d405a025, 0x3280b404a005, 0x5280b404a005, 0x3280d404a005, 0x5280d404a005, 0x52819406a025, 0x9202900c80340160094044004, 0x9202900c80340140094044004, 0x9202900c802c0140094044004, 0x9202900c803401600a004a022, 0x408125, 0x40c125, 0x414125, 0x41c125, 0x428125, 0x42c125, 0x1780a404e023, 0x1b80a404e023]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00448Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00448Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00448Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 18 [17, 22, 82] (by decide))
  · exact (up h 18 [17, 26, 2] (by decide))
  · exact (up h 18 [17, 26, 82] (by decide))
  · exact (up h 18 [20, 22, 26] (by decide))
  · exact (up h 18 [20, 22, 2] (by decide))
  · exact (up h 18 [20, 22, 50] (by decide))
  · exact (up h 18 [20, 22, 82] (by decide))
  · exact (up h 18 [20, 26, 2] (by decide))
  · exact (up h 18 [20, 26, 50] (by decide))
  · exact (up h 18 [20, 26, 82] (by decide))
  · exact (up h 18 [20, 2, 50] (by decide))
  · exact (up h 18 [20, 2, 82] (by decide))
  · exact (up h 18 [22, 26, 2] (by decide))
  · exact (up h 18 [22, 26, 50] (by decide))
  · exact (up h 18 [22, 26, 82] (by decide))
  · exact (up h 18 [22, 2, 50] (by decide))
  · exact (up h 18 [22, 2, 82] (by decide))
  · exact (up h 18 [26, 2, 50] (by decide))
  · exact (up h 18 [26, 2, 82] (by decide))
  · exact (up h 18 [26, 50, 82] (by decide))
  · exact (low h 18 [17, 22, 26, 2, 50, 82] (by decide))
  · exact (low h 18 [17, 20, 26, 2, 50, 82] (by decide))
  · exact (low h 18 [17, 20, 22, 2, 50, 82] (by decide))
  · exact (low h 18 [17, 20, 22, 26, 50, 82] (by decide))
  · exact (bitC h 17 0 0 (by decide))
  · exact (bitC h 17 0 1 (by decide))
  · exact (bitC h 17 0 2 (by decide))
  · exact (bitC h 17 0 3 (by decide))
  · exact (bitC h 17 0 4 (by decide))
  · exact (bitC h 17 0 5 (by decide))
  · exact (up h 19 [20, 17, 23] (by decide))
  · exact (up h 19 [20, 17, 27] (by decide))
def R00480Words : List Nat := [0x14809c046007, 0x5380a404e023, 0x1b80bc052027, 0x3380bc052027, 0x5380bc052027, 0x1b80a404e007, 0x3380dc052027, 0x5380dc052027, 0x3380a404e007, 0x5380a404e007, 0x53819c052027, 0x1b80bc04e023, 0x1b809c046007, 0x5380dc04e023, 0x3380dc05e027, 0x5380dc05e027, 0x3380dc04e007, 0x5380dc04e007, 0x53819c06e027, 0x9302980cc036017009c044006, 0x9302980cc03601700a004e006, 0x9302980cc036014009c044006, 0x9302980cc02e014009c044006, 0x93029806c02e014009c044006, 0x93019806c02e014009c044006, 0x404127, 0x410127, 0x414127, 0x41c127, 0x428127, 0x42c127, 0x1880a404e025]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00480Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00480Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00480Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 19 [20, 17, 3] (by decide))
  · exact (up h 19 [20, 17, 83] (by decide))
  · exact (up h 19 [20, 23, 27] (by decide))
  · exact (up h 19 [20, 23, 51] (by decide))
  · exact (up h 19 [20, 23, 83] (by decide))
  · exact (up h 19 [20, 27, 3] (by decide))
  · exact (up h 19 [20, 27, 51] (by decide))
  · exact (up h 19 [20, 27, 83] (by decide))
  · exact (up h 19 [20, 3, 51] (by decide))
  · exact (up h 19 [20, 3, 83] (by decide))
  · exact (up h 19 [20, 51, 83] (by decide))
  · exact (up h 19 [17, 23, 27] (by decide))
  · exact (up h 19 [17, 27, 3] (by decide))
  · exact (up h 19 [17, 27, 83] (by decide))
  · exact (up h 19 [23, 27, 51] (by decide))
  · exact (up h 19 [23, 27, 83] (by decide))
  · exact (up h 19 [27, 3, 51] (by decide))
  · exact (up h 19 [27, 3, 83] (by decide))
  · exact (up h 19 [27, 51, 83] (by decide))
  · exact (low h 19 [17, 23, 27, 3, 51, 83] (by decide))
  · exact (low h 19 [20, 23, 27, 3, 51, 83] (by decide))
  · exact (low h 19 [20, 17, 27, 3, 51, 83] (by decide))
  · exact (low h 19 [20, 17, 23, 3, 51, 83] (by decide))
  · exact (low h 19 [20, 17, 23, 27, 3, 83] (by decide))
  · exact (low h 19 [20, 17, 23, 27, 3, 51] (by decide))
  · exact (bitC h 18 0 0 (by decide))
  · exact (bitC h 18 0 1 (by decide))
  · exact (bitC h 18 0 2 (by decide))
  · exact (bitC h 18 0 3 (by decide))
  · exact (bitC h 18 0 4 (by decide))
  · exact (bitC h 18 0 5 (by decide))
  · exact (up h 20 [19, 18, 24] (by decide))
end TripleARoot
