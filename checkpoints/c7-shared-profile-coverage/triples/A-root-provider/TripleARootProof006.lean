import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R01536Words : List Nat := [0x7881c40de031, 0x4081c40da069, 0x3881b40d2051, 0x3881b40d2031, 0x7881c40da069, 0x4081c40da051, 0x4081c40da031, 0x7882040e206d, 0x3881b40a2031, 0x7881c40da051, 0x7881c40da031, 0x4081c40d2051, 0x4081c40d2031, 0x7882040e2069, 0x3881a40a2031, 0x7881c40d2051, 0x7881c40d2031, 0x4081c40a2031, 0x7882040e2051, 0x7882040e2031, 0x7881c40a2031, 0x3c010007103601a00a0030, 0x3c010007103701a00a0030, 0x3c010007103701b00a0030, 0x3c00e206e03601a00a0030, 0x3c010007103701b00d0030, 0x3c010007103701b00d0050, 0x2000e206e03601a00a0030, 0x3e81e40ea065, 0x3e81e40ea055, 0x3e81e40ea035, 0x7a81f40f2075]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01536Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01536Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01536Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 56 [55, 24, 120] (by decide))
  · exact (up h 56 [54, 52, 64] (by decide))
  · exact (up h 56 [54, 52, 40] (by decide))
  · exact (up h 56 [54, 52, 24] (by decide))
  · exact (up h 56 [54, 52, 120] (by decide))
  · exact (up h 56 [54, 64, 40] (by decide))
  · exact (up h 56 [54, 64, 24] (by decide))
  · exact (up h 56 [54, 64, 120] (by decide))
  · exact (up h 56 [54, 40, 24] (by decide))
  · exact (up h 56 [54, 40, 120] (by decide))
  · exact (up h 56 [54, 24, 120] (by decide))
  · exact (up h 56 [52, 64, 40] (by decide))
  · exact (up h 56 [52, 64, 24] (by decide))
  · exact (up h 56 [52, 64, 120] (by decide))
  · exact (up h 56 [52, 40, 24] (by decide))
  · exact (up h 56 [52, 40, 120] (by decide))
  · exact (up h 56 [52, 24, 120] (by decide))
  · exact (up h 56 [64, 40, 24] (by decide))
  · exact (up h 56 [64, 40, 120] (by decide))
  · exact (up h 56 [64, 24, 120] (by decide))
  · exact (up h 56 [40, 24, 120] (by decide))
  · exact (low h 56 [54, 52, 64, 40, 24, 120] (by decide))
  · exact (low h 56 [55, 52, 64, 40, 24, 120] (by decide))
  · exact (low h 56 [55, 54, 64, 40, 24, 120] (by decide))
  · exact (low h 56 [55, 54, 52, 40, 24, 120] (by decide))
  · exact (low h 56 [55, 54, 52, 64, 24, 120] (by decide))
  · exact (low h 56 [55, 54, 52, 64, 40, 120] (by decide))
  · exact (low h 56 [55, 54, 52, 64, 40, 24] (by decide))
  · exact (up h 58 [60, 62, 50] (by decide))
  · exact (up h 58 [60, 62, 42] (by decide))
  · exact (up h 58 [60, 62, 26] (by decide))
  · exact (up h 58 [60, 62, 122] (by decide))
def R01568Words : List Nat := [0x3c81d40ca055, 0x3c81d40ca035, 0x3c81d40aa035, 0x7a81e40ea055, 0x7a81e40ea035, 0x3e81d40ca055, 0x3e81d40ca035, 0x3e81d40aa035, 0x7a81f40ea035, 0x3a81940aa035, 0x7a81d40aa035, 0xba03d00f807503901900a8034, 0xba03d00f007503901900a8034, 0xba03d00f807803a81c80a8034, 0xba03d00f807803a81c80c8034, 0xba03d00f807803a81c80c8054, 0x408175, 0x40c175, 0x414175, 0x420175, 0x428175, 0x430175, 0x3f81e40ee067, 0x3f81e40ee057, 0x3f81e40ee037, 0x7b81fc0f2077, 0x3c81dc0ce057, 0x3c81dc0ce037, 0x7b81e40ee067, 0x3c81dc0ae037, 0x7b81e40ee057, 0x7b81e40ee037]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01568Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01568Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01568Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 58 [60, 50, 42] (by decide))
  · exact (up h 58 [60, 50, 26] (by decide))
  · exact (up h 58 [60, 42, 26] (by decide))
  · exact (up h 58 [60, 42, 122] (by decide))
  · exact (up h 58 [60, 26, 122] (by decide))
  · exact (up h 58 [62, 50, 42] (by decide))
  · exact (up h 58 [62, 50, 26] (by decide))
  · exact (up h 58 [62, 42, 26] (by decide))
  · exact (up h 58 [62, 26, 122] (by decide))
  · exact (up h 58 [50, 42, 26] (by decide))
  · exact (up h 58 [42, 26, 122] (by decide))
  · exact (low h 58 [57, 62, 50, 42, 26, 122] (by decide))
  · exact (low h 58 [57, 60, 50, 42, 26, 122] (by decide))
  · exact (low h 58 [57, 60, 62, 42, 26, 122] (by decide))
  · exact (low h 58 [57, 60, 62, 50, 26, 122] (by decide))
  · exact (low h 58 [57, 60, 62, 50, 42, 122] (by decide))
  · exact (bitC h 57 0 0 (by decide))
  · exact (bitC h 57 0 1 (by decide))
  · exact (bitC h 57 0 2 (by decide))
  · exact (bitC h 57 0 3 (by decide))
  · exact (bitC h 57 0 4 (by decide))
  · exact (bitC h 57 0 5 (by decide))
  · exact (up h 59 [60, 63, 51] (by decide))
  · exact (up h 59 [60, 63, 43] (by decide))
  · exact (up h 59 [60, 63, 27] (by decide))
  · exact (up h 59 [60, 63, 123] (by decide))
  · exact (up h 59 [60, 51, 43] (by decide))
  · exact (up h 59 [60, 51, 27] (by decide))
  · exact (up h 59 [60, 51, 123] (by decide))
  · exact (up h 59 [60, 43, 27] (by decide))
  · exact (up h 59 [60, 43, 123] (by decide))
  · exact (up h 59 [60, 27, 123] (by decide))
def R01600Words : List Nat := [0x3f81dc0ce057, 0x3f81dc0ce037, 0x7b81fc0ee067, 0x3f81dc0ae037, 0x7b81fc0ee037, 0x3b819c0ae037, 0xbb03d80fc07703901980ac036, 0xbb03d80f007703901980ac036, 0xbb03d80fc07803b81c80ac036, 0xbb03d80fc07803b81c80cc056, 0x404177, 0x410177, 0x414177, 0x41a20b, 0x420177, 0x428177, 0x430177, 0x4081e40ee075, 0x3c81dc0ea069, 0x3c81dc0ea059, 0x3c81dc0ea039, 0x7c81e40ee075, 0x4081e40ee069, 0x4081e40ee059, 0x4081e40ee039, 0x7c82040f2077, 0x3c81dc0d2059, 0x3c81dc0d2039, 0x7c81e40ee069, 0x3c81dc0b2039, 0x7c81e40ee059, 0x7c81e40ee039]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01600Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01600Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01600Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 59 [63, 51, 43] (by decide))
  · exact (up h 59 [63, 51, 27] (by decide))
  · exact (up h 59 [63, 51, 123] (by decide))
  · exact (up h 59 [63, 43, 27] (by decide))
  · exact (up h 59 [63, 27, 123] (by decide))
  · exact (up h 59 [51, 43, 27] (by decide))
  · exact (low h 59 [57, 63, 51, 43, 27, 123] (by decide))
  · exact (low h 59 [60, 57, 51, 43, 27, 123] (by decide))
  · exact (low h 59 [60, 57, 63, 43, 27, 123] (by decide))
  · exact (low h 59 [60, 57, 63, 51, 43, 123] (by decide))
  · exact (bitC h 58 0 0 (by decide))
  · exact (bitC h 58 0 1 (by decide))
  · exact (bitC h 58 0 2 (by decide))
  · exact (conC h 2 (by decide))
  · exact (bitC h 58 0 3 (by decide))
  · exact (bitC h 58 0 4 (by decide))
  · exact (bitC h 58 0 5 (by decide))
  · exact (up h 60 [59, 58, 64] (by decide))
  · exact (up h 60 [59, 58, 52] (by decide))
  · exact (up h 60 [59, 58, 44] (by decide))
  · exact (up h 60 [59, 58, 28] (by decide))
  · exact (up h 60 [59, 58, 124] (by decide))
  · exact (up h 60 [59, 64, 52] (by decide))
  · exact (up h 60 [59, 64, 44] (by decide))
  · exact (up h 60 [59, 64, 28] (by decide))
  · exact (up h 60 [59, 64, 124] (by decide))
  · exact (up h 60 [59, 52, 44] (by decide))
  · exact (up h 60 [59, 52, 28] (by decide))
  · exact (up h 60 [59, 52, 124] (by decide))
  · exact (up h 60 [59, 44, 28] (by decide))
  · exact (up h 60 [59, 44, 124] (by decide))
  · exact (up h 60 [59, 28, 124] (by decide))
def R01632Words : List Nat := [0x4081e40ea069, 0x4081e40ea059, 0x4081e40ea039, 0x7c82040f2075, 0x3c81d40d2059, 0x3c81d40d2039, 0x7c81e40ea069, 0x3c81d40b2039, 0x7c81e40ea059, 0x7c81e40ea039, 0x4081e40d2059, 0x4081e40d2039, 0x7c82040f2069, 0x4081e40b2039, 0x7c82040f2059, 0x7c82040f2039, 0x3c81a40b2039, 0x7c81e40d2059, 0x7c81e40d2039, 0x7c81e40b2039, 0x3e010007903a01a00b0038, 0x3e010007903b01a00b0038, 0x3e00f207603a01a00b0038, 0x3e010007903b01d00b0038, 0x3e010007903b01d00d0038, 0x3e010007903b01d00d0058, 0x2000f207603a01a00b0038, 0x3f81f40f606b, 0x3f81f40f605b, 0x3f81f40f603b, 0x7d81fc0fa07b, 0x3e81ec0d605b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01632Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01632Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01632Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 60 [58, 64, 52] (by decide))
  · exact (up h 60 [58, 64, 44] (by decide))
  · exact (up h 60 [58, 64, 28] (by decide))
  · exact (up h 60 [58, 64, 124] (by decide))
  · exact (up h 60 [58, 52, 44] (by decide))
  · exact (up h 60 [58, 52, 28] (by decide))
  · exact (up h 60 [58, 52, 124] (by decide))
  · exact (up h 60 [58, 44, 28] (by decide))
  · exact (up h 60 [58, 44, 124] (by decide))
  · exact (up h 60 [58, 28, 124] (by decide))
  · exact (up h 60 [64, 52, 44] (by decide))
  · exact (up h 60 [64, 52, 28] (by decide))
  · exact (up h 60 [64, 52, 124] (by decide))
  · exact (up h 60 [64, 44, 28] (by decide))
  · exact (up h 60 [64, 44, 124] (by decide))
  · exact (up h 60 [64, 28, 124] (by decide))
  · exact (up h 60 [52, 44, 28] (by decide))
  · exact (up h 60 [52, 44, 124] (by decide))
  · exact (up h 60 [52, 28, 124] (by decide))
  · exact (up h 60 [44, 28, 124] (by decide))
  · exact (low h 60 [58, 64, 52, 44, 28, 124] (by decide))
  · exact (low h 60 [59, 64, 52, 44, 28, 124] (by decide))
  · exact (low h 60 [59, 58, 52, 44, 28, 124] (by decide))
  · exact (low h 60 [59, 58, 64, 44, 28, 124] (by decide))
  · exact (low h 60 [59, 58, 64, 52, 28, 124] (by decide))
  · exact (low h 60 [59, 58, 64, 52, 44, 124] (by decide))
  · exact (low h 60 [59, 58, 64, 52, 44, 28] (by decide))
  · exact (up h 61 [62, 63, 53] (by decide))
  · exact (up h 61 [62, 63, 45] (by decide))
  · exact (up h 61 [62, 63, 29] (by decide))
  · exact (up h 61 [62, 63, 125] (by decide))
  · exact (up h 61 [62, 53, 45] (by decide))
def R01664Words : List Nat := [0x3e81ec0d603b, 0x3e81ec0b603b, 0x7d81f40f603b, 0x3f81ec0d605b, 0x3f81ec0d603b, 0x3f81ec0b603b, 0x7d81fc0f603b, 0x3d81ac0b603b, 0xbd03e80fc07b03901a80b403a, 0xbd03e80f807b03901a80b403a, 0xbd03e80fc07c03d81c80b403a, 0xbd03e80fc07c03d81c80d403a, 0xbd03e80fc07c03d81c80d405a, 0xbd01f80f807b03901a80b403a, 0x40417b, 0x40a203, 0x40c17b, 0x412207, 0x41817b, 0x42017b, 0x42817b, 0x43017b, 0x4081f40f6075, 0x4081f40f606d, 0x4081f40f605d, 0x4081f40f603d, 0x7e82040fa07b, 0x3e81ec0ea06d, 0x3e81ec0ea05d, 0x3e81ec0ea03d, 0x7e81f40f6075, 0x3e81ec0da05d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01664Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01664Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01664Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 61 [62, 53, 29] (by decide))
  · exact (up h 61 [62, 45, 29] (by decide))
  · exact (up h 61 [62, 29, 125] (by decide))
  · exact (up h 61 [63, 53, 45] (by decide))
  · exact (up h 61 [63, 53, 29] (by decide))
  · exact (up h 61 [63, 45, 29] (by decide))
  · exact (up h 61 [63, 29, 125] (by decide))
  · exact (up h 61 [53, 45, 29] (by decide))
  · exact (low h 61 [63, 57, 53, 45, 29, 125] (by decide))
  · exact (low h 61 [62, 57, 53, 45, 29, 125] (by decide))
  · exact (low h 61 [62, 63, 57, 45, 29, 125] (by decide))
  · exact (low h 61 [62, 63, 57, 53, 29, 125] (by decide))
  · exact (low h 61 [62, 63, 57, 53, 45, 125] (by decide))
  · exact (low h 61 [62, 63, 57, 53, 45, 29] (by decide))
  · exact (bitC h 60 0 0 (by decide))
  · exact (conC h 0 (by decide))
  · exact (bitC h 60 0 1 (by decide))
  · exact (conC h 1 (by decide))
  · exact (bitC h 60 0 2 (by decide))
  · exact (bitC h 60 0 3 (by decide))
  · exact (bitC h 60 0 4 (by decide))
  · exact (bitC h 60 0 5 (by decide))
  · exact (up h 62 [61, 64, 58] (by decide))
  · exact (up h 62 [61, 64, 54] (by decide))
  · exact (up h 62 [61, 64, 46] (by decide))
  · exact (up h 62 [61, 64, 30] (by decide))
  · exact (up h 62 [61, 64, 126] (by decide))
  · exact (up h 62 [61, 58, 54] (by decide))
  · exact (up h 62 [61, 58, 46] (by decide))
  · exact (up h 62 [61, 58, 30] (by decide))
  · exact (up h 62 [61, 58, 126] (by decide))
  · exact (up h 62 [61, 54, 46] (by decide))
def R01696Words : List Nat := [0x3e81ec0da03d, 0x7e81f40f606d, 0x3e81ec0ba03d, 0x7e81f40f605d, 0x7e81f40f603d, 0x4081f40ea06d, 0x4081f40ea05d, 0x4081f40ea03d, 0x7e82040fa075, 0x4081f40da05d, 0x4081f40da03d, 0x7e82040fa06d, 0x4081f40ba03d, 0x7e82040fa05d, 0x7e82040fa03d, 0x3e81d40da05d, 0x3e81d40da03d, 0x7e81f40ea06d, 0x3e81d40ba03d, 0x7e81f40ea05d, 0x7e81f40ea03d, 0x3e81b40ba03d, 0x7e81f40da05d, 0x7e81f40da03d, 0x7e81f40ba03d, 0x3f010007d03a01b00b803c, 0x3f00fa07a03a01b00b803c, 0x3f010007d03d01b00b803c, 0x3f010007d03d01d00b803c, 0x3f010007d03d01d00d803c, 0x3f010007d03d01d00d805c, 0x2000fa07a03a01b00b803c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01696Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01696Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01696Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 62 [61, 54, 30] (by decide))
  · exact (up h 62 [61, 54, 126] (by decide))
  · exact (up h 62 [61, 46, 30] (by decide))
  · exact (up h 62 [61, 46, 126] (by decide))
  · exact (up h 62 [61, 30, 126] (by decide))
  · exact (up h 62 [64, 58, 54] (by decide))
  · exact (up h 62 [64, 58, 46] (by decide))
  · exact (up h 62 [64, 58, 30] (by decide))
  · exact (up h 62 [64, 58, 126] (by decide))
  · exact (up h 62 [64, 54, 46] (by decide))
  · exact (up h 62 [64, 54, 30] (by decide))
  · exact (up h 62 [64, 54, 126] (by decide))
  · exact (up h 62 [64, 46, 30] (by decide))
  · exact (up h 62 [64, 46, 126] (by decide))
  · exact (up h 62 [64, 30, 126] (by decide))
  · exact (up h 62 [58, 54, 46] (by decide))
  · exact (up h 62 [58, 54, 30] (by decide))
  · exact (up h 62 [58, 54, 126] (by decide))
  · exact (up h 62 [58, 46, 30] (by decide))
  · exact (up h 62 [58, 46, 126] (by decide))
  · exact (up h 62 [58, 30, 126] (by decide))
  · exact (up h 62 [54, 46, 30] (by decide))
  · exact (up h 62 [54, 46, 126] (by decide))
  · exact (up h 62 [54, 30, 126] (by decide))
  · exact (up h 62 [46, 30, 126] (by decide))
  · exact (low h 62 [64, 58, 54, 46, 30, 126] (by decide))
  · exact (low h 62 [61, 58, 54, 46, 30, 126] (by decide))
  · exact (low h 62 [61, 64, 54, 46, 30, 126] (by decide))
  · exact (low h 62 [61, 64, 58, 46, 30, 126] (by decide))
  · exact (low h 62 [61, 64, 58, 54, 30, 126] (by decide))
  · exact (low h 62 [61, 64, 58, 54, 46, 126] (by decide))
  · exact (low h 62 [61, 64, 58, 54, 46, 30] (by decide))
def R01728Words : List Nat := [0x4081fc0f6077, 0x4081fc0f606f, 0x4081fc0f605f, 0x4081fc0f603f, 0x7f82040fe07b, 0x4081fc0ee06f, 0x4081fc0ee05f, 0x4081fc0ee03f, 0x7f82040fe077, 0x4081fc0de05f, 0x4081fc0de03f, 0x7f82040fe06f, 0x4081fc0be03f, 0x7f82040fe05f, 0x7f82040fe03f, 0x3f81ec0ee06f, 0x3f81ec0ee05f, 0x3f81ec0ee03f, 0x7f81fc0f6077, 0x3f81ec0de05f, 0x3f81ec0de03f, 0x7f81fc0f606f, 0x3f81ec0be03f, 0x7f81fc0f605f, 0x7f81fc0f603f, 0x3f81dc0de05f, 0x3f81dc0de03f, 0x7f81fc0ee06f, 0x3f81dc0be03f, 0x7f81fc0ee05f, 0x7f81fc0ee03f, 0x3f81bc0be03f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01728Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01728Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01728Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 63 [64, 61, 59] (by decide))
  · exact (up h 63 [64, 61, 55] (by decide))
  · exact (up h 63 [64, 61, 47] (by decide))
  · exact (up h 63 [64, 61, 31] (by decide))
  · exact (up h 63 [64, 61, 127] (by decide))
  · exact (up h 63 [64, 59, 55] (by decide))
  · exact (up h 63 [64, 59, 47] (by decide))
  · exact (up h 63 [64, 59, 31] (by decide))
  · exact (up h 63 [64, 59, 127] (by decide))
  · exact (up h 63 [64, 55, 47] (by decide))
  · exact (up h 63 [64, 55, 31] (by decide))
  · exact (up h 63 [64, 55, 127] (by decide))
  · exact (up h 63 [64, 47, 31] (by decide))
  · exact (up h 63 [64, 47, 127] (by decide))
  · exact (up h 63 [64, 31, 127] (by decide))
  · exact (up h 63 [61, 59, 55] (by decide))
  · exact (up h 63 [61, 59, 47] (by decide))
  · exact (up h 63 [61, 59, 31] (by decide))
  · exact (up h 63 [61, 59, 127] (by decide))
  · exact (up h 63 [61, 55, 47] (by decide))
  · exact (up h 63 [61, 55, 31] (by decide))
  · exact (up h 63 [61, 55, 127] (by decide))
  · exact (up h 63 [61, 47, 31] (by decide))
  · exact (up h 63 [61, 47, 127] (by decide))
  · exact (up h 63 [61, 31, 127] (by decide))
  · exact (up h 63 [59, 55, 47] (by decide))
  · exact (up h 63 [59, 55, 31] (by decide))
  · exact (up h 63 [59, 55, 127] (by decide))
  · exact (up h 63 [59, 47, 31] (by decide))
  · exact (up h 63 [59, 47, 127] (by decide))
  · exact (up h 63 [59, 31, 127] (by decide))
  · exact (up h 63 [55, 47, 31] (by decide))
def R01760Words : List Nat := [0x7f81fc0de05f, 0x7f81fc0de03f, 0x7f81fc0be03f, 0x3f80fe07a03b01b80bc03e, 0x3f810007f03b01b80bc03e, 0x3f810007f03d01b80bc03e, 0x3f810007f03d01d80bc03e, 0x3f810007f03d01d80dc03e, 0x3f810007f03d01d80dc05e, 0x2000fe07a03b01b80bc03e, 0x4081fc0fa079, 0x4081fc0fa071, 0x4081fc0fa061, 0x4081fc0fa041, 0x4081fc0f2071, 0x4081fc0f2061, 0x4081fc0f2041, 0x4081fc0e2061, 0x4081fc0e2041, 0x4081fc0c2041, 0x8082040fe041, 0x4081f40f2071, 0x4081f40f2061, 0x4081f40f2041, 0x4081f40e2061, 0x4081f40e2041, 0x8082040fa071, 0x4081f40c2041, 0x8082040fa041, 0x4081e40e2061, 0x4081e40e2041, 0x4081e40c2041]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01760Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01760Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01760Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 63 [55, 47, 127] (by decide))
  · exact (up h 63 [55, 31, 127] (by decide))
  · exact (up h 63 [47, 31, 127] (by decide))
  · exact (low h 63 [61, 59, 55, 47, 31, 127] (by decide))
  · exact (low h 63 [64, 59, 55, 47, 31, 127] (by decide))
  · exact (low h 63 [64, 61, 55, 47, 31, 127] (by decide))
  · exact (low h 63 [64, 61, 59, 47, 31, 127] (by decide))
  · exact (low h 63 [64, 61, 59, 55, 31, 127] (by decide))
  · exact (low h 63 [64, 61, 59, 55, 47, 127] (by decide))
  · exact (low h 63 [64, 61, 59, 55, 47, 31] (by decide))
  · exact (up h 64 [63, 62, 60] (by decide))
  · exact (up h 64 [63, 62, 56] (by decide))
  · exact (up h 64 [63, 62, 48] (by decide))
  · exact (up h 64 [63, 62, 32] (by decide))
  · exact (up h 64 [63, 60, 56] (by decide))
  · exact (up h 64 [63, 60, 48] (by decide))
  · exact (up h 64 [63, 60, 32] (by decide))
  · exact (up h 64 [63, 56, 48] (by decide))
  · exact (up h 64 [63, 56, 32] (by decide))
  · exact (up h 64 [63, 48, 32] (by decide))
  · exact (up h 64 [63, 32, 128] (by decide))
  · exact (up h 64 [62, 60, 56] (by decide))
  · exact (up h 64 [62, 60, 48] (by decide))
  · exact (up h 64 [62, 60, 32] (by decide))
  · exact (up h 64 [62, 56, 48] (by decide))
  · exact (up h 64 [62, 56, 32] (by decide))
  · exact (up h 64 [62, 56, 128] (by decide))
  · exact (up h 64 [62, 48, 32] (by decide))
  · exact (up h 64 [62, 32, 128] (by decide))
  · exact (up h 64 [60, 56, 48] (by decide))
  · exact (up h 64 [60, 56, 32] (by decide))
  · exact (up h 64 [60, 48, 32] (by decide))
end TripleARoot
