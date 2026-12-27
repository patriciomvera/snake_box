import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R03072Words : List Nat := [0x7d836c1a609b, 0x3e81bc0dc06d832813405a, 0x7083741b60cd, 0x7e83841ba0db, 0x7083741b609d, 0x7e83741b60cd, 0x6e836c19a09d, 0x7e83741b609d, 0x7e83741b605d, 0x7083741aa0cd, 0x7e83841ba0d5, 0x7083741aa09d, 0x7e83841ba0cd, 0x70837419a09d, 0x7e83841ba09d, 0x7e83841ba05d, 0x70837413a05d, 0x7e83741aa0cd, 0x6e835419a09d, 0x7e83741aa09d, 0x7e837419a09d, 0x7e837419a05d, 0x6e833413a05d, 0x7e837413a05d, 0xee03f01ba0da06a033013805c, 0xee03f01c00dd06d035013805c, 0xee03801ba0da06a033013805c, 0xee03f01c00dd06d035019805c, 0x4381dd, 0x43c1dd, 0x4481dd, 0x4501dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03072Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03072Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03072Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 109 [105, 125, 77] (by decide))
  · exact (low h 109 [110, 111, 101, 125, 77, 45] (by decide))
  · exact (up h 110 [109, 112, 102] (by decide))
  · exact (up h 110 [109, 112, 126] (by decide))
  · exact (up h 110 [109, 112, 78] (by decide))
  · exact (up h 110 [109, 102, 126] (by decide))
  · exact (up h 110 [109, 102, 78] (by decide))
  · exact (up h 110 [109, 126, 78] (by decide))
  · exact (up h 110 [109, 126, 46] (by decide))
  · exact (up h 110 [112, 106, 102] (by decide))
  · exact (up h 110 [112, 106, 126] (by decide))
  · exact (up h 110 [112, 106, 78] (by decide))
  · exact (up h 110 [112, 102, 126] (by decide))
  · exact (up h 110 [112, 102, 78] (by decide))
  · exact (up h 110 [112, 126, 78] (by decide))
  · exact (up h 110 [112, 126, 46] (by decide))
  · exact (up h 110 [112, 78, 46] (by decide))
  · exact (up h 110 [106, 102, 126] (by decide))
  · exact (up h 110 [106, 102, 78] (by decide))
  · exact (up h 110 [106, 126, 78] (by decide))
  · exact (up h 110 [102, 126, 78] (by decide))
  · exact (up h 110 [102, 126, 46] (by decide))
  · exact (up h 110 [102, 78, 46] (by decide))
  · exact (up h 110 [126, 78, 46] (by decide))
  · exact (low h 110 [109, 106, 102, 126, 78, 46] (by decide))
  · exact (low h 110 [109, 112, 106, 126, 78, 46] (by decide))
  · exact (low h 110 [109, 112, 106, 102, 78, 46] (by decide))
  · exact (low h 110 [109, 112, 106, 102, 126, 46] (by decide))
  · exact (bitC h 45 1 0 (by decide))
  · exact (bitC h 45 1 1 (by decide))
  · exact (bitC h 45 1 2 (by decide))
  · exact (bitC h 45 1 3 (by decide))
def R03104Words : List Nat := [0x4541dd, 0x4601dd, 0x70837c1b60cf, 0x7f83841be0db, 0x70837c1b609f, 0x70837c1b605f, 0x70837c1ae0cf, 0x7f83841be0d7, 0x70837c1ae09f, 0x70837c1ae05f, 0x7f83841be0cf, 0x70837c19e05f, 0x7f83841be09f, 0x7f83841be05f, 0x70837c13e05f, 0x7f837c1b60cf, 0x6f836c19e05f, 0x7f837c1b609f, 0x7f837c1b605f, 0x7f837c1ae0cf, 0x7f837c1ae09f, 0x7f837c1ae05f, 0x7f837c19e05f, 0x7f837c13e05f, 0xef03f81be0da06b033813c05e, 0xef03f81c00df06b033813c05e, 0xef03f81c00df06d033813c05e, 0xef03f81c00df06d035813c05e, 0xef03801be0da06b033813c05e, 0xef03f81c00df06d035819c05e, 0x4341df, 0x4401df]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03104Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03104Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03104Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 45 1 4 (by decide))
  · exact (bitC h 45 1 5 (by decide))
  · exact (up h 111 [112, 109, 103] (by decide))
  · exact (up h 111 [112, 109, 127] (by decide))
  · exact (up h 111 [112, 109, 79] (by decide))
  · exact (up h 111 [112, 109, 47] (by decide))
  · exact (up h 111 [112, 107, 103] (by decide))
  · exact (up h 111 [112, 107, 127] (by decide))
  · exact (up h 111 [112, 107, 79] (by decide))
  · exact (up h 111 [112, 107, 47] (by decide))
  · exact (up h 111 [112, 103, 127] (by decide))
  · exact (up h 111 [112, 103, 47] (by decide))
  · exact (up h 111 [112, 127, 79] (by decide))
  · exact (up h 111 [112, 127, 47] (by decide))
  · exact (up h 111 [112, 79, 47] (by decide))
  · exact (up h 111 [109, 103, 127] (by decide))
  · exact (up h 111 [109, 103, 47] (by decide))
  · exact (up h 111 [109, 127, 79] (by decide))
  · exact (up h 111 [109, 127, 47] (by decide))
  · exact (up h 111 [107, 103, 127] (by decide))
  · exact (up h 111 [107, 127, 79] (by decide))
  · exact (up h 111 [107, 127, 47] (by decide))
  · exact (up h 111 [103, 127, 47] (by decide))
  · exact (up h 111 [127, 79, 47] (by decide))
  · exact (low h 111 [109, 107, 103, 127, 79, 47] (by decide))
  · exact (low h 111 [112, 107, 103, 127, 79, 47] (by decide))
  · exact (low h 111 [112, 109, 103, 127, 79, 47] (by decide))
  · exact (low h 111 [112, 109, 107, 127, 79, 47] (by decide))
  · exact (low h 111 [112, 109, 107, 103, 79, 47] (by decide))
  · exact (low h 111 [112, 109, 107, 103, 127, 47] (by decide))
  · exact (bitC h 46 1 0 (by decide))
  · exact (bitC h 46 1 1 (by decide))
def R03136Words : List Nat := [0x4481df, 0x4501df, 0x4541df, 0x45a22b, 0x4601df, 0x70837c1ba0d9, 0x70837c1ba0d1, 0x8083841be0dd, 0x70837c1ba0a1, 0x70837c1ba061, 0x70837c1b20d1, 0x8083841be0d9, 0x70837c1b20a1, 0x70837c1b2061, 0x8083841be0d1, 0x70837c1a20a1, 0x70837c1a2061, 0x8083841be0a1, 0x8083841be061, 0x70837c142061, 0x7083741b20d1, 0x8083841ba0d9, 0x7083741b20a1, 0x7083741b2061, 0x8083841ba0d1, 0x7083741a20a1, 0x7083741a2061, 0x8083841ba0a1, 0x8083841ba061, 0x708374142061, 0x8083841b20d1, 0x7083641a20a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03136Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03136Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03136Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 46 1 2 (by decide))
  · exact (bitC h 46 1 3 (by decide))
  · exact (bitC h 46 1 4 (by decide))
  · exact (conC h 10 (by decide))
  · exact (bitC h 46 1 5 (by decide))
  · exact (up h 112 [111, 110, 108] (by decide))
  · exact (up h 112 [111, 110, 104] (by decide))
  · exact (up h 112 [111, 110, 128] (by decide))
  · exact (up h 112 [111, 110, 80] (by decide))
  · exact (up h 112 [111, 110, 48] (by decide))
  · exact (up h 112 [111, 108, 104] (by decide))
  · exact (up h 112 [111, 108, 128] (by decide))
  · exact (up h 112 [111, 108, 80] (by decide))
  · exact (up h 112 [111, 108, 48] (by decide))
  · exact (up h 112 [111, 104, 128] (by decide))
  · exact (up h 112 [111, 104, 80] (by decide))
  · exact (up h 112 [111, 104, 48] (by decide))
  · exact (up h 112 [111, 128, 80] (by decide))
  · exact (up h 112 [111, 128, 48] (by decide))
  · exact (up h 112 [111, 80, 48] (by decide))
  · exact (up h 112 [110, 108, 104] (by decide))
  · exact (up h 112 [110, 108, 128] (by decide))
  · exact (up h 112 [110, 108, 80] (by decide))
  · exact (up h 112 [110, 108, 48] (by decide))
  · exact (up h 112 [110, 104, 128] (by decide))
  · exact (up h 112 [110, 104, 80] (by decide))
  · exact (up h 112 [110, 104, 48] (by decide))
  · exact (up h 112 [110, 128, 80] (by decide))
  · exact (up h 112 [110, 128, 48] (by decide))
  · exact (up h 112 [110, 80, 48] (by decide))
  · exact (up h 112 [108, 104, 128] (by decide))
  · exact (up h 112 [108, 104, 80] (by decide))
def R03168Words : List Nat := [0x7083641a2061, 0x8083841b20a1, 0x8083841b2061, 0x708364142061, 0x8083841a20a1, 0x8083841a2061, 0x708344142061, 0x808384142061, 0x4001c20dc06c0340140060, 0x4001c20de06c0340140060, 0x4001c20de06e0340140060, 0x4001c20de06e0360140060, 0x3841bc0dc06c0340140060, 0x4001c20de06e03601a0060, 0x4001c20de06e03601a00a0, 0x7383941c6063, 0x7583941c6063, 0x72838c146063, 0x75839c1c6063, 0x73838c146063, 0x75838c146063, 0x7683a41ca0e3, 0x7a83a41ca0e3, 0x7483941c60c5, 0x7483941c60a5, 0x7a83b41ca0e3, 0x7683941c60c5, 0x7683941c60a5, 0x7a83941c60c5, 0x7a83941c60a5, 0x72838c18a0a5, 0x3d01d80e80728310148064]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03168Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03168Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03168Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 112 [108, 104, 48] (by decide))
  · exact (up h 112 [108, 128, 80] (by decide))
  · exact (up h 112 [108, 128, 48] (by decide))
  · exact (up h 112 [108, 80, 48] (by decide))
  · exact (up h 112 [104, 128, 80] (by decide))
  · exact (up h 112 [104, 128, 48] (by decide))
  · exact (up h 112 [104, 80, 48] (by decide))
  · exact (up h 112 [128, 80, 48] (by decide))
  · exact (low h 112 [110, 108, 104, 128, 80, 48] (by decide))
  · exact (low h 112 [111, 108, 104, 128, 80, 48] (by decide))
  · exact (low h 112 [111, 110, 104, 128, 80, 48] (by decide))
  · exact (low h 112 [111, 110, 108, 128, 80, 48] (by decide))
  · exact (low h 112 [111, 110, 108, 104, 80, 48] (by decide))
  · exact (low h 112 [111, 110, 108, 104, 128, 48] (by decide))
  · exact (low h 112 [111, 110, 108, 104, 128, 80] (by decide))
  · exact (up h 113 [114, 115, 49] (by decide))
  · exact (up h 113 [114, 117, 49] (by decide))
  · exact (up h 113 [114, 81, 49] (by decide))
  · exact (up h 113 [115, 117, 49] (by decide))
  · exact (up h 113 [115, 81, 49] (by decide))
  · exact (up h 113 [117, 81, 49] (by decide))
  · exact (up h 114 [113, 116, 118] (by decide))
  · exact (up h 114 [113, 116, 122] (by decide))
  · exact (up h 114 [113, 116, 98] (by decide))
  · exact (up h 114 [113, 116, 82] (by decide))
  · exact (up h 114 [113, 118, 122] (by decide))
  · exact (up h 114 [113, 118, 98] (by decide))
  · exact (up h 114 [113, 118, 82] (by decide))
  · exact (up h 114 [113, 122, 98] (by decide))
  · exact (up h 114 [113, 122, 82] (by decide))
  · exact (up h 114 [113, 98, 82] (by decide))
  · exact (low h 114 [116, 118, 122, 98, 82, 50] (by decide))
def R03200Words : List Nat := [0x7783a41ce0e3, 0x7b83a41ce0e3, 0x74839c1c60c7, 0x74839c1c60a7, 0x7b83bc1ce0e3, 0x77839c1c60c7, 0x77839c1c60a7, 0x7b839c1c60c7, 0x7b839c1c60a7, 0x73838c18e0a7, 0x3d81dc0e8073831814c066, 0x7c83c41d20e7, 0x7883a41ce0c9, 0x7883a41ce0a9, 0x7c83a41ce0c9, 0x7c83a41ce0a9, 0x7c83a41ce069, 0x74839c1920a9, 0x7c83c41d20e5, 0x7883a41ca0c9, 0x7883a41ca0a9, 0x7c83a41ca0c9, 0x7c83a41ca0a9, 0x7c83a41ca069, 0x7483941920a9, 0x7c83c41d20c9, 0x7c83c41d20a9, 0x7c83c41d2069, 0x7883a41920a9, 0x7883a4192069, 0x7883a4152069, 0x7c83a41920a9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03200Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03200Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03200Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 115 [116, 113, 119] (by decide))
  · exact (up h 115 [116, 113, 123] (by decide))
  · exact (up h 115 [116, 113, 99] (by decide))
  · exact (up h 115 [116, 113, 83] (by decide))
  · exact (up h 115 [113, 119, 123] (by decide))
  · exact (up h 115 [113, 119, 99] (by decide))
  · exact (up h 115 [113, 119, 83] (by decide))
  · exact (up h 115 [113, 123, 99] (by decide))
  · exact (up h 115 [113, 123, 83] (by decide))
  · exact (up h 115 [113, 99, 83] (by decide))
  · exact (low h 115 [116, 119, 123, 99, 83, 51] (by decide))
  · exact (up h 116 [115, 120, 124] (by decide))
  · exact (up h 116 [115, 120, 100] (by decide))
  · exact (up h 116 [115, 120, 84] (by decide))
  · exact (up h 116 [115, 124, 100] (by decide))
  · exact (up h 116 [115, 124, 84] (by decide))
  · exact (up h 116 [115, 124, 52] (by decide))
  · exact (up h 116 [115, 100, 84] (by decide))
  · exact (up h 116 [114, 120, 124] (by decide))
  · exact (up h 116 [114, 120, 100] (by decide))
  · exact (up h 116 [114, 120, 84] (by decide))
  · exact (up h 116 [114, 124, 100] (by decide))
  · exact (up h 116 [114, 124, 84] (by decide))
  · exact (up h 116 [114, 124, 52] (by decide))
  · exact (up h 116 [114, 100, 84] (by decide))
  · exact (up h 116 [120, 124, 100] (by decide))
  · exact (up h 116 [120, 124, 84] (by decide))
  · exact (up h 116 [120, 124, 52] (by decide))
  · exact (up h 116 [120, 100, 84] (by decide))
  · exact (up h 116 [120, 100, 52] (by decide))
  · exact (up h 116 [120, 84, 52] (by decide))
  · exact (up h 116 [124, 100, 84] (by decide))
def R03232Words : List Nat := [0x7c83a4192069, 0x7c83a4152069, 0xf403e01d20e60720320150068, 0xf403c01d20e60720320150068, 0xf403e01e00e90730390150068, 0xf403e01e00e90730390190068, 0x4381e9, 0x4401e9, 0x4441e9, 0x44c1e9, 0x4581e9, 0x4601e9, 0x7783b41d60e3, 0x7d83b41d60e3, 0x7683ac1c60cb, 0x7683ac1c60ab, 0x7d83bc1d60e3, 0x7783ac1c60cb, 0x7783ac1c60ab, 0x7d83ac1c60cb, 0x7d83ac1c60ab, 0x75838c1960ab, 0x3e81dc0ec075832815406a, 0x7e83c41da0eb, 0x7883b41d60cd, 0x7883b41d60ad, 0x7e83b41d60cd, 0x7e83b41d60ad, 0x7e83b41d606d, 0x7683ac19a0ad, 0x7683ac15a06d, 0x7e83c41da0e5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03232Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03232Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03232Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 116 [124, 100, 52] (by decide))
  · exact (up h 116 [124, 84, 52] (by decide))
  · exact (low h 116 [115, 114, 124, 100, 84, 52] (by decide))
  · exact (low h 116 [115, 114, 120, 100, 84, 52] (by decide))
  · exact (low h 116 [115, 114, 120, 124, 84, 52] (by decide))
  · exact (low h 116 [115, 114, 120, 124, 100, 52] (by decide))
  · exact (bitC h 51 1 0 (by decide))
  · exact (bitC h 51 1 1 (by decide))
  · exact (bitC h 51 1 2 (by decide))
  · exact (bitC h 51 1 3 (by decide))
  · exact (bitC h 51 1 4 (by decide))
  · exact (bitC h 51 1 5 (by decide))
  · exact (up h 117 [118, 119, 113] (by decide))
  · exact (up h 117 [118, 113, 125] (by decide))
  · exact (up h 117 [118, 113, 101] (by decide))
  · exact (up h 117 [118, 113, 85] (by decide))
  · exact (up h 117 [119, 113, 125] (by decide))
  · exact (up h 117 [119, 113, 101] (by decide))
  · exact (up h 117 [119, 113, 85] (by decide))
  · exact (up h 117 [113, 125, 101] (by decide))
  · exact (up h 117 [113, 125, 85] (by decide))
  · exact (up h 117 [113, 101, 85] (by decide))
  · exact (low h 117 [118, 119, 125, 101, 85, 53] (by decide))
  · exact (up h 118 [117, 120, 126] (by decide))
  · exact (up h 118 [117, 120, 102] (by decide))
  · exact (up h 118 [117, 120, 86] (by decide))
  · exact (up h 118 [117, 126, 102] (by decide))
  · exact (up h 118 [117, 126, 86] (by decide))
  · exact (up h 118 [117, 126, 54] (by decide))
  · exact (up h 118 [117, 102, 86] (by decide))
  · exact (up h 118 [117, 86, 54] (by decide))
  · exact (up h 118 [120, 114, 126] (by decide))
def R03264Words : List Nat := [0x7883b41ca0cd, 0x7883b41ca0ad, 0x7e83c41da0cd, 0x7e83c41da0ad, 0x7e83c41da06d, 0x7883b419a0ad, 0x7883b419a06d, 0x7883b415a06d, 0x7e83b41ca0cd, 0x7e83b41ca0ad, 0x7e83b41ca06d, 0x76839419a0ad, 0x76839415a06d, 0x7e83b419a0ad, 0x7e83b419a06d, 0x7e83b415a06d, 0x76833415a06d, 0xf603f01e00ed072033015806c, 0xf603f01da0ea072033015806c, 0xf603c01da0ea072033015806c, 0xf603f01e00ed075039015806c, 0xf603f01e00ed075039019806c, 0x4381ed, 0x43c1ed, 0x4481ed, 0x44c1ed, 0x4581ed, 0x4601ed, 0x7f83c41de0eb, 0x7883bc1d60cf, 0x7883bc1d60af, 0x7883bc1d606f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03264Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03264Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03264Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 118 [120, 114, 102] (by decide))
  · exact (up h 118 [120, 114, 86] (by decide))
  · exact (up h 118 [120, 126, 102] (by decide))
  · exact (up h 118 [120, 126, 86] (by decide))
  · exact (up h 118 [120, 126, 54] (by decide))
  · exact (up h 118 [120, 102, 86] (by decide))
  · exact (up h 118 [120, 102, 54] (by decide))
  · exact (up h 118 [120, 86, 54] (by decide))
  · exact (up h 118 [114, 126, 102] (by decide))
  · exact (up h 118 [114, 126, 86] (by decide))
  · exact (up h 118 [114, 126, 54] (by decide))
  · exact (up h 118 [114, 102, 86] (by decide))
  · exact (up h 118 [114, 86, 54] (by decide))
  · exact (up h 118 [126, 102, 86] (by decide))
  · exact (up h 118 [126, 102, 54] (by decide))
  · exact (up h 118 [126, 86, 54] (by decide))
  · exact (up h 118 [102, 86, 54] (by decide))
  · exact (low h 118 [120, 114, 126, 102, 86, 54] (by decide))
  · exact (low h 118 [117, 114, 126, 102, 86, 54] (by decide))
  · exact (low h 118 [117, 120, 114, 102, 86, 54] (by decide))
  · exact (low h 118 [117, 120, 114, 126, 86, 54] (by decide))
  · exact (low h 118 [117, 120, 114, 126, 102, 54] (by decide))
  · exact (bitC h 53 1 0 (by decide))
  · exact (bitC h 53 1 1 (by decide))
  · exact (bitC h 53 1 2 (by decide))
  · exact (bitC h 53 1 3 (by decide))
  · exact (bitC h 53 1 4 (by decide))
  · exact (bitC h 53 1 5 (by decide))
  · exact (up h 119 [120, 117, 127] (by decide))
  · exact (up h 119 [120, 117, 103] (by decide))
  · exact (up h 119 [120, 117, 87] (by decide))
  · exact (up h 119 [120, 117, 55] (by decide))
def R03296Words : List Nat := [0x7f83c41de0e7, 0x7883bc1ce0cf, 0x7883bc1ce0af, 0x7883bc1ce06f, 0x7f83c41de0cf, 0x7f83c41de0af, 0x7f83c41de06f, 0x7883bc19e06f, 0x7883bc15e06f, 0x7f83bc1d60cf, 0x7f83bc1d60af, 0x7f83bc1d606f, 0x7783ac19e06f, 0x7f83bc1ce0cf, 0x7f83bc1ce0af, 0x7f83bc1ce06f, 0x7f83bc19e06f, 0x7f83bc15e06f, 0xf703f81de0ea073033815c06e, 0xf703f81e00ef073033815c06e, 0xf703f81e00ef075033815c06e, 0xf703c01de0ea073033815c06e, 0xf703f81e00ef075039819c06e, 0x4341ef, 0x4401ef, 0x4481ef, 0x44c1ef, 0x452227, 0x4581ef, 0x4601ef, 0x7883bc1da0e9, 0x8083c41de0ed]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03296Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03296Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03296Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 119 [120, 115, 127] (by decide))
  · exact (up h 119 [120, 115, 103] (by decide))
  · exact (up h 119 [120, 115, 87] (by decide))
  · exact (up h 119 [120, 115, 55] (by decide))
  · exact (up h 119 [120, 127, 103] (by decide))
  · exact (up h 119 [120, 127, 87] (by decide))
  · exact (up h 119 [120, 127, 55] (by decide))
  · exact (up h 119 [120, 103, 55] (by decide))
  · exact (up h 119 [120, 87, 55] (by decide))
  · exact (up h 119 [117, 127, 103] (by decide))
  · exact (up h 119 [117, 127, 87] (by decide))
  · exact (up h 119 [117, 127, 55] (by decide))
  · exact (up h 119 [117, 103, 55] (by decide))
  · exact (up h 119 [115, 127, 103] (by decide))
  · exact (up h 119 [115, 127, 87] (by decide))
  · exact (up h 119 [115, 127, 55] (by decide))
  · exact (up h 119 [127, 103, 55] (by decide))
  · exact (up h 119 [127, 87, 55] (by decide))
  · exact (low h 119 [117, 115, 127, 103, 87, 55] (by decide))
  · exact (low h 119 [120, 115, 127, 103, 87, 55] (by decide))
  · exact (low h 119 [120, 117, 127, 103, 87, 55] (by decide))
  · exact (low h 119 [120, 117, 115, 103, 87, 55] (by decide))
  · exact (low h 119 [120, 117, 115, 127, 103, 55] (by decide))
  · exact (bitC h 54 1 0 (by decide))
  · exact (bitC h 54 1 1 (by decide))
  · exact (bitC h 54 1 2 (by decide))
  · exact (bitC h 54 1 3 (by decide))
  · exact (conC h 9 (by decide))
  · exact (bitC h 54 1 4 (by decide))
  · exact (bitC h 54 1 5 (by decide))
  · exact (up h 120 [119, 118, 116] (by decide))
  · exact (up h 120 [119, 118, 128] (by decide))
end TripleARoot
