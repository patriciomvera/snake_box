import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R03328Words : List Nat := [0x7883bc1da0d1, 0x7883bc1da0b1, 0x7883bc1da071, 0x8083c41de0e9, 0x7883bc1d20d1, 0x7883bc1d20b1, 0x7883bc1d2071, 0x8083c41de0d1, 0x8083c41de0b1, 0x8083c41de071, 0x7883bc1a20b1, 0x7883bc1a2071, 0x7883bc162071, 0x8083c41da0e9, 0x7883b41d20d1, 0x7883b41d20b1, 0x7883b41d2071, 0x8083c41da0d1, 0x8083c41da0b1, 0x8083c41da071, 0x7883b41a20b1, 0x7883b41a2071, 0x7883b4162071, 0x8083c41d20d1, 0x8083c41d20b1, 0x8083c41d2071, 0x7883a41a20b1, 0x7883a41a2071, 0x7883a4162071, 0x8083c41a20b1, 0x8083c41a2071, 0x8083c4162071]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03328Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03328Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03328Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 120 [119, 118, 104] (by decide))
  · exact (up h 120 [119, 118, 88] (by decide))
  · exact (up h 120 [119, 118, 56] (by decide))
  · exact (up h 120 [119, 116, 128] (by decide))
  · exact (up h 120 [119, 116, 104] (by decide))
  · exact (up h 120 [119, 116, 88] (by decide))
  · exact (up h 120 [119, 116, 56] (by decide))
  · exact (up h 120 [119, 128, 104] (by decide))
  · exact (up h 120 [119, 128, 88] (by decide))
  · exact (up h 120 [119, 128, 56] (by decide))
  · exact (up h 120 [119, 104, 88] (by decide))
  · exact (up h 120 [119, 104, 56] (by decide))
  · exact (up h 120 [119, 88, 56] (by decide))
  · exact (up h 120 [118, 116, 128] (by decide))
  · exact (up h 120 [118, 116, 104] (by decide))
  · exact (up h 120 [118, 116, 88] (by decide))
  · exact (up h 120 [118, 116, 56] (by decide))
  · exact (up h 120 [118, 128, 104] (by decide))
  · exact (up h 120 [118, 128, 88] (by decide))
  · exact (up h 120 [118, 128, 56] (by decide))
  · exact (up h 120 [118, 104, 88] (by decide))
  · exact (up h 120 [118, 104, 56] (by decide))
  · exact (up h 120 [118, 88, 56] (by decide))
  · exact (up h 120 [116, 128, 104] (by decide))
  · exact (up h 120 [116, 128, 88] (by decide))
  · exact (up h 120 [116, 128, 56] (by decide))
  · exact (up h 120 [116, 104, 88] (by decide))
  · exact (up h 120 [116, 104, 56] (by decide))
  · exact (up h 120 [116, 88, 56] (by decide))
  · exact (up h 120 [128, 104, 88] (by decide))
  · exact (up h 120 [128, 104, 56] (by decide))
  · exact (up h 120 [128, 88, 56] (by decide))
def R03360Words : List Nat := [0x788344162071, 0x4001e20ec0740340160070, 0x4001e20ee0740340160070, 0x4001e20ee0760340160070, 0x3c41dc0ec0740340160070, 0x4001e20ee07603a0160070, 0x4001e20ee07603a01a0070, 0x4001e20ee07603a01a00b0, 0x7e83e41ea0e5, 0x7e83e41ea0d5, 0x7e83e41ea0b5, 0x7e83e41ea075, 0x7c83d41ca0d5, 0x7c83d41ca0b5, 0x7c83d41aa0b5, 0x7c83d416a075, 0x7e83d41ca0d5, 0x7e83d41ca0b5, 0x7e83d41aa0b5, 0x7e83d41aa075, 0x7e83d416a075, 0x7a83941aa0b5, 0x7a835416a075, 0xfa03f01ea0f20720350168074, 0xfa03e01ea0f20720350168074, 0xfa03f01f00f50790350168074, 0xfa03f01f00f50790390168074, 0xfa03f01f00f507903901a8074, 0x4381f5, 0x43c1f5, 0x4441f5, 0x4501f5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03360Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03360Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03360Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 120 [104, 88, 56] (by decide))
  · exact (low h 120 [118, 116, 128, 104, 88, 56] (by decide))
  · exact (low h 120 [119, 116, 128, 104, 88, 56] (by decide))
  · exact (low h 120 [119, 118, 128, 104, 88, 56] (by decide))
  · exact (low h 120 [119, 118, 116, 104, 88, 56] (by decide))
  · exact (low h 120 [119, 118, 116, 128, 88, 56] (by decide))
  · exact (low h 120 [119, 118, 116, 128, 104, 56] (by decide))
  · exact (low h 120 [119, 118, 116, 128, 104, 88] (by decide))
  · exact (up h 122 [124, 126, 114] (by decide))
  · exact (up h 122 [124, 126, 106] (by decide))
  · exact (up h 122 [124, 126, 90] (by decide))
  · exact (up h 122 [124, 126, 58] (by decide))
  · exact (up h 122 [124, 114, 106] (by decide))
  · exact (up h 122 [124, 114, 90] (by decide))
  · exact (up h 122 [124, 106, 90] (by decide))
  · exact (up h 122 [124, 90, 58] (by decide))
  · exact (up h 122 [126, 114, 106] (by decide))
  · exact (up h 122 [126, 114, 90] (by decide))
  · exact (up h 122 [126, 106, 90] (by decide))
  · exact (up h 122 [126, 106, 58] (by decide))
  · exact (up h 122 [126, 90, 58] (by decide))
  · exact (up h 122 [114, 106, 90] (by decide))
  · exact (up h 122 [106, 90, 58] (by decide))
  · exact (low h 122 [121, 126, 114, 106, 90, 58] (by decide))
  · exact (low h 122 [121, 124, 114, 106, 90, 58] (by decide))
  · exact (low h 122 [121, 124, 126, 106, 90, 58] (by decide))
  · exact (low h 122 [121, 124, 126, 114, 90, 58] (by decide))
  · exact (low h 122 [121, 124, 126, 114, 106, 58] (by decide))
  · exact (bitC h 57 1 0 (by decide))
  · exact (bitC h 57 1 1 (by decide))
  · exact (bitC h 57 1 2 (by decide))
  · exact (bitC h 57 1 3 (by decide))
def R03392Words : List Nat := [0x4581f5, 0x4601f5, 0x7f83e41ee0e7, 0x7f83e41ee0d7, 0x7f83e41ee0b7, 0x7f83e41ee077, 0x7c83dc1ce0d7, 0x7c83dc1ce0b7, 0x7c83dc1ae0b7, 0x7c83dc16e077, 0x7f83dc1ce0d7, 0x7f83dc1ce0b7, 0x7f83dc1ce077, 0x7f83dc1ae0b7, 0x7f83dc16e077, 0x7b839c1ae0b7, 0xfb03f81ee0f2073035816c076, 0xfb03e01ee0f2073035816c076, 0xfb03f81f00f707903981ac076, 0x4341f7, 0x4401f7, 0x4441f7, 0x44a223, 0x4501f7, 0x4581f7, 0x4601f7, 0x8083e41ee0f5, 0x7c83dc1ea0e9, 0x7c83dc1ea0d9, 0x7c83dc1ea0b9, 0x7c83dc1ea079, 0x8083e41ee0e9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03392Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03392Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03392Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 57 1 4 (by decide))
  · exact (bitC h 57 1 5 (by decide))
  · exact (up h 123 [124, 127, 115] (by decide))
  · exact (up h 123 [124, 127, 107] (by decide))
  · exact (up h 123 [124, 127, 91] (by decide))
  · exact (up h 123 [124, 127, 59] (by decide))
  · exact (up h 123 [124, 115, 107] (by decide))
  · exact (up h 123 [124, 115, 91] (by decide))
  · exact (up h 123 [124, 107, 91] (by decide))
  · exact (up h 123 [124, 91, 59] (by decide))
  · exact (up h 123 [127, 115, 107] (by decide))
  · exact (up h 123 [127, 115, 91] (by decide))
  · exact (up h 123 [127, 115, 59] (by decide))
  · exact (up h 123 [127, 107, 91] (by decide))
  · exact (up h 123 [127, 91, 59] (by decide))
  · exact (up h 123 [115, 107, 91] (by decide))
  · exact (low h 123 [121, 127, 115, 107, 91, 59] (by decide))
  · exact (low h 123 [124, 121, 115, 107, 91, 59] (by decide))
  · exact (low h 123 [124, 121, 127, 115, 107, 59] (by decide))
  · exact (bitC h 58 1 0 (by decide))
  · exact (bitC h 58 1 1 (by decide))
  · exact (bitC h 58 1 2 (by decide))
  · exact (conC h 8 (by decide))
  · exact (bitC h 58 1 3 (by decide))
  · exact (bitC h 58 1 4 (by decide))
  · exact (bitC h 58 1 5 (by decide))
  · exact (up h 124 [123, 122, 128] (by decide))
  · exact (up h 124 [123, 122, 116] (by decide))
  · exact (up h 124 [123, 122, 108] (by decide))
  · exact (up h 124 [123, 122, 92] (by decide))
  · exact (up h 124 [123, 122, 60] (by decide))
  · exact (up h 124 [123, 128, 116] (by decide))
def R03424Words : List Nat := [0x8083e41ee0d9, 0x8083e41ee0b9, 0x8083e41ee079, 0x7c83dc1d20d9, 0x7c83dc1d20b9, 0x7c83dc1d2079, 0x7c83dc1b20b9, 0x7c83dc1b2079, 0x7c83dc172079, 0x8083e41ea0e9, 0x8083e41ea0d9, 0x8083e41ea0b9, 0x8083e41ea079, 0x7c83d41d20d9, 0x7c83d41d20b9, 0x7c83d41d2079, 0x7c83d41b20b9, 0x7c83d41b2079, 0x7c83d4172079, 0x8083e41d20d9, 0x8083e41d20b9, 0x8083e41d2079, 0x8083e41b20b9, 0x8083e41b2079, 0x8083e4172079, 0x7c83a41b20b9, 0x7c83a41b2079, 0x7c83a4172079, 0x7c8364172079, 0x4001f20f40740360170078, 0x4001f20f60740360170078, 0x3e41ec0f40740360170078]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03424Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03424Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03424Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 124 [123, 128, 108] (by decide))
  · exact (up h 124 [123, 128, 92] (by decide))
  · exact (up h 124 [123, 128, 60] (by decide))
  · exact (up h 124 [123, 116, 108] (by decide))
  · exact (up h 124 [123, 116, 92] (by decide))
  · exact (up h 124 [123, 116, 60] (by decide))
  · exact (up h 124 [123, 108, 92] (by decide))
  · exact (up h 124 [123, 108, 60] (by decide))
  · exact (up h 124 [123, 92, 60] (by decide))
  · exact (up h 124 [122, 128, 116] (by decide))
  · exact (up h 124 [122, 128, 108] (by decide))
  · exact (up h 124 [122, 128, 92] (by decide))
  · exact (up h 124 [122, 128, 60] (by decide))
  · exact (up h 124 [122, 116, 108] (by decide))
  · exact (up h 124 [122, 116, 92] (by decide))
  · exact (up h 124 [122, 116, 60] (by decide))
  · exact (up h 124 [122, 108, 92] (by decide))
  · exact (up h 124 [122, 108, 60] (by decide))
  · exact (up h 124 [122, 92, 60] (by decide))
  · exact (up h 124 [128, 116, 108] (by decide))
  · exact (up h 124 [128, 116, 92] (by decide))
  · exact (up h 124 [128, 116, 60] (by decide))
  · exact (up h 124 [128, 108, 92] (by decide))
  · exact (up h 124 [128, 108, 60] (by decide))
  · exact (up h 124 [128, 92, 60] (by decide))
  · exact (up h 124 [116, 108, 92] (by decide))
  · exact (up h 124 [116, 108, 60] (by decide))
  · exact (up h 124 [116, 92, 60] (by decide))
  · exact (up h 124 [108, 92, 60] (by decide))
  · exact (low h 124 [122, 128, 116, 108, 92, 60] (by decide))
  · exact (low h 124 [123, 128, 116, 108, 92, 60] (by decide))
  · exact (low h 124 [123, 122, 116, 108, 92, 60] (by decide))
def R03456Words : List Nat := [0x4001f20f607a0360170078, 0x4001f20f607a03a0170078, 0x4001f20f607a03a01b0078, 0x4001f20f607a03a01b00b8, 0x7f83f41f60eb, 0x7f83f41f60db, 0x7f83f41f60bb, 0x7f83f41f607b, 0x7e83ec1d60db, 0x7e83ec1d60bb, 0x7e83ec1d607b, 0x7e83ec1b60bb, 0x7e83ec17607b, 0x7f83ec1d60db, 0x7f83ec1d60bb, 0x7f83ec1d607b, 0x7f83ec1b60bb, 0x7f83ec17607b, 0x7d83ac1b60bb, 0x7d83ac17607b, 0xfd03f81f60f2075036817407a, 0xfd03f01f60f2075036817407a, 0xfd03f81f80fb079036817407a, 0xfd03f81f80fb07903a81b407a, 0x4341fb, 0x43a21b, 0x43c1fb, 0x44221f, 0x4481fb, 0x4501fb, 0x4581fb, 0x4601fb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03456Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03456Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03456Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 124 [123, 122, 128, 108, 92, 60] (by decide))
  · exact (low h 124 [123, 122, 128, 116, 92, 60] (by decide))
  · exact (low h 124 [123, 122, 128, 116, 108, 60] (by decide))
  · exact (low h 124 [123, 122, 128, 116, 108, 92] (by decide))
  · exact (up h 125 [126, 127, 117] (by decide))
  · exact (up h 125 [126, 127, 109] (by decide))
  · exact (up h 125 [126, 127, 93] (by decide))
  · exact (up h 125 [126, 127, 61] (by decide))
  · exact (up h 125 [126, 117, 109] (by decide))
  · exact (up h 125 [126, 117, 93] (by decide))
  · exact (up h 125 [126, 117, 61] (by decide))
  · exact (up h 125 [126, 109, 93] (by decide))
  · exact (up h 125 [126, 93, 61] (by decide))
  · exact (up h 125 [127, 117, 109] (by decide))
  · exact (up h 125 [127, 117, 93] (by decide))
  · exact (up h 125 [127, 117, 61] (by decide))
  · exact (up h 125 [127, 109, 93] (by decide))
  · exact (up h 125 [127, 93, 61] (by decide))
  · exact (up h 125 [117, 109, 93] (by decide))
  · exact (up h 125 [117, 93, 61] (by decide))
  · exact (low h 125 [127, 121, 117, 109, 93, 61] (by decide))
  · exact (low h 125 [126, 121, 117, 109, 93, 61] (by decide))
  · exact (low h 125 [126, 127, 121, 109, 93, 61] (by decide))
  · exact (low h 125 [126, 127, 121, 117, 109, 61] (by decide))
  · exact (bitC h 60 1 0 (by decide))
  · exact (conC h 6 (by decide))
  · exact (bitC h 60 1 1 (by decide))
  · exact (conC h 7 (by decide))
  · exact (bitC h 60 1 2 (by decide))
  · exact (bitC h 60 1 3 (by decide))
  · exact (bitC h 60 1 4 (by decide))
  · exact (bitC h 60 1 5 (by decide))
def R03488Words : List Nat := [0x8083f41f60f5, 0x8083f41f60ed, 0x8083f41f60dd, 0x8083f41f60bd, 0x8083f41f607d, 0x7e83ec1ea0ed, 0x7e83ec1ea0dd, 0x7e83ec1ea0bd, 0x7e83ec1ea07d, 0x7e83ec1da0dd, 0x7e83ec1da0bd, 0x7e83ec1da07d, 0x7e83ec1ba0bd, 0x7e83ec1ba07d, 0x7e83ec17a07d, 0x8083f41ea0ed, 0x8083f41ea0dd, 0x8083f41ea0bd, 0x8083f41ea07d, 0x8083f41da0dd, 0x8083f41da0bd, 0x8083f41da07d, 0x8083f41ba0bd, 0x8083f41ba07d, 0x8083f417a07d, 0x7e83d41da0dd, 0x7e83d41da0bd, 0x7e83d41da07d, 0x7e83d41ba0bd, 0x7e83d41ba07d, 0x7e83d417a07d, 0x7e83b41ba0bd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03488Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03488Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03488Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 126 [125, 128, 122] (by decide))
  · exact (up h 126 [125, 128, 118] (by decide))
  · exact (up h 126 [125, 128, 110] (by decide))
  · exact (up h 126 [125, 128, 94] (by decide))
  · exact (up h 126 [125, 128, 62] (by decide))
  · exact (up h 126 [125, 122, 118] (by decide))
  · exact (up h 126 [125, 122, 110] (by decide))
  · exact (up h 126 [125, 122, 94] (by decide))
  · exact (up h 126 [125, 122, 62] (by decide))
  · exact (up h 126 [125, 118, 110] (by decide))
  · exact (up h 126 [125, 118, 94] (by decide))
  · exact (up h 126 [125, 118, 62] (by decide))
  · exact (up h 126 [125, 110, 94] (by decide))
  · exact (up h 126 [125, 110, 62] (by decide))
  · exact (up h 126 [125, 94, 62] (by decide))
  · exact (up h 126 [128, 122, 118] (by decide))
  · exact (up h 126 [128, 122, 110] (by decide))
  · exact (up h 126 [128, 122, 94] (by decide))
  · exact (up h 126 [128, 122, 62] (by decide))
  · exact (up h 126 [128, 118, 110] (by decide))
  · exact (up h 126 [128, 118, 94] (by decide))
  · exact (up h 126 [128, 118, 62] (by decide))
  · exact (up h 126 [128, 110, 94] (by decide))
  · exact (up h 126 [128, 110, 62] (by decide))
  · exact (up h 126 [128, 94, 62] (by decide))
  · exact (up h 126 [122, 118, 110] (by decide))
  · exact (up h 126 [122, 118, 94] (by decide))
  · exact (up h 126 [122, 118, 62] (by decide))
  · exact (up h 126 [122, 110, 94] (by decide))
  · exact (up h 126 [122, 110, 62] (by decide))
  · exact (up h 126 [122, 94, 62] (by decide))
  · exact (up h 126 [118, 110, 94] (by decide))
def R03520Words : List Nat := [0x7e83b41ba07d, 0x7e83b417a07d, 0x7e837417a07d, 0x4001fa0f4076037017807c, 0x3f41f40f4076037017807c, 0x4001fa0fa076037017807c, 0x4001fa0fa07a037017807c, 0x4001fa0fa07a03b017807c, 0x4001fa0fa07a03b01b807c, 0x4001fa0fa07a03b01b80bc, 0x8083fc1f60f7, 0x8083fc1f60ef, 0x8083fc1f60df, 0x8083fc1f60bf, 0x8083fc1f607f, 0x8083fc1ee0ef, 0x8083fc1ee0df, 0x8083fc1ee07f, 0x8083fc1de0df, 0x8083fc1de0bf, 0x8083fc1de07f, 0x8083fc1be0bf, 0x8083fc1be07f, 0x8083fc17e07f, 0x7f83ec1ee0ef, 0x7f83ec1ee0df, 0x7f83ec1ee0bf, 0x7f83ec1ee07f, 0x7f83ec1de0df, 0x7f83ec1de0bf, 0x7f83ec1de07f, 0x7f83ec1be0bf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03520Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03520Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03520Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 126 [118, 110, 62] (by decide))
  · exact (up h 126 [118, 94, 62] (by decide))
  · exact (up h 126 [110, 94, 62] (by decide))
  · exact (low h 126 [128, 122, 118, 110, 94, 62] (by decide))
  · exact (low h 126 [125, 122, 118, 110, 94, 62] (by decide))
  · exact (low h 126 [125, 128, 118, 110, 94, 62] (by decide))
  · exact (low h 126 [125, 128, 122, 110, 94, 62] (by decide))
  · exact (low h 126 [125, 128, 122, 118, 94, 62] (by decide))
  · exact (low h 126 [125, 128, 122, 118, 110, 62] (by decide))
  · exact (low h 126 [125, 128, 122, 118, 110, 94] (by decide))
  · exact (up h 127 [128, 125, 123] (by decide))
  · exact (up h 127 [128, 125, 119] (by decide))
  · exact (up h 127 [128, 125, 111] (by decide))
  · exact (up h 127 [128, 125, 95] (by decide))
  · exact (up h 127 [128, 125, 63] (by decide))
  · exact (up h 127 [128, 123, 119] (by decide))
  · exact (up h 127 [128, 123, 111] (by decide))
  · exact (up h 127 [128, 123, 63] (by decide))
  · exact (up h 127 [128, 119, 111] (by decide))
  · exact (up h 127 [128, 119, 95] (by decide))
  · exact (up h 127 [128, 119, 63] (by decide))
  · exact (up h 127 [128, 111, 95] (by decide))
  · exact (up h 127 [128, 111, 63] (by decide))
  · exact (up h 127 [128, 95, 63] (by decide))
  · exact (up h 127 [125, 123, 119] (by decide))
  · exact (up h 127 [125, 123, 111] (by decide))
  · exact (up h 127 [125, 123, 95] (by decide))
  · exact (up h 127 [125, 123, 63] (by decide))
  · exact (up h 127 [125, 119, 111] (by decide))
  · exact (up h 127 [125, 119, 95] (by decide))
  · exact (up h 127 [125, 119, 63] (by decide))
  · exact (up h 127 [125, 111, 95] (by decide))
def R03552Words : List Nat := [0x7f83ec1be07f, 0x7f83ec17e07f, 0x7f83dc1de0df, 0x7f83dc1de0bf, 0x7f83dc1de07f, 0x7f83dc1be0bf, 0x7f83dc1be07f, 0x7f83dc17e07f, 0x7f83bc1be0bf, 0x7f83bc1be07f, 0x7f83bc17e07f, 0x7f837c17e07f, 0x3fc1f40f6077037817c07e, 0x4001fe0f6077037817c07e, 0x4001fe0fa077037817c07e, 0x4001fe0fa07b037817c07e, 0x4001fe0fa07b03b817c07e, 0x4001fe0fa07b03b81bc07e, 0x4001fe0fa07b03b81bc0be, 0x8083fc1fa0f9, 0x8083fc1fa0f1, 0x8083fc1fa0e1, 0x8083fc1fa0c1, 0x8083fc1f20f1, 0x8083fc1f20e1, 0x8083fc1f20c1, 0x8083fc1e20e1, 0x8083fc1e20c1, 0x8083fc1c20c1, 0x8083f41f20f1, 0x8083f41f20e1, 0x8083f41f20c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03552Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03552Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03552Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 127 [125, 111, 63] (by decide))
  · exact (up h 127 [125, 95, 63] (by decide))
  · exact (up h 127 [123, 119, 111] (by decide))
  · exact (up h 127 [123, 119, 95] (by decide))
  · exact (up h 127 [123, 119, 63] (by decide))
  · exact (up h 127 [123, 111, 95] (by decide))
  · exact (up h 127 [123, 111, 63] (by decide))
  · exact (up h 127 [123, 95, 63] (by decide))
  · exact (up h 127 [119, 111, 95] (by decide))
  · exact (up h 127 [119, 111, 63] (by decide))
  · exact (up h 127 [119, 95, 63] (by decide))
  · exact (up h 127 [111, 95, 63] (by decide))
  · exact (low h 127 [125, 123, 119, 111, 95, 63] (by decide))
  · exact (low h 127 [128, 123, 119, 111, 95, 63] (by decide))
  · exact (low h 127 [128, 125, 119, 111, 95, 63] (by decide))
  · exact (low h 127 [128, 125, 123, 111, 95, 63] (by decide))
  · exact (low h 127 [128, 125, 123, 119, 95, 63] (by decide))
  · exact (low h 127 [128, 125, 123, 119, 111, 63] (by decide))
  · exact (low h 127 [128, 125, 123, 119, 111, 95] (by decide))
  · exact (up h 128 [127, 126, 124] (by decide))
  · exact (up h 128 [127, 126, 120] (by decide))
  · exact (up h 128 [127, 126, 112] (by decide))
  · exact (up h 128 [127, 126, 96] (by decide))
  · exact (up h 128 [127, 124, 120] (by decide))
  · exact (up h 128 [127, 124, 112] (by decide))
  · exact (up h 128 [127, 124, 96] (by decide))
  · exact (up h 128 [127, 120, 112] (by decide))
  · exact (up h 128 [127, 120, 96] (by decide))
  · exact (up h 128 [127, 112, 96] (by decide))
  · exact (up h 128 [126, 124, 120] (by decide))
  · exact (up h 128 [126, 124, 112] (by decide))
  · exact (up h 128 [126, 124, 96] (by decide))
end TripleARoot
