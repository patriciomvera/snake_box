import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R03584Words : List Nat := [0x8083f41f2081, 0x8083f41e20e1, 0x8083f41e20c1, 0x8083f41e2081, 0x8083f41c20c1, 0x8083e41e20e1, 0x8083e41e20c1, 0x8083e41c20c1, 0x8083e41c2081, 0x8083e4182081, 0x8083c41c20c1, 0x808384182081, 0x10004041f80f80780380180080, 0x10004041fc0f80780380180080, 0x10004041fc0fc0780380180080, 0x10004041fc0fc07c0380180080, 0x10004041fc0fc07c03c0180080, 0x10004041fc0fc07c03c01c0080, 0x438201, 0x440201, 0x448201, 0x450201, 0x458201, 0x460201, 0x108004, 0x130018, 0x13801c, 0x150028, 0x15802c, 0x168034, 0x16c036, 0x17403a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03584Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03584Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03584Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 128 [126, 124, 64] (by decide))
  · exact (up h 128 [126, 120, 112] (by decide))
  · exact (up h 128 [126, 120, 96] (by decide))
  · exact (up h 128 [126, 120, 64] (by decide))
  · exact (up h 128 [126, 112, 96] (by decide))
  · exact (up h 128 [124, 120, 112] (by decide))
  · exact (up h 128 [124, 120, 96] (by decide))
  · exact (up h 128 [124, 112, 96] (by decide))
  · exact (up h 128 [124, 112, 64] (by decide))
  · exact (up h 128 [124, 96, 64] (by decide))
  · exact (up h 128 [120, 112, 96] (by decide))
  · exact (up h 128 [112, 96, 64] (by decide))
  · exact (low h 128 [126, 124, 120, 112, 96, 64] (by decide))
  · exact (low h 128 [127, 124, 120, 112, 96, 64] (by decide))
  · exact (low h 128 [127, 126, 120, 112, 96, 64] (by decide))
  · exact (low h 128 [127, 126, 124, 112, 96, 64] (by decide))
  · exact (low h 128 [127, 126, 124, 120, 96, 64] (by decide))
  · exact (low h 128 [127, 126, 124, 120, 112, 64] (by decide))
  · exact (bitC h 63 1 0 (by decide))
  · exact (bitC h 63 1 1 (by decide))
  · exact (bitC h 63 1 2 (by decide))
  · exact (bitC h 63 1 3 (by decide))
  · exact (bitC h 63 1 4 (by decide))
  · exact (bitC h 63 1 5 (by decide))
  · exact (filled h 1 (by decide))
  · exact (filled h 11 (by decide))
  · exact (filled h 13 (by decide))
  · exact (filled h 19 (by decide))
  · exact (filled h 21 (by decide))
  · exact (filled h 25 (by decide))
  · exact (filled h 26 (by decide))
  · exact (filled h 28 (by decide))
def R03616Words : List Nat := [0x180040, 0x43, 0xc3, 0x190048, 0x19804c, 0x1c0060, 0x1e0070, 0x73, 0xf3, 0x1f0078, 0x1f807c, 0x1fc07e, 0x9c02e00f0040014006, 0x19c0ae04f0240114086, 0xe405a02b0150084012, 0x1e40da06b0350184092, 0xe406a0330190084022, 0x1e40ea07303901840a2, 0x4801c00a003, 0xa804c00a003, 0x42820c00a003, 0xc8054012005, 0x148094012005, 0x248114012005, 0x448214012005, 0xe805401a005, 0x16809401a005, 0x26811401a005, 0x1a809402a005, 0x47821c01e007, 0x1c80a4032009, 0x2c8124032009]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03616Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03616Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03616Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (filled h 31 (by decide))
  · exact (forced h 32 0 (by decide))
  · exact (forced h 32 1 (by decide))
  · exact (filled h 35 (by decide))
  · exact (filled h 37 (by decide))
  · exact (filled h 47 (by decide))
  · exact (filled h 55 (by decide))
  · exact (forced h 56 0 (by decide))
  · exact (forced h 56 1 (by decide))
  · exact (filled h 59 (by decide))
  · exact (filled h 61 (by decide))
  · exact (filled h 62 (by decide))
  · exact (row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  · exact (row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  · exact (row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  · exact (row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  · exact (row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  · exact (row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  · exact (cycle h [1, 2, 3, 4] (by decide))
  · exact (cycle h [1, 2, 9, 10] (by decide))
  · exact (cycle h [1, 2, 65, 66] (by decide))
  · exact (cycle h [2, 4, 10, 12] (by decide))
  · exact (cycle h [2, 4, 18, 20] (by decide))
  · exact (cycle h [2, 4, 34, 36] (by decide))
  · exact (cycle h [2, 4, 66, 68] (by decide))
  · exact (cycle h [2, 6, 10, 14] (by decide))
  · exact (cycle h [2, 6, 18, 22] (by decide))
  · exact (cycle h [2, 6, 34, 38] (by decide))
  · exact (cycle h [2, 10, 18, 26] (by decide))
  · exact (cycle h [3, 7, 67, 71] (by decide))
  · exact (cycle h [4, 12, 20, 28] (by decide))
  · exact (cycle h [4, 12, 36, 44] (by decide))
def R03648Words : List Nat := [0x4c8224032009, 0x348124052009, 0x1680ac01a00b, 0x47822c01e00b, 0x1e80b403a00d, 0x2e813403a00d, 0x36813405a00d, 0x48823c02200f, 0x4f823c03e00f, 0x57823c05e00f, 0x67823c09e00f, 0xc805c02a013, 0xe806c02a013, 0x1a80cc02a013, 0x69824c0a6013, 0x108074032015, 0x1c80d4032015, 0x4c8254032015, 0x1e80d403a015, 0x4e825403a015, 0x1c80dc032017, 0x4c825c032017, 0x5b825c06e017, 0x2080e4042019, 0x308164042019, 0x508264042019, 0x3c8164072019, 0x1e80ec03a01b, 0x4e826c03a01b, 0x5d826c07601b, 0x2080f404201d, 0x30817404201d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03648Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03648Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03648Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [4, 12, 68, 76] (by decide))
  · exact (cycle h [4, 20, 36, 52] (by decide))
  · exact (cycle h [5, 6, 21, 22] (by decide))
  · exact (cycle h [5, 7, 69, 71] (by decide))
  · exact (cycle h [6, 14, 22, 30] (by decide))
  · exact (cycle h [6, 14, 38, 46] (by decide))
  · exact (cycle h [6, 22, 38, 54] (by decide))
  · exact (cycle h [7, 8, 71, 72] (by decide))
  · exact (cycle h [7, 15, 71, 79] (by decide))
  · exact (cycle h [7, 23, 71, 87] (by decide))
  · exact (cycle h [7, 39, 71, 103] (by decide))
  · exact (cycle h [9, 10, 11, 12] (by decide))
  · exact (cycle h [9, 10, 13, 14] (by decide))
  · exact (cycle h [9, 10, 25, 26] (by decide))
  · exact (cycle h [9, 41, 73, 105] (by decide))
  · exact (cycle h [10, 12, 14, 16] (by decide))
  · exact (cycle h [10, 12, 26, 28] (by decide))
  · exact (cycle h [10, 12, 74, 76] (by decide))
  · exact (cycle h [10, 14, 26, 30] (by decide))
  · exact (cycle h [10, 14, 74, 78] (by decide))
  · exact (cycle h [11, 12, 27, 28] (by decide))
  · exact (cycle h [11, 12, 75, 76] (by decide))
  · exact (cycle h [11, 27, 75, 91] (by decide))
  · exact (cycle h [12, 16, 28, 32] (by decide))
  · exact (cycle h [12, 16, 44, 48] (by decide))
  · exact (cycle h [12, 16, 76, 80] (by decide))
  · exact (cycle h [12, 28, 44, 60] (by decide))
  · exact (cycle h [13, 14, 29, 30] (by decide))
  · exact (cycle h [13, 14, 77, 78] (by decide))
  · exact (cycle h [13, 29, 77, 93] (by decide))
  · exact (cycle h [14, 16, 30, 32] (by decide))
  · exact (cycle h [14, 16, 46, 48] (by decide))
def R03680Words : List Nat := [0x50827404201d, 0x3e817407a01d, 0x408184082021, 0x608284082021, 0x7082840c2021, 0x1a80cc04a023, 0x71828c0c6023, 0x1880b4052025, 0x1c80d4052025, 0x1e80d405a025, 0x1c80dc052027, 0x54829c052027, 0x5b829c06e027, 0x2080e4062029, 0x3881a4062029, 0x3c81a4072029, 0x1e80ec05a02b, 0x5682ac05a02b, 0x5d82ac07602b, 0x2080f406202d, 0x3881b406202d, 0x3e81b407a02d, 0x7682b40da02d, 0x4081c4082031, 0x6082c4082031, 0x1c80dc06a033, 0x1e80ec06a033, 0x5a82cc06a033, 0x1f80ec06e033, 0x5b82cc06e033, 0x2080f4072035, 0x3c81d4072035]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03680Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03680Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03680Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [14, 16, 78, 80] (by decide))
  · exact (cycle h [14, 30, 46, 62] (by decide))
  · exact (cycle h [16, 32, 48, 64] (by decide))
  · exact (cycle h [16, 32, 80, 96] (by decide))
  · exact (cycle h [16, 48, 80, 112] (by decide))
  · exact (cycle h [17, 18, 25, 26] (by decide))
  · exact (cycle h [17, 49, 81, 113] (by decide))
  · exact (cycle h [18, 20, 22, 24] (by decide))
  · exact (cycle h [18, 20, 26, 28] (by decide))
  · exact (cycle h [18, 22, 26, 30] (by decide))
  · exact (cycle h [19, 20, 27, 28] (by decide))
  · exact (cycle h [19, 20, 83, 84] (by decide))
  · exact (cycle h [19, 27, 83, 91] (by decide))
  · exact (cycle h [20, 24, 28, 32] (by decide))
  · exact (cycle h [20, 24, 52, 56] (by decide))
  · exact (cycle h [20, 28, 52, 60] (by decide))
  · exact (cycle h [21, 22, 29, 30] (by decide))
  · exact (cycle h [21, 22, 85, 86] (by decide))
  · exact (cycle h [21, 29, 85, 93] (by decide))
  · exact (cycle h [22, 24, 30, 32] (by decide))
  · exact (cycle h [22, 24, 54, 56] (by decide))
  · exact (cycle h [22, 30, 54, 62] (by decide))
  · exact (cycle h [22, 54, 86, 118] (by decide))
  · exact (cycle h [24, 32, 56, 64] (by decide))
  · exact (cycle h [24, 32, 88, 96] (by decide))
  · exact (cycle h [25, 26, 27, 28] (by decide))
  · exact (cycle h [25, 26, 29, 30] (by decide))
  · exact (cycle h [25, 26, 89, 90] (by decide))
  · exact (cycle h [25, 27, 29, 31] (by decide))
  · exact (cycle h [25, 27, 89, 91] (by decide))
  · exact (cycle h [26, 28, 30, 32] (by decide))
  · exact (cycle h [26, 28, 58, 60] (by decide))
def R03712Words : List Nat := [0x3e81d407a035, 0x2080fc072037, 0x3c81dc072037, 0x3f81dc07e037, 0x4081e4082039, 0x2080fc07a03b, 0x3e81ec07a03b, 0x3f81ec07e03b, 0x4081f408203d, 0x4081fc08203f, 0x288134092045, 0x36819409a045, 0x64831c092047, 0x3081640a2049, 0x3881a40a2049, 0x3c81a40b2049, 0x28813c09a04b, 0x66832c09a04b, 0x3081740a204d, 0x3881b40a204d, 0x3e81b40ba04d, 0x4081c40c2051, 0x6a834c0aa053, 0x6b834c0ae053, 0x6d834c0b6053, 0x4081e40c2059, 0x7c83640f2059, 0x4081f40c205d, 0x7e83740fa05d, 0x4081fc0c205f, 0x70837c0c205f, 0x7f837c0fe05f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03712Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03712Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03712Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [26, 30, 58, 62] (by decide))
  · exact (cycle h [27, 28, 31, 32] (by decide))
  · exact (cycle h [27, 28, 59, 60] (by decide))
  · exact (cycle h [27, 31, 59, 63] (by decide))
  · exact (cycle h [28, 32, 60, 64] (by decide))
  · exact (cycle h [29, 30, 31, 32] (by decide))
  · exact (cycle h [29, 30, 61, 62] (by decide))
  · exact (cycle h [29, 31, 61, 63] (by decide))
  · exact (cycle h [30, 32, 62, 64] (by decide))
  · exact (cycle h [31, 32, 63, 64] (by decide))
  · exact (cycle h [34, 36, 38, 40] (by decide))
  · exact (cycle h [34, 38, 50, 54] (by decide))
  · exact (cycle h [35, 36, 99, 100] (by decide))
  · exact (cycle h [36, 40, 44, 48] (by decide))
  · exact (cycle h [36, 40, 52, 56] (by decide))
  · exact (cycle h [36, 44, 52, 60] (by decide))
  · exact (cycle h [37, 38, 39, 40] (by decide))
  · exact (cycle h [37, 38, 101, 102] (by decide))
  · exact (cycle h [38, 40, 46, 48] (by decide))
  · exact (cycle h [38, 40, 54, 56] (by decide))
  · exact (cycle h [38, 46, 54, 62] (by decide))
  · exact (cycle h [40, 48, 56, 64] (by decide))
  · exact (cycle h [41, 42, 105, 106] (by decide))
  · exact (cycle h [41, 43, 105, 107] (by decide))
  · exact (cycle h [41, 45, 105, 109] (by decide))
  · exact (cycle h [44, 48, 60, 64] (by decide))
  · exact (cycle h [44, 60, 108, 124] (by decide))
  · exact (cycle h [46, 48, 62, 64] (by decide))
  · exact (cycle h [46, 62, 110, 126] (by decide))
  · exact (cycle h [47, 48, 63, 64] (by decide))
  · exact (cycle h [47, 48, 111, 112] (by decide))
  · exact (cycle h [47, 63, 111, 127] (by decide))
def R03744Words : List Nat := [0x72838c0ca063, 0x73838c0ce063, 0x75838c0d6063, 0x3c81d40d2065, 0x4081e40e2069, 0x7c83a40f2069, 0x4081f40e206d, 0x4081fc0e206f, 0x7883bc0e206f, 0x7f83bc0fe06f, 0x4081f40f2075, 0x4081fc0f2077, 0x4081fc0fa07b, 0x7e83ec0fa07b, 0x8083fc10207f, 0x4a824c10a083, 0x4c8254112085, 0x548294112085, 0x648314112085, 0x4e825411a085, 0x56829411a085, 0x66831411a085, 0x5a829412a085, 0x5c82a4132089, 0x6c8324132089, 0x748324152089, 0x5e82b413a08d, 0x6e833413a08d, 0x76833415a08d, 0x508274132095, 0x5c82d4132095, 0x5e82d413a095]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03744Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03744Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03744Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [49, 50, 113, 114] (by decide))
  · exact (cycle h [49, 51, 113, 115] (by decide))
  · exact (cycle h [49, 53, 113, 117] (by decide))
  · exact (cycle h [50, 52, 58, 60] (by decide))
  · exact (cycle h [52, 56, 60, 64] (by decide))
  · exact (cycle h [52, 60, 116, 124] (by decide))
  · exact (cycle h [54, 56, 62, 64] (by decide))
  · exact (cycle h [55, 56, 63, 64] (by decide))
  · exact (cycle h [55, 56, 119, 120] (by decide))
  · exact (cycle h [55, 63, 119, 127] (by decide))
  · exact (cycle h [58, 60, 62, 64] (by decide))
  · exact (cycle h [59, 60, 63, 64] (by decide))
  · exact (cycle h [61, 62, 63, 64] (by decide))
  · exact (cycle h [61, 62, 125, 126] (by decide))
  · exact (cycle h [63, 64, 127, 128] (by decide))
  · exact (cycle h [65, 66, 73, 74] (by decide))
  · exact (cycle h [66, 68, 74, 76] (by decide))
  · exact (cycle h [66, 68, 82, 84] (by decide))
  · exact (cycle h [66, 68, 98, 100] (by decide))
  · exact (cycle h [66, 70, 74, 78] (by decide))
  · exact (cycle h [66, 70, 82, 86] (by decide))
  · exact (cycle h [66, 70, 98, 102] (by decide))
  · exact (cycle h [66, 74, 82, 90] (by decide))
  · exact (cycle h [68, 76, 84, 92] (by decide))
  · exact (cycle h [68, 76, 100, 108] (by decide))
  · exact (cycle h [68, 84, 100, 116] (by decide))
  · exact (cycle h [70, 78, 86, 94] (by decide))
  · exact (cycle h [70, 78, 102, 110] (by decide))
  · exact (cycle h [70, 86, 102, 118] (by decide))
  · exact (cycle h [74, 76, 78, 80] (by decide))
  · exact (cycle h [74, 76, 90, 92] (by decide))
  · exact (cycle h [74, 78, 90, 94] (by decide))
def R03776Words : List Nat := [0x5c82dc132097, 0x6082e4142099, 0x708364142099, 0x7c8364172099, 0x5e82ec13a09b, 0x6082f414209d, 0x70837414209d, 0x7e837417a09d, 0x8083841820a1, 0x5882b41520a5, 0x5c82d41520a5, 0x5e82d415a0a5, 0x5c82dc1520a7, 0x6082e41620a9, 0x7883a41620a9, 0x7c83a41720a9, 0x5e82ec15a0ab, 0x7d83ac1760ab, 0x6082f41620ad, 0x7883b41620ad, 0x7e83b417a0ad, 0x8083c41820b1, 0x5c82dc16a0b3, 0x5e82ec16a0b3, 0x5f82ec16e0b3, 0x6082f41720b5, 0x7c83d41720b5, 0x7e83d417a0b5, 0x6082fc1720b7, 0x7c83dc1720b7, 0x7f83dc17e0b7, 0x8083e41820b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03776Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03776Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03776Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [75, 76, 91, 92] (by decide))
  · exact (cycle h [76, 80, 92, 96] (by decide))
  · exact (cycle h [76, 80, 108, 112] (by decide))
  · exact (cycle h [76, 92, 108, 124] (by decide))
  · exact (cycle h [77, 78, 93, 94] (by decide))
  · exact (cycle h [78, 80, 94, 96] (by decide))
  · exact (cycle h [78, 80, 110, 112] (by decide))
  · exact (cycle h [78, 94, 110, 126] (by decide))
  · exact (cycle h [80, 96, 112, 128] (by decide))
  · exact (cycle h [82, 84, 86, 88] (by decide))
  · exact (cycle h [82, 84, 90, 92] (by decide))
  · exact (cycle h [82, 86, 90, 94] (by decide))
  · exact (cycle h [83, 84, 91, 92] (by decide))
  · exact (cycle h [84, 88, 92, 96] (by decide))
  · exact (cycle h [84, 88, 116, 120] (by decide))
  · exact (cycle h [84, 92, 116, 124] (by decide))
  · exact (cycle h [85, 86, 93, 94] (by decide))
  · exact (cycle h [85, 93, 117, 125] (by decide))
  · exact (cycle h [86, 88, 94, 96] (by decide))
  · exact (cycle h [86, 88, 118, 120] (by decide))
  · exact (cycle h [86, 94, 118, 126] (by decide))
  · exact (cycle h [88, 96, 120, 128] (by decide))
  · exact (cycle h [89, 90, 91, 92] (by decide))
  · exact (cycle h [89, 90, 93, 94] (by decide))
  · exact (cycle h [89, 91, 93, 95] (by decide))
  · exact (cycle h [90, 92, 94, 96] (by decide))
  · exact (cycle h [90, 92, 122, 124] (by decide))
  · exact (cycle h [90, 94, 122, 126] (by decide))
  · exact (cycle h [91, 92, 95, 96] (by decide))
  · exact (cycle h [91, 92, 123, 124] (by decide))
  · exact (cycle h [91, 95, 123, 127] (by decide))
  · exact (cycle h [92, 96, 124, 128] (by decide))
def R03808Words : List Nat := [0x6082fc17a0bb, 0x7e83ec17a0bb, 0x7f83ec17e0bb, 0x8083f41820bd, 0x8083fc1820bf, 0x6883341920c5, 0x7083641a20c9, 0x7883a41a20c9, 0x7c83a41b20c9, 0x7083741a20cd, 0x7883b41a20cd, 0x7e83b41ba0cd, 0x8083c41c20d1, 0x7c83dc1b20d7, 0x8083e41c20d9, 0x70837c1ba0db, 0x8083f41c20dd, 0x8083fc1c20df, 0x8083e41e20e9, 0x8083f41e20ed, 0x8083fc1e20ef, 0x8083f41f20f5, 0x8083fc1f20f7, 0x8083fc1fa0fb, 0x466002, 0x466082, 0xb04564232, 0xb0c5682b2, 0xb1456c2b4, 0xb1c5702b6, 0xb245742b8, 0xb2c5782ba]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03808Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03808Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03808Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (cycle h [93, 94, 95, 96] (by decide))
  · exact (cycle h [93, 94, 125, 126] (by decide))
  · exact (cycle h [93, 95, 125, 127] (by decide))
  · exact (cycle h [94, 96, 126, 128] (by decide))
  · exact (cycle h [95, 96, 127, 128] (by decide))
  · exact (cycle h [98, 100, 102, 104] (by decide))
  · exact (cycle h [100, 104, 108, 112] (by decide))
  · exact (cycle h [100, 104, 116, 120] (by decide))
  · exact (cycle h [100, 108, 116, 124] (by decide))
  · exact (cycle h [102, 104, 110, 112] (by decide))
  · exact (cycle h [102, 104, 118, 120] (by decide))
  · exact (cycle h [102, 110, 118, 126] (by decide))
  · exact (cycle h [104, 112, 120, 128] (by decide))
  · exact (cycle h [107, 108, 123, 124] (by decide))
  · exact (cycle h [108, 112, 124, 128] (by decide))
  · exact (cycle h [109, 110, 111, 112] (by decide))
  · exact (cycle h [110, 112, 126, 128] (by decide))
  · exact (cycle h [111, 112, 127, 128] (by decide))
  · exact (cycle h [116, 120, 124, 128] (by decide))
  · exact (cycle h [118, 120, 126, 128] (by decide))
  · exact (cycle h [119, 120, 127, 128] (by decide))
  · exact (cycle h [122, 124, 126, 128] (by decide))
  · exact (cycle h [123, 124, 127, 128] (by decide))
  · exact (cycle h [125, 126, 127, 128] (by decide))
  · exact (pinD h 0 0 (by decide))
  · exact (pinD h 0 1 (by decide))
  · exact (inc h 0 1 (by decide))
  · exact (prev h 0 2 (by decide))
  · exact (prev h 0 3 (by decide))
  · exact (prev h 0 4 (by decide))
  · exact (prev h 0 5 (by decide))
  · exact (prev h 0 6 (by decide))
end TripleARoot
