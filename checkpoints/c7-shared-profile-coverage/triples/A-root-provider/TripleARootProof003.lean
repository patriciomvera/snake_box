import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R00768Words : List Nat := [0x5b81dc06e033, 0x1f80dc04e017, 0x3b80fc06e027, 0x5b80fc06e027, 0x3b80fc06e017, 0x5b80fc06e017, 0x5b81dc07e037, 0x3b80dc04e017, 0x5b80dc04e017, 0x5b81dc06e027, 0x5b81dc06e017, 0x2d80ec03e01b80c804c016, 0x2d80ec03e01c00dc04c016, 0x2d80ec03801b80c804c016, 0x2d80ec03e01c00dc064016, 0x2d80ec03e01c00dc064026, 0x2d807c03801b80c804c016, 0x1d807c03801b80c804c016, 0x2080e406e035, 0x1c80dc06a029, 0x1c80dc06a019, 0x3c80e406e035, 0x5c80e406e035, 0x2080e406e029, 0x2080e406e019, 0x3c8104072037, 0x1c80dc052019, 0x3c80e406e029, 0x5c80e406e029, 0x3c80e406e019, 0x2080e406a029, 0x2080e406a019]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00768Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00768Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00768Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 27 [25, 59, 91] (by decide))
  · exact (up h 27 [31, 19, 11] (by decide))
  · exact (up h 27 [31, 19, 59] (by decide))
  · exact (up h 27 [31, 19, 91] (by decide))
  · exact (up h 27 [31, 11, 59] (by decide))
  · exact (up h 27 [31, 11, 91] (by decide))
  · exact (up h 27 [31, 59, 91] (by decide))
  · exact (up h 27 [19, 11, 59] (by decide))
  · exact (up h 27 [19, 11, 91] (by decide))
  · exact (up h 27 [19, 59, 91] (by decide))
  · exact (up h 27 [11, 59, 91] (by decide))
  · exact (low h 27 [25, 31, 19, 11, 59, 91] (by decide))
  · exact (low h 27 [28, 31, 19, 11, 59, 91] (by decide))
  · exact (low h 27 [28, 25, 19, 11, 59, 91] (by decide))
  · exact (low h 27 [28, 25, 31, 11, 59, 91] (by decide))
  · exact (low h 27 [28, 25, 31, 19, 59, 91] (by decide))
  · exact (low h 27 [28, 25, 31, 19, 11, 91] (by decide))
  · exact (low h 27 [28, 25, 31, 19, 11, 59] (by decide))
  · exact (up h 28 [27, 26, 32] (by decide))
  · exact (up h 28 [27, 26, 20] (by decide))
  · exact (up h 28 [27, 26, 12] (by decide))
  · exact (up h 28 [27, 26, 60] (by decide))
  · exact (up h 28 [27, 26, 92] (by decide))
  · exact (up h 28 [27, 32, 20] (by decide))
  · exact (up h 28 [27, 32, 12] (by decide))
  · exact (up h 28 [27, 32, 60] (by decide))
  · exact (up h 28 [27, 20, 12] (by decide))
  · exact (up h 28 [27, 20, 60] (by decide))
  · exact (up h 28 [27, 20, 92] (by decide))
  · exact (up h 28 [27, 12, 60] (by decide))
  · exact (up h 28 [26, 32, 20] (by decide))
  · exact (up h 28 [26, 32, 12] (by decide))
def R00800Words : List Nat := [0x3c8104072035, 0x5c8104072035, 0x1c80d4052019, 0x3c80e406a029, 0x3c80e406a019, 0x5c80e406a019, 0x2080e4052019, 0x3c8104072029, 0x5c8104072029, 0x3c8104072019, 0x5c8104072019, 0x5c81e4082039, 0x3c80e4052019, 0x5c81e4072029, 0x9c02e00f004001c80d0050018, 0x9c02e00f004001c80d8050018, 0x9c02e00f003901b00d0050018, 0x9c02e00f004001c80d8068018, 0x9c02e00f004001c80d8068028, 0x9c02e008003901b00d0050018, 0x410139, 0x414139, 0x420139, 0x428139, 0x42c139, 0x1f80f407602b, 0x1f80f407601b, 0x3d80fc07a03b, 0x5d80fc07a03b, 0x1e80ec06602b, 0x1e80ec06601b, 0x3d80f4076033]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00800Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00800Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00800Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 28 [26, 32, 60] (by decide))
  · exact (up h 28 [26, 32, 92] (by decide))
  · exact (up h 28 [26, 20, 12] (by decide))
  · exact (up h 28 [26, 20, 60] (by decide))
  · exact (up h 28 [26, 12, 60] (by decide))
  · exact (up h 28 [26, 12, 92] (by decide))
  · exact (up h 28 [32, 20, 12] (by decide))
  · exact (up h 28 [32, 20, 60] (by decide))
  · exact (up h 28 [32, 20, 92] (by decide))
  · exact (up h 28 [32, 12, 60] (by decide))
  · exact (up h 28 [32, 12, 92] (by decide))
  · exact (up h 28 [32, 60, 92] (by decide))
  · exact (up h 28 [20, 12, 60] (by decide))
  · exact (up h 28 [20, 60, 92] (by decide))
  · exact (low h 28 [26, 32, 20, 12, 60, 92] (by decide))
  · exact (low h 28 [27, 32, 20, 12, 60, 92] (by decide))
  · exact (low h 28 [27, 26, 20, 12, 60, 92] (by decide))
  · exact (low h 28 [27, 26, 32, 12, 60, 92] (by decide))
  · exact (low h 28 [27, 26, 32, 20, 60, 92] (by decide))
  · exact (low h 28 [27, 26, 32, 20, 12, 92] (by decide))
  · exact (bitC h 27 0 1 (by decide))
  · exact (bitC h 27 0 2 (by decide))
  · exact (bitC h 27 0 3 (by decide))
  · exact (bitC h 27 0 4 (by decide))
  · exact (bitC h 27 0 5 (by decide))
  · exact (up h 29 [30, 31, 21] (by decide))
  · exact (up h 29 [30, 31, 13] (by decide))
  · exact (up h 29 [30, 31, 61] (by decide))
  · exact (up h 29 [30, 31, 93] (by decide))
  · exact (up h 29 [30, 25, 21] (by decide))
  · exact (up h 29 [30, 25, 13] (by decide))
  · exact (up h 29 [30, 25, 61] (by decide))
def R00832Words : List Nat := [0x5d80f4076033, 0x1e80ec05601b, 0x3d80f407602b, 0x5d80f407602b, 0x3d80f407601b, 0x5d80f407601b, 0x5d81ec07a03b, 0x1f80ec06602b, 0x1f80ec06601b, 0x3d80fc076033, 0x5d80fc076033, 0x1f80ec05601b, 0x3d80fc07602b, 0x5d80fc07602b, 0x3d80fc07601b, 0x5d80fc07601b, 0x5d81ec07e03b, 0x1d80cc05601b, 0x3d80ec06602b, 0x5d80ec06602b, 0x3d80ec06601b, 0x5d80ec06601b, 0x5d81ec076033, 0x3d80ec05601b, 0x5d80ec05601b, 0x5d81ec07602b, 0x5d81ec07601b, 0x2e80f403e01d80c805401a, 0x2e80f403c01d80c805401a, 0x2e80f403e01e00ec05401a, 0x2e80f403e01e00ec06401a, 0x2e80f403e01e00ec06402a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00832Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00832Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00832Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 29 [30, 25, 93] (by decide))
  · exact (up h 29 [30, 21, 13] (by decide))
  · exact (up h 29 [30, 21, 61] (by decide))
  · exact (up h 29 [30, 21, 93] (by decide))
  · exact (up h 29 [30, 13, 61] (by decide))
  · exact (up h 29 [30, 13, 93] (by decide))
  · exact (up h 29 [30, 61, 93] (by decide))
  · exact (up h 29 [31, 25, 21] (by decide))
  · exact (up h 29 [31, 25, 13] (by decide))
  · exact (up h 29 [31, 25, 61] (by decide))
  · exact (up h 29 [31, 25, 93] (by decide))
  · exact (up h 29 [31, 21, 13] (by decide))
  · exact (up h 29 [31, 21, 61] (by decide))
  · exact (up h 29 [31, 21, 93] (by decide))
  · exact (up h 29 [31, 13, 61] (by decide))
  · exact (up h 29 [31, 13, 93] (by decide))
  · exact (up h 29 [31, 61, 93] (by decide))
  · exact (up h 29 [25, 21, 13] (by decide))
  · exact (up h 29 [25, 21, 61] (by decide))
  · exact (up h 29 [25, 21, 93] (by decide))
  · exact (up h 29 [25, 13, 61] (by decide))
  · exact (up h 29 [25, 13, 93] (by decide))
  · exact (up h 29 [25, 61, 93] (by decide))
  · exact (up h 29 [21, 13, 61] (by decide))
  · exact (up h 29 [21, 13, 93] (by decide))
  · exact (up h 29 [21, 61, 93] (by decide))
  · exact (up h 29 [13, 61, 93] (by decide))
  · exact (low h 29 [31, 25, 21, 13, 61, 93] (by decide))
  · exact (low h 29 [30, 25, 21, 13, 61, 93] (by decide))
  · exact (low h 29 [30, 31, 21, 13, 61, 93] (by decide))
  · exact (low h 29 [30, 31, 25, 13, 61, 93] (by decide))
  · exact (low h 29 [30, 31, 25, 21, 61, 93] (by decide))
def R00864Words : List Nat := [0x2e807c03c01d80c805401a, 0x1e807c03c01d80c805401a, 0x2080f4076035, 0x2080f407602d, 0x2080f407601d, 0x3e810407a03b, 0x5e810407a03b, 0x1e80ec06a02d, 0x1e80ec06a01d, 0x3e80f4076035, 0x1e80ec05a01d, 0x3e80f407602d, 0x5e80f407602d, 0x3e80f407601d, 0x5e80f407601d, 0x2080f406a02d, 0x2080f406a01d, 0x3e810407a035, 0x2080f405a01d, 0x3e810407a02d, 0x3e810407a01d, 0x1e80d405a01d, 0x3e80f406a02d, 0x5e80f406a02d, 0x3e80f406a01d, 0x5e80f406a01d, 0x3e80f405a01d, 0x5e81f407a02d, 0x5e81f407a01d, 0x9e02f00f803d01d00d005801c, 0x9e02f00f804001e80e805801c, 0x9e02f00f804001e80e806801c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00864Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00864Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00864Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 29 [30, 31, 25, 21, 13, 93] (by decide))
  · exact (low h 29 [30, 31, 25, 21, 13, 61] (by decide))
  · exact (up h 30 [29, 32, 26] (by decide))
  · exact (up h 30 [29, 32, 22] (by decide))
  · exact (up h 30 [29, 32, 14] (by decide))
  · exact (up h 30 [29, 32, 62] (by decide))
  · exact (up h 30 [29, 32, 94] (by decide))
  · exact (up h 30 [29, 26, 22] (by decide))
  · exact (up h 30 [29, 26, 14] (by decide))
  · exact (up h 30 [29, 26, 62] (by decide))
  · exact (up h 30 [29, 22, 14] (by decide))
  · exact (up h 30 [29, 22, 62] (by decide))
  · exact (up h 30 [29, 22, 94] (by decide))
  · exact (up h 30 [29, 14, 62] (by decide))
  · exact (up h 30 [29, 14, 94] (by decide))
  · exact (up h 30 [32, 26, 22] (by decide))
  · exact (up h 30 [32, 26, 14] (by decide))
  · exact (up h 30 [32, 26, 62] (by decide))
  · exact (up h 30 [32, 22, 14] (by decide))
  · exact (up h 30 [32, 22, 62] (by decide))
  · exact (up h 30 [32, 14, 62] (by decide))
  · exact (up h 30 [26, 22, 14] (by decide))
  · exact (up h 30 [26, 22, 62] (by decide))
  · exact (up h 30 [26, 22, 94] (by decide))
  · exact (up h 30 [26, 14, 62] (by decide))
  · exact (up h 30 [26, 14, 94] (by decide))
  · exact (up h 30 [22, 14, 62] (by decide))
  · exact (up h 30 [22, 62, 94] (by decide))
  · exact (up h 30 [14, 62, 94] (by decide))
  · exact (low h 30 [29, 26, 22, 14, 62, 94] (by decide))
  · exact (low h 30 [29, 32, 22, 14, 62, 94] (by decide))
  · exact (low h 30 [29, 32, 26, 14, 62, 94] (by decide))
def R00896Words : List Nat := [0x9e02f008003d01d00d005801c, 0x40813d, 0x40c13d, 0x42013d, 0x42813d, 0x42c13d, 0x2080fc076037, 0x2080fc07602f, 0x2080fc07601f, 0x3f810407e03b, 0x5f810407e03b, 0x2080fc06e02f, 0x2080fc06e01f, 0x3f810407e037, 0x5f810407e037, 0x3f810407e02f, 0x3f810407e01f, 0x5f81fc08203f, 0x1f80ec06e02f, 0x1f80ec06e01f, 0x3f80fc076037, 0x5f80fc076037, 0x3f80fc07602f, 0x3f80fc07601f, 0x3f80fc06e02f, 0x3f80fc06e01f, 0x5f81fc07e037, 0x9f02f80fc03f01d00d805c01e, 0x9f02f80fc04001f80d805c01e, 0x9f02f80fc04001f80e805c01e, 0x9f02f808003f01d00d805c01e, 0x40413f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00896Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00896Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00896Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 30 [29, 32, 26, 22, 14, 94] (by decide))
  · exact (bitC h 29 0 0 (by decide))
  · exact (bitC h 29 0 1 (by decide))
  · exact (bitC h 29 0 3 (by decide))
  · exact (bitC h 29 0 4 (by decide))
  · exact (bitC h 29 0 5 (by decide))
  · exact (up h 31 [32, 29, 27] (by decide))
  · exact (up h 31 [32, 29, 23] (by decide))
  · exact (up h 31 [32, 29, 15] (by decide))
  · exact (up h 31 [32, 29, 63] (by decide))
  · exact (up h 31 [32, 29, 95] (by decide))
  · exact (up h 31 [32, 27, 23] (by decide))
  · exact (up h 31 [32, 27, 15] (by decide))
  · exact (up h 31 [32, 27, 63] (by decide))
  · exact (up h 31 [32, 27, 95] (by decide))
  · exact (up h 31 [32, 23, 63] (by decide))
  · exact (up h 31 [32, 15, 63] (by decide))
  · exact (up h 31 [32, 63, 95] (by decide))
  · exact (up h 31 [29, 27, 23] (by decide))
  · exact (up h 31 [29, 27, 15] (by decide))
  · exact (up h 31 [29, 27, 63] (by decide))
  · exact (up h 31 [29, 27, 95] (by decide))
  · exact (up h 31 [29, 23, 63] (by decide))
  · exact (up h 31 [29, 15, 63] (by decide))
  · exact (up h 31 [27, 23, 63] (by decide))
  · exact (up h 31 [27, 15, 63] (by decide))
  · exact (up h 31 [27, 63, 95] (by decide))
  · exact (low h 31 [29, 27, 23, 15, 63, 95] (by decide))
  · exact (low h 31 [32, 27, 23, 15, 63, 95] (by decide))
  · exact (low h 31 [32, 29, 23, 15, 63, 95] (by decide))
  · exact (low h 31 [32, 29, 27, 23, 15, 95] (by decide))
  · exact (bitC h 30 0 0 (by decide))
def R00928Words : List Nat := [0x41013f, 0x41813f, 0x42013f, 0x42813f, 0x42c13f, 0x432217, 0x2080fc07a039, 0x2080fc07a031, 0x2080fc07a021, 0x40810407e03d, 0x60810407e03d, 0x2080fc072031, 0x2080fc072021, 0x40810407e039, 0x60810407e039, 0x2080fc062021, 0x40810407e031, 0x60810407e031, 0x40810407e021, 0x60810407e021, 0x60820408203f, 0x2080f4072031, 0x2080f4072021, 0x40810407a039, 0x60810407a039, 0x2080f4062021, 0x40810407a031, 0x60810407a031, 0x40810407a021, 0x60810407a021, 0x60820408203d, 0x2080e4062021]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00928Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00928Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00928Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 30 0 1 (by decide))
  · exact (bitC h 30 0 2 (by decide))
  · exact (bitC h 30 0 3 (by decide))
  · exact (bitC h 30 0 4 (by decide))
  · exact (bitC h 30 0 5 (by decide))
  · exact (conC h 5 (by decide))
  · exact (up h 32 [31, 30, 28] (by decide))
  · exact (up h 32 [31, 30, 24] (by decide))
  · exact (up h 32 [31, 30, 16] (by decide))
  · exact (up h 32 [31, 30, 64] (by decide))
  · exact (up h 32 [31, 30, 96] (by decide))
  · exact (up h 32 [31, 28, 24] (by decide))
  · exact (up h 32 [31, 28, 16] (by decide))
  · exact (up h 32 [31, 28, 64] (by decide))
  · exact (up h 32 [31, 28, 96] (by decide))
  · exact (up h 32 [31, 24, 16] (by decide))
  · exact (up h 32 [31, 24, 64] (by decide))
  · exact (up h 32 [31, 24, 96] (by decide))
  · exact (up h 32 [31, 16, 64] (by decide))
  · exact (up h 32 [31, 16, 96] (by decide))
  · exact (up h 32 [31, 64, 96] (by decide))
  · exact (up h 32 [30, 28, 24] (by decide))
  · exact (up h 32 [30, 28, 16] (by decide))
  · exact (up h 32 [30, 28, 64] (by decide))
  · exact (up h 32 [30, 28, 96] (by decide))
  · exact (up h 32 [30, 24, 16] (by decide))
  · exact (up h 32 [30, 24, 64] (by decide))
  · exact (up h 32 [30, 24, 96] (by decide))
  · exact (up h 32 [30, 16, 64] (by decide))
  · exact (up h 32 [30, 16, 96] (by decide))
  · exact (up h 32 [30, 64, 96] (by decide))
  · exact (up h 32 [28, 24, 16] (by decide))
def R00960Words : List Nat := [0x408104072031, 0x608104072031, 0x408104072021, 0x608104072021, 0x608204082039, 0x408104062021, 0x608104062021, 0x608204082031, 0x608204082021, 0x30010004101e00e0060020, 0x30010004101f00e0060020, 0x30010004101f00f0060020, 0x30010004101f00f0070020, 0x30010004101f00f0070030, 0x30008203e01e00e0060020, 0x20008203e01e00e0060020, 0x2a8134092045, 0x328134092045, 0x26812408a005, 0x628134092045, 0x328154092045, 0x2a812408a005, 0x628154092045, 0x32812408a005, 0x628194092045, 0x62812408a005, 0x32815409a045, 0x2a813408a005, 0x62815409a045, 0x32813408a005, 0x62819409a045, 0x62813408a005]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00960Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00960Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00960Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 32 [28, 24, 64] (by decide))
  · exact (up h 32 [28, 24, 96] (by decide))
  · exact (up h 32 [28, 16, 64] (by decide))
  · exact (up h 32 [28, 16, 96] (by decide))
  · exact (up h 32 [28, 64, 96] (by decide))
  · exact (up h 32 [24, 16, 64] (by decide))
  · exact (up h 32 [24, 16, 96] (by decide))
  · exact (up h 32 [24, 64, 96] (by decide))
  · exact (up h 32 [16, 64, 96] (by decide))
  · exact (low h 32 [30, 28, 24, 16, 64, 96] (by decide))
  · exact (low h 32 [31, 28, 24, 16, 64, 96] (by decide))
  · exact (low h 32 [31, 30, 24, 16, 64, 96] (by decide))
  · exact (low h 32 [31, 30, 28, 16, 64, 96] (by decide))
  · exact (low h 32 [31, 30, 28, 24, 64, 96] (by decide))
  · exact (low h 32 [31, 30, 28, 24, 16, 96] (by decide))
  · exact (low h 32 [31, 30, 28, 24, 16, 64] (by decide))
  · exact (up h 34 [36, 38, 42] (by decide))
  · exact (up h 34 [36, 38, 50] (by decide))
  · exact (up h 34 [36, 38, 2] (by decide))
  · exact (up h 34 [36, 38, 98] (by decide))
  · exact (up h 34 [36, 42, 50] (by decide))
  · exact (up h 34 [36, 42, 2] (by decide))
  · exact (up h 34 [36, 42, 98] (by decide))
  · exact (up h 34 [36, 50, 2] (by decide))
  · exact (up h 34 [36, 50, 98] (by decide))
  · exact (up h 34 [36, 2, 98] (by decide))
  · exact (up h 34 [38, 42, 50] (by decide))
  · exact (up h 34 [38, 42, 2] (by decide))
  · exact (up h 34 [38, 42, 98] (by decide))
  · exact (up h 34 [38, 50, 2] (by decide))
  · exact (up h 34 [38, 50, 98] (by decide))
  · exact (up h 34 [38, 2, 98] (by decide))
def R00992Words : List Nat := [0x32815408a005, 0x62815408a005, 0x62819408a005, 0xa203100c80540260114084004, 0xa203100c80540240114084004, 0xa203100c804c0240114084004, 0xa203100a804c0240114084004, 0xa203100c8054026012008a042, 0x408145, 0x40c145, 0x414145, 0x41c145, 0x424145, 0x430145, 0x2b813c092047, 0x33813c092047, 0x63813c092047, 0x33815c092047, 0x2b812408e007, 0x63815c092047, 0x33812408e007, 0x63819c092047, 0x63812408e007, 0x33815c09e047, 0x63815c09e047, 0x63819c09e047, 0x33815c08e007, 0x63819c0ae047, 0x63815c08e007, 0x63819c08e007, 0xa303180cc056027011c084006, 0xa303180cc056024011c084006]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00992Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00992Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00992Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 34 [42, 50, 2] (by decide))
  · exact (up h 34 [42, 2, 98] (by decide))
  · exact (up h 34 [50, 2, 98] (by decide))
  · exact (low h 34 [33, 38, 42, 50, 2, 98] (by decide))
  · exact (low h 34 [33, 36, 42, 50, 2, 98] (by decide))
  · exact (low h 34 [33, 36, 38, 50, 2, 98] (by decide))
  · exact (low h 34 [33, 36, 38, 42, 2, 98] (by decide))
  · exact (low h 34 [33, 36, 38, 42, 50, 98] (by decide))
  · exact (bitC h 33 0 0 (by decide))
  · exact (bitC h 33 0 1 (by decide))
  · exact (bitC h 33 0 2 (by decide))
  · exact (bitC h 33 0 3 (by decide))
  · exact (bitC h 33 0 4 (by decide))
  · exact (bitC h 33 0 5 (by decide))
  · exact (up h 35 [36, 39, 43] (by decide))
  · exact (up h 35 [36, 39, 51] (by decide))
  · exact (up h 35 [36, 39, 99] (by decide))
  · exact (up h 35 [36, 43, 51] (by decide))
  · exact (up h 35 [36, 43, 3] (by decide))
  · exact (up h 35 [36, 43, 99] (by decide))
  · exact (up h 35 [36, 51, 3] (by decide))
  · exact (up h 35 [36, 51, 99] (by decide))
  · exact (up h 35 [36, 3, 99] (by decide))
  · exact (up h 35 [39, 43, 51] (by decide))
  · exact (up h 35 [39, 43, 99] (by decide))
  · exact (up h 35 [39, 51, 99] (by decide))
  · exact (up h 35 [43, 51, 3] (by decide))
  · exact (up h 35 [43, 51, 99] (by decide))
  · exact (up h 35 [43, 3, 99] (by decide))
  · exact (up h 35 [51, 3, 99] (by decide))
  · exact (low h 35 [33, 39, 43, 51, 3, 99] (by decide))
  · exact (low h 35 [36, 33, 43, 51, 3, 99] (by decide))
end TripleARoot
