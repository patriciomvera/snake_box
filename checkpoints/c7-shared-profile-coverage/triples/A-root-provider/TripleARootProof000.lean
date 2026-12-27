import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R00000Words : List Nat := [0xe, 0x8e, 0x52, 0xd2, 0x62, 0xe2, 0x9801c00a003, 0x11801c00a003, 0x41801c00a003, 0x9802c00a003, 0x11802c00a003, 0x41802c00a003, 0x11804c00a003, 0x41804c00a003, 0x41808c00a003, 0x11804c00e003, 0x41804c00e003, 0x41808c00e003, 0x11804c016003, 0x41804c016003, 0x41808c016003, 0x41808c026003, 0x810208084022009002800c003, 0x8102080840220090028008003, 0x8102080840220090018008003, 0x8102080840120050018008003, 0x8101080440120050018008003, 0x404103, 0x40a203, 0x40c103, 0x412207, 0x414103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00000Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00000Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00000Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pinC h 6 0 (by decide))
  · exact (pinC h 6 1 (by decide))
  · exact (pinC h 40 0 (by decide))
  · exact (pinC h 40 1 (by decide))
  · exact (pinC h 48 0 (by decide))
  · exact (pinC h 48 1 (by decide))
  · exact (up h 1 [2, 3, 9] (by decide))
  · exact (up h 1 [2, 3, 17] (by decide))
  · exact (up h 1 [2, 3, 65] (by decide))
  · exact (up h 1 [2, 5, 9] (by decide))
  · exact (up h 1 [2, 5, 17] (by decide))
  · exact (up h 1 [2, 5, 65] (by decide))
  · exact (up h 1 [2, 9, 17] (by decide))
  · exact (up h 1 [2, 9, 65] (by decide))
  · exact (up h 1 [2, 17, 65] (by decide))
  · exact (up h 1 [3, 9, 17] (by decide))
  · exact (up h 1 [3, 9, 65] (by decide))
  · exact (up h 1 [3, 17, 65] (by decide))
  · exact (up h 1 [5, 9, 17] (by decide))
  · exact (up h 1 [5, 9, 65] (by decide))
  · exact (up h 1 [5, 17, 65] (by decide))
  · exact (up h 1 [9, 17, 65] (by decide))
  · exact (low h 1 [3, 5, 9, 17, 33, 65] (by decide))
  · exact (low h 1 [2, 5, 9, 17, 33, 65] (by decide))
  · exact (low h 1 [2, 3, 9, 17, 33, 65] (by decide))
  · exact (low h 1 [2, 3, 5, 9, 33, 65] (by decide))
  · exact (low h 1 [2, 3, 5, 9, 17, 33] (by decide))
  · exact (bitC h 0 0 0 (by decide))
  · exact (conC h 0 (by decide))
  · exact (bitC h 0 0 1 (by decide))
  · exact (conC h 1 (by decide))
  · exact (bitC h 0 0 2 (by decide))
def R00032Words : List Nat := [0x41a20b, 0x41c103, 0x42220f, 0x424103, 0x42c103, 0x6802400a003, 0xa802400a003, 0x12802400a003, 0x22802400a003, 0x42802400a003, 0xa803400a003, 0x12803400a003, 0x22803400a003, 0x42803400a003, 0x12805400a003, 0x22805400a003, 0x42805400a003, 0x22809400a003, 0x42809400a003, 0x42811400a003, 0xa8034012005, 0x128034012005, 0x228034012005, 0x428034012005, 0x128054012005, 0x228054012005, 0x428054012005, 0x228094012005, 0x428094012005, 0x428114012005, 0x12805401a005, 0x22805401a005]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00032Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00032Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00032Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (conC h 2 (by decide))
  · exact (bitC h 0 0 3 (by decide))
  · exact (conC h 3 (by decide))
  · exact (bitC h 0 0 4 (by decide))
  · exact (bitC h 0 0 5 (by decide))
  · exact (up h 2 [1, 4, 6] (by decide))
  · exact (up h 2 [1, 4, 10] (by decide))
  · exact (up h 2 [1, 4, 18] (by decide))
  · exact (up h 2 [1, 4, 34] (by decide))
  · exact (up h 2 [1, 4, 66] (by decide))
  · exact (up h 2 [1, 6, 10] (by decide))
  · exact (up h 2 [1, 6, 18] (by decide))
  · exact (up h 2 [1, 6, 34] (by decide))
  · exact (up h 2 [1, 6, 66] (by decide))
  · exact (up h 2 [1, 10, 18] (by decide))
  · exact (up h 2 [1, 10, 34] (by decide))
  · exact (up h 2 [1, 10, 66] (by decide))
  · exact (up h 2 [1, 18, 34] (by decide))
  · exact (up h 2 [1, 18, 66] (by decide))
  · exact (up h 2 [1, 34, 66] (by decide))
  · exact (up h 2 [4, 6, 10] (by decide))
  · exact (up h 2 [4, 6, 18] (by decide))
  · exact (up h 2 [4, 6, 34] (by decide))
  · exact (up h 2 [4, 6, 66] (by decide))
  · exact (up h 2 [4, 10, 18] (by decide))
  · exact (up h 2 [4, 10, 34] (by decide))
  · exact (up h 2 [4, 10, 66] (by decide))
  · exact (up h 2 [4, 18, 34] (by decide))
  · exact (up h 2 [4, 18, 66] (by decide))
  · exact (up h 2 [4, 34, 66] (by decide))
  · exact (up h 2 [6, 10, 18] (by decide))
  · exact (up h 2 [6, 10, 34] (by decide))
def R00064Words : List Nat := [0x42805401a005, 0x22809401a005, 0x42809401a005, 0x42811401a005, 0x22809402a005, 0x42809402a005, 0x42811402a005, 0x42811404a005, 0x21008802400a0030010005, 0x21008802400a003000a002, 0x21008802400a002000a002, 0x210088024006002000a002, 0x210088014006002000a002, 0x210048014006002000a002, 0x110048014006002000a002, 0x7802400e003, 0xb803c012007, 0x13803c012007, 0x23803c012007, 0xb803c00e003, 0x13803c00e003, 0x23803c00e003, 0x13805c01e007, 0x23805c01e007, 0x43805c01e007, 0x23809c01e007, 0x21808c02600b002000e002, 0xc802400e005, 0x14802400e005, 0x24802400e005, 0x44802400e005, 0x148064012007]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00064Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00064Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00064Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 2 [6, 10, 66] (by decide))
  · exact (up h 2 [6, 18, 34] (by decide))
  · exact (up h 2 [6, 18, 66] (by decide))
  · exact (up h 2 [6, 34, 66] (by decide))
  · exact (up h 2 [10, 18, 34] (by decide))
  · exact (up h 2 [10, 18, 66] (by decide))
  · exact (up h 2 [10, 34, 66] (by decide))
  · exact (up h 2 [18, 34, 66] (by decide))
  · exact (low h 2 [4, 6, 10, 18, 34, 66] (by decide))
  · exact (low h 2 [1, 6, 10, 18, 34, 66] (by decide))
  · exact (low h 2 [1, 4, 10, 18, 34, 66] (by decide))
  · exact (low h 2 [1, 4, 6, 18, 34, 66] (by decide))
  · exact (low h 2 [1, 4, 6, 10, 34, 66] (by decide))
  · exact (low h 2 [1, 4, 6, 10, 18, 66] (by decide))
  · exact (low h 2 [1, 4, 6, 10, 18, 34] (by decide))
  · exact (up h 3 [4, 1, 7] (by decide))
  · exact (up h 3 [4, 7, 11] (by decide))
  · exact (up h 3 [4, 7, 19] (by decide))
  · exact (up h 3 [4, 7, 35] (by decide))
  · exact (up h 3 [1, 7, 11] (by decide))
  · exact (up h 3 [1, 7, 19] (by decide))
  · exact (up h 3 [1, 7, 35] (by decide))
  · exact (up h 3 [7, 11, 19] (by decide))
  · exact (up h 3 [7, 11, 35] (by decide))
  · exact (up h 3 [7, 11, 67] (by decide))
  · exact (up h 3 [7, 19, 35] (by decide))
  · exact (low h 3 [4, 1, 11, 19, 35, 67] (by decide))
  · exact (up h 4 [3, 2, 12] (by decide))
  · exact (up h 4 [3, 2, 20] (by decide))
  · exact (up h 4 [3, 2, 36] (by decide))
  · exact (up h 4 [3, 2, 68] (by decide))
  · exact (up h 4 [3, 12, 20] (by decide))
def R00096Words : List Nat := [0x248064012007, 0x2480a4012007, 0xc8044012005, 0x148044012005, 0x248044012005, 0x148064012005, 0x248064012005, 0x448064012005, 0x2480a4012005, 0x4480a4012005, 0x448124012005, 0x148064022009, 0x248064022009, 0x2480a4022009, 0x2480a4032009, 0x4480a4032009, 0x448124032009, 0x448124052009, 0x84022009002800c0040012004, 0x84022009002800c0040012006, 0x840220090028008002400c004, 0x840220090018008002400c004, 0x840220050018008002400c004, 0x408109, 0x410109, 0x414109, 0x41c109, 0x424109, 0x42c109, 0x78034016003, 0xd803c01a00b, 0x15803c01a00b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00096Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00096Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00096Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 4 [3, 12, 36] (by decide))
  · exact (up h 4 [3, 20, 36] (by decide))
  · exact (up h 4 [2, 8, 12] (by decide))
  · exact (up h 4 [2, 8, 20] (by decide))
  · exact (up h 4 [2, 8, 36] (by decide))
  · exact (up h 4 [2, 12, 20] (by decide))
  · exact (up h 4 [2, 12, 36] (by decide))
  · exact (up h 4 [2, 12, 68] (by decide))
  · exact (up h 4 [2, 20, 36] (by decide))
  · exact (up h 4 [2, 20, 68] (by decide))
  · exact (up h 4 [2, 36, 68] (by decide))
  · exact (up h 4 [8, 12, 20] (by decide))
  · exact (up h 4 [8, 12, 36] (by decide))
  · exact (up h 4 [8, 20, 36] (by decide))
  · exact (up h 4 [12, 20, 36] (by decide))
  · exact (up h 4 [12, 20, 68] (by decide))
  · exact (up h 4 [12, 36, 68] (by decide))
  · exact (up h 4 [20, 36, 68] (by decide))
  · exact (low h 4 [2, 8, 12, 20, 36, 68] (by decide))
  · exact (low h 4 [3, 8, 12, 20, 36, 68] (by decide))
  · exact (low h 4 [3, 2, 8, 20, 36, 68] (by decide))
  · exact (low h 4 [3, 2, 8, 12, 36, 68] (by decide))
  · exact (low h 4 [3, 2, 8, 12, 20, 68] (by decide))
  · exact (bitC h 3 0 0 (by decide))
  · exact (bitC h 3 0 1 (by decide))
  · exact (bitC h 3 0 2 (by decide))
  · exact (bitC h 3 0 3 (by decide))
  · exact (bitC h 3 0 4 (by decide))
  · exact (bitC h 3 0 5 (by decide))
  · exact (up h 5 [6, 7, 1] (by decide))
  · exact (up h 5 [6, 7, 13] (by decide))
  · exact (up h 5 [6, 7, 21] (by decide))
def R00128Words : List Nat := [0x25803c01a00b, 0x45803c01a00b, 0xd803c016003, 0x15803c016003, 0x25803c016003, 0x15806c01e00b, 0x25806c01e00b, 0x2580ac01e00b, 0x22809402a00d0030016002, 0xe8034016005, 0x168034016005, 0x268034016005, 0x16807401a00b, 0x26807401a00b, 0x2680b401a00b, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0x16807402200d, 0x26807402200d, 0x2680b402200d, 0x16807401a005, 0x26807401a005, 0x46807401a005, 0x2680b401a005, 0x4680b401a005, 0x2680b403a00d, 0x4680b403a00d, 0x86023009802c00e004001a00a, 0x86023009802c0080034014004, 0x86023009801c0080034014004, 0x86023005801c0080034014004]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00128Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00128Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00128Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 5 [6, 7, 37] (by decide))
  · exact (up h 5 [6, 7, 69] (by decide))
  · exact (up h 5 [7, 1, 13] (by decide))
  · exact (up h 5 [7, 1, 21] (by decide))
  · exact (up h 5 [7, 1, 37] (by decide))
  · exact (up h 5 [7, 13, 21] (by decide))
  · exact (up h 5 [7, 13, 37] (by decide))
  · exact (up h 5 [7, 21, 37] (by decide))
  · exact (low h 5 [6, 1, 13, 21, 37, 69] (by decide))
  · exact (up h 6 [5, 2, 14] (by decide))
  · exact (up h 6 [5, 2, 22] (by decide))
  · exact (up h 6 [5, 2, 38] (by decide))
  · exact (up h 6 [5, 14, 22] (by decide))
  · exact (up h 6 [5, 14, 38] (by decide))
  · exact (up h 6 [5, 22, 38] (by decide))
  · exact (up h 6 [8, 2, 14] (by decide))
  · exact (up h 6 [8, 2, 22] (by decide))
  · exact (up h 6 [8, 2, 38] (by decide))
  · exact (up h 6 [8, 14, 22] (by decide))
  · exact (up h 6 [8, 14, 38] (by decide))
  · exact (up h 6 [8, 22, 38] (by decide))
  · exact (up h 6 [2, 14, 22] (by decide))
  · exact (up h 6 [2, 14, 38] (by decide))
  · exact (up h 6 [2, 14, 70] (by decide))
  · exact (up h 6 [2, 22, 38] (by decide))
  · exact (up h 6 [2, 22, 70] (by decide))
  · exact (up h 6 [14, 22, 38] (by decide))
  · exact (up h 6 [14, 22, 70] (by decide))
  · exact (low h 6 [5, 8, 14, 22, 38, 70] (by decide))
  · exact (low h 6 [5, 8, 2, 22, 38, 70] (by decide))
  · exact (low h 6 [5, 8, 2, 14, 38, 70] (by decide))
  · exact (low h 6 [5, 8, 2, 14, 22, 70] (by decide))
def R00160Words : List Nat := [0x40810d, 0x40c10d, 0x41810d, 0x41c10d, 0x42410d, 0x42c10d, 0x47804401e00b, 0x47804401e007, 0x47807c02200f, 0x4780bc02200f, 0x47813c02200f, 0x47803c016007, 0x47807c01e00b, 0x4780bc01e00b, 0x47813c01e00b, 0x47807c01e007, 0x4780bc01e007, 0x47813c01e007, 0x4780bc03e00f, 0x47813c03e00f, 0x47813c05e00f, 0x8803c01a009, 0x10804401e00d, 0x18804401e00d, 0x28804401e00d, 0x10804401e009, 0x18804401e009, 0x28804401e009, 0x18808402200f, 0x28808402200f, 0x2880c402200f, 0x2400a00300100044018008]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00160Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00160Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00160Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 5 0 0 (by decide))
  · exact (bitC h 5 0 1 (by decide))
  · exact (bitC h 5 0 2 (by decide))
  · exact (bitC h 5 0 3 (by decide))
  · exact (bitC h 5 0 4 (by decide))
  · exact (bitC h 5 0 5 (by decide))
  · exact (up h 7 [8, 5, 71] (by decide))
  · exact (up h 7 [8, 3, 71] (by decide))
  · exact (up h 7 [8, 15, 71] (by decide))
  · exact (up h 7 [8, 23, 71] (by decide))
  · exact (up h 7 [8, 39, 71] (by decide))
  · exact (up h 7 [5, 3, 71] (by decide))
  · exact (up h 7 [5, 15, 71] (by decide))
  · exact (up h 7 [5, 23, 71] (by decide))
  · exact (up h 7 [5, 39, 71] (by decide))
  · exact (up h 7 [3, 15, 71] (by decide))
  · exact (up h 7 [3, 23, 71] (by decide))
  · exact (up h 7 [3, 39, 71] (by decide))
  · exact (up h 7 [15, 23, 71] (by decide))
  · exact (up h 7 [15, 39, 71] (by decide))
  · exact (up h 7 [23, 39, 71] (by decide))
  · exact (up h 8 [7, 6, 4] (by decide))
  · exact (up h 8 [7, 6, 16] (by decide))
  · exact (up h 8 [7, 6, 24] (by decide))
  · exact (up h 8 [7, 6, 40] (by decide))
  · exact (up h 8 [7, 4, 16] (by decide))
  · exact (up h 8 [7, 4, 24] (by decide))
  · exact (up h 8 [7, 4, 40] (by decide))
  · exact (up h 8 [7, 16, 24] (by decide))
  · exact (up h 8 [7, 16, 40] (by decide))
  · exact (up h 8 [7, 24, 40] (by decide))
  · exact (low h 8 [6, 4, 16, 24, 40, 72] (by decide))
def R00192Words : List Nat := [0x29805c02a013, 0x29806c02a013, 0x298054026003, 0x2980cc02a013, 0x29806c02e013, 0x29805c026003, 0x2980cc02e013, 0x29806c026003, 0x2980cc036013, 0x2980cc026003, 0x24806401a00b0050026002, 0xe806402a013, 0xc8054026005, 0x1a806402a013, 0xe8054026005, 0x1a807402a013, 0x1a8054026005, 0xe806402a005, 0x1a8074032015, 0x2a8074032015, 0x4a8074032015, 0x1a806402a005, 0x2a806402a005, 0x4a806402a005, 0x2a80d4032015, 0x1a807402a005, 0x2a807402a005, 0x4a807402a005, 0x2a80d403a015, 0x2a80d402a005, 0x8a02500a803400e006002a004, 0x8a02500a803400e0054024004]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00192Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00192Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00192Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 9 [10, 11, 41] (by decide))
  · exact (up h 9 [10, 13, 41] (by decide))
  · exact (up h 9 [10, 1, 41] (by decide))
  · exact (up h 9 [10, 25, 41] (by decide))
  · exact (up h 9 [11, 13, 41] (by decide))
  · exact (up h 9 [11, 1, 41] (by decide))
  · exact (up h 9 [11, 25, 41] (by decide))
  · exact (up h 9 [13, 1, 41] (by decide))
  · exact (up h 9 [13, 25, 41] (by decide))
  · exact (up h 9 [1, 25, 41] (by decide))
  · exact (low h 9 [10, 11, 13, 1, 25, 73] (by decide))
  · exact (up h 10 [9, 12, 14] (by decide))
  · exact (up h 10 [9, 12, 2] (by decide))
  · exact (up h 10 [9, 12, 26] (by decide))
  · exact (up h 10 [9, 14, 2] (by decide))
  · exact (up h 10 [9, 14, 26] (by decide))
  · exact (up h 10 [9, 2, 26] (by decide))
  · exact (up h 10 [12, 14, 2] (by decide))
  · exact (up h 10 [12, 14, 26] (by decide))
  · exact (up h 10 [12, 14, 42] (by decide))
  · exact (up h 10 [12, 14, 74] (by decide))
  · exact (up h 10 [12, 2, 26] (by decide))
  · exact (up h 10 [12, 2, 42] (by decide))
  · exact (up h 10 [12, 2, 74] (by decide))
  · exact (up h 10 [12, 26, 42] (by decide))
  · exact (up h 10 [14, 2, 26] (by decide))
  · exact (up h 10 [14, 2, 42] (by decide))
  · exact (up h 10 [14, 2, 74] (by decide))
  · exact (up h 10 [14, 26, 42] (by decide))
  · exact (up h 10 [2, 26, 42] (by decide))
  · exact (low h 10 [12, 14, 2, 26, 42, 74] (by decide))
  · exact (low h 10 [9, 14, 2, 26, 42, 74] (by decide))
def R00224Words : List Nat := [0x8a02500a803400c0054024004, 0x8a02500a803400e006002a012, 0x8a02500a801c00c0054024004, 0x408115, 0x40c115, 0x414115, 0x420115, 0x424115, 0x42c115, 0xf806402e013, 0xc805c026007, 0x1b806402e013, 0x4b806402e013, 0x1b807c032017, 0x2b807c032017, 0x4b807c032017, 0x1b806402e007, 0x2b806402e007, 0x4b806402e007, 0x2b80dc032017, 0x4b80dc032017, 0x4b815c032017, 0x1b807c02e013, 0x1b805c026007, 0x4b805c026007, 0x4b80dc02e013, 0x2b80dc03e017, 0x4b80dc03e017, 0x2b80dc02e007, 0x4b80dc02e007, 0x4b815c02e007, 0x4b815c06e017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00224Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00224Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00224Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 10 [9, 12, 2, 26, 42, 74] (by decide))
  · exact (low h 10 [9, 12, 14, 26, 42, 74] (by decide))
  · exact (low h 10 [9, 12, 14, 2, 42, 74] (by decide))
  · exact (bitC h 9 0 0 (by decide))
  · exact (bitC h 9 0 1 (by decide))
  · exact (bitC h 9 0 2 (by decide))
  · exact (bitC h 9 0 3 (by decide))
  · exact (bitC h 9 0 4 (by decide))
  · exact (bitC h 9 0 5 (by decide))
  · exact (up h 11 [12, 9, 15] (by decide))
  · exact (up h 11 [12, 9, 3] (by decide))
  · exact (up h 11 [12, 9, 27] (by decide))
  · exact (up h 11 [12, 9, 75] (by decide))
  · exact (up h 11 [12, 15, 27] (by decide))
  · exact (up h 11 [12, 15, 43] (by decide))
  · exact (up h 11 [12, 15, 75] (by decide))
  · exact (up h 11 [12, 3, 27] (by decide))
  · exact (up h 11 [12, 3, 43] (by decide))
  · exact (up h 11 [12, 3, 75] (by decide))
  · exact (up h 11 [12, 27, 43] (by decide))
  · exact (up h 11 [12, 27, 75] (by decide))
  · exact (up h 11 [12, 43, 75] (by decide))
  · exact (up h 11 [9, 15, 27] (by decide))
  · exact (up h 11 [9, 3, 27] (by decide))
  · exact (up h 11 [9, 3, 75] (by decide))
  · exact (up h 11 [9, 27, 75] (by decide))
  · exact (up h 11 [15, 27, 43] (by decide))
  · exact (up h 11 [15, 27, 75] (by decide))
  · exact (up h 11 [3, 27, 43] (by decide))
  · exact (up h 11 [3, 27, 75] (by decide))
  · exact (up h 11 [3, 43, 75] (by decide))
  · exact (up h 11 [27, 43, 75] (by decide))
end TripleARoot
