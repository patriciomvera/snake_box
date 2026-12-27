import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R01024Words : List Nat := [0xa303180cc04e024011c084006, 0xa303180ac04e024011c084006, 0xa303180cc056027012008e042, 0xa301980ac04e024011c084006, 0x404147, 0x410147, 0x414147, 0x41c147, 0x424147, 0x430147, 0x28812408e045, 0x2c812408e045, 0x34812408e045, 0x24811c08a009, 0x64812408e045, 0x2c8144092047, 0x348144092047, 0x28812408e009, 0x648144092047, 0x348164092047, 0x2c812408e009, 0x648164092047, 0x34812408e009, 0x6481a4092047, 0x64812408e009, 0x2c8144092045, 0x348144092045, 0x28812408a009, 0x648144092045, 0x348164092045, 0x2c812408a009, 0x648164092045]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01024Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01024Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01024Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 35 [36, 33, 39, 51, 3, 99] (by decide))
  · exact (low h 35 [36, 33, 39, 43, 3, 99] (by decide))
  · exact (low h 35 [36, 33, 39, 43, 51, 99] (by decide))
  · exact (low h 35 [36, 33, 39, 43, 51, 3] (by decide))
  · exact (bitC h 34 0 0 (by decide))
  · exact (bitC h 34 0 1 (by decide))
  · exact (bitC h 34 0 2 (by decide))
  · exact (bitC h 34 0 3 (by decide))
  · exact (bitC h 34 0 4 (by decide))
  · exact (bitC h 34 0 5 (by decide))
  · exact (up h 36 [35, 34, 40] (by decide))
  · exact (up h 36 [35, 34, 44] (by decide))
  · exact (up h 36 [35, 34, 52] (by decide))
  · exact (up h 36 [35, 34, 4] (by decide))
  · exact (up h 36 [35, 34, 100] (by decide))
  · exact (up h 36 [35, 40, 44] (by decide))
  · exact (up h 36 [35, 40, 52] (by decide))
  · exact (up h 36 [35, 40, 4] (by decide))
  · exact (up h 36 [35, 40, 100] (by decide))
  · exact (up h 36 [35, 44, 52] (by decide))
  · exact (up h 36 [35, 44, 4] (by decide))
  · exact (up h 36 [35, 44, 100] (by decide))
  · exact (up h 36 [35, 52, 4] (by decide))
  · exact (up h 36 [35, 52, 100] (by decide))
  · exact (up h 36 [35, 4, 100] (by decide))
  · exact (up h 36 [34, 40, 44] (by decide))
  · exact (up h 36 [34, 40, 52] (by decide))
  · exact (up h 36 [34, 40, 4] (by decide))
  · exact (up h 36 [34, 40, 100] (by decide))
  · exact (up h 36 [34, 44, 52] (by decide))
  · exact (up h 36 [34, 44, 4] (by decide))
  · exact (up h 36 [34, 44, 100] (by decide))
def R01056Words : List Nat := [0x34812408a009, 0x6481a4092045, 0x64812408a009, 0x3481640a2049, 0x2c8144092009, 0x6481640a2049, 0x348144092009, 0x6481a40a2049, 0x648144092009, 0x348164092009, 0x6481a40b2049, 0x648164092009, 0x6481a4092009, 0x3200d00580280124088008, 0x3200d0058028012408c008, 0x3200d00580248118088008, 0x3200d00500248118088008, 0x3200b00500248118088008, 0x3200d0058028012408c044, 0x1a00b00500248118088008, 0x2d813c09a04b, 0x35813c09a04b, 0x65813c09a04b, 0x35816c09a04b, 0x2d813409600b, 0x65816c09a04b, 0x35813409600b, 0x6581ac09a04b, 0x65813409600b, 0x35816c09e04b, 0x65816c09e04b, 0x6581ac09e04b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01056Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01056Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01056Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 36 [34, 52, 4] (by decide))
  · exact (up h 36 [34, 52, 100] (by decide))
  · exact (up h 36 [34, 4, 100] (by decide))
  · exact (up h 36 [40, 44, 52] (by decide))
  · exact (up h 36 [40, 44, 4] (by decide))
  · exact (up h 36 [40, 44, 100] (by decide))
  · exact (up h 36 [40, 52, 4] (by decide))
  · exact (up h 36 [40, 52, 100] (by decide))
  · exact (up h 36 [40, 4, 100] (by decide))
  · exact (up h 36 [44, 52, 4] (by decide))
  · exact (up h 36 [44, 52, 100] (by decide))
  · exact (up h 36 [44, 4, 100] (by decide))
  · exact (up h 36 [52, 4, 100] (by decide))
  · exact (low h 36 [34, 40, 44, 52, 4, 100] (by decide))
  · exact (low h 36 [35, 40, 44, 52, 4, 100] (by decide))
  · exact (low h 36 [35, 34, 44, 52, 4, 100] (by decide))
  · exact (low h 36 [35, 34, 40, 52, 4, 100] (by decide))
  · exact (low h 36 [35, 34, 40, 44, 4, 100] (by decide))
  · exact (low h 36 [35, 34, 40, 44, 52, 100] (by decide))
  · exact (low h 36 [35, 34, 40, 44, 52, 4] (by decide))
  · exact (up h 37 [38, 39, 45] (by decide))
  · exact (up h 37 [38, 39, 53] (by decide))
  · exact (up h 37 [38, 39, 101] (by decide))
  · exact (up h 37 [38, 45, 53] (by decide))
  · exact (up h 37 [38, 45, 5] (by decide))
  · exact (up h 37 [38, 45, 101] (by decide))
  · exact (up h 37 [38, 53, 5] (by decide))
  · exact (up h 37 [38, 53, 101] (by decide))
  · exact (up h 37 [38, 5, 101] (by decide))
  · exact (up h 37 [39, 45, 53] (by decide))
  · exact (up h 37 [39, 45, 101] (by decide))
  · exact (up h 37 [39, 53, 101] (by decide))
def R01088Words : List Nat := [0x35816c09600b, 0x6581ac0b604b, 0x65816c09600b, 0x6581ac09600b, 0xa503280d405a027012c08400a, 0xa503280d404e026012c08400a, 0xa503280b404e026012c08400a, 0xa503280d405a0270130096042, 0xa501a80b404e026012c08400a, 0x40414b, 0x40c14b, 0x41814b, 0x41c14b, 0x42414b, 0x43014b, 0x288134096045, 0x2e814409a04b, 0x36814409a04b, 0x28813409600d, 0x66814409a04b, 0x2e8134096045, 0x368134096045, 0x26812c08a00d, 0x668134096045, 0x36817409a04b, 0x2e813409600d, 0x66817409a04b, 0x36813409600d, 0x6681b409a04b, 0x66813409600d, 0x2e814409a045, 0x36814409a045]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01088Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01088Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01088Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 37 [45, 53, 5] (by decide))
  · exact (up h 37 [45, 53, 101] (by decide))
  · exact (up h 37 [45, 5, 101] (by decide))
  · exact (up h 37 [53, 5, 101] (by decide))
  · exact (low h 37 [39, 33, 45, 53, 5, 101] (by decide))
  · exact (low h 37 [38, 39, 33, 53, 5, 101] (by decide))
  · exact (low h 37 [38, 39, 33, 45, 5, 101] (by decide))
  · exact (low h 37 [38, 39, 33, 45, 53, 101] (by decide))
  · exact (low h 37 [38, 39, 33, 45, 53, 5] (by decide))
  · exact (bitC h 36 0 0 (by decide))
  · exact (bitC h 36 0 1 (by decide))
  · exact (bitC h 36 0 2 (by decide))
  · exact (bitC h 36 0 3 (by decide))
  · exact (bitC h 36 0 4 (by decide))
  · exact (bitC h 36 0 5 (by decide))
  · exact (up h 38 [37, 40, 34] (by decide))
  · exact (up h 38 [37, 40, 46] (by decide))
  · exact (up h 38 [37, 40, 54] (by decide))
  · exact (up h 38 [37, 40, 6] (by decide))
  · exact (up h 38 [37, 40, 102] (by decide))
  · exact (up h 38 [37, 34, 46] (by decide))
  · exact (up h 38 [37, 34, 54] (by decide))
  · exact (up h 38 [37, 34, 6] (by decide))
  · exact (up h 38 [37, 34, 102] (by decide))
  · exact (up h 38 [37, 46, 54] (by decide))
  · exact (up h 38 [37, 46, 6] (by decide))
  · exact (up h 38 [37, 46, 102] (by decide))
  · exact (up h 38 [37, 54, 6] (by decide))
  · exact (up h 38 [37, 54, 102] (by decide))
  · exact (up h 38 [37, 6, 102] (by decide))
  · exact (up h 38 [40, 34, 46] (by decide))
  · exact (up h 38 [40, 34, 54] (by decide))
def R01120Words : List Nat := [0x28813408a00d, 0x66814409a045, 0x3681740a204d, 0x2e814409a00d, 0x6681740a204d, 0x36814409a00d, 0x6681b40a204d, 0x66814409a00d, 0x36817409a045, 0x2e813408a00d, 0x66817409a045, 0x36813408a00d, 0x6681b409a045, 0x66813408a00d, 0x36817409a00d, 0x6681b40ba04d, 0x66817409a00d, 0x6681b409a00d, 0x3300d805c028013408800c, 0x3300d805c026812808800c, 0x3300d805c028013409400c, 0x3300d8050026812808800c, 0x3300b8050026812808800c, 0x3300d805c0280134094044, 0x1b00b8050026812808800c, 0x28813c09600f, 0x28813c08e00f, 0x2f814409e00f, 0x37814409e00f, 0x27812c08e00f, 0x2f813c09600f, 0x37813c09600f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01120Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01120Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01120Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 38 [40, 34, 6] (by decide))
  · exact (up h 38 [40, 34, 102] (by decide))
  · exact (up h 38 [40, 46, 54] (by decide))
  · exact (up h 38 [40, 46, 6] (by decide))
  · exact (up h 38 [40, 46, 102] (by decide))
  · exact (up h 38 [40, 54, 6] (by decide))
  · exact (up h 38 [40, 54, 102] (by decide))
  · exact (up h 38 [40, 6, 102] (by decide))
  · exact (up h 38 [34, 46, 54] (by decide))
  · exact (up h 38 [34, 46, 6] (by decide))
  · exact (up h 38 [34, 46, 102] (by decide))
  · exact (up h 38 [34, 54, 6] (by decide))
  · exact (up h 38 [34, 54, 102] (by decide))
  · exact (up h 38 [34, 6, 102] (by decide))
  · exact (up h 38 [46, 54, 6] (by decide))
  · exact (up h 38 [46, 54, 102] (by decide))
  · exact (up h 38 [46, 6, 102] (by decide))
  · exact (up h 38 [54, 6, 102] (by decide))
  · exact (low h 38 [40, 34, 46, 54, 6, 102] (by decide))
  · exact (low h 38 [37, 34, 46, 54, 6, 102] (by decide))
  · exact (low h 38 [37, 40, 46, 54, 6, 102] (by decide))
  · exact (low h 38 [37, 40, 34, 54, 6, 102] (by decide))
  · exact (low h 38 [37, 40, 34, 46, 6, 102] (by decide))
  · exact (low h 38 [37, 40, 34, 46, 54, 102] (by decide))
  · exact (low h 38 [37, 40, 34, 46, 54, 6] (by decide))
  · exact (up h 39 [40, 37, 7] (by decide))
  · exact (up h 39 [40, 35, 7] (by decide))
  · exact (up h 39 [40, 47, 7] (by decide))
  · exact (up h 39 [40, 55, 7] (by decide))
  · exact (up h 39 [37, 35, 7] (by decide))
  · exact (up h 39 [37, 47, 7] (by decide))
  · exact (up h 39 [37, 55, 7] (by decide))
def R01152Words : List Nat := [0x2f813c08e00f, 0x37813c08e00f, 0x37817c09e00f, 0x3380dc05e028013c094046, 0x28813c09a049, 0x30814409e04d, 0x38814409e04d, 0x30814409e049, 0x38814409e049, 0x68814409e049, 0x3881840a204f, 0x6881840a204f, 0x6881c40a204f, 0x30814409a049, 0x38814409a049, 0x288134092011, 0x68814409a049, 0x3881840a204d, 0x30814409a011, 0x6881840a204d, 0x38814409a011, 0x6881c40a204d, 0x3881840a2049, 0x308144092011, 0x6881840a2049, 0x388144092011, 0x6881c40a2049, 0x3881840a2011, 0x6881c40c2051, 0xa803400e00600288138090010, 0xa803400e00600288138098010, 0xa803400e00510270130090010]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01152Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01152Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01152Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 39 [35, 47, 7] (by decide))
  · exact (up h 39 [35, 55, 7] (by decide))
  · exact (up h 39 [47, 55, 7] (by decide))
  · exact (low h 39 [40, 37, 35, 47, 55, 103] (by decide))
  · exact (up h 40 [39, 38, 36] (by decide))
  · exact (up h 40 [39, 38, 48] (by decide))
  · exact (up h 40 [39, 38, 56] (by decide))
  · exact (up h 40 [39, 36, 48] (by decide))
  · exact (up h 40 [39, 36, 56] (by decide))
  · exact (up h 40 [39, 36, 104] (by decide))
  · exact (up h 40 [39, 48, 56] (by decide))
  · exact (up h 40 [39, 48, 104] (by decide))
  · exact (up h 40 [39, 56, 104] (by decide))
  · exact (up h 40 [38, 36, 48] (by decide))
  · exact (up h 40 [38, 36, 56] (by decide))
  · exact (up h 40 [38, 36, 8] (by decide))
  · exact (up h 40 [38, 36, 104] (by decide))
  · exact (up h 40 [38, 48, 56] (by decide))
  · exact (up h 40 [38, 48, 8] (by decide))
  · exact (up h 40 [38, 48, 104] (by decide))
  · exact (up h 40 [38, 56, 8] (by decide))
  · exact (up h 40 [38, 56, 104] (by decide))
  · exact (up h 40 [36, 48, 56] (by decide))
  · exact (up h 40 [36, 48, 8] (by decide))
  · exact (up h 40 [36, 48, 104] (by decide))
  · exact (up h 40 [36, 56, 8] (by decide))
  · exact (up h 40 [36, 56, 104] (by decide))
  · exact (up h 40 [48, 56, 8] (by decide))
  · exact (up h 40 [48, 56, 104] (by decide))
  · exact (low h 40 [39, 36, 48, 56, 8, 104] (by decide))
  · exact (low h 40 [39, 38, 48, 56, 8, 104] (by decide))
  · exact (low h 40 [39, 38, 36, 56, 8, 104] (by decide))
def R01184Words : List Nat := [0xa803400c00510270130090010, 0x408151, 0x410151, 0x418151, 0x41c151, 0x424151, 0x430151, 0x69815c0aa053, 0x69816c0aa053, 0x6981540a6013, 0x69816c0ae053, 0x69815c0a6013, 0x69816c0a6013, 0x2e81640aa053, 0x2c81540a6045, 0x3a81640aa053, 0x2c81540a6015, 0x2e81540a6045, 0x3a81740aa053, 0x2e81540a6015, 0x3a81540a6045, 0x2a814c08a015, 0x3a81540a6015, 0x3500e805c02c0154088014, 0x2f81640ae053, 0x2c815c0a6047, 0x3b81640ae053, 0x2c815c0a6017, 0x2f815c0a6047, 0x3b817c0ae053, 0x2f815c0a6017, 0x3b815c0a6047]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01184Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01184Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01184Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 40 [39, 38, 36, 48, 8, 104] (by decide))
  · exact (bitC h 39 0 0 (by decide))
  · exact (bitC h 39 0 1 (by decide))
  · exact (bitC h 39 0 2 (by decide))
  · exact (bitC h 39 0 3 (by decide))
  · exact (bitC h 39 0 4 (by decide))
  · exact (bitC h 39 0 5 (by decide))
  · exact (up h 41 [42, 43, 105] (by decide))
  · exact (up h 41 [42, 45, 105] (by decide))
  · exact (up h 41 [42, 9, 105] (by decide))
  · exact (up h 41 [43, 45, 105] (by decide))
  · exact (up h 41 [43, 9, 105] (by decide))
  · exact (up h 41 [45, 9, 105] (by decide))
  · exact (up h 42 [41, 44, 46] (by decide))
  · exact (up h 42 [41, 44, 34] (by decide))
  · exact (up h 42 [41, 44, 58] (by decide))
  · exact (up h 42 [41, 44, 10] (by decide))
  · exact (up h 42 [41, 46, 34] (by decide))
  · exact (up h 42 [41, 46, 58] (by decide))
  · exact (up h 42 [41, 46, 10] (by decide))
  · exact (up h 42 [41, 34, 58] (by decide))
  · exact (up h 42 [41, 34, 10] (by decide))
  · exact (up h 42 [41, 58, 10] (by decide))
  · exact (low h 42 [44, 46, 34, 58, 10, 106] (by decide))
  · exact (up h 43 [44, 41, 47] (by decide))
  · exact (up h 43 [44, 41, 35] (by decide))
  · exact (up h 43 [44, 41, 59] (by decide))
  · exact (up h 43 [44, 41, 11] (by decide))
  · exact (up h 43 [41, 47, 35] (by decide))
  · exact (up h 43 [41, 47, 59] (by decide))
  · exact (up h 43 [41, 47, 11] (by decide))
  · exact (up h 43 [41, 35, 59] (by decide))
def R01216Words : List Nat := [0x2b814c08e017, 0x3b815c0a6017, 0x3580ec05e02c015c08c016, 0x3081640ae049, 0x3c81840b2057, 0x3081640ae019, 0x6c81840b2057, 0x3c81640ae049, 0x2c815c092019, 0x6c81640ae049, 0x3c81640ae019, 0x6c81e40b2057, 0x3081640aa049, 0x3c81840b2055, 0x3081640aa019, 0x6c81840b2055, 0x3c81640aa049, 0x2c8154092019, 0x3c81640aa019, 0x3c81840b2049, 0x308164092019, 0x6c81840b2049, 0x3c81840b2019, 0x6c81e40c2059, 0x6c81840b2019, 0x3c8164092019, 0x6c81e40b2049, 0x6c8164092019, 0x6c81e40b2019, 0xac03600f005902b0150090018, 0xac03600f006002c81580a8018, 0xac03600c005902b0150090018]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01216Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01216Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01216Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 43 [41, 35, 11] (by decide))
  · exact (up h 43 [41, 59, 11] (by decide))
  · exact (low h 43 [44, 47, 35, 59, 11, 107] (by decide))
  · exact (up h 44 [43, 48, 36] (by decide))
  · exact (up h 44 [43, 48, 60] (by decide))
  · exact (up h 44 [43, 48, 12] (by decide))
  · exact (up h 44 [43, 48, 108] (by decide))
  · exact (up h 44 [43, 36, 60] (by decide))
  · exact (up h 44 [43, 36, 12] (by decide))
  · exact (up h 44 [43, 36, 108] (by decide))
  · exact (up h 44 [43, 60, 12] (by decide))
  · exact (up h 44 [43, 60, 108] (by decide))
  · exact (up h 44 [42, 48, 36] (by decide))
  · exact (up h 44 [42, 48, 60] (by decide))
  · exact (up h 44 [42, 48, 12] (by decide))
  · exact (up h 44 [42, 48, 108] (by decide))
  · exact (up h 44 [42, 36, 60] (by decide))
  · exact (up h 44 [42, 36, 12] (by decide))
  · exact (up h 44 [42, 60, 12] (by decide))
  · exact (up h 44 [48, 36, 60] (by decide))
  · exact (up h 44 [48, 36, 12] (by decide))
  · exact (up h 44 [48, 36, 108] (by decide))
  · exact (up h 44 [48, 60, 12] (by decide))
  · exact (up h 44 [48, 60, 108] (by decide))
  · exact (up h 44 [48, 12, 108] (by decide))
  · exact (up h 44 [36, 60, 12] (by decide))
  · exact (up h 44 [36, 60, 108] (by decide))
  · exact (up h 44 [36, 12, 108] (by decide))
  · exact (up h 44 [60, 12, 108] (by decide))
  · exact (low h 44 [43, 42, 36, 60, 12, 108] (by decide))
  · exact (low h 44 [43, 42, 48, 60, 12, 108] (by decide))
  · exact (low h 44 [43, 42, 48, 36, 12, 108] (by decide))
def R01248Words : List Nat := [0xac03600f006002c81580a8048, 0x408159, 0x410159, 0x414159, 0x420159, 0x424159, 0x430159, 0x2f81740b6053, 0x2e816c0a604b, 0x3d81740b6053, 0x2e816c0a601b, 0x2f816c0a604b, 0x3d817c0b6053, 0x2f816c0a601b, 0x3d816c0a604b, 0x2d814c09601b, 0x3d816c0a601b, 0x3680f405e02e016c09401a, 0x3081740b604d, 0x3e81840ba05b, 0x3081740b601d, 0x6e81840ba05b, 0x3e81740b604d, 0x2e816c09a01d, 0x3e81740b601d, 0x3081740aa04d, 0x3e81840ba055, 0x3081740aa01d, 0x3e81840ba04d, 0x30817409a01d, 0x6e81840ba04d, 0x3e81840ba01d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01248Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01248Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01248Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 44 [43, 42, 48, 36, 60, 108] (by decide))
  · exact (bitC h 43 0 0 (by decide))
  · exact (bitC h 43 0 1 (by decide))
  · exact (bitC h 43 0 2 (by decide))
  · exact (bitC h 43 0 3 (by decide))
  · exact (bitC h 43 0 4 (by decide))
  · exact (bitC h 43 0 5 (by decide))
  · exact (up h 45 [46, 47, 41] (by decide))
  · exact (up h 45 [46, 41, 37] (by decide))
  · exact (up h 45 [46, 41, 61] (by decide))
  · exact (up h 45 [46, 41, 13] (by decide))
  · exact (up h 45 [47, 41, 37] (by decide))
  · exact (up h 45 [47, 41, 61] (by decide))
  · exact (up h 45 [47, 41, 13] (by decide))
  · exact (up h 45 [41, 37, 61] (by decide))
  · exact (up h 45 [41, 37, 13] (by decide))
  · exact (up h 45 [41, 61, 13] (by decide))
  · exact (low h 45 [46, 47, 37, 61, 13, 109] (by decide))
  · exact (up h 46 [45, 48, 38] (by decide))
  · exact (up h 46 [45, 48, 62] (by decide))
  · exact (up h 46 [45, 48, 14] (by decide))
  · exact (up h 46 [45, 48, 110] (by decide))
  · exact (up h 46 [45, 38, 62] (by decide))
  · exact (up h 46 [45, 38, 14] (by decide))
  · exact (up h 46 [45, 62, 14] (by decide))
  · exact (up h 46 [48, 42, 38] (by decide))
  · exact (up h 46 [48, 42, 62] (by decide))
  · exact (up h 46 [48, 42, 14] (by decide))
  · exact (up h 46 [48, 38, 62] (by decide))
  · exact (up h 46 [48, 38, 14] (by decide))
  · exact (up h 46 [48, 38, 110] (by decide))
  · exact (up h 46 [48, 62, 14] (by decide))
end TripleARoot
