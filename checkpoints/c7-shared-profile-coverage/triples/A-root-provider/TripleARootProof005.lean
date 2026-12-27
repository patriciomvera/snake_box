import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R01280Words : List Nat := [0x6e81f40c205d, 0x6e81840ba01d, 0x3e81740aa04d, 0x2e815409a01d, 0x6e81740aa04d, 0x3e81740aa01d, 0x3e817409a01d, 0x6e81f40ba04d, 0x6e817409a01d, 0x6e81f40ba01d, 0xae03700f806002e815009801c, 0xae03700f805d02d015009801c, 0xae03700f806002e81680a801c, 0xae03700c005d02d015009801c, 0xae03700f806002e81680a804c, 0x40815d, 0x40c15d, 0x41815d, 0x42015d, 0x42415d, 0x43015d, 0x30817c0b604f, 0x3f81840be05b, 0x30817c0b601f, 0x6f81840be05b, 0x30817c0ae04f, 0x3f81840be057, 0x30817c0ae01f, 0x6f81840be057, 0x3f81840be04f, 0x6f81840be04f, 0x3f81840be01f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01280Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01280Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01280Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 46 [48, 62, 110] (by decide))
  · exact (up h 46 [48, 14, 110] (by decide))
  · exact (up h 46 [42, 38, 62] (by decide))
  · exact (up h 46 [42, 38, 14] (by decide))
  · exact (up h 46 [42, 38, 110] (by decide))
  · exact (up h 46 [42, 62, 14] (by decide))
  · exact (up h 46 [38, 62, 14] (by decide))
  · exact (up h 46 [38, 62, 110] (by decide))
  · exact (up h 46 [38, 14, 110] (by decide))
  · exact (up h 46 [62, 14, 110] (by decide))
  · exact (low h 46 [48, 42, 38, 62, 14, 110] (by decide))
  · exact (low h 46 [45, 42, 38, 62, 14, 110] (by decide))
  · exact (low h 46 [45, 48, 42, 62, 14, 110] (by decide))
  · exact (low h 46 [45, 48, 42, 38, 14, 110] (by decide))
  · exact (low h 46 [45, 48, 42, 38, 62, 110] (by decide))
  · exact (bitC h 45 0 0 (by decide))
  · exact (bitC h 45 0 1 (by decide))
  · exact (bitC h 45 0 2 (by decide))
  · exact (bitC h 45 0 3 (by decide))
  · exact (bitC h 45 0 4 (by decide))
  · exact (bitC h 45 0 5 (by decide))
  · exact (up h 47 [48, 45, 39] (by decide))
  · exact (up h 47 [48, 45, 63] (by decide))
  · exact (up h 47 [48, 45, 15] (by decide))
  · exact (up h 47 [48, 45, 111] (by decide))
  · exact (up h 47 [48, 43, 39] (by decide))
  · exact (up h 47 [48, 43, 63] (by decide))
  · exact (up h 47 [48, 43, 15] (by decide))
  · exact (up h 47 [48, 43, 111] (by decide))
  · exact (up h 47 [48, 39, 63] (by decide))
  · exact (up h 47 [48, 39, 111] (by decide))
  · exact (up h 47 [48, 63, 15] (by decide))
def R01312Words : List Nat := [0x6f81fc0c205f, 0x6f81840be01f, 0x3f817c0b604f, 0x6f817c0b604f, 0x3f817c0b601f, 0x6f81fc0be05b, 0x3f817c0ae04f, 0x3f817c0ae01f, 0x6f81fc0be057, 0x6f81fc0be04f, 0x6f81fc0be01f, 0xaf03780fc05f02d015809c01e, 0xaf03780fc06002f815809c01e, 0xaf03780fc06002f816809c01e, 0xaf03780c005f02d015809c01e, 0xaf03780fc06002f81680ac04e, 0x40415f, 0x41015f, 0x41815f, 0x42015f, 0x42415f, 0x42a213, 0x43015f, 0x30817c0ba059, 0x30817c0ba051, 0x4081840be05d, 0x30817c0ba021, 0x7081840be05d, 0x30817c0b2051, 0x4081840be059, 0x30817c0b2021, 0x7081840be059]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01312Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01312Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01312Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 47 [48, 63, 111] (by decide))
  · exact (up h 47 [48, 15, 111] (by decide))
  · exact (up h 47 [45, 39, 63] (by decide))
  · exact (up h 47 [45, 39, 111] (by decide))
  · exact (up h 47 [45, 63, 15] (by decide))
  · exact (up h 47 [45, 63, 111] (by decide))
  · exact (up h 47 [43, 39, 63] (by decide))
  · exact (up h 47 [43, 63, 15] (by decide))
  · exact (up h 47 [43, 63, 111] (by decide))
  · exact (up h 47 [39, 63, 111] (by decide))
  · exact (up h 47 [63, 15, 111] (by decide))
  · exact (low h 47 [45, 43, 39, 63, 15, 111] (by decide))
  · exact (low h 47 [48, 43, 39, 63, 15, 111] (by decide))
  · exact (low h 47 [48, 45, 39, 63, 15, 111] (by decide))
  · exact (low h 47 [48, 45, 43, 39, 15, 111] (by decide))
  · exact (low h 47 [48, 45, 43, 39, 63, 111] (by decide))
  · exact (bitC h 46 0 0 (by decide))
  · exact (bitC h 46 0 1 (by decide))
  · exact (bitC h 46 0 2 (by decide))
  · exact (bitC h 46 0 3 (by decide))
  · exact (bitC h 46 0 4 (by decide))
  · exact (conC h 4 (by decide))
  · exact (bitC h 46 0 5 (by decide))
  · exact (up h 48 [47, 46, 44] (by decide))
  · exact (up h 48 [47, 46, 40] (by decide))
  · exact (up h 48 [47, 46, 64] (by decide))
  · exact (up h 48 [47, 46, 16] (by decide))
  · exact (up h 48 [47, 46, 112] (by decide))
  · exact (up h 48 [47, 44, 40] (by decide))
  · exact (up h 48 [47, 44, 64] (by decide))
  · exact (up h 48 [47, 44, 16] (by decide))
  · exact (up h 48 [47, 44, 112] (by decide))
def R01344Words : List Nat := [0x4081840be051, 0x30817c0a2021, 0x7081840be051, 0x4081840be021, 0x7082040c205f, 0x7081840be021, 0x3081740b2051, 0x4081840ba059, 0x3081740b2021, 0x7081840ba059, 0x4081840ba051, 0x3081740a2021, 0x7081840ba051, 0x4081840ba021, 0x7082040c205d, 0x7081840ba021, 0x4081840b2051, 0x3081640a2021, 0x7081840b2051, 0x4081840b2021, 0x7082040c2059, 0x7081840b2021, 0x4081840a2021, 0x7082040c2051, 0x7081840a2021, 0x7082040c2021, 0x38010006102e01600a0020, 0x38010006102f01600a0020, 0x38010006102f01700a0020, 0x38010006102f01700b0020, 0x3800c205e02e01600a0020, 0x38010006102f01700b0050]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01344Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01344Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01344Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 48 [47, 40, 64] (by decide))
  · exact (up h 48 [47, 40, 16] (by decide))
  · exact (up h 48 [47, 40, 112] (by decide))
  · exact (up h 48 [47, 64, 16] (by decide))
  · exact (up h 48 [47, 64, 112] (by decide))
  · exact (up h 48 [47, 16, 112] (by decide))
  · exact (up h 48 [46, 44, 40] (by decide))
  · exact (up h 48 [46, 44, 64] (by decide))
  · exact (up h 48 [46, 44, 16] (by decide))
  · exact (up h 48 [46, 44, 112] (by decide))
  · exact (up h 48 [46, 40, 64] (by decide))
  · exact (up h 48 [46, 40, 16] (by decide))
  · exact (up h 48 [46, 40, 112] (by decide))
  · exact (up h 48 [46, 64, 16] (by decide))
  · exact (up h 48 [46, 64, 112] (by decide))
  · exact (up h 48 [46, 16, 112] (by decide))
  · exact (up h 48 [44, 40, 64] (by decide))
  · exact (up h 48 [44, 40, 16] (by decide))
  · exact (up h 48 [44, 40, 112] (by decide))
  · exact (up h 48 [44, 64, 16] (by decide))
  · exact (up h 48 [44, 64, 112] (by decide))
  · exact (up h 48 [44, 16, 112] (by decide))
  · exact (up h 48 [40, 64, 16] (by decide))
  · exact (up h 48 [40, 64, 112] (by decide))
  · exact (up h 48 [40, 16, 112] (by decide))
  · exact (up h 48 [64, 16, 112] (by decide))
  · exact (low h 48 [46, 44, 40, 64, 16, 112] (by decide))
  · exact (low h 48 [47, 44, 40, 64, 16, 112] (by decide))
  · exact (low h 48 [47, 46, 40, 64, 16, 112] (by decide))
  · exact (low h 48 [47, 46, 44, 64, 16, 112] (by decide))
  · exact (low h 48 [47, 46, 44, 40, 16, 112] (by decide))
  · exact (low h 48 [47, 46, 44, 40, 64, 112] (by decide))
def R01376Words : List Nat := [0x2000c205e02e01600a0020, 0x71819c0ca063, 0x7181ac0ca063, 0x7181940c6023, 0x7181ac0ce063, 0x71819c0c6023, 0x7181ac0c6023, 0xb101c80d4066032018c084022, 0x428163, 0x3681a40ca063, 0x3a81a40ca063, 0x3481940c6045, 0x3481940c6025, 0x3a81b40ca063, 0x3681940c6045, 0x3681940c6025, 0x3a81940c6045, 0x3a81940c6025, 0x32818c08a025, 0x3900e806c0340194088024, 0x3781a40ce063, 0x3b81a40ce063, 0x34819c0c6047, 0x34819c0c6027, 0x3b81bc0ce063, 0x37819c0c6047, 0x37819c0c6027, 0x3b819c0c6047, 0x3b819c0c6027, 0x33818c08e027, 0x3980ec06e034019c08c026, 0x3c81c40d2067]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01376Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01376Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01376Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 48 [47, 46, 44, 40, 64, 16] (by decide))
  · exact (up h 49 [50, 51, 113] (by decide))
  · exact (up h 49 [50, 53, 113] (by decide))
  · exact (up h 49 [50, 17, 113] (by decide))
  · exact (up h 49 [51, 53, 113] (by decide))
  · exact (up h 49 [51, 17, 113] (by decide))
  · exact (up h 49 [53, 17, 113] (by decide))
  · exact (low h 49 [50, 51, 53, 57, 33, 17] (by decide))
  · exact (bitC h 48 0 4 (by decide))
  · exact (up h 50 [49, 52, 54] (by decide))
  · exact (up h 50 [49, 52, 58] (by decide))
  · exact (up h 50 [49, 52, 34] (by decide))
  · exact (up h 50 [49, 52, 18] (by decide))
  · exact (up h 50 [49, 54, 58] (by decide))
  · exact (up h 50 [49, 54, 34] (by decide))
  · exact (up h 50 [49, 54, 18] (by decide))
  · exact (up h 50 [49, 58, 34] (by decide))
  · exact (up h 50 [49, 58, 18] (by decide))
  · exact (up h 50 [49, 34, 18] (by decide))
  · exact (low h 50 [52, 54, 58, 34, 18, 114] (by decide))
  · exact (up h 51 [52, 49, 55] (by decide))
  · exact (up h 51 [52, 49, 59] (by decide))
  · exact (up h 51 [52, 49, 35] (by decide))
  · exact (up h 51 [52, 49, 19] (by decide))
  · exact (up h 51 [49, 55, 59] (by decide))
  · exact (up h 51 [49, 55, 35] (by decide))
  · exact (up h 51 [49, 55, 19] (by decide))
  · exact (up h 51 [49, 59, 35] (by decide))
  · exact (up h 51 [49, 59, 19] (by decide))
  · exact (up h 51 [49, 35, 19] (by decide))
  · exact (low h 51 [52, 55, 59, 35, 19, 115] (by decide))
  · exact (up h 52 [51, 56, 60] (by decide))
def R01408Words : List Nat := [0x3881a40ce049, 0x3881a40ce029, 0x3c81a40ce049, 0x3c81a40ce029, 0x7481e40d2067, 0x34819c092029, 0x3c81c40d2065, 0x3881a40ca049, 0x3881a40ca029, 0x3c81a40ca049, 0x3c81a40ca029, 0x348194092029, 0x3c81c40d2049, 0x3c81c40d2029, 0x7481e40e2069, 0x3881a4092029, 0x7481c40d2049, 0x7481c40d2029, 0x3c81a4092029, 0x7481e40d2049, 0x7481e40d2029, 0x7481a4092029, 0xb403a00f00690330190090028, 0xb403a00e00690330190090028, 0xb403a00f007003481980c8028, 0xb403a00f007003481980c8048, 0x408169, 0x410169, 0x414169, 0x41c169, 0x428169, 0x430169]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01408Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01408Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01408Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 52 [51, 56, 36] (by decide))
  · exact (up h 52 [51, 56, 20] (by decide))
  · exact (up h 52 [51, 60, 36] (by decide))
  · exact (up h 52 [51, 60, 20] (by decide))
  · exact (up h 52 [51, 60, 116] (by decide))
  · exact (up h 52 [51, 36, 20] (by decide))
  · exact (up h 52 [50, 56, 60] (by decide))
  · exact (up h 52 [50, 56, 36] (by decide))
  · exact (up h 52 [50, 56, 20] (by decide))
  · exact (up h 52 [50, 60, 36] (by decide))
  · exact (up h 52 [50, 60, 20] (by decide))
  · exact (up h 52 [50, 36, 20] (by decide))
  · exact (up h 52 [56, 60, 36] (by decide))
  · exact (up h 52 [56, 60, 20] (by decide))
  · exact (up h 52 [56, 60, 116] (by decide))
  · exact (up h 52 [56, 36, 20] (by decide))
  · exact (up h 52 [56, 36, 116] (by decide))
  · exact (up h 52 [56, 20, 116] (by decide))
  · exact (up h 52 [60, 36, 20] (by decide))
  · exact (up h 52 [60, 36, 116] (by decide))
  · exact (up h 52 [60, 20, 116] (by decide))
  · exact (up h 52 [36, 20, 116] (by decide))
  · exact (low h 52 [51, 50, 60, 36, 20, 116] (by decide))
  · exact (low h 52 [51, 50, 56, 36, 20, 116] (by decide))
  · exact (low h 52 [51, 50, 56, 60, 20, 116] (by decide))
  · exact (low h 52 [51, 50, 56, 60, 36, 116] (by decide))
  · exact (bitC h 51 0 0 (by decide))
  · exact (bitC h 51 0 1 (by decide))
  · exact (bitC h 51 0 2 (by decide))
  · exact (bitC h 51 0 3 (by decide))
  · exact (bitC h 51 0 4 (by decide))
  · exact (bitC h 51 0 5 (by decide))
def R01440Words : List Nat := [0x3781b40d6063, 0x3d81b40d6063, 0x3681ac0c604b, 0x3681ac0c602b, 0x3d81bc0d6063, 0x3781ac0c604b, 0x3781ac0c602b, 0x3d81ac0c604b, 0x3d81ac0c602b, 0x35818c09602b, 0x3a80f406e03601ac09402a, 0x3e81c40da06b, 0x3881b40d604d, 0x3881b40d602d, 0x7681c40da06b, 0x3e81b40d604d, 0x3e81b40d602d, 0x3681ac09a02d, 0x7681b40d604d, 0x3e81c40da065, 0x3881b40ca04d, 0x3881b40ca02d, 0x3e81c40da04d, 0x3e81c40da02d, 0x7681f40e206d, 0x3881b409a02d, 0x7681c40da04d, 0x7681c40da02d, 0x3e81b40ca04d, 0x3e81b40ca02d, 0x36819409a02d, 0x3e81b409a02d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01440Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01440Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01440Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 53 [54, 55, 49] (by decide))
  · exact (up h 53 [54, 49, 61] (by decide))
  · exact (up h 53 [54, 49, 37] (by decide))
  · exact (up h 53 [54, 49, 21] (by decide))
  · exact (up h 53 [55, 49, 61] (by decide))
  · exact (up h 53 [55, 49, 37] (by decide))
  · exact (up h 53 [55, 49, 21] (by decide))
  · exact (up h 53 [49, 61, 37] (by decide))
  · exact (up h 53 [49, 61, 21] (by decide))
  · exact (up h 53 [49, 37, 21] (by decide))
  · exact (low h 53 [54, 55, 61, 37, 21, 117] (by decide))
  · exact (up h 54 [53, 56, 62] (by decide))
  · exact (up h 54 [53, 56, 38] (by decide))
  · exact (up h 54 [53, 56, 22] (by decide))
  · exact (up h 54 [53, 56, 118] (by decide))
  · exact (up h 54 [53, 62, 38] (by decide))
  · exact (up h 54 [53, 62, 22] (by decide))
  · exact (up h 54 [53, 38, 22] (by decide))
  · exact (up h 54 [53, 38, 118] (by decide))
  · exact (up h 54 [56, 50, 62] (by decide))
  · exact (up h 54 [56, 50, 38] (by decide))
  · exact (up h 54 [56, 50, 22] (by decide))
  · exact (up h 54 [56, 62, 38] (by decide))
  · exact (up h 54 [56, 62, 22] (by decide))
  · exact (up h 54 [56, 62, 118] (by decide))
  · exact (up h 54 [56, 38, 22] (by decide))
  · exact (up h 54 [56, 38, 118] (by decide))
  · exact (up h 54 [56, 22, 118] (by decide))
  · exact (up h 54 [50, 62, 38] (by decide))
  · exact (up h 54 [50, 62, 22] (by decide))
  · exact (up h 54 [50, 38, 22] (by decide))
  · exact (up h 54 [62, 38, 22] (by decide))
def R01472Words : List Nat := [0x7681f40da04d, 0x7681f40da02d, 0x7681b409a02d, 0xb603b00f8070036819009802c, 0xb603b00f806d035019009802c, 0xb603b00e006d035019009802c, 0xb603b00f807003681a80c802c, 0xb603b00f807003681a80c804c, 0x40816d, 0x40c16d, 0x41816d, 0x41c16d, 0x42816d, 0x43016d, 0x3f81c40de06b, 0x3881bc0d604f, 0x3881bc0d602f, 0x7781c40de06b, 0x3f81c40de067, 0x3881bc0ce04f, 0x3881bc0ce02f, 0x7781c40de067, 0x3f81c40de04f, 0x3f81c40de02f, 0x7781fc0e206f, 0x7781c40de04f, 0x7781c40de02f, 0x3f81bc0d604f, 0x3f81bc0d602f, 0x7781fc0de06b, 0x7781bc0d604f, 0x3f81bc0ce04f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01472Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01472Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01472Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 54 [62, 38, 118] (by decide))
  · exact (up h 54 [62, 22, 118] (by decide))
  · exact (up h 54 [38, 22, 118] (by decide))
  · exact (low h 54 [56, 50, 62, 38, 22, 118] (by decide))
  · exact (low h 54 [53, 50, 62, 38, 22, 118] (by decide))
  · exact (low h 54 [53, 56, 50, 38, 22, 118] (by decide))
  · exact (low h 54 [53, 56, 50, 62, 22, 118] (by decide))
  · exact (low h 54 [53, 56, 50, 62, 38, 118] (by decide))
  · exact (bitC h 53 0 0 (by decide))
  · exact (bitC h 53 0 1 (by decide))
  · exact (bitC h 53 0 2 (by decide))
  · exact (bitC h 53 0 3 (by decide))
  · exact (bitC h 53 0 4 (by decide))
  · exact (bitC h 53 0 5 (by decide))
  · exact (up h 55 [56, 53, 63] (by decide))
  · exact (up h 55 [56, 53, 39] (by decide))
  · exact (up h 55 [56, 53, 23] (by decide))
  · exact (up h 55 [56, 53, 119] (by decide))
  · exact (up h 55 [56, 51, 63] (by decide))
  · exact (up h 55 [56, 51, 39] (by decide))
  · exact (up h 55 [56, 51, 23] (by decide))
  · exact (up h 55 [56, 51, 119] (by decide))
  · exact (up h 55 [56, 63, 39] (by decide))
  · exact (up h 55 [56, 63, 23] (by decide))
  · exact (up h 55 [56, 63, 119] (by decide))
  · exact (up h 55 [56, 39, 119] (by decide))
  · exact (up h 55 [56, 23, 119] (by decide))
  · exact (up h 55 [53, 63, 39] (by decide))
  · exact (up h 55 [53, 63, 23] (by decide))
  · exact (up h 55 [53, 63, 119] (by decide))
  · exact (up h 55 [53, 39, 119] (by decide))
  · exact (up h 55 [51, 63, 39] (by decide))
def R01504Words : List Nat := [0x3f81bc0ce02f, 0x7781fc0de067, 0x7781bc0ce04f, 0x7781fc0de04f, 0x7781fc0de02f, 0xb703b80fc06f035019809c02e, 0xb703b80fc070037819809c02e, 0xb703b80fc07003781a809c02e, 0xb703b80e006f035019809c02e, 0xb703b80fc07003781a80cc02e, 0xb703b80fc07003781a80cc04e, 0x40416f, 0x41016f, 0x41816f, 0x41c16f, 0x42220f, 0x42816f, 0x43016f, 0x3881bc0da069, 0x4081c40de06d, 0x3881bc0da051, 0x3881bc0da031, 0x7881c40de06d, 0x4081c40de069, 0x3881bc0d2051, 0x3881bc0d2031, 0x7881c40de069, 0x4081c40de051, 0x4081c40de031, 0x7882040e206f, 0x3881bc0a2031, 0x7881c40de051]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R01504Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R01504Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R01504Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 55 [51, 63, 23] (by decide))
  · exact (up h 55 [51, 63, 119] (by decide))
  · exact (up h 55 [51, 39, 119] (by decide))
  · exact (up h 55 [63, 39, 119] (by decide))
  · exact (up h 55 [63, 23, 119] (by decide))
  · exact (low h 55 [53, 51, 63, 39, 23, 119] (by decide))
  · exact (low h 55 [56, 51, 63, 39, 23, 119] (by decide))
  · exact (low h 55 [56, 53, 63, 39, 23, 119] (by decide))
  · exact (low h 55 [56, 53, 51, 39, 23, 119] (by decide))
  · exact (low h 55 [56, 53, 51, 63, 23, 119] (by decide))
  · exact (low h 55 [56, 53, 51, 63, 39, 119] (by decide))
  · exact (bitC h 54 0 0 (by decide))
  · exact (bitC h 54 0 1 (by decide))
  · exact (bitC h 54 0 2 (by decide))
  · exact (bitC h 54 0 3 (by decide))
  · exact (conC h 3 (by decide))
  · exact (bitC h 54 0 4 (by decide))
  · exact (bitC h 54 0 5 (by decide))
  · exact (up h 56 [55, 54, 52] (by decide))
  · exact (up h 56 [55, 54, 64] (by decide))
  · exact (up h 56 [55, 54, 40] (by decide))
  · exact (up h 56 [55, 54, 24] (by decide))
  · exact (up h 56 [55, 54, 120] (by decide))
  · exact (up h 56 [55, 52, 64] (by decide))
  · exact (up h 56 [55, 52, 40] (by decide))
  · exact (up h 56 [55, 52, 24] (by decide))
  · exact (up h 56 [55, 52, 120] (by decide))
  · exact (up h 56 [55, 64, 40] (by decide))
  · exact (up h 56 [55, 64, 24] (by decide))
  · exact (up h 56 [55, 64, 120] (by decide))
  · exact (up h 56 [55, 40, 24] (by decide))
  · exact (up h 56 [55, 40, 120] (by decide))
end TripleARoot
