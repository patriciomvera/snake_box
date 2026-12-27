import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R02560Words : List Nat := [0x5b82cc14e037, 0x7b82dc166097, 0x5b82cc12e037, 0x7b82dc166037, 0x5f82dc14e097, 0x7b82fc16e0a7, 0x5f82dc14e037, 0x7b82fc16e097, 0x5f82dc12e037, 0x7b82fc16e037, 0x7b82dc14e097, 0x5b829c12e037, 0x7b82dc14e037, 0x7b82dc12e037, 0x3d817c0b7059029812c036, 0x3d817c0b805b829812c036, 0x3d81700b7059029812c036, 0x3d817c0b805b82c812c036, 0x3d817c0b805b82c814c036, 0x2f81700b7059029812c036, 0x3d817c0b805b82c814c096, 0x6082e416e0b5, 0x5c82dc16a0a9, 0x5c82dc16a099, 0x7c82e416e0b5, 0x5c82dc16a039, 0x6082e416e0a9, 0x6082e416e099, 0x7c83041720b7, 0x5c82dc152099, 0x7c82e416e0a9, 0x5c82dc152039]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02560Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02560Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02560Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 91 [89, 83, 27] (by decide))
  · exact (up h 91 [89, 75, 123] (by decide))
  · exact (up h 91 [89, 75, 27] (by decide))
  · exact (up h 91 [89, 123, 27] (by decide))
  · exact (up h 91 [95, 83, 75] (by decide))
  · exact (up h 91 [95, 83, 123] (by decide))
  · exact (up h 91 [95, 83, 27] (by decide))
  · exact (up h 91 [95, 75, 123] (by decide))
  · exact (up h 91 [95, 75, 27] (by decide))
  · exact (up h 91 [95, 123, 27] (by decide))
  · exact (up h 91 [83, 75, 123] (by decide))
  · exact (up h 91 [83, 75, 27] (by decide))
  · exact (up h 91 [83, 123, 27] (by decide))
  · exact (up h 91 [75, 123, 27] (by decide))
  · exact (low h 91 [89, 95, 83, 75, 123, 27] (by decide))
  · exact (low h 91 [92, 95, 83, 75, 123, 27] (by decide))
  · exact (low h 91 [92, 89, 83, 75, 123, 27] (by decide))
  · exact (low h 91 [92, 89, 95, 75, 123, 27] (by decide))
  · exact (low h 91 [92, 89, 95, 83, 123, 27] (by decide))
  · exact (low h 91 [92, 89, 95, 83, 75, 27] (by decide))
  · exact (low h 91 [92, 89, 95, 83, 75, 123] (by decide))
  · exact (up h 92 [91, 90, 96] (by decide))
  · exact (up h 92 [91, 90, 84] (by decide))
  · exact (up h 92 [91, 90, 76] (by decide))
  · exact (up h 92 [91, 90, 124] (by decide))
  · exact (up h 92 [91, 90, 28] (by decide))
  · exact (up h 92 [91, 96, 84] (by decide))
  · exact (up h 92 [91, 96, 76] (by decide))
  · exact (up h 92 [91, 96, 124] (by decide))
  · exact (up h 92 [91, 84, 76] (by decide))
  · exact (up h 92 [91, 84, 124] (by decide))
  · exact (up h 92 [91, 84, 28] (by decide))
def R02592Words : List Nat := [0x7c82e416e099, 0x5c82dc132039, 0x7c82e416e039, 0x6082e416a0a9, 0x6082e416a099, 0x7c83041720b5, 0x6082e416a039, 0x5c82d4152099, 0x7c82e416a0a9, 0x5c82d4152039, 0x7c82e416a099, 0x5c82d4132039, 0x7c82e416a039, 0x6082e4152099, 0x7c83041720a9, 0x7c8304172099, 0x7c8304172039, 0x7c82e4152099, 0x5c82a4132039, 0x7c82e4152039, 0x7c82e4132039, 0xdc03e01800b905a02a0130038, 0xdc03e01800b905b02a0130038, 0xdc03e01720b605a02a0130038, 0xdc03e01800b905b02d0130038, 0xdc03e01800b905b02d0150038, 0xdc03001720b605a02a0130038, 0x4381b9, 0x4401b9, 0x4441b9, 0x4501b9, 0x4581b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02592Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02592Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02592Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 92 [91, 76, 124] (by decide))
  · exact (up h 92 [91, 76, 28] (by decide))
  · exact (up h 92 [91, 124, 28] (by decide))
  · exact (up h 92 [90, 96, 84] (by decide))
  · exact (up h 92 [90, 96, 76] (by decide))
  · exact (up h 92 [90, 96, 124] (by decide))
  · exact (up h 92 [90, 96, 28] (by decide))
  · exact (up h 92 [90, 84, 76] (by decide))
  · exact (up h 92 [90, 84, 124] (by decide))
  · exact (up h 92 [90, 84, 28] (by decide))
  · exact (up h 92 [90, 76, 124] (by decide))
  · exact (up h 92 [90, 76, 28] (by decide))
  · exact (up h 92 [90, 124, 28] (by decide))
  · exact (up h 92 [96, 84, 76] (by decide))
  · exact (up h 92 [96, 84, 124] (by decide))
  · exact (up h 92 [96, 76, 124] (by decide))
  · exact (up h 92 [96, 124, 28] (by decide))
  · exact (up h 92 [84, 76, 124] (by decide))
  · exact (up h 92 [84, 76, 28] (by decide))
  · exact (up h 92 [84, 124, 28] (by decide))
  · exact (up h 92 [76, 124, 28] (by decide))
  · exact (low h 92 [90, 96, 84, 76, 124, 28] (by decide))
  · exact (low h 92 [91, 96, 84, 76, 124, 28] (by decide))
  · exact (low h 92 [91, 90, 84, 76, 124, 28] (by decide))
  · exact (low h 92 [91, 90, 96, 76, 124, 28] (by decide))
  · exact (low h 92 [91, 90, 96, 84, 124, 28] (by decide))
  · exact (low h 92 [91, 90, 96, 84, 76, 28] (by decide))
  · exact (bitC h 27 1 0 (by decide))
  · exact (bitC h 27 1 1 (by decide))
  · exact (bitC h 27 1 2 (by decide))
  · exact (bitC h 27 1 3 (by decide))
  · exact (bitC h 27 1 4 (by decide))
def R02624Words : List Nat := [0x45c1b9, 0x5f82f41760ab, 0x5f82f417609b, 0x7d82fc17a0bb, 0x5f82f417603b, 0x5e82ec1660ab, 0x5e82ec16609b, 0x7d82f41760b3, 0x5e82ec16603b, 0x5e82ec15609b, 0x7d82f41760ab, 0x5e82ec15603b, 0x7d82f417609b, 0x5e82ec13603b, 0x7d82f417603b, 0x5f82ec1660ab, 0x5f82ec16609b, 0x7d82fc1760b3, 0x5f82ec16603b, 0x5f82ec15609b, 0x7d82fc1760ab, 0x5f82ec15603b, 0x7d82fc17609b, 0x5f82ec13603b, 0x7d82fc17603b, 0x5d82cc15609b, 0x7d82ec1660ab, 0x5d82cc15603b, 0x7d82ec16609b, 0x5d82cc13603b, 0x7d82ec16603b, 0x7d82ec15609b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02624Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02624Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02624Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 27 1 5 (by decide))
  · exact (up h 93 [94, 95, 85] (by decide))
  · exact (up h 93 [94, 95, 77] (by decide))
  · exact (up h 93 [94, 95, 125] (by decide))
  · exact (up h 93 [94, 95, 29] (by decide))
  · exact (up h 93 [94, 89, 85] (by decide))
  · exact (up h 93 [94, 89, 77] (by decide))
  · exact (up h 93 [94, 89, 125] (by decide))
  · exact (up h 93 [94, 89, 29] (by decide))
  · exact (up h 93 [94, 85, 77] (by decide))
  · exact (up h 93 [94, 85, 125] (by decide))
  · exact (up h 93 [94, 85, 29] (by decide))
  · exact (up h 93 [94, 77, 125] (by decide))
  · exact (up h 93 [94, 77, 29] (by decide))
  · exact (up h 93 [94, 125, 29] (by decide))
  · exact (up h 93 [95, 89, 85] (by decide))
  · exact (up h 93 [95, 89, 77] (by decide))
  · exact (up h 93 [95, 89, 125] (by decide))
  · exact (up h 93 [95, 89, 29] (by decide))
  · exact (up h 93 [95, 85, 77] (by decide))
  · exact (up h 93 [95, 85, 125] (by decide))
  · exact (up h 93 [95, 85, 29] (by decide))
  · exact (up h 93 [95, 77, 125] (by decide))
  · exact (up h 93 [95, 77, 29] (by decide))
  · exact (up h 93 [95, 125, 29] (by decide))
  · exact (up h 93 [89, 85, 77] (by decide))
  · exact (up h 93 [89, 85, 125] (by decide))
  · exact (up h 93 [89, 85, 29] (by decide))
  · exact (up h 93 [89, 77, 125] (by decide))
  · exact (up h 93 [89, 77, 29] (by decide))
  · exact (up h 93 [89, 125, 29] (by decide))
  · exact (up h 93 [85, 77, 125] (by decide))
def R02656Words : List Nat := [0x5d82ac13603b, 0x7d82ec15603b, 0x7d82ec13603b, 0x3e817c0bb05902a813403a, 0x3e81780bb05902a813403a, 0x3e817c0bc05d82a813403a, 0x3e817c0bc05d82c813403a, 0x3e817c0bc05d82c815403a, 0x2f81780bb05902a813403a, 0x3e817c0bc05d82c815409a, 0x6082f41760b5, 0x6082f41760ad, 0x6082f417609d, 0x7e830417a0bb, 0x6082f417603d, 0x5e82ec16a0ad, 0x5e82ec16a09d, 0x7e82f41760b5, 0x5e82ec16a03d, 0x5e82ec15a09d, 0x7e82f41760ad, 0x5e82ec15a03d, 0x7e82f417609d, 0x5e82ec13a03d, 0x7e82f417603d, 0x6082f416a0ad, 0x6082f416a09d, 0x7e830417a0b5, 0x6082f415a09d, 0x7e830417a0ad, 0x6082f415a03d, 0x7e830417a09d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02656Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02656Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02656Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 93 [85, 77, 29] (by decide))
  · exact (up h 93 [85, 125, 29] (by decide))
  · exact (up h 93 [77, 125, 29] (by decide))
  · exact (low h 93 [95, 89, 85, 77, 125, 29] (by decide))
  · exact (low h 93 [94, 89, 85, 77, 125, 29] (by decide))
  · exact (low h 93 [94, 95, 85, 77, 125, 29] (by decide))
  · exact (low h 93 [94, 95, 89, 77, 125, 29] (by decide))
  · exact (low h 93 [94, 95, 89, 85, 125, 29] (by decide))
  · exact (low h 93 [94, 95, 89, 85, 77, 29] (by decide))
  · exact (low h 93 [94, 95, 89, 85, 77, 125] (by decide))
  · exact (up h 94 [93, 96, 90] (by decide))
  · exact (up h 94 [93, 96, 86] (by decide))
  · exact (up h 94 [93, 96, 78] (by decide))
  · exact (up h 94 [93, 96, 126] (by decide))
  · exact (up h 94 [93, 96, 30] (by decide))
  · exact (up h 94 [93, 90, 86] (by decide))
  · exact (up h 94 [93, 90, 78] (by decide))
  · exact (up h 94 [93, 90, 126] (by decide))
  · exact (up h 94 [93, 90, 30] (by decide))
  · exact (up h 94 [93, 86, 78] (by decide))
  · exact (up h 94 [93, 86, 126] (by decide))
  · exact (up h 94 [93, 86, 30] (by decide))
  · exact (up h 94 [93, 78, 126] (by decide))
  · exact (up h 94 [93, 78, 30] (by decide))
  · exact (up h 94 [93, 126, 30] (by decide))
  · exact (up h 94 [96, 90, 86] (by decide))
  · exact (up h 94 [96, 90, 78] (by decide))
  · exact (up h 94 [96, 90, 126] (by decide))
  · exact (up h 94 [96, 86, 78] (by decide))
  · exact (up h 94 [96, 86, 126] (by decide))
  · exact (up h 94 [96, 86, 30] (by decide))
  · exact (up h 94 [96, 78, 126] (by decide))
def R02688Words : List Nat := [0x7e830417a03d, 0x5e82d415a09d, 0x7e82f416a0ad, 0x7e82f416a09d, 0x5e82d413a03d, 0x7e82f416a03d, 0x7e82f415a09d, 0x5e82b413a03d, 0x7e82f413a03d, 0xde03f01800bd05a02b013803c, 0xde03f017a0ba05a02b013803c, 0xde03f01800bd05d02b013803c, 0xde03f01800bd05d02d013803c, 0xde03f01800bd05d02d015803c, 0xde030017a0ba05a02b013803c, 0x4381bd, 0x43c1bd, 0x4481bd, 0x4501bd, 0x4581bd, 0x45c1bd, 0x6082fc1760b7, 0x6082fc1760af, 0x6082fc17609f, 0x7f830417e0bb, 0x6082fc17603f, 0x6082fc16e0af, 0x6082fc16e09f, 0x7f830417e0b7, 0x6082fc16e03f, 0x7f830417e0af, 0x7f830417e09f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02688Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02688Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02688Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 94 [96, 126, 30] (by decide))
  · exact (up h 94 [90, 86, 78] (by decide))
  · exact (up h 94 [90, 86, 126] (by decide))
  · exact (up h 94 [90, 78, 126] (by decide))
  · exact (up h 94 [90, 78, 30] (by decide))
  · exact (up h 94 [90, 126, 30] (by decide))
  · exact (up h 94 [86, 78, 126] (by decide))
  · exact (up h 94 [86, 78, 30] (by decide))
  · exact (up h 94 [78, 126, 30] (by decide))
  · exact (low h 94 [96, 90, 86, 78, 126, 30] (by decide))
  · exact (low h 94 [93, 90, 86, 78, 126, 30] (by decide))
  · exact (low h 94 [93, 96, 86, 78, 126, 30] (by decide))
  · exact (low h 94 [93, 96, 90, 78, 126, 30] (by decide))
  · exact (low h 94 [93, 96, 90, 86, 126, 30] (by decide))
  · exact (low h 94 [93, 96, 90, 86, 78, 30] (by decide))
  · exact (bitC h 29 1 0 (by decide))
  · exact (bitC h 29 1 1 (by decide))
  · exact (bitC h 29 1 2 (by decide))
  · exact (bitC h 29 1 3 (by decide))
  · exact (bitC h 29 1 4 (by decide))
  · exact (bitC h 29 1 5 (by decide))
  · exact (up h 95 [96, 93, 91] (by decide))
  · exact (up h 95 [96, 93, 87] (by decide))
  · exact (up h 95 [96, 93, 79] (by decide))
  · exact (up h 95 [96, 93, 127] (by decide))
  · exact (up h 95 [96, 93, 31] (by decide))
  · exact (up h 95 [96, 91, 87] (by decide))
  · exact (up h 95 [96, 91, 79] (by decide))
  · exact (up h 95 [96, 91, 127] (by decide))
  · exact (up h 95 [96, 91, 31] (by decide))
  · exact (up h 95 [96, 87, 127] (by decide))
  · exact (up h 95 [96, 79, 127] (by decide))
def R02720Words : List Nat := [0x7f830417e03f, 0x5f82ec16e0af, 0x5f82ec16e09f, 0x7f82fc1760b7, 0x5f82ec16e03f, 0x7f82fc1760af, 0x7f82fc17609f, 0x7f82fc17603f, 0x7f82fc16e0af, 0x7f82fc16e09f, 0x7f82fc16e03f, 0xdf03f817e0ba05b02b813c03e, 0xdf03f81800bf05b02b813c03e, 0xdf03f81800bf05d02b813c03e, 0xdf030017e0ba05b02b813c03e, 0x4341bf, 0x4401bf, 0x4481bf, 0x4501bf, 0x4581bf, 0x45c1bf, 0x46222f, 0x6082fc17a0b9, 0x6082fc17a0b1, 0x6082fc17a0a1, 0x80830417e0bd, 0x6082fc17a041, 0x6082fc1720b1, 0x6082fc1720a1, 0x80830417e0b9, 0x6082fc172041, 0x6082fc1620a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02720Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02720Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02720Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 95 [96, 127, 31] (by decide))
  · exact (up h 95 [93, 91, 87] (by decide))
  · exact (up h 95 [93, 91, 79] (by decide))
  · exact (up h 95 [93, 91, 127] (by decide))
  · exact (up h 95 [93, 91, 31] (by decide))
  · exact (up h 95 [93, 87, 127] (by decide))
  · exact (up h 95 [93, 79, 127] (by decide))
  · exact (up h 95 [93, 127, 31] (by decide))
  · exact (up h 95 [91, 87, 127] (by decide))
  · exact (up h 95 [91, 79, 127] (by decide))
  · exact (up h 95 [91, 127, 31] (by decide))
  · exact (low h 95 [93, 91, 87, 79, 127, 31] (by decide))
  · exact (low h 95 [96, 91, 87, 79, 127, 31] (by decide))
  · exact (low h 95 [96, 93, 87, 79, 127, 31] (by decide))
  · exact (low h 95 [96, 93, 91, 87, 79, 31] (by decide))
  · exact (bitC h 30 1 0 (by decide))
  · exact (bitC h 30 1 1 (by decide))
  · exact (bitC h 30 1 2 (by decide))
  · exact (bitC h 30 1 3 (by decide))
  · exact (bitC h 30 1 4 (by decide))
  · exact (bitC h 30 1 5 (by decide))
  · exact (conC h 11 (by decide))
  · exact (up h 96 [95, 94, 92] (by decide))
  · exact (up h 96 [95, 94, 88] (by decide))
  · exact (up h 96 [95, 94, 80] (by decide))
  · exact (up h 96 [95, 94, 128] (by decide))
  · exact (up h 96 [95, 94, 32] (by decide))
  · exact (up h 96 [95, 92, 88] (by decide))
  · exact (up h 96 [95, 92, 80] (by decide))
  · exact (up h 96 [95, 92, 128] (by decide))
  · exact (up h 96 [95, 92, 32] (by decide))
  · exact (up h 96 [95, 88, 80] (by decide))
def R02752Words : List Nat := [0x80830417e0b1, 0x6082fc162041, 0x80830417e0a1, 0x6082fc142041, 0x80830417e041, 0x6082f41720b1, 0x6082f41720a1, 0x80830417a0b9, 0x6082f4172041, 0x6082f41620a1, 0x80830417a0b1, 0x6082f4162041, 0x80830417a0a1, 0x6082f4142041, 0x80830417a041, 0x6082e41620a1, 0x8083041720b1, 0x6082e4162041, 0x8083041720a1, 0x6082e4142041, 0x808304172041, 0x8083041620a1, 0x6082c4142041, 0x808304162041, 0x808304142041, 0x4001820bc05c02c0140040, 0x4001820be05c02c0140040, 0x4001820be05e02c0140040, 0x4001820be05e02e0140040, 0x4001820be05e02e0160040, 0x30417c0bc05c02c0140040, 0x4001820be05e02e01600a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02752Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02752Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02752Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 96 [95, 88, 128] (by decide))
  · exact (up h 96 [95, 88, 32] (by decide))
  · exact (up h 96 [95, 80, 128] (by decide))
  · exact (up h 96 [95, 80, 32] (by decide))
  · exact (up h 96 [95, 128, 32] (by decide))
  · exact (up h 96 [94, 92, 88] (by decide))
  · exact (up h 96 [94, 92, 80] (by decide))
  · exact (up h 96 [94, 92, 128] (by decide))
  · exact (up h 96 [94, 92, 32] (by decide))
  · exact (up h 96 [94, 88, 80] (by decide))
  · exact (up h 96 [94, 88, 128] (by decide))
  · exact (up h 96 [94, 88, 32] (by decide))
  · exact (up h 96 [94, 80, 128] (by decide))
  · exact (up h 96 [94, 80, 32] (by decide))
  · exact (up h 96 [94, 128, 32] (by decide))
  · exact (up h 96 [92, 88, 80] (by decide))
  · exact (up h 96 [92, 88, 128] (by decide))
  · exact (up h 96 [92, 88, 32] (by decide))
  · exact (up h 96 [92, 80, 128] (by decide))
  · exact (up h 96 [92, 80, 32] (by decide))
  · exact (up h 96 [92, 128, 32] (by decide))
  · exact (up h 96 [88, 80, 128] (by decide))
  · exact (up h 96 [88, 80, 32] (by decide))
  · exact (up h 96 [88, 128, 32] (by decide))
  · exact (up h 96 [80, 128, 32] (by decide))
  · exact (low h 96 [94, 92, 88, 80, 128, 32] (by decide))
  · exact (low h 96 [95, 92, 88, 80, 128, 32] (by decide))
  · exact (low h 96 [95, 94, 88, 80, 128, 32] (by decide))
  · exact (low h 96 [95, 94, 92, 80, 128, 32] (by decide))
  · exact (low h 96 [95, 94, 92, 88, 128, 32] (by decide))
  · exact (low h 96 [95, 94, 92, 88, 80, 32] (by decide))
  · exact (low h 96 [95, 94, 92, 88, 80, 128] (by decide))
def R02784Words : List Nat := [0x6a83341920c5, 0x7283341920c5, 0x66832418a085, 0x66832418a045, 0x7283541920c5, 0x6a832418a085, 0x6a832418a045, 0x72832418a085, 0x72832418a045, 0x64831410a045, 0x72835419a0c5, 0x6a833418a085, 0x6a833418a045, 0x72833418a085, 0x72833418a045, 0x66831410a045, 0x72835418a085, 0x72835418a045, 0x6a831410a045, 0x72831410a045, 0xe203901a80cc0628308108044, 0xe203901a80c80628308108044, 0xe203901980c80628308108044, 0xe203501980c80628308108044, 0xe203901a80cc0640314184044, 0x4381c5, 0x43c1c5, 0x4441c5, 0x44c1c5, 0x4541c5, 0x4601c5, 0x6b833c1920c7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02784Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02784Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02784Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 98 [100, 102, 106] (by decide))
  · exact (up h 98 [100, 102, 114] (by decide))
  · exact (up h 98 [100, 102, 66] (by decide))
  · exact (up h 98 [100, 102, 34] (by decide))
  · exact (up h 98 [100, 106, 114] (by decide))
  · exact (up h 98 [100, 106, 66] (by decide))
  · exact (up h 98 [100, 106, 34] (by decide))
  · exact (up h 98 [100, 114, 66] (by decide))
  · exact (up h 98 [100, 114, 34] (by decide))
  · exact (up h 98 [100, 66, 34] (by decide))
  · exact (up h 98 [102, 106, 114] (by decide))
  · exact (up h 98 [102, 106, 66] (by decide))
  · exact (up h 98 [102, 106, 34] (by decide))
  · exact (up h 98 [102, 114, 66] (by decide))
  · exact (up h 98 [102, 114, 34] (by decide))
  · exact (up h 98 [102, 66, 34] (by decide))
  · exact (up h 98 [106, 114, 66] (by decide))
  · exact (up h 98 [106, 114, 34] (by decide))
  · exact (up h 98 [106, 66, 34] (by decide))
  · exact (up h 98 [114, 66, 34] (by decide))
  · exact (low h 98 [97, 102, 106, 114, 66, 34] (by decide))
  · exact (low h 98 [97, 100, 106, 114, 66, 34] (by decide))
  · exact (low h 98 [97, 100, 102, 114, 66, 34] (by decide))
  · exact (low h 98 [97, 100, 102, 106, 66, 34] (by decide))
  · exact (low h 98 [97, 100, 102, 106, 114, 34] (by decide))
  · exact (bitC h 33 1 0 (by decide))
  · exact (bitC h 33 1 1 (by decide))
  · exact (bitC h 33 1 2 (by decide))
  · exact (bitC h 33 1 3 (by decide))
  · exact (bitC h 33 1 4 (by decide))
  · exact (bitC h 33 1 5 (by decide))
  · exact (up h 99 [100, 103, 107] (by decide))
end TripleARoot
