import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R02816Words : List Nat := [0x73833c1920c7, 0x67832418e047, 0x73835c1920c7, 0x6b832418e087, 0x6b832418e047, 0x73832418e087, 0x73832418e047, 0x64831c10e047, 0x73835c19e0c7, 0x6b833c18e047, 0x73833c18e047, 0x73835c18e087, 0x73835c18e047, 0x6b831c10e047, 0x73831c10e047, 0xe303981ac0ce063830810c046, 0xe3035819c0c8063830810c046, 0xe303981ac0ce064031c184086, 0x4341c7, 0x4401c7, 0x4441c7, 0x44c1c7, 0x4541c7, 0x4601c7, 0x68832418e0c5, 0x6c832418e0c5, 0x74832418e0c5, 0x64831c18a089, 0x64831c18a049, 0x6c83441920c7, 0x7483441920c7, 0x68832418e089]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02816Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02816Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02816Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 99 [100, 103, 115] (by decide))
  · exact (up h 99 [100, 103, 35] (by decide))
  · exact (up h 99 [100, 107, 115] (by decide))
  · exact (up h 99 [100, 107, 67] (by decide))
  · exact (up h 99 [100, 107, 35] (by decide))
  · exact (up h 99 [100, 115, 67] (by decide))
  · exact (up h 99 [100, 115, 35] (by decide))
  · exact (up h 99 [100, 67, 35] (by decide))
  · exact (up h 99 [103, 107, 115] (by decide))
  · exact (up h 99 [103, 107, 35] (by decide))
  · exact (up h 99 [103, 115, 35] (by decide))
  · exact (up h 99 [107, 115, 67] (by decide))
  · exact (up h 99 [107, 115, 35] (by decide))
  · exact (up h 99 [107, 67, 35] (by decide))
  · exact (up h 99 [115, 67, 35] (by decide))
  · exact (low h 99 [97, 103, 107, 115, 67, 35] (by decide))
  · exact (low h 99 [100, 97, 103, 107, 67, 35] (by decide))
  · exact (low h 99 [100, 97, 103, 107, 115, 67] (by decide))
  · exact (bitC h 34 1 0 (by decide))
  · exact (bitC h 34 1 1 (by decide))
  · exact (bitC h 34 1 2 (by decide))
  · exact (bitC h 34 1 3 (by decide))
  · exact (bitC h 34 1 4 (by decide))
  · exact (bitC h 34 1 5 (by decide))
  · exact (up h 100 [99, 98, 104] (by decide))
  · exact (up h 100 [99, 98, 108] (by decide))
  · exact (up h 100 [99, 98, 116] (by decide))
  · exact (up h 100 [99, 98, 68] (by decide))
  · exact (up h 100 [99, 98, 36] (by decide))
  · exact (up h 100 [99, 104, 108] (by decide))
  · exact (up h 100 [99, 104, 116] (by decide))
  · exact (up h 100 [99, 104, 68] (by decide))
def R02848Words : List Nat := [0x68832418e049, 0x7483641920c7, 0x6c832418e089, 0x6c832418e049, 0x74832418e089, 0x74832418e049, 0x64831c112049, 0x6c83441920c5, 0x7483441920c5, 0x68832418a089, 0x68832418a049, 0x7483641920c5, 0x6c832418a089, 0x6c832418a049, 0x74832418a089, 0x74832418a049, 0x648314112049, 0x7483641a20c9, 0x6c8344192089, 0x6c8344192049, 0x748344192089, 0x748344192049, 0x688324112049, 0x748364192089, 0x748364192049, 0x6c8324112049, 0x748324112049, 0x3a01b00d00648310110048, 0x3a01b00d00648318110048, 0x3a01b00c90630310110048, 0x3a01a00c90630310110048, 0x3601a00c90630310110048]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02848Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02848Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02848Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 100 [99, 104, 36] (by decide))
  · exact (up h 100 [99, 108, 116] (by decide))
  · exact (up h 100 [99, 108, 68] (by decide))
  · exact (up h 100 [99, 108, 36] (by decide))
  · exact (up h 100 [99, 116, 68] (by decide))
  · exact (up h 100 [99, 116, 36] (by decide))
  · exact (up h 100 [99, 68, 36] (by decide))
  · exact (up h 100 [98, 104, 108] (by decide))
  · exact (up h 100 [98, 104, 116] (by decide))
  · exact (up h 100 [98, 104, 68] (by decide))
  · exact (up h 100 [98, 104, 36] (by decide))
  · exact (up h 100 [98, 108, 116] (by decide))
  · exact (up h 100 [98, 108, 68] (by decide))
  · exact (up h 100 [98, 108, 36] (by decide))
  · exact (up h 100 [98, 116, 68] (by decide))
  · exact (up h 100 [98, 116, 36] (by decide))
  · exact (up h 100 [98, 68, 36] (by decide))
  · exact (up h 100 [104, 108, 116] (by decide))
  · exact (up h 100 [104, 108, 68] (by decide))
  · exact (up h 100 [104, 108, 36] (by decide))
  · exact (up h 100 [104, 116, 68] (by decide))
  · exact (up h 100 [104, 116, 36] (by decide))
  · exact (up h 100 [104, 68, 36] (by decide))
  · exact (up h 100 [108, 116, 68] (by decide))
  · exact (up h 100 [108, 116, 36] (by decide))
  · exact (up h 100 [108, 68, 36] (by decide))
  · exact (up h 100 [116, 68, 36] (by decide))
  · exact (low h 100 [98, 104, 108, 116, 68, 36] (by decide))
  · exact (low h 100 [99, 104, 108, 116, 68, 36] (by decide))
  · exact (low h 100 [99, 98, 108, 116, 68, 36] (by decide))
  · exact (low h 100 [99, 98, 104, 116, 68, 36] (by decide))
  · exact (low h 100 [99, 98, 104, 108, 68, 36] (by decide))
def R02880Words : List Nat := [0x3a01b00d00648318188048, 0x3a01b00d00648318188088, 0x6d833c19a0cb, 0x75833c19a0cb, 0x67833419604b, 0x75836c19a0cb, 0x6d833419608b, 0x6d833419604b, 0x75833419608b, 0x75833419604b, 0x66832c11604b, 0x75836c19e0cb, 0x6d833c19604b, 0x75833c19604b, 0x75836c19608b, 0x75836c19604b, 0x6d832c11604b, 0x75832c11604b, 0xe503a81b40ce065830811404a, 0xe503a81b40cc065830811404a, 0xe503a819c0cc065830811404a, 0xe5036819c0cc065830811404a, 0xe503a81b40ce066032c18404a, 0xe503a81b40ce066032c18408a, 0x4341cb, 0x43c1cb, 0x4481cb, 0x44c1cb, 0x4541cb, 0x4601cb, 0x6883341960c5, 0x6e834419a0cb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02880Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02880Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02880Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 100 [99, 98, 104, 108, 116, 36] (by decide))
  · exact (low h 100 [99, 98, 104, 108, 116, 68] (by decide))
  · exact (up h 101 [102, 103, 109] (by decide))
  · exact (up h 101 [102, 103, 117] (by decide))
  · exact (up h 101 [102, 103, 37] (by decide))
  · exact (up h 101 [102, 109, 117] (by decide))
  · exact (up h 101 [102, 109, 69] (by decide))
  · exact (up h 101 [102, 109, 37] (by decide))
  · exact (up h 101 [102, 117, 69] (by decide))
  · exact (up h 101 [102, 117, 37] (by decide))
  · exact (up h 101 [102, 69, 37] (by decide))
  · exact (up h 101 [103, 109, 117] (by decide))
  · exact (up h 101 [103, 109, 37] (by decide))
  · exact (up h 101 [103, 117, 37] (by decide))
  · exact (up h 101 [109, 117, 69] (by decide))
  · exact (up h 101 [109, 117, 37] (by decide))
  · exact (up h 101 [109, 69, 37] (by decide))
  · exact (up h 101 [117, 69, 37] (by decide))
  · exact (low h 101 [103, 97, 109, 117, 69, 37] (by decide))
  · exact (low h 101 [102, 97, 109, 117, 69, 37] (by decide))
  · exact (low h 101 [102, 103, 97, 117, 69, 37] (by decide))
  · exact (low h 101 [102, 103, 97, 109, 69, 37] (by decide))
  · exact (low h 101 [102, 103, 97, 109, 117, 37] (by decide))
  · exact (low h 101 [102, 103, 97, 109, 117, 69] (by decide))
  · exact (bitC h 36 1 0 (by decide))
  · exact (bitC h 36 1 1 (by decide))
  · exact (bitC h 36 1 2 (by decide))
  · exact (bitC h 36 1 3 (by decide))
  · exact (bitC h 36 1 4 (by decide))
  · exact (bitC h 36 1 5 (by decide))
  · exact (up h 102 [101, 104, 98] (by decide))
  · exact (up h 102 [101, 104, 110] (by decide))
def R02912Words : List Nat := [0x76834419a0cb, 0x68833419608d, 0x68833419604d, 0x6e83341960c5, 0x7683341960c5, 0x66832c18a08d, 0x66832c18a04d, 0x76837419a0cb, 0x6e833419608d, 0x6e833419604d, 0x76833419608d, 0x76833419604d, 0x66832c11a04d, 0x6e834419a0c5, 0x76834419a0c5, 0x68833418a08d, 0x68833418a04d, 0x7683741a20cd, 0x6e834419a08d, 0x6e834419a04d, 0x76834419a08d, 0x76834419a04d, 0x68833411a04d, 0x76837419a0c5, 0x6e833418a08d, 0x6e833418a04d, 0x76833418a08d, 0x76833418a04d, 0x66831411a04d, 0x76837419a08d, 0x76837419a04d, 0x6e833411a04d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02912Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02912Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02912Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 102 [101, 104, 118] (by decide))
  · exact (up h 102 [101, 104, 70] (by decide))
  · exact (up h 102 [101, 104, 38] (by decide))
  · exact (up h 102 [101, 98, 110] (by decide))
  · exact (up h 102 [101, 98, 118] (by decide))
  · exact (up h 102 [101, 98, 70] (by decide))
  · exact (up h 102 [101, 98, 38] (by decide))
  · exact (up h 102 [101, 110, 118] (by decide))
  · exact (up h 102 [101, 110, 70] (by decide))
  · exact (up h 102 [101, 110, 38] (by decide))
  · exact (up h 102 [101, 118, 70] (by decide))
  · exact (up h 102 [101, 118, 38] (by decide))
  · exact (up h 102 [101, 70, 38] (by decide))
  · exact (up h 102 [104, 98, 110] (by decide))
  · exact (up h 102 [104, 98, 118] (by decide))
  · exact (up h 102 [104, 98, 70] (by decide))
  · exact (up h 102 [104, 98, 38] (by decide))
  · exact (up h 102 [104, 110, 118] (by decide))
  · exact (up h 102 [104, 110, 70] (by decide))
  · exact (up h 102 [104, 110, 38] (by decide))
  · exact (up h 102 [104, 118, 70] (by decide))
  · exact (up h 102 [104, 118, 38] (by decide))
  · exact (up h 102 [104, 70, 38] (by decide))
  · exact (up h 102 [98, 110, 118] (by decide))
  · exact (up h 102 [98, 110, 70] (by decide))
  · exact (up h 102 [98, 110, 38] (by decide))
  · exact (up h 102 [98, 118, 70] (by decide))
  · exact (up h 102 [98, 118, 38] (by decide))
  · exact (up h 102 [98, 70, 38] (by decide))
  · exact (up h 102 [110, 118, 70] (by decide))
  · exact (up h 102 [110, 118, 38] (by decide))
  · exact (up h 102 [110, 70, 38] (by decide))
def R02944Words : List Nat := [0x76833411a04d, 0x3b01b80d0066831011804c, 0x3b01b80cd065031011804c, 0x3b01b80d0066832811804c, 0x3b01a00cd065031011804c, 0x3701a00cd065031011804c, 0x3b01b80d0066832818804c, 0x3b01b80d0066832818808c, 0x68833c19608f, 0x68833c18e08f, 0x6f834419e08f, 0x77834419e08f, 0x67832c18e08f, 0x6f833c19608f, 0x77833c19608f, 0x6f833c18e08f, 0x77833c18e08f, 0x77837c19e08f, 0x3b81bc0d0067832818c04e, 0x68833c19a0c9, 0x70834419e0cd, 0x78834419e0cd, 0x70834419e0c9, 0x78834419e0c9, 0x68833c192051, 0x7883841a20cf, 0x70834419a0c9, 0x78834419a0c9, 0x688334192091, 0x688334192051, 0x7883841a20cd, 0x70834419a091]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02944Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02944Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02944Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 102 [118, 70, 38] (by decide))
  · exact (low h 102 [104, 98, 110, 118, 70, 38] (by decide))
  · exact (low h 102 [101, 98, 110, 118, 70, 38] (by decide))
  · exact (low h 102 [101, 104, 110, 118, 70, 38] (by decide))
  · exact (low h 102 [101, 104, 98, 118, 70, 38] (by decide))
  · exact (low h 102 [101, 104, 98, 110, 70, 38] (by decide))
  · exact (low h 102 [101, 104, 98, 110, 118, 38] (by decide))
  · exact (low h 102 [101, 104, 98, 110, 118, 70] (by decide))
  · exact (up h 103 [104, 101, 71] (by decide))
  · exact (up h 103 [104, 99, 71] (by decide))
  · exact (up h 103 [104, 111, 71] (by decide))
  · exact (up h 103 [104, 119, 71] (by decide))
  · exact (up h 103 [101, 99, 71] (by decide))
  · exact (up h 103 [101, 111, 71] (by decide))
  · exact (up h 103 [101, 119, 71] (by decide))
  · exact (up h 103 [99, 111, 71] (by decide))
  · exact (up h 103 [99, 119, 71] (by decide))
  · exact (up h 103 [111, 119, 71] (by decide))
  · exact (low h 103 [104, 101, 99, 111, 119, 39] (by decide))
  · exact (up h 104 [103, 102, 100] (by decide))
  · exact (up h 104 [103, 102, 112] (by decide))
  · exact (up h 104 [103, 102, 120] (by decide))
  · exact (up h 104 [103, 100, 112] (by decide))
  · exact (up h 104 [103, 100, 120] (by decide))
  · exact (up h 104 [103, 100, 40] (by decide))
  · exact (up h 104 [103, 112, 120] (by decide))
  · exact (up h 104 [102, 100, 112] (by decide))
  · exact (up h 104 [102, 100, 120] (by decide))
  · exact (up h 104 [102, 100, 72] (by decide))
  · exact (up h 104 [102, 100, 40] (by decide))
  · exact (up h 104 [102, 112, 120] (by decide))
  · exact (up h 104 [102, 112, 72] (by decide))
def R02976Words : List Nat := [0x70834419a051, 0x78834419a091, 0x78834419a051, 0x7883841a20c9, 0x708344192091, 0x708344192051, 0x788344192091, 0x788344192051, 0x7883841a2091, 0x7883841a2051, 0xe803c01c00d10670320120050, 0xe803c01c00d10670330120050, 0xe803c01a20ce0660320120050, 0xe803801a20ce0660320120050, 0x4381d1, 0x4401d1, 0x4481d1, 0x44c1d1, 0x4541d1, 0x4601d1, 0x6b83541a6053, 0x6d83541a6053, 0x6a834c126053, 0x6d835c1a6053, 0x6b834c126053, 0x6d834c126053, 0xe903c81b40d606a034c184092, 0x4341d3, 0x6e83641aa0d3, 0x6c83541a60c5, 0x7a83641aa0d3, 0x6c83541a6095]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02976Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02976Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02976Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 104 [102, 112, 40] (by decide))
  · exact (up h 104 [102, 120, 72] (by decide))
  · exact (up h 104 [102, 120, 40] (by decide))
  · exact (up h 104 [100, 112, 120] (by decide))
  · exact (up h 104 [100, 112, 72] (by decide))
  · exact (up h 104 [100, 112, 40] (by decide))
  · exact (up h 104 [100, 120, 72] (by decide))
  · exact (up h 104 [100, 120, 40] (by decide))
  · exact (up h 104 [112, 120, 72] (by decide))
  · exact (up h 104 [112, 120, 40] (by decide))
  · exact (low h 104 [103, 100, 112, 120, 72, 40] (by decide))
  · exact (low h 104 [103, 102, 112, 120, 72, 40] (by decide))
  · exact (low h 104 [103, 102, 100, 120, 72, 40] (by decide))
  · exact (low h 104 [103, 102, 100, 112, 72, 40] (by decide))
  · exact (bitC h 39 1 0 (by decide))
  · exact (bitC h 39 1 1 (by decide))
  · exact (bitC h 39 1 2 (by decide))
  · exact (bitC h 39 1 3 (by decide))
  · exact (bitC h 39 1 4 (by decide))
  · exact (bitC h 39 1 5 (by decide))
  · exact (up h 105 [106, 107, 41] (by decide))
  · exact (up h 105 [106, 109, 41] (by decide))
  · exact (up h 105 [106, 73, 41] (by decide))
  · exact (up h 105 [107, 109, 41] (by decide))
  · exact (up h 105 [107, 73, 41] (by decide))
  · exact (up h 105 [109, 73, 41] (by decide))
  · exact (low h 105 [106, 107, 109, 97, 121, 73] (by decide))
  · exact (bitC h 40 1 0 (by decide))
  · exact (up h 106 [105, 108, 110] (by decide))
  · exact (up h 106 [105, 108, 98] (by decide))
  · exact (up h 106 [105, 108, 122] (by decide))
  · exact (up h 106 [105, 108, 74] (by decide))
def R03008Words : List Nat := [0x6e83541a60c5, 0x7a83741aa0d3, 0x6e83541a6095, 0x7a83541a60c5, 0x6a834c18a095, 0x7a83541a6095, 0x3d01b80d806a8310128054, 0x6f83641ae0d3, 0x6c835c1a60c7, 0x7b83641ae0d3, 0x6c835c1a6097, 0x6f835c1a60c7, 0x7b837c1ae0d3, 0x6f835c1a6097, 0x7b835c1a60c7, 0x6b834c18e097, 0x7b835c1a6097, 0x3d81bc0d806b831812c056, 0x7083641ae0c9, 0x7c83841b20d7, 0x7083641ae099, 0x7083641ae059, 0x7c83641ae0c9, 0x6c835c192099, 0x7c83641ae099, 0x7c83641ae059, 0x7083641aa0c9, 0x7c83841b20d5, 0x7083641aa099, 0x7083641aa059, 0x7c83641aa0c9, 0x6c8354192099]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03008Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03008Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03008Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 106 [105, 110, 98] (by decide))
  · exact (up h 106 [105, 110, 122] (by decide))
  · exact (up h 106 [105, 110, 74] (by decide))
  · exact (up h 106 [105, 98, 122] (by decide))
  · exact (up h 106 [105, 98, 74] (by decide))
  · exact (up h 106 [105, 122, 74] (by decide))
  · exact (low h 106 [108, 110, 98, 122, 74, 42] (by decide))
  · exact (up h 107 [108, 105, 111] (by decide))
  · exact (up h 107 [108, 105, 99] (by decide))
  · exact (up h 107 [108, 105, 123] (by decide))
  · exact (up h 107 [108, 105, 75] (by decide))
  · exact (up h 107 [105, 111, 99] (by decide))
  · exact (up h 107 [105, 111, 123] (by decide))
  · exact (up h 107 [105, 111, 75] (by decide))
  · exact (up h 107 [105, 99, 123] (by decide))
  · exact (up h 107 [105, 99, 75] (by decide))
  · exact (up h 107 [105, 123, 75] (by decide))
  · exact (low h 107 [108, 111, 99, 123, 75, 43] (by decide))
  · exact (up h 108 [107, 112, 100] (by decide))
  · exact (up h 108 [107, 112, 124] (by decide))
  · exact (up h 108 [107, 112, 76] (by decide))
  · exact (up h 108 [107, 112, 44] (by decide))
  · exact (up h 108 [107, 100, 124] (by decide))
  · exact (up h 108 [107, 100, 76] (by decide))
  · exact (up h 108 [107, 124, 76] (by decide))
  · exact (up h 108 [107, 124, 44] (by decide))
  · exact (up h 108 [106, 112, 100] (by decide))
  · exact (up h 108 [106, 112, 124] (by decide))
  · exact (up h 108 [106, 112, 76] (by decide))
  · exact (up h 108 [106, 112, 44] (by decide))
  · exact (up h 108 [106, 100, 124] (by decide))
  · exact (up h 108 [106, 100, 76] (by decide))
def R03040Words : List Nat := [0x7c83641aa099, 0x7c83641aa059, 0x7c83841b20c9, 0x708364192099, 0x708364192059, 0x7c83841b2099, 0x7c83841b2059, 0x708364132059, 0x7c8364192099, 0x7c8364192059, 0x6c8324132059, 0x7c8364132059, 0xec03e01c00d906a0320130058, 0xec03e01b20d606a0320130058, 0xec03e01c00d906b0350130058, 0xec03801b20d606a0320130058, 0xec03e01c00d906b0350190058, 0x4381d9, 0x4401d9, 0x4441d9, 0x4501d9, 0x4541d9, 0x4601d9, 0x6f83741b60d3, 0x6e836c1a60cb, 0x7d83741b60d3, 0x6e836c1a609b, 0x6f836c1a60cb, 0x7d837c1b60d3, 0x6f836c1a609b, 0x7d836c1a60cb, 0x6d834c19609b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03040Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03040Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03040Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 108 [106, 124, 76] (by decide))
  · exact (up h 108 [106, 124, 44] (by decide))
  · exact (up h 108 [112, 100, 124] (by decide))
  · exact (up h 108 [112, 100, 76] (by decide))
  · exact (up h 108 [112, 100, 44] (by decide))
  · exact (up h 108 [112, 124, 76] (by decide))
  · exact (up h 108 [112, 124, 44] (by decide))
  · exact (up h 108 [112, 76, 44] (by decide))
  · exact (up h 108 [100, 124, 76] (by decide))
  · exact (up h 108 [100, 124, 44] (by decide))
  · exact (up h 108 [100, 76, 44] (by decide))
  · exact (up h 108 [124, 76, 44] (by decide))
  · exact (low h 108 [106, 112, 100, 124, 76, 44] (by decide))
  · exact (low h 108 [107, 106, 100, 124, 76, 44] (by decide))
  · exact (low h 108 [107, 106, 112, 124, 76, 44] (by decide))
  · exact (low h 108 [107, 106, 112, 100, 76, 44] (by decide))
  · exact (low h 108 [107, 106, 112, 100, 124, 44] (by decide))
  · exact (bitC h 43 1 0 (by decide))
  · exact (bitC h 43 1 1 (by decide))
  · exact (bitC h 43 1 2 (by decide))
  · exact (bitC h 43 1 3 (by decide))
  · exact (bitC h 43 1 4 (by decide))
  · exact (bitC h 43 1 5 (by decide))
  · exact (up h 109 [110, 111, 105] (by decide))
  · exact (up h 109 [110, 105, 101] (by decide))
  · exact (up h 109 [110, 105, 125] (by decide))
  · exact (up h 109 [110, 105, 77] (by decide))
  · exact (up h 109 [111, 105, 101] (by decide))
  · exact (up h 109 [111, 105, 125] (by decide))
  · exact (up h 109 [111, 105, 77] (by decide))
  · exact (up h 109 [105, 101, 125] (by decide))
  · exact (up h 109 [105, 101, 77] (by decide))
end TripleARoot
