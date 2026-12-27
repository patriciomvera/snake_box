import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R02048Words : List Nat := [0x6b82dc13e097, 0x5b827c12e017, 0x6b82dc12e087, 0x5b825c10e017, 0x6b825c10e017, 0x6b82dc12e017, 0xcb035816c09e04b824810c016, 0xcb035816c09e04c025c10c016, 0xcb035813c09804b824810c016, 0x434197, 0x440197, 0x444197, 0x450197, 0x454197, 0x45c197, 0x50826412e095, 0x4c825c12a089, 0x5c826412e095, 0x6c826412e095, 0x4c825c12a019, 0x50826412e089, 0x5c8284132097, 0x6c8284132097, 0x50826412e019, 0x5c826412e089, 0x6c826412e089, 0x4c825c112019, 0x6c82e4132097, 0x6c826412e019, 0x50826412a089, 0x5c8284132095, 0x6c8284132095]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02048Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02048Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02048Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 75 [79, 91, 107] (by decide))
  · exact (up h 75 [79, 91, 11] (by decide))
  · exact (up h 75 [67, 91, 107] (by decide))
  · exact (up h 75 [67, 91, 11] (by decide))
  · exact (up h 75 [67, 107, 11] (by decide))
  · exact (up h 75 [91, 107, 11] (by decide))
  · exact (low h 75 [73, 79, 67, 91, 107, 11] (by decide))
  · exact (low h 75 [76, 79, 67, 91, 107, 11] (by decide))
  · exact (low h 75 [76, 73, 79, 67, 107, 11] (by decide))
  · exact (bitC h 10 1 0 (by decide))
  · exact (bitC h 10 1 1 (by decide))
  · exact (bitC h 10 1 2 (by decide))
  · exact (bitC h 10 1 3 (by decide))
  · exact (bitC h 10 1 4 (by decide))
  · exact (bitC h 10 1 5 (by decide))
  · exact (up h 76 [75, 74, 80] (by decide))
  · exact (up h 76 [75, 74, 68] (by decide))
  · exact (up h 76 [75, 74, 92] (by decide))
  · exact (up h 76 [75, 74, 108] (by decide))
  · exact (up h 76 [75, 74, 12] (by decide))
  · exact (up h 76 [75, 80, 68] (by decide))
  · exact (up h 76 [75, 80, 92] (by decide))
  · exact (up h 76 [75, 80, 108] (by decide))
  · exact (up h 76 [75, 80, 12] (by decide))
  · exact (up h 76 [75, 68, 92] (by decide))
  · exact (up h 76 [75, 68, 108] (by decide))
  · exact (up h 76 [75, 68, 12] (by decide))
  · exact (up h 76 [75, 92, 108] (by decide))
  · exact (up h 76 [75, 108, 12] (by decide))
  · exact (up h 76 [74, 80, 68] (by decide))
  · exact (up h 76 [74, 80, 92] (by decide))
  · exact (up h 76 [74, 80, 108] (by decide))
def R02080Words : List Nat := [0x50826412a019, 0x5c826412a089, 0x6c826412a089, 0x4c8254112019, 0x6c82e4132095, 0x5c826412a019, 0x6c826412a019, 0x5c8284132089, 0x6c8284132089, 0x508264112019, 0x6c82e4142099, 0x5c8284132019, 0x6c8284132019, 0x6c82e4132089, 0x5c8264112019, 0x6c8264112019, 0x6c82e4132019, 0x3601700a004c8250110018, 0x3601700a004c8258110018, 0x36017009904b0250110018, 0x3601700a004c8258128018, 0x36014009904b0250110018, 0x2e014009904b0250110018, 0x3601700a004c8258128088, 0x4f8274136093, 0x5d827c13a09b, 0x6d827c13a09b, 0x4f827413601b, 0x4e826c12608b, 0x5d8274136093, 0x4e826c12601b, 0x5d827413608b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02080Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02080Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02080Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 76 [74, 80, 12] (by decide))
  · exact (up h 76 [74, 68, 92] (by decide))
  · exact (up h 76 [74, 68, 108] (by decide))
  · exact (up h 76 [74, 68, 12] (by decide))
  · exact (up h 76 [74, 92, 108] (by decide))
  · exact (up h 76 [74, 92, 12] (by decide))
  · exact (up h 76 [74, 108, 12] (by decide))
  · exact (up h 76 [80, 68, 92] (by decide))
  · exact (up h 76 [80, 68, 108] (by decide))
  · exact (up h 76 [80, 68, 12] (by decide))
  · exact (up h 76 [80, 92, 108] (by decide))
  · exact (up h 76 [80, 92, 12] (by decide))
  · exact (up h 76 [80, 108, 12] (by decide))
  · exact (up h 76 [68, 92, 108] (by decide))
  · exact (up h 76 [68, 92, 12] (by decide))
  · exact (up h 76 [68, 108, 12] (by decide))
  · exact (up h 76 [92, 108, 12] (by decide))
  · exact (low h 76 [74, 80, 68, 92, 108, 12] (by decide))
  · exact (low h 76 [75, 80, 68, 92, 108, 12] (by decide))
  · exact (low h 76 [75, 74, 68, 92, 108, 12] (by decide))
  · exact (low h 76 [75, 74, 80, 92, 108, 12] (by decide))
  · exact (low h 76 [75, 74, 80, 68, 108, 12] (by decide))
  · exact (low h 76 [75, 74, 80, 68, 92, 12] (by decide))
  · exact (low h 76 [75, 74, 80, 68, 92, 108] (by decide))
  · exact (up h 77 [78, 79, 73] (by decide))
  · exact (up h 77 [78, 79, 93] (by decide))
  · exact (up h 77 [78, 79, 109] (by decide))
  · exact (up h 77 [78, 79, 13] (by decide))
  · exact (up h 77 [78, 73, 69] (by decide))
  · exact (up h 77 [78, 73, 93] (by decide))
  · exact (up h 77 [78, 73, 13] (by decide))
  · exact (up h 77 [78, 69, 93] (by decide))
def R02112Words : List Nat := [0x6d827413608b, 0x4e826c11601b, 0x6d82ec13a09b, 0x5d827413601b, 0x6d827413601b, 0x5d827c136093, 0x6d82ec13e09b, 0x5d827c13601b, 0x5d826c12608b, 0x4d824c11601b, 0x5d826c12601b, 0x6d82ec13608b, 0x5d826c11601b, 0x6d826c11601b, 0x6d82ec13601b, 0xcd036817409e04d824811401a, 0xcd036817409c04d824811401a, 0xcd036817409e04e026c11401a, 0xcd036813c09c04d824811401a, 0xcd02e813c09c04d824811401a, 0x43419b, 0x43c19b, 0x44819b, 0x45019b, 0x45419b, 0x45c19b, 0x508274136095, 0x50827413608d, 0x5e828413a09b, 0x6e828413a09b, 0x50827413601d, 0x4e826c12a08d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02112Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02112Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02112Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 77 [78, 69, 109] (by decide))
  · exact (up h 77 [78, 69, 13] (by decide))
  · exact (up h 77 [78, 93, 109] (by decide))
  · exact (up h 77 [78, 93, 13] (by decide))
  · exact (up h 77 [78, 109, 13] (by decide))
  · exact (up h 77 [79, 73, 93] (by decide))
  · exact (up h 77 [79, 93, 109] (by decide))
  · exact (up h 77 [79, 93, 13] (by decide))
  · exact (up h 77 [73, 69, 93] (by decide))
  · exact (up h 77 [73, 69, 13] (by decide))
  · exact (up h 77 [73, 93, 13] (by decide))
  · exact (up h 77 [69, 93, 109] (by decide))
  · exact (up h 77 [69, 93, 13] (by decide))
  · exact (up h 77 [69, 109, 13] (by decide))
  · exact (up h 77 [93, 109, 13] (by decide))
  · exact (low h 77 [79, 73, 69, 93, 109, 13] (by decide))
  · exact (low h 77 [78, 73, 69, 93, 109, 13] (by decide))
  · exact (low h 77 [78, 79, 69, 93, 109, 13] (by decide))
  · exact (low h 77 [78, 79, 73, 69, 109, 13] (by decide))
  · exact (low h 77 [78, 79, 73, 69, 93, 13] (by decide))
  · exact (bitC h 12 1 0 (by decide))
  · exact (bitC h 12 1 1 (by decide))
  · exact (bitC h 12 1 2 (by decide))
  · exact (bitC h 12 1 3 (by decide))
  · exact (bitC h 12 1 4 (by decide))
  · exact (bitC h 12 1 5 (by decide))
  · exact (up h 78 [77, 80, 74] (by decide))
  · exact (up h 78 [77, 80, 70] (by decide))
  · exact (up h 78 [77, 80, 94] (by decide))
  · exact (up h 78 [77, 80, 110] (by decide))
  · exact (up h 78 [77, 80, 14] (by decide))
  · exact (up h 78 [77, 74, 70] (by decide))
def R02144Words : List Nat := [0x5e8274136095, 0x6e8274136095, 0x4e826c12a01d, 0x5e827413608d, 0x6e827413608d, 0x4e826c11a01d, 0x6e82f413a09b, 0x5e827413601d, 0x6e827413601d, 0x50827412a08d, 0x5e828413a095, 0x6e828413a095, 0x50827412a01d, 0x5e828413a08d, 0x6e828413a08d, 0x50827411a01d, 0x6e82f414209d, 0x5e828413a01d, 0x6e828413a01d, 0x5e827412a08d, 0x6e827412a08d, 0x4e825411a01d, 0x6e82f413a095, 0x5e827412a01d, 0x6e827412a01d, 0x6e82f413a08d, 0x5e827411a01d, 0x6e827411a01d, 0x6e82f413a01d, 0x3701780a004e825011801c, 0x37017809d04d025011801c, 0x3701780a004e826811801c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02144Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02144Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02144Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 78 [77, 74, 94] (by decide))
  · exact (up h 78 [77, 74, 110] (by decide))
  · exact (up h 78 [77, 74, 14] (by decide))
  · exact (up h 78 [77, 70, 94] (by decide))
  · exact (up h 78 [77, 70, 110] (by decide))
  · exact (up h 78 [77, 70, 14] (by decide))
  · exact (up h 78 [77, 94, 110] (by decide))
  · exact (up h 78 [77, 94, 14] (by decide))
  · exact (up h 78 [77, 110, 14] (by decide))
  · exact (up h 78 [80, 74, 70] (by decide))
  · exact (up h 78 [80, 74, 94] (by decide))
  · exact (up h 78 [80, 74, 110] (by decide))
  · exact (up h 78 [80, 74, 14] (by decide))
  · exact (up h 78 [80, 70, 94] (by decide))
  · exact (up h 78 [80, 70, 110] (by decide))
  · exact (up h 78 [80, 70, 14] (by decide))
  · exact (up h 78 [80, 94, 110] (by decide))
  · exact (up h 78 [80, 94, 14] (by decide))
  · exact (up h 78 [80, 110, 14] (by decide))
  · exact (up h 78 [74, 70, 94] (by decide))
  · exact (up h 78 [74, 70, 110] (by decide))
  · exact (up h 78 [74, 70, 14] (by decide))
  · exact (up h 78 [74, 94, 110] (by decide))
  · exact (up h 78 [74, 94, 14] (by decide))
  · exact (up h 78 [74, 110, 14] (by decide))
  · exact (up h 78 [70, 94, 110] (by decide))
  · exact (up h 78 [70, 94, 14] (by decide))
  · exact (up h 78 [70, 110, 14] (by decide))
  · exact (up h 78 [94, 110, 14] (by decide))
  · exact (low h 78 [80, 74, 70, 94, 110, 14] (by decide))
  · exact (low h 78 [77, 74, 70, 94, 110, 14] (by decide))
  · exact (low h 78 [77, 80, 70, 94, 110, 14] (by decide))
def R02176Words : List Nat := [0x3701780a004e826812801c, 0x37014009d04d025011801c, 0x2f014009d04d025011801c, 0x3701780a004e826812808c, 0x50827c13608f, 0x50827c12e08f, 0x5f828413e08f, 0x6f828413e08f, 0x4f826c12e08f, 0x5f827c13608f, 0x6f827c13608f, 0x5f827c12e08f, 0x6f827c12e08f, 0x6f82fc13e08f, 0x37817c0a004f826812c01e, 0x50827c13a099, 0x60828413e09d, 0x70828413e09d, 0x60828413e099, 0x70828413e099, 0x70830414209f, 0x508274132091, 0x60828413a099, 0x70828413a099, 0x508274132021, 0x60828413a091, 0x70828413a091, 0x70830414209d, 0x60828413a021, 0x70828413a021, 0x608284132091, 0x708284132091]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02176Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02176Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02176Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 78 [77, 80, 74, 94, 110, 14] (by decide))
  · exact (low h 78 [77, 80, 74, 70, 110, 14] (by decide))
  · exact (low h 78 [77, 80, 74, 70, 94, 14] (by decide))
  · exact (low h 78 [77, 80, 74, 70, 94, 110] (by decide))
  · exact (up h 79 [80, 77, 71] (by decide))
  · exact (up h 79 [80, 75, 71] (by decide))
  · exact (up h 79 [80, 71, 95] (by decide))
  · exact (up h 79 [80, 71, 111] (by decide))
  · exact (up h 79 [77, 75, 71] (by decide))
  · exact (up h 79 [77, 71, 95] (by decide))
  · exact (up h 79 [77, 71, 111] (by decide))
  · exact (up h 79 [75, 71, 95] (by decide))
  · exact (up h 79 [75, 71, 111] (by decide))
  · exact (up h 79 [71, 95, 111] (by decide))
  · exact (low h 79 [80, 77, 75, 95, 111, 15] (by decide))
  · exact (up h 80 [79, 78, 76] (by decide))
  · exact (up h 80 [79, 78, 96] (by decide))
  · exact (up h 80 [79, 78, 112] (by decide))
  · exact (up h 80 [79, 76, 96] (by decide))
  · exact (up h 80 [79, 76, 112] (by decide))
  · exact (up h 80 [79, 96, 112] (by decide))
  · exact (up h 80 [78, 76, 72] (by decide))
  · exact (up h 80 [78, 76, 96] (by decide))
  · exact (up h 80 [78, 76, 112] (by decide))
  · exact (up h 80 [78, 76, 16] (by decide))
  · exact (up h 80 [78, 72, 96] (by decide))
  · exact (up h 80 [78, 72, 112] (by decide))
  · exact (up h 80 [78, 96, 112] (by decide))
  · exact (up h 80 [78, 96, 16] (by decide))
  · exact (up h 80 [78, 112, 16] (by decide))
  · exact (up h 80 [76, 72, 96] (by decide))
  · exact (up h 80 [76, 72, 112] (by decide))
def R02208Words : List Nat := [0x708304142099, 0x608284132021, 0x708304142091, 0x708304142021, 0xd003801800a104f0260120020, 0xd003801800a104f0270120020, 0xd003801800a104f0270130020, 0xd0038014209e04e0260120020, 0xd0030014209e04e0260120020, 0x4381a1, 0x4401a1, 0x4481a1, 0x4501a1, 0x4541a1, 0x45c1a1, 0x71829c14a0a3, 0x7182ac14a0a3, 0x7182cc14a0a3, 0x718294146083, 0x7182ac14e0a3, 0x7182cc14e0a3, 0x71829c146083, 0x7182cc1560a3, 0x7182ac146083, 0x7182cc146083, 0x2c81540a6052028c104022, 0x5682a414a0a3, 0x5a82a414a0a3, 0x548294146085, 0x5a82b414a0a3, 0x568294146085, 0x568294146025]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02208Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02208Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02208Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 80 [76, 96, 112] (by decide))
  · exact (up h 80 [76, 96, 16] (by decide))
  · exact (up h 80 [72, 96, 112] (by decide))
  · exact (up h 80 [96, 112, 16] (by decide))
  · exact (low h 80 [79, 76, 72, 96, 112, 16] (by decide))
  · exact (low h 80 [79, 78, 72, 96, 112, 16] (by decide))
  · exact (low h 80 [79, 78, 76, 96, 112, 16] (by decide))
  · exact (low h 80 [79, 78, 76, 72, 112, 16] (by decide))
  · exact (low h 80 [79, 78, 76, 72, 96, 16] (by decide))
  · exact (bitC h 15 1 0 (by decide))
  · exact (bitC h 15 1 1 (by decide))
  · exact (bitC h 15 1 2 (by decide))
  · exact (bitC h 15 1 3 (by decide))
  · exact (bitC h 15 1 4 (by decide))
  · exact (bitC h 15 1 5 (by decide))
  · exact (up h 81 [82, 83, 113] (by decide))
  · exact (up h 81 [82, 85, 113] (by decide))
  · exact (up h 81 [82, 89, 113] (by decide))
  · exact (up h 81 [82, 65, 113] (by decide))
  · exact (up h 81 [83, 85, 113] (by decide))
  · exact (up h 81 [83, 89, 113] (by decide))
  · exact (up h 81 [83, 65, 113] (by decide))
  · exact (up h 81 [85, 89, 113] (by decide))
  · exact (up h 81 [85, 65, 113] (by decide))
  · exact (up h 81 [89, 65, 113] (by decide))
  · exact (low h 81 [82, 83, 85, 89, 65, 17] (by decide))
  · exact (up h 82 [81, 84, 86] (by decide))
  · exact (up h 82 [81, 84, 90] (by decide))
  · exact (up h 82 [81, 84, 66] (by decide))
  · exact (up h 82 [81, 86, 90] (by decide))
  · exact (up h 82 [81, 86, 66] (by decide))
  · exact (up h 82 [81, 86, 18] (by decide))
def R02240Words : List Nat := [0x5a8294146085, 0x5a82b41520a5, 0x5682a414a085, 0x7282b41520a5, 0x5682a414a025, 0x5a82a414a085, 0x7282d41520a5, 0x5a82a414a025, 0x7282a414a085, 0x54829410a025, 0x7282a414a025, 0x5a82b414a085, 0x7282d415a0a5, 0x5a82b414a025, 0x7282b414a085, 0x56829410a025, 0x7282b414a025, 0x7282d414a085, 0x5a829410a025, 0x7282d414a025, 0xd203901680ac0540294108024, 0xd203901680ac0528288108024, 0xd203901680a80528288108024, 0xd203901580a80528288108024, 0xd203901680ac0540294144024, 0x4381a5, 0x43c1a5, 0x4441a5, 0x44c1a5, 0x4581a5, 0x45c1a5, 0x5782a414e0a3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02240Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02240Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02240Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 82 [81, 90, 66] (by decide))
  · exact (up h 82 [84, 86, 90] (by decide))
  · exact (up h 82 [84, 86, 66] (by decide))
  · exact (up h 82 [84, 86, 114] (by decide))
  · exact (up h 82 [84, 86, 18] (by decide))
  · exact (up h 82 [84, 90, 66] (by decide))
  · exact (up h 82 [84, 90, 114] (by decide))
  · exact (up h 82 [84, 90, 18] (by decide))
  · exact (up h 82 [84, 66, 114] (by decide))
  · exact (up h 82 [84, 66, 18] (by decide))
  · exact (up h 82 [84, 114, 18] (by decide))
  · exact (up h 82 [86, 90, 66] (by decide))
  · exact (up h 82 [86, 90, 114] (by decide))
  · exact (up h 82 [86, 90, 18] (by decide))
  · exact (up h 82 [86, 66, 114] (by decide))
  · exact (up h 82 [86, 66, 18] (by decide))
  · exact (up h 82 [86, 114, 18] (by decide))
  · exact (up h 82 [90, 66, 114] (by decide))
  · exact (up h 82 [90, 66, 18] (by decide))
  · exact (up h 82 [90, 114, 18] (by decide))
  · exact (low h 82 [84, 86, 90, 66, 114, 18] (by decide))
  · exact (low h 82 [81, 86, 90, 66, 114, 18] (by decide))
  · exact (low h 82 [81, 84, 90, 66, 114, 18] (by decide))
  · exact (low h 82 [81, 84, 86, 66, 114, 18] (by decide))
  · exact (low h 82 [81, 84, 86, 90, 114, 18] (by decide))
  · exact (bitC h 17 1 0 (by decide))
  · exact (bitC h 17 1 1 (by decide))
  · exact (bitC h 17 1 2 (by decide))
  · exact (bitC h 17 1 3 (by decide))
  · exact (bitC h 17 1 4 (by decide))
  · exact (bitC h 17 1 5 (by decide))
  · exact (up h 83 [84, 81, 87] (by decide))
def R02272Words : List Nat := [0x5b82a414e0a3, 0x54829c146087, 0x54829c146027, 0x5b82bc1520a7, 0x7382bc1520a7, 0x5782a414e027, 0x5b82a414e087, 0x7382dc1520a7, 0x5b82a414e027, 0x7382a414e087, 0x54829c10e027, 0x7382a414e027, 0x5b82bc14e0a3, 0x57829c146027, 0x5b829c146087, 0x5b829c146027, 0x7382dc15e0a7, 0x5b82bc14e027, 0x7382dc14e087, 0x5b829c10e027, 0x7382dc14e027, 0x73829c10e027, 0xd3039816c0ae053828810c026, 0xd3039816c0ae054029c10c026, 0xd3039816c0a8053828810c026, 0xd3039815c0a8053828810c026, 0xd3039816c0ae054029c144026, 0xd302d815c0a8053828810c026, 0x4341a7, 0x4401a7, 0x4441a7, 0x44c1a7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R02272Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R02272Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R02272Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 83 [84, 81, 91] (by decide))
  · exact (up h 83 [84, 81, 67] (by decide))
  · exact (up h 83 [84, 81, 19] (by decide))
  · exact (up h 83 [84, 87, 91] (by decide))
  · exact (up h 83 [84, 87, 115] (by decide))
  · exact (up h 83 [84, 87, 19] (by decide))
  · exact (up h 83 [84, 91, 67] (by decide))
  · exact (up h 83 [84, 91, 115] (by decide))
  · exact (up h 83 [84, 91, 19] (by decide))
  · exact (up h 83 [84, 67, 115] (by decide))
  · exact (up h 83 [84, 67, 19] (by decide))
  · exact (up h 83 [84, 115, 19] (by decide))
  · exact (up h 83 [81, 87, 91] (by decide))
  · exact (up h 83 [81, 87, 19] (by decide))
  · exact (up h 83 [81, 91, 67] (by decide))
  · exact (up h 83 [81, 91, 19] (by decide))
  · exact (up h 83 [87, 91, 115] (by decide))
  · exact (up h 83 [87, 91, 19] (by decide))
  · exact (up h 83 [91, 67, 115] (by decide))
  · exact (up h 83 [91, 67, 19] (by decide))
  · exact (up h 83 [91, 115, 19] (by decide))
  · exact (up h 83 [67, 115, 19] (by decide))
  · exact (low h 83 [81, 87, 91, 67, 115, 19] (by decide))
  · exact (low h 83 [84, 87, 91, 67, 115, 19] (by decide))
  · exact (low h 83 [84, 81, 91, 67, 115, 19] (by decide))
  · exact (low h 83 [84, 81, 87, 67, 115, 19] (by decide))
  · exact (low h 83 [84, 81, 87, 91, 115, 19] (by decide))
  · exact (low h 83 [84, 81, 87, 91, 67, 19] (by decide))
  · exact (bitC h 18 1 0 (by decide))
  · exact (bitC h 18 1 1 (by decide))
  · exact (bitC h 18 1 2 (by decide))
  · exact (bitC h 18 1 3 (by decide))
end TripleARoot
