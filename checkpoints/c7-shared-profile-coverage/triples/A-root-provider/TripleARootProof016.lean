import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R04096Words : List Nat := [0x1064814408, 0x106c818262, 0x106c81840a, 0x107481c262, 0x107481c40c, 0x4ca034, 0x4ca0b4, 0x1084824264, 0x108c828264, 0x108c828412, 0x109482c264, 0x109482c414, 0x109c830264, 0x109c830416, 0x10a4834264, 0x10a4834418, 0x10ac838264, 0x10ac83841a, 0x4ce036, 0x4ce0b6, 0x10bc840266, 0x10c4844266, 0x10c4844420, 0x10cc848266, 0x10cc848422, 0x10d484c266, 0x10d484c424, 0x10dc850266, 0x10dc850426, 0x10e4854266, 0x10e4854428, 0x4d2038]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04096Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04096Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04096Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 24 5 (by decide))
  · exact (inc h 24 6 (by decide))
  · exact (prev h 24 6 (by decide))
  · exact (inc h 24 7 (by decide))
  · exact (prev h 24 7 (by decide))
  · exact (pinD h 25 0 (by decide))
  · exact (pinD h 25 1 (by decide))
  · exact (inc h 25 2 (by decide))
  · exact (inc h 25 3 (by decide))
  · exact (prev h 25 3 (by decide))
  · exact (inc h 25 4 (by decide))
  · exact (prev h 25 4 (by decide))
  · exact (inc h 25 5 (by decide))
  · exact (prev h 25 5 (by decide))
  · exact (inc h 25 6 (by decide))
  · exact (prev h 25 6 (by decide))
  · exact (inc h 25 7 (by decide))
  · exact (prev h 25 7 (by decide))
  · exact (pinD h 26 0 (by decide))
  · exact (pinD h 26 1 (by decide))
  · exact (inc h 26 2 (by decide))
  · exact (inc h 26 3 (by decide))
  · exact (prev h 26 3 (by decide))
  · exact (inc h 26 4 (by decide))
  · exact (prev h 26 4 (by decide))
  · exact (inc h 26 5 (by decide))
  · exact (prev h 26 5 (by decide))
  · exact (inc h 26 6 (by decide))
  · exact (prev h 26 6 (by decide))
  · exact (inc h 26 7 (by decide))
  · exact (prev h 26 7 (by decide))
  · exact (pinD h 27 0 (by decide))
def R04128Words : List Nat := [0x4d20b8, 0x10f485c268, 0x10fc860268, 0x1104864268, 0x110c868268, 0x111486c268, 0x111c870268, 0x4d603a, 0x4d60ba, 0x112c87826a, 0x113487c26a, 0x113487c43c, 0x113c88026a, 0x113c88043e, 0x114488426a, 0x1144884440, 0x114c88826a, 0x114c888442, 0x115488c26a, 0x115488c444, 0x4da03c, 0x4da0bc, 0x116489426c, 0x116c89826c, 0x117489c26c, 0x117c8a026c, 0x11848a426c, 0x118c8a826c, 0x4de03e, 0x4de0be, 0x119c8b026e, 0x11a48b426e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04128Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04128Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04128Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pinD h 27 1 (by decide))
  · exact (inc h 27 2 (by decide))
  · exact (inc h 27 3 (by decide))
  · exact (inc h 27 4 (by decide))
  · exact (inc h 27 5 (by decide))
  · exact (inc h 27 6 (by decide))
  · exact (inc h 27 7 (by decide))
  · exact (pinD h 28 0 (by decide))
  · exact (pinD h 28 1 (by decide))
  · exact (inc h 28 2 (by decide))
  · exact (inc h 28 3 (by decide))
  · exact (prev h 28 3 (by decide))
  · exact (inc h 28 4 (by decide))
  · exact (prev h 28 4 (by decide))
  · exact (inc h 28 5 (by decide))
  · exact (prev h 28 5 (by decide))
  · exact (inc h 28 6 (by decide))
  · exact (prev h 28 6 (by decide))
  · exact (inc h 28 7 (by decide))
  · exact (prev h 28 7 (by decide))
  · exact (pinD h 29 0 (by decide))
  · exact (pinD h 29 1 (by decide))
  · exact (inc h 29 2 (by decide))
  · exact (inc h 29 3 (by decide))
  · exact (inc h 29 4 (by decide))
  · exact (inc h 29 5 (by decide))
  · exact (inc h 29 6 (by decide))
  · exact (inc h 29 7 (by decide))
  · exact (pinD h 30 0 (by decide))
  · exact (pinD h 30 1 (by decide))
  · exact (inc h 30 2 (by decide))
  · exact (inc h 30 3 (by decide))
def R04160Words : List Nat := [0x11ac8b826e, 0x11b48bc26e, 0x11bc8c026e, 0x11c48c426e, 0x4e2040, 0x4e20c0, 0x11d48cc270, 0x11dc8d0270, 0x11dc8d0466, 0x11e48d4270, 0x11e48d4468, 0x11ec8d8270, 0x11ec8d846a, 0x11f48dc270, 0x11f48dc46c, 0x11fc8e0270, 0x11fc8e046e, 0x4e6042, 0x120c8e8272, 0x12148ec272, 0x121c8f0272, 0x12248f4272, 0x122c8f8272, 0x12348fc272, 0x4ea044, 0x4ea0c4, 0x1244904274, 0x124c908274, 0x124c908482, 0x125490c274, 0x125490c484, 0x125c910274]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04160Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04160Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04160Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 30 4 (by decide))
  · exact (inc h 30 5 (by decide))
  · exact (inc h 30 6 (by decide))
  · exact (inc h 30 7 (by decide))
  · exact (pinD h 31 0 (by decide))
  · exact (pinD h 31 1 (by decide))
  · exact (inc h 31 2 (by decide))
  · exact (inc h 31 3 (by decide))
  · exact (prev h 31 3 (by decide))
  · exact (inc h 31 4 (by decide))
  · exact (prev h 31 4 (by decide))
  · exact (inc h 31 5 (by decide))
  · exact (prev h 31 5 (by decide))
  · exact (inc h 31 6 (by decide))
  · exact (prev h 31 6 (by decide))
  · exact (inc h 31 7 (by decide))
  · exact (prev h 31 7 (by decide))
  · exact (pinD h 32 0 (by decide))
  · exact (inc h 32 2 (by decide))
  · exact (inc h 32 3 (by decide))
  · exact (inc h 32 4 (by decide))
  · exact (inc h 32 5 (by decide))
  · exact (inc h 32 6 (by decide))
  · exact (inc h 32 7 (by decide))
  · exact (pinD h 33 0 (by decide))
  · exact (pinD h 33 1 (by decide))
  · exact (inc h 33 2 (by decide))
  · exact (inc h 33 3 (by decide))
  · exact (prev h 33 3 (by decide))
  · exact (inc h 33 4 (by decide))
  · exact (prev h 33 4 (by decide))
  · exact (inc h 33 5 (by decide))
def R04192Words : List Nat := [0x125c910486, 0x1264914274, 0x1264914488, 0x126c918274, 0x126c91848a, 0x4ee046, 0x4ee0c6, 0x127c920276, 0x1284924276, 0x1284924490, 0x128c928276, 0x128c928492, 0x129492c276, 0x129492c494, 0x129c930276, 0x129c930496, 0x12a4934276, 0x12a4934498, 0x4f2048, 0x4f20c8, 0x12b493c278, 0x12bc940278, 0x12bc94049e, 0x12c4944278, 0x12c49444a0, 0x12cc948278, 0x12cc9484a2, 0x12d494c278, 0x12d494c4a4, 0x12dc950278, 0x12dc9504a6, 0x4f604a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04192Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04192Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04192Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 33 5 (by decide))
  · exact (inc h 33 6 (by decide))
  · exact (prev h 33 6 (by decide))
  · exact (inc h 33 7 (by decide))
  · exact (prev h 33 7 (by decide))
  · exact (pinD h 34 0 (by decide))
  · exact (pinD h 34 1 (by decide))
  · exact (inc h 34 2 (by decide))
  · exact (inc h 34 3 (by decide))
  · exact (prev h 34 3 (by decide))
  · exact (inc h 34 4 (by decide))
  · exact (prev h 34 4 (by decide))
  · exact (inc h 34 5 (by decide))
  · exact (prev h 34 5 (by decide))
  · exact (inc h 34 6 (by decide))
  · exact (prev h 34 6 (by decide))
  · exact (inc h 34 7 (by decide))
  · exact (prev h 34 7 (by decide))
  · exact (pinD h 35 0 (by decide))
  · exact (pinD h 35 1 (by decide))
  · exact (inc h 35 2 (by decide))
  · exact (inc h 35 3 (by decide))
  · exact (prev h 35 3 (by decide))
  · exact (inc h 35 4 (by decide))
  · exact (prev h 35 4 (by decide))
  · exact (inc h 35 5 (by decide))
  · exact (prev h 35 5 (by decide))
  · exact (inc h 35 6 (by decide))
  · exact (prev h 35 6 (by decide))
  · exact (inc h 35 7 (by decide))
  · exact (prev h 35 7 (by decide))
  · exact (pinD h 36 0 (by decide))
def R04224Words : List Nat := [0x4f60ca, 0x12ec95827a, 0x12f495c27a, 0x12f495c4ac, 0x12fc96027a, 0x12fc9604ae, 0x130496427a, 0x13049644b0, 0x130c96827a, 0x130c9684b2, 0x131496c27a, 0x131496c4b4, 0x4fa04c, 0x4fa0cc, 0x132497427c, 0x132c97827c, 0x132c9784ba, 0x133497c27c, 0x133497c4bc, 0x133c98027c, 0x133c9804be, 0x134498427c, 0x13449844c0, 0x134c98827c, 0x134c9884c2, 0x4fe04e, 0x4fe0ce, 0x135c99027e, 0x136499427e, 0x136c99827e, 0x137499c27e, 0x137c9a027e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04224Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04224Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04224Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pinD h 36 1 (by decide))
  · exact (inc h 36 2 (by decide))
  · exact (inc h 36 3 (by decide))
  · exact (prev h 36 3 (by decide))
  · exact (inc h 36 4 (by decide))
  · exact (prev h 36 4 (by decide))
  · exact (inc h 36 5 (by decide))
  · exact (prev h 36 5 (by decide))
  · exact (inc h 36 6 (by decide))
  · exact (prev h 36 6 (by decide))
  · exact (inc h 36 7 (by decide))
  · exact (prev h 36 7 (by decide))
  · exact (pinD h 37 0 (by decide))
  · exact (pinD h 37 1 (by decide))
  · exact (inc h 37 2 (by decide))
  · exact (inc h 37 3 (by decide))
  · exact (prev h 37 3 (by decide))
  · exact (inc h 37 4 (by decide))
  · exact (prev h 37 4 (by decide))
  · exact (inc h 37 5 (by decide))
  · exact (prev h 37 5 (by decide))
  · exact (inc h 37 6 (by decide))
  · exact (prev h 37 6 (by decide))
  · exact (inc h 37 7 (by decide))
  · exact (prev h 37 7 (by decide))
  · exact (pinD h 38 0 (by decide))
  · exact (pinD h 38 1 (by decide))
  · exact (inc h 38 2 (by decide))
  · exact (inc h 38 3 (by decide))
  · exact (inc h 38 4 (by decide))
  · exact (inc h 38 5 (by decide))
  · exact (inc h 38 6 (by decide))
def R04256Words : List Nat := [0x13849a427e, 0x502050, 0x5020d0, 0x13949ac280, 0x139c9b0280, 0x139c9b04d6, 0x13a49b4280, 0x13a49b44d8, 0x13ac9b8280, 0x13ac9b84da, 0x13b49bc280, 0x13b49bc4dc, 0x13bc9c0280, 0x13bc9c04de, 0x13d49cc4e4, 0x13dc9d04e6, 0x13e49d44e8, 0x13ec9d84ea, 0x13f49dc4ec, 0x50a054, 0x50a0d4, 0x140c9e8284, 0x14149ec284, 0x141c9f0284, 0x14249f4284, 0x142c9f8284, 0x50e056, 0x50e0d6, 0x1444a04286, 0x144ca08286, 0x1454a0c286, 0x145ca10286]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04256Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04256Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04256Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 38 7 (by decide))
  · exact (pinD h 39 0 (by decide))
  · exact (pinD h 39 1 (by decide))
  · exact (inc h 39 2 (by decide))
  · exact (inc h 39 3 (by decide))
  · exact (prev h 39 3 (by decide))
  · exact (inc h 39 4 (by decide))
  · exact (prev h 39 4 (by decide))
  · exact (inc h 39 5 (by decide))
  · exact (prev h 39 5 (by decide))
  · exact (inc h 39 6 (by decide))
  · exact (prev h 39 6 (by decide))
  · exact (inc h 39 7 (by decide))
  · exact (prev h 39 7 (by decide))
  · exact (prev h 40 3 (by decide))
  · exact (prev h 40 4 (by decide))
  · exact (prev h 40 5 (by decide))
  · exact (prev h 40 6 (by decide))
  · exact (prev h 40 7 (by decide))
  · exact (pinD h 41 0 (by decide))
  · exact (pinD h 41 1 (by decide))
  · exact (inc h 41 3 (by decide))
  · exact (inc h 41 4 (by decide))
  · exact (inc h 41 5 (by decide))
  · exact (inc h 41 6 (by decide))
  · exact (inc h 41 7 (by decide))
  · exact (pinD h 42 0 (by decide))
  · exact (pinD h 42 1 (by decide))
  · exact (inc h 42 3 (by decide))
  · exact (inc h 42 4 (by decide))
  · exact (inc h 42 5 (by decide))
  · exact (inc h 42 6 (by decide))
def R04288Words : List Nat := [0x1464a14286, 0x512058, 0x5120d8, 0x147ca20288, 0x1484a24288, 0x148ca28288, 0x1494a2c288, 0x149ca30288, 0x51605a, 0x5160da, 0x14b4a3c28a, 0x14bca4028a, 0x14c4a4428a, 0x14cca4828a, 0x14d4a4c28a, 0x51a05c, 0x51a0dc, 0x14eca5828c, 0x14f4a5c28c, 0x14fca6028c, 0x1504a6428c, 0x150ca6828c, 0x51e05e, 0x51e0de, 0x1524a7428e, 0x152ca7828e, 0x152ca7853a, 0x1534a7c28e, 0x1534a7c53c, 0x153ca8028e, 0x153ca8053e, 0x1544a8428e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04288Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04288Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04288Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 42 7 (by decide))
  · exact (pinD h 43 0 (by decide))
  · exact (pinD h 43 1 (by decide))
  · exact (inc h 43 3 (by decide))
  · exact (inc h 43 4 (by decide))
  · exact (inc h 43 5 (by decide))
  · exact (inc h 43 6 (by decide))
  · exact (inc h 43 7 (by decide))
  · exact (pinD h 44 0 (by decide))
  · exact (pinD h 44 1 (by decide))
  · exact (inc h 44 3 (by decide))
  · exact (inc h 44 4 (by decide))
  · exact (inc h 44 5 (by decide))
  · exact (inc h 44 6 (by decide))
  · exact (inc h 44 7 (by decide))
  · exact (pinD h 45 0 (by decide))
  · exact (pinD h 45 1 (by decide))
  · exact (inc h 45 3 (by decide))
  · exact (inc h 45 4 (by decide))
  · exact (inc h 45 5 (by decide))
  · exact (inc h 45 6 (by decide))
  · exact (inc h 45 7 (by decide))
  · exact (pinD h 46 0 (by decide))
  · exact (pinD h 46 1 (by decide))
  · exact (inc h 46 3 (by decide))
  · exact (inc h 46 4 (by decide))
  · exact (prev h 46 4 (by decide))
  · exact (inc h 46 5 (by decide))
  · exact (prev h 46 5 (by decide))
  · exact (inc h 46 6 (by decide))
  · exact (prev h 46 6 (by decide))
  · exact (inc h 46 7 (by decide))
def R04320Words : List Nat := [0x1544a84540, 0x522060, 0x5220e0, 0x155ca90290, 0x1564a94290, 0x156ca98290, 0x156ca9854a, 0x1574a9c290, 0x1574a9c54c, 0x157caa0290, 0x157caa054e, 0x159cab0556, 0x15a4ab4558, 0x15acab855a, 0x15b4abc55c, 0x52a064, 0x52a0e4, 0x15d4acc294, 0x15dcad0294, 0x15e4ad4294, 0x15ecad8294, 0x52e066, 0x52e0e6, 0x160cae8296, 0x1614aec296, 0x161caf0296, 0x1624af4296, 0x532068, 0x5320e8, 0x1644b04298, 0x164cb08298, 0x1654b0c298]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04320Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04320Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04320Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 46 7 (by decide))
  · exact (pinD h 47 0 (by decide))
  · exact (pinD h 47 1 (by decide))
  · exact (inc h 47 3 (by decide))
  · exact (inc h 47 4 (by decide))
  · exact (inc h 47 5 (by decide))
  · exact (prev h 47 5 (by decide))
  · exact (inc h 47 6 (by decide))
  · exact (prev h 47 6 (by decide))
  · exact (inc h 47 7 (by decide))
  · exact (prev h 47 7 (by decide))
  · exact (prev h 48 4 (by decide))
  · exact (prev h 48 5 (by decide))
  · exact (prev h 48 6 (by decide))
  · exact (prev h 48 7 (by decide))
  · exact (pinD h 49 0 (by decide))
  · exact (pinD h 49 1 (by decide))
  · exact (inc h 49 4 (by decide))
  · exact (inc h 49 5 (by decide))
  · exact (inc h 49 6 (by decide))
  · exact (inc h 49 7 (by decide))
  · exact (pinD h 50 0 (by decide))
  · exact (pinD h 50 1 (by decide))
  · exact (inc h 50 4 (by decide))
  · exact (inc h 50 5 (by decide))
  · exact (inc h 50 6 (by decide))
  · exact (inc h 50 7 (by decide))
  · exact (pinD h 51 0 (by decide))
  · exact (pinD h 51 1 (by decide))
  · exact (inc h 51 4 (by decide))
  · exact (inc h 51 5 (by decide))
  · exact (inc h 51 6 (by decide))
end TripleARoot
