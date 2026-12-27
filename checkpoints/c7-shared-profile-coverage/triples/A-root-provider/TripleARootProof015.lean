import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R03840Words : List Nat := [0xb3457c2bc, 0x46a004, 0x46a084, 0xb3c580234, 0xb44584234, 0xb445842c0, 0xb4c5882c2, 0xb5458c2c4, 0xb5c5902c6, 0xb645942c8, 0xb6c5982ca, 0x46e006, 0x46e086, 0xb7459c236, 0xb7c5a0236, 0xb845a4236, 0xb845a42d0, 0xb8c5a82d2, 0xb945ac2d4, 0xb9c5b02d6, 0xba45b42d8, 0x472008, 0x472088, 0xbac5b8238, 0xbb45bc238, 0xbb45bc2dc, 0xbbc5c0238, 0xbbc5c02de, 0xbc45c4238, 0xbc45c42e0, 0xbcc5c82e2, 0xbd45cc2e4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03840Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03840Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03840Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 0 7 (by decide))
  · exact (pinD h 1 0 (by decide))
  · exact (pinD h 1 1 (by decide))
  · exact (inc h 1 1 (by decide))
  · exact (inc h 1 2 (by decide))
  · exact (prev h 1 2 (by decide))
  · exact (prev h 1 3 (by decide))
  · exact (prev h 1 4 (by decide))
  · exact (prev h 1 5 (by decide))
  · exact (prev h 1 6 (by decide))
  · exact (prev h 1 7 (by decide))
  · exact (pinD h 2 0 (by decide))
  · exact (pinD h 2 1 (by decide))
  · exact (inc h 2 1 (by decide))
  · exact (inc h 2 2 (by decide))
  · exact (inc h 2 3 (by decide))
  · exact (prev h 2 3 (by decide))
  · exact (prev h 2 4 (by decide))
  · exact (prev h 2 5 (by decide))
  · exact (prev h 2 6 (by decide))
  · exact (prev h 2 7 (by decide))
  · exact (pinD h 3 0 (by decide))
  · exact (pinD h 3 1 (by decide))
  · exact (inc h 3 1 (by decide))
  · exact (inc h 3 2 (by decide))
  · exact (prev h 3 2 (by decide))
  · exact (inc h 3 3 (by decide))
  · exact (prev h 3 3 (by decide))
  · exact (inc h 3 4 (by decide))
  · exact (prev h 3 4 (by decide))
  · exact (prev h 3 5 (by decide))
  · exact (prev h 3 6 (by decide))
def R03872Words : List Nat := [0xbdc5d02e6, 0x47600a, 0x47608a, 0xbe45d423a, 0xbec5d823a, 0xbf45dc23a, 0xbfc5e023a, 0xc045e423a, 0xc0c5e82f2, 0xc145ec2f4, 0x47a00c, 0x47a08c, 0xc1c5f023c, 0xc245f423c, 0xc2c5f823c, 0xc345fc2fc, 0xc3c60023c, 0xc3c6002fe, 0xc4460423c, 0xc44604300, 0xc4c608302, 0xc5c610306, 0xc64614308, 0xc6c61830a, 0xc7461c30c, 0xc7c62030e, 0xc84624310, 0x482010, 0x482090, 0xc9462c240, 0xc9c630240, 0xca4634240]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03872Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03872Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03872Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 3 7 (by decide))
  · exact (pinD h 4 0 (by decide))
  · exact (pinD h 4 1 (by decide))
  · exact (inc h 4 1 (by decide))
  · exact (inc h 4 2 (by decide))
  · exact (inc h 4 3 (by decide))
  · exact (inc h 4 4 (by decide))
  · exact (inc h 4 5 (by decide))
  · exact (prev h 4 6 (by decide))
  · exact (prev h 4 7 (by decide))
  · exact (pinD h 5 0 (by decide))
  · exact (pinD h 5 1 (by decide))
  · exact (inc h 5 1 (by decide))
  · exact (inc h 5 2 (by decide))
  · exact (inc h 5 3 (by decide))
  · exact (prev h 5 4 (by decide))
  · exact (inc h 5 5 (by decide))
  · exact (prev h 5 5 (by decide))
  · exact (inc h 5 6 (by decide))
  · exact (prev h 5 6 (by decide))
  · exact (prev h 5 7 (by decide))
  · exact (prev h 6 2 (by decide))
  · exact (prev h 6 3 (by decide))
  · exact (prev h 6 4 (by decide))
  · exact (prev h 6 5 (by decide))
  · exact (prev h 6 6 (by decide))
  · exact (prev h 6 7 (by decide))
  · exact (pinD h 7 0 (by decide))
  · exact (pinD h 7 1 (by decide))
  · exact (inc h 7 2 (by decide))
  · exact (inc h 7 3 (by decide))
  · exact (inc h 7 4 (by decide))
def R03904Words : List Nat := [0xcac638240, 0xcb463c240, 0xcbc640240, 0x486012, 0x486092, 0xccc648242, 0xcd464c242, 0xcdc650242, 0xce4654242, 0xcec658242, 0xcf465c242, 0x48a014, 0x48a094, 0xd04664244, 0xd0c668244, 0xd1466c244, 0xd1c670244, 0xd1c670336, 0xd24674244, 0xd24674338, 0xd2c678244, 0xd2c67833a, 0x48e016, 0x48e096, 0xd3c680246, 0xd44684246, 0xd44684340, 0xd4c688246, 0xd4c688342, 0xd5468c246, 0xd5468c344, 0xd5c690246]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03904Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03904Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03904Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 7 5 (by decide))
  · exact (inc h 7 6 (by decide))
  · exact (inc h 7 7 (by decide))
  · exact (pinD h 8 0 (by decide))
  · exact (pinD h 8 1 (by decide))
  · exact (inc h 8 2 (by decide))
  · exact (inc h 8 3 (by decide))
  · exact (inc h 8 4 (by decide))
  · exact (inc h 8 5 (by decide))
  · exact (inc h 8 6 (by decide))
  · exact (inc h 8 7 (by decide))
  · exact (pinD h 9 0 (by decide))
  · exact (pinD h 9 1 (by decide))
  · exact (inc h 9 2 (by decide))
  · exact (inc h 9 3 (by decide))
  · exact (inc h 9 4 (by decide))
  · exact (inc h 9 5 (by decide))
  · exact (prev h 9 5 (by decide))
  · exact (inc h 9 6 (by decide))
  · exact (prev h 9 6 (by decide))
  · exact (inc h 9 7 (by decide))
  · exact (prev h 9 7 (by decide))
  · exact (pinD h 10 0 (by decide))
  · exact (pinD h 10 1 (by decide))
  · exact (inc h 10 2 (by decide))
  · exact (inc h 10 3 (by decide))
  · exact (prev h 10 3 (by decide))
  · exact (inc h 10 4 (by decide))
  · exact (prev h 10 4 (by decide))
  · exact (inc h 10 5 (by decide))
  · exact (prev h 10 5 (by decide))
  · exact (inc h 10 6 (by decide))
def R03936Words : List Nat := [0xd5c690346, 0xd64694246, 0xd64694348, 0x492018, 0x492098, 0xd7469c248, 0xd7c6a0248, 0xd7c6a034e, 0xd846a4248, 0xd846a4350, 0xd8c6a8248, 0xd8c6a8352, 0xd946ac248, 0xd946ac354, 0xd9c6b0248, 0xd9c6b0356, 0x49601a, 0x49609a, 0xdac6b824a, 0xdb46bc24a, 0xdb46bc35c, 0xdbc6c024a, 0xdbc6c035e, 0xdc46c424a, 0xdc46c4360, 0xdcc6c824a, 0xdcc6c8362, 0xdd46cc24a, 0xdd46cc364, 0x49a01c, 0x49a09c, 0xde46d424c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03936Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03936Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03936Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 10 6 (by decide))
  · exact (inc h 10 7 (by decide))
  · exact (prev h 10 7 (by decide))
  · exact (pinD h 11 0 (by decide))
  · exact (pinD h 11 1 (by decide))
  · exact (inc h 11 2 (by decide))
  · exact (inc h 11 3 (by decide))
  · exact (prev h 11 3 (by decide))
  · exact (inc h 11 4 (by decide))
  · exact (prev h 11 4 (by decide))
  · exact (inc h 11 5 (by decide))
  · exact (prev h 11 5 (by decide))
  · exact (inc h 11 6 (by decide))
  · exact (prev h 11 6 (by decide))
  · exact (inc h 11 7 (by decide))
  · exact (prev h 11 7 (by decide))
  · exact (pinD h 12 0 (by decide))
  · exact (pinD h 12 1 (by decide))
  · exact (inc h 12 2 (by decide))
  · exact (inc h 12 3 (by decide))
  · exact (prev h 12 3 (by decide))
  · exact (inc h 12 4 (by decide))
  · exact (prev h 12 4 (by decide))
  · exact (inc h 12 5 (by decide))
  · exact (prev h 12 5 (by decide))
  · exact (inc h 12 6 (by decide))
  · exact (prev h 12 6 (by decide))
  · exact (inc h 12 7 (by decide))
  · exact (prev h 12 7 (by decide))
  · exact (pinD h 13 0 (by decide))
  · exact (pinD h 13 1 (by decide))
  · exact (inc h 13 2 (by decide))
def R03968Words : List Nat := [0xdec6d824c, 0xdec6d836a, 0xdf46dc24c, 0xdf46dc36c, 0xdfc6e024c, 0xdfc6e036e, 0xe046e424c, 0xe046e4370, 0xe0c6e824c, 0xe0c6e8372, 0x49e01e, 0x49e09e, 0xe1c6f024e, 0xe246f424e, 0xe2c6f824e, 0xe346fc24e, 0xe3c70024e, 0xe4470424e, 0x4a2020, 0x4a20a0, 0xe5470c250, 0xe5c710250, 0xe5c710386, 0xe64714250, 0xe64714388, 0xe6c718250, 0xe6c71838a, 0xe7471c250, 0xe7471c38c, 0xe7c720250, 0xe7c72038e, 0x4a6022]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R03968Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R03968Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R03968Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 13 3 (by decide))
  · exact (prev h 13 3 (by decide))
  · exact (inc h 13 4 (by decide))
  · exact (prev h 13 4 (by decide))
  · exact (inc h 13 5 (by decide))
  · exact (prev h 13 5 (by decide))
  · exact (inc h 13 6 (by decide))
  · exact (prev h 13 6 (by decide))
  · exact (inc h 13 7 (by decide))
  · exact (prev h 13 7 (by decide))
  · exact (pinD h 14 0 (by decide))
  · exact (pinD h 14 1 (by decide))
  · exact (inc h 14 2 (by decide))
  · exact (inc h 14 3 (by decide))
  · exact (inc h 14 4 (by decide))
  · exact (inc h 14 5 (by decide))
  · exact (inc h 14 6 (by decide))
  · exact (inc h 14 7 (by decide))
  · exact (pinD h 15 0 (by decide))
  · exact (pinD h 15 1 (by decide))
  · exact (inc h 15 2 (by decide))
  · exact (inc h 15 3 (by decide))
  · exact (prev h 15 3 (by decide))
  · exact (inc h 15 4 (by decide))
  · exact (prev h 15 4 (by decide))
  · exact (inc h 15 5 (by decide))
  · exact (prev h 15 5 (by decide))
  · exact (inc h 15 6 (by decide))
  · exact (prev h 15 6 (by decide))
  · exact (inc h 15 7 (by decide))
  · exact (prev h 15 7 (by decide))
  · exact (pinD h 16 0 (by decide))
def R04000Words : List Nat := [0x4a60a2, 0xe8c728252, 0xe9472c252, 0xe9c730252, 0xea4734252, 0xeac738252, 0xeb473c252, 0x4aa024, 0x4aa0a4, 0xec4744254, 0xecc748254, 0xecc7483a2, 0xed474c254, 0xed474c3a4, 0xedc750254, 0xedc7503a6, 0xee4754254, 0xee47543a8, 0xeec758254, 0xeec7583aa, 0x4ae026, 0x4ae0a6, 0xefc760256, 0xf04764256, 0xf047643b0, 0xf0c768256, 0xf0c7683b2, 0xf1476c256, 0xf1476c3b4, 0xf1c770256, 0xf1c7703b6, 0xf24774256]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04000Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04000Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04000Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pinD h 16 1 (by decide))
  · exact (inc h 16 2 (by decide))
  · exact (inc h 16 3 (by decide))
  · exact (inc h 16 4 (by decide))
  · exact (inc h 16 5 (by decide))
  · exact (inc h 16 6 (by decide))
  · exact (inc h 16 7 (by decide))
  · exact (pinD h 17 0 (by decide))
  · exact (pinD h 17 1 (by decide))
  · exact (inc h 17 2 (by decide))
  · exact (inc h 17 3 (by decide))
  · exact (prev h 17 3 (by decide))
  · exact (inc h 17 4 (by decide))
  · exact (prev h 17 4 (by decide))
  · exact (inc h 17 5 (by decide))
  · exact (prev h 17 5 (by decide))
  · exact (inc h 17 6 (by decide))
  · exact (prev h 17 6 (by decide))
  · exact (inc h 17 7 (by decide))
  · exact (prev h 17 7 (by decide))
  · exact (pinD h 18 0 (by decide))
  · exact (pinD h 18 1 (by decide))
  · exact (inc h 18 2 (by decide))
  · exact (inc h 18 3 (by decide))
  · exact (prev h 18 3 (by decide))
  · exact (inc h 18 4 (by decide))
  · exact (prev h 18 4 (by decide))
  · exact (inc h 18 5 (by decide))
  · exact (prev h 18 5 (by decide))
  · exact (inc h 18 6 (by decide))
  · exact (prev h 18 6 (by decide))
  · exact (inc h 18 7 (by decide))
def R04032Words : List Nat := [0xf247743b8, 0x4b2028, 0x4b20a8, 0xf3477c258, 0xf3c780258, 0xf3c7803be, 0xf44784258, 0xf447843c0, 0xf4c788258, 0xf4c7883c2, 0xf5478c258, 0xf5478c3c4, 0xf5c790258, 0xf5c7903c6, 0x4b602a, 0x4b60aa, 0xf6c79825a, 0xf7479c25a, 0xf7479c3cc, 0xf7c7a025a, 0xf7c7a03ce, 0xf847a425a, 0xf847a43d0, 0xf8c7a825a, 0xf8c7a83d2, 0xf947ac25a, 0xf947ac3d4, 0x4ba02c, 0x4ba0ac, 0xfa47b425c, 0xfac7b825c, 0xfac7b83da]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04032Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04032Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04032Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (prev h 18 7 (by decide))
  · exact (pinD h 19 0 (by decide))
  · exact (pinD h 19 1 (by decide))
  · exact (inc h 19 2 (by decide))
  · exact (inc h 19 3 (by decide))
  · exact (prev h 19 3 (by decide))
  · exact (inc h 19 4 (by decide))
  · exact (prev h 19 4 (by decide))
  · exact (inc h 19 5 (by decide))
  · exact (prev h 19 5 (by decide))
  · exact (inc h 19 6 (by decide))
  · exact (prev h 19 6 (by decide))
  · exact (inc h 19 7 (by decide))
  · exact (prev h 19 7 (by decide))
  · exact (pinD h 20 0 (by decide))
  · exact (pinD h 20 1 (by decide))
  · exact (inc h 20 2 (by decide))
  · exact (inc h 20 3 (by decide))
  · exact (prev h 20 3 (by decide))
  · exact (inc h 20 4 (by decide))
  · exact (prev h 20 4 (by decide))
  · exact (inc h 20 5 (by decide))
  · exact (prev h 20 5 (by decide))
  · exact (inc h 20 6 (by decide))
  · exact (prev h 20 6 (by decide))
  · exact (inc h 20 7 (by decide))
  · exact (prev h 20 7 (by decide))
  · exact (pinD h 21 0 (by decide))
  · exact (pinD h 21 1 (by decide))
  · exact (inc h 21 2 (by decide))
  · exact (inc h 21 3 (by decide))
  · exact (prev h 21 3 (by decide))
def R04064Words : List Nat := [0xfb47bc25c, 0xfb47bc3dc, 0xfbc7c025c, 0xfbc7c03de, 0xfc47c425c, 0xfc47c43e0, 0xfcc7c825c, 0xfcc7c83e2, 0x4be02e, 0x4be0ae, 0xfdc7d025e, 0xfe47d425e, 0xfec7d825e, 0xff47dc25e, 0xffc7e025e, 0x10047e425e, 0x4c2030, 0x4c20b0, 0x10147ec260, 0x101c7f0260, 0x10247f4260, 0x102c7f8260, 0x10347fc260, 0x103c800260, 0x4c6032, 0x4c60b2, 0x104c808262, 0x105480c262, 0x105480c404, 0x105c810262, 0x105c810406, 0x1064814262]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R04064Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R04064Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R04064Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (inc h 21 4 (by decide))
  · exact (prev h 21 4 (by decide))
  · exact (inc h 21 5 (by decide))
  · exact (prev h 21 5 (by decide))
  · exact (inc h 21 6 (by decide))
  · exact (prev h 21 6 (by decide))
  · exact (inc h 21 7 (by decide))
  · exact (prev h 21 7 (by decide))
  · exact (pinD h 22 0 (by decide))
  · exact (pinD h 22 1 (by decide))
  · exact (inc h 22 2 (by decide))
  · exact (inc h 22 3 (by decide))
  · exact (inc h 22 4 (by decide))
  · exact (inc h 22 5 (by decide))
  · exact (inc h 22 6 (by decide))
  · exact (inc h 22 7 (by decide))
  · exact (pinD h 23 0 (by decide))
  · exact (pinD h 23 1 (by decide))
  · exact (inc h 23 2 (by decide))
  · exact (inc h 23 3 (by decide))
  · exact (inc h 23 4 (by decide))
  · exact (inc h 23 5 (by decide))
  · exact (inc h 23 6 (by decide))
  · exact (inc h 23 7 (by decide))
  · exact (pinD h 24 0 (by decide))
  · exact (pinD h 24 1 (by decide))
  · exact (inc h 24 2 (by decide))
  · exact (inc h 24 3 (by decide))
  · exact (prev h 24 3 (by decide))
  · exact (inc h 24 4 (by decide))
  · exact (prev h 24 4 (by decide))
  · exact (inc h 24 5 (by decide))
end TripleARoot
