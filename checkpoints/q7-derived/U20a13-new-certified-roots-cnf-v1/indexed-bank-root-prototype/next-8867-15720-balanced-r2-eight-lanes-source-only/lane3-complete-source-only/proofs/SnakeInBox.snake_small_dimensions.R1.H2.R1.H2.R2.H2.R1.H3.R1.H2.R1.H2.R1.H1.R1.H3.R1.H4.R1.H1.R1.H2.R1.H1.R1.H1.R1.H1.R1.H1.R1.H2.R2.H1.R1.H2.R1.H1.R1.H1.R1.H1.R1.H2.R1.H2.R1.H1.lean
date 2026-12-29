import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7Rup
def Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by
  intro i hi he
  exact h ⟨i,hi,he⟩
theorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}
    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by
  intro i hi he
  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi
  rcases hi with hOld|hNew
  · exact h i hOld he
  · have hh := of_decide_eq_true hNew
    subst i
    unfold other at he
    split at he
    · have eq : (k+1)/2 = k/2 := by omega
      have mod : (k+1)%2 = 1 := by omega
      rw [eq,mod] at he
      simp_all
    · have eq : (k-1)/2 = k/2 := by omega
      have mod : (k-1)%2 = 0 := by omega
      rw [eq,mod] at he
      simp_all
theorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :
    (outside m a).testBit i = true := by
  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)

def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (w : Nat) := readBits 8192 w
def rup : Nat → Store → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by
  induction n generalizing a code with
  | zero => simp [rup] at ok
  | succ n ih =>
    simp only [rup] at ok
    split at ok
    · rename_i z
      exact conflict (h _) bad z
    rename_i nz
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)
    exact ih _ _ (bad_extend bad t) rest
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok

structure Step where
  word : Nat
  count : Nat
  code : Nat

def build : Store → Nat → List Nat → Store
 | s,_,[] => s
 | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws
theorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)
    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by
  induction ws generalizing s i with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    · exact insert 15 h i (hs x (by simp))
    · intro w hw; exact hs w (by simp [hw])
def initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws
set_option maxRecDepth 8192 in
theorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])
    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by
  apply build_good
  · intro i
    cases ws with
    | nil => contradiction
    | cons x xs => exact h x (by simp)
  · exact h

def run : Store → Nat → List Step → Option Store
 | s,_,[] => some s
 | s,i,t::ts =>
   if rup t.count s (val t.word) t.code then
     run (put 15 s i (val t.word)) (i+1) ts
   else none
theorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)
    (out : Store) (e : run s i ts = some out) : Good f out := by
  induction ts generalizing s i with
  | nil => simp [run] at e; subst out; exact h
  | cons t ts ih =>
    simp only [run] at e
    split at e
    · rename_i ok
      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e
    · simp at e
def fits (s : Store) (os : List (Nat × Nat)) : Bool :=
  os.all fun x => get s x.1 == val x.2
def check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=
  if ws.isEmpty then false
  else match run (initial ws) ws.length ts with
       | none => false
       | some s => fits s os
theorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))
    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :
    ∀ o ∈ os, Sat f (val o.2) := by
  unfold check at ok
  split at ok
  · simp at ok
  rename_i hn
  have hne : ws ≠ [] := fun e => by subst ws; simp at hn
  split at ok
  · simp at ok
  rename_i out e
  have g := run_good _ (initial_good ws hne h) ws.length ts out e
  intro o ho
  have z := List.all_eq_true.mp ok o ho
  rw [←beq_iff_eq.mp z]
  exact g o.1
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
def gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=
  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0
def indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=
  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)
theorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))
    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :
    ∀ w ∈ gather ss is, Sat f (val w) := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have a := of_decide_eq_true ha
  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢
  have b := of_decide_eq_true hb
  rw [List.getElem?_eq_getElem b,Option.getD_some]
  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)
end Q7Rup

namespace U25NextBalanced
open Q7Rup
def ws : List Nat := [0x10e004, 0xe005, 0x94012005, 0x2480a4012005, 0xb401a005, 0x26005, 0x6402a005, 0xd402a005, 0x9402a00d003501800a4032005, 0xcdc04601300790248104040005, 0x1a80a404a005, 0x3280d404a005, 0x9402a00d003801800a404c005, 0x66e023009802c0104052005, 0xd4e83ac1c20d0048821c0e205a02c0124052005, 0x1bd703881700a004d01e00c005a005, 0x6c8c1d608003f81e40e807102680e006a005, 0x26812408a005, 0x32813408a005, 0xa603300e206c02e0134092005, 0x66e023009e04c01e4092005, 0xa603300e206502e014009a005, 0x4580fe05602080fc02e006, 0x9402a00d003801800a4048008, 0x5200d00580280124088008, 0x8240d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0xcdc047813c09802f00f806e00e, 0x11e00f, 0xcbb6524124012, 0x4600b0038010006402c014, 0x2f011803c81c40d00570208080032014, 0x9a01d007803801a80c8048014, 0xcf3066016a0a004b021c050018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x6eab4dc2700a004041d60e106000c0040019, 0x104042019, 0x2080e406a019, 0x3c80e406a019, 0x3c8104072019, 0x3c81840b2019, 0x132019, 0x1b00d005f028013e099048822010e01e, 0x19b80cf037814009a04c823810e01e, 0xd806802f814009f04c824410e01e, 0xcf037817c0a004f826811c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x3f80fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0x1b2207583401800800278134082020, 0x184082021, 0xba021, 0x2aa14809c04cc25812705f01f808003e81d00e2021, 0x36460f80758278100021, 0xeb0600278130021, 0x1b2307c03ac13c021, 0xdeb81f40f20710340194088024, 0x5a80e406a025, 0x14e027, 0xd403a01700a90530290110028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080e406a029, 0x3c80e406a029, 0x348194092029, 0x34819c092029, 0x3c81a4092029, 0x2ac1550a404e024e0cc0280132096044021c098029, 0x1b2307581e40d2029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xdd583f0100074038818407802d, 0x3881b409a02d, 0x3e81c40da02d, 0x3f810407e02f, 0x1780a0030010007f03d81e40e806802080f006a030, 0xa0030010004101f00f0070030, 0xb802000f2071033814009e030, 0x1b2307582000fa079038814009e030, 0x5c0100071036019c0a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x5c010007103701b00a0030, 0x5c010007103701b00d0030, 0x162031, 0x166033, 0x4ca034, 0xbc02000fe07903a01a006e035, 0xd6483e010007d03b01a0070035, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x1f00eb0540104072035, 0x1f407a035, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0x3c81d40ca035, 0x3e81e40ea035, 0xdd587f01d60e105e01e40ea035, 0x6eac3f80eb07081e40ea035, 0xeb06002d8080036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b829812c036, 0xd3703ac16c036, 0x4ce036, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00b0038, 0x6c8f5920eb070836413208003e81e40d0038, 0x6b2439a10107583841b80d904c81e40d0038, 0x2aa138099c082039, 0x9940ea039, 0x172039, 0xd37690417403a, 0x3f810407e03b, 0xbe03f010007d03a01c409a03c, 0xdd585f01f808003d01d00b803c, 0x15509c008203d, 0x3f81ec0ee03f, 0x17e03f, 0x35959e70758300158040, 0xd3703ac180040, 0x5200d0058028012408c044, 0x1bc0ce047, 0xd4e69b4190048, 0xd6569bc190048, 0x38814409a049, 0x1b2307581c40d2049, 0xd4e83ac1c20d0048821c09c04c, 0x3ac1c20cd048823811004c, 0x6a743980eb070834012204c, 0x35901cc075838412204c, 0x6a744420eb06a034019004c, 0x6b204420eb06a034019004c, 0xd656a7419804c, 0x375626612c09382020fe07c83841be04c, 0x38814409e04d, 0x1840ba04d, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xa4419a04d, 0xd4e87381fe0eb070824410e04e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3f81c40de04f, 0x19e04f, 0x69bf2900eb04881c40c2051, 0x35edac706b03500ac054, 0x3e81e40ea055, 0x1b2059, 0x1b605b, 0x1be05f, 0x1bab07883ac1c20d806802800f8060, 0x1bab07c83ac1c20d806802800f8060, 0x1bab07f83ac1c20d806802800f8060, 0x6eac1fa0eb07083701a00be050027c0fc060, 0x1d60e106f03701b00d0067828010e060, 0xf003841bc0dc06c0340140060, 0x522060, 0x7382020eb070833c10e061, 0x8083841b2061, 0x8083841ba061, 0xa401c2061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1baa07c03c01d6069, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0xdeb09601d60e106f02f80fc07c, 0x6eac3f80ff075838416a07c, 0xfe03f41f40f4076037017807c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0x6eac1fc07e, 0x202081, 0x1ac90e706601d60e106f83601a00cf0500264110087, 0x23c112087, 0x4c8244112087, 0x548244112087, 0x648244112087, 0x3ac1b00d006783241700a004c825011c087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0x29c11e087, 0x31c11e087, 0x12708801e00eb06c034019a0c00500264122087, 0x7381d60d00678324122087, 0x1d60dd0678324122087, 0x126087, 0x5b826412e087, 0x7381d60e1068033c13e087, 0x67832418e087, 0xd6487381d60e106a034019e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x1c808083e41c20d00648318152088, 0x7201d00d8068032418c088, 0x17a08d, 0x6601700a904c8258128091, 0x3300d805a82a4132091, 0x384142091, 0x7882c4152091, 0x43a0f206d03581a8092, 0x2d4132095, 0x136095, 0x27012702e4152099, 0x5c82dc16a099, 0x7c82e416a099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x8741f40de06e036c19409a, 0x8c01f40de06e036c19409a, 0x36c13e09b, 0x1ba09b, 0x6f81fc0c005f82e815c09e, 0x49e09e, 0x70837c19e09f, 0x1a407202d01580a5, 0x6c01e00c005882b81580a8, 0x5c82dc16a0a9, 0x1d60ad, 0x1d60af, 0x55426408083e41c20b1, 0x9c42020b1, 0x4ca0b4, 0x7e83d41aa0b5, 0x1d60bb, 0x1560aa81fa0bd, 0x8002020fe07e03e01e00c0, 0x7a01f00f007483981c80c8, 0x7083641aa0c9, 0x7083641ae0c9, 0x1d60cb, 0x3841ba0cd, 0x1b22d6383681ac0d4, 0x3ec0fe07c03dc1cc0d6, 0x3dc1be0d7, 0x8083841ba0d9, 0x8083841be0d9, 0x8083e41c20d9, 0x8083841be0dd, 0x3f41c20dd, 0x8083fc1c20df, 0xd4e89641d60e1, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x40a117, 0x41a119, 0x37ae119, 0x37ae11f, 0x432129, 0x37ae129, 0x37ae135, 0x408141, 0x418141, 0x37ae141, 0x42a149, 0x37ae149, 0x37ae14d, 0x410171, 0x428171, 0x37ae171, 0x41a179, 0x430179, 0x37ae179, 0x37ae17d, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x46219f, 0x44a1a5, 0x4401a9, 0x4401b1, 0x4621b1, 0x43a1b7, 0x43a1bf, 0x44a1c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4601cf, 0x4501e1, 0x4401e9, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4581fd, 0x458201, 0x15509c04c824e, 0x52224f, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x22107583841b80d606a033c134092, 0xd9183ac0fa0710370184092030, 0x1d60e106802c4120087, 0x2900d8066032010107583841b00d006002c4132087, 0x19b807083601a00cf04c824410e01e, 0x6b201d60e1048823811004c, 0x33cc10107883ac1c20b10488104032005, 0x1ac808083ac1c20d80680300162087]
def ts : List Step := [⟨0x1ac907c03ac1b00c005a82a0140099044021c10007f03e810006a030,34,0xa3013c00e0037c07580d800de02f8022006100c601900060020009e00280250047010603ec0b40121025604b009c016e02d4059c003800000d001b006000e8⟩, ⟨0x2020f107583841b00d006002c4132087,33,0x82005a015c020803100ce00dc0bb806801fe01880ae80c5024a03000638114022604540730124023a018007280c801fc04bc0b7016a02ce05d80658171⟩, ⟨0x35922aa13804041fe0e10600104060020,13,0x6202ba00dc09280c00230045c064012f02dc05a80b38080⟩, ⟨0x4041d60e106c03401800b104c821c082020,45,0xa500a4015008b001a000802fc0280043006e058003d00ff00c400bc0ad002b006001f402a8036018e05e4041003800740200092011d02d00484000006001ca032007f012f02dc05a80658171016c05e00b38176⟩, ⟨0xa4039a10107583841b00d006002c4132087,6,0xb90145027604f80a7014b⟩, ⟨0x1ac908083fc1d60e106c0340140071030014009e030,7,0x16406000a6022e03200b50167⟩, ⟨0xd4e84041d60e106c03401800b104c821c0c004f,26,0x5280bf012e02cc02f005c0138031c0be0093011a05ec055016d024601800728171019004d40b7016a016c05e00b38176⟩, ⟨0xd4e89381e00eb07083601a00c004c824410e04c,7,0x3500a50091011a05a009080e5⟩, ⟨0x4041d60e106c034019c0c0058826410e040,43,0x45806280bf012e016002d00b0002a026004a017e02b60278057017d003a057c04d816002c6020c04200fb023204680b4012102da048c06b8005000001800b880c8026404d40b7016a016c05e00b38176⟩, ⟨0x1b2314809c039810107583841b00d00600264122087026010406001e,24,0x22c049405f806500cc015c041002d005e058008f0163011a0394064012f02dc05a8040006202b400c0092011d⟩, ⟨0xd9189c02020eb07083601a00a00388104072021,21,0x3e014a045802400bf0092019803d0079019004e40b7016a015400f0031015a006000c4092011d⟩, ⟨0x2020eb07083601a00ce06002c4132087,32,0x2fa026c0b1811e02c000bc015808200ae060401e003102f402000bf8124023a05a0090806001ca032007f012f02dc05a80658171016c05e00b38176⟩, ⟨0x4041d60e106c03401800b104c821c0c0041,55,0x16804480b00110025c03500ce014a0458076003f01d000ac08f00ff00c402080b0015a00ae06000b98030030200c401e817a0100046408d0124023a05a0090816d0246018007280c801fc04bc09a813902dc05a806580b602f0059c0bb00d0030405c40bd80aa⟩, ⟨0x3647a6f08083e41d60e106c034019e0b104c821c0e2060,35,0x22402d00880160033803500ec01d0025404b80ff00c4029408b00fd02320468092011d02d004840b6812300c003940640135027205b80b500d00116058c0b8809d⟩, ⟨0xa4039e10107583841b00d006002c4132087,6,0xb90145027604f80a90151⟩, ⟨0x2020eb07083601a00c0058826410e060,54,0x61810001c4040c06e805d01fe056409d0157011205680638140027e04f404400f6021e036c04c80c901aa036406e0185016603000c2008b02c602100c180aa0236049008e8168024205b4091806001ca03f80b500cb016c05e00b38176013a03400c10171⟩, ⟨0x10107583841b00d006002c4132087,17,0xf901c8051409f00ff02a405440ae00ab015c06180c1017801f603f00b880fe⟩, ⟨0x1ac908083c41d60e106c03401800b104c02440c0041,33,0x4f008c0158011007f004a00f4036003700c4057409280c0018e029008a0113022a039808f806001ca03200978138027205b80b50167010003f8092011d⟩, ⟨0x1ac908083ac1c20d806803001620910388180082020,29,0x6500fc04940528116017e00dc03d006202b400c001b00c702f200e001d006001ca0320097813902dc05a80b380aa010003f8092011d⟩, ⟨0x353a0f007583841a00c0058823810e04c,12,0x1f203300a2808c029c024404680fb01f805a00908171⟩, ⟨0x4041d60e106c034019c0c0058821c0c0041,39,0x14003e8055018e003c0be00930314026c0b1811e02c0015c01100cf03020094020003d031202d80c40080024804740b40121000001800728171019003f8097816e02d4059c0bb0187⟩, ⟨0x35939e608083c41d60e10588244032005,18,0x31000802ba013c09280c0008e045008980e60248047403000fe025605b80b50167⟩, ⟨0xcdc047813c09803f817806e00e,3,0xd000d802f⟩, ⟨0x4041d60e106c03401800b10438180098040,58,0x85010b00e203e8049006f00e6063407a80c701fe0444051815a015203e407b0153028a05540a38146019e0344069001c021005300a701490314024404680fc02020468092011d01ca03f8094816e02d4059c0890163010806300110160030e020c07d8168024205d80b88000⟩, ⟨0x2020eb07083601a00ce06002c410e060,36,0x14a02fc04b80b300bc017004e00c702f8024c0c700b60318008804d816002c6020c042018b01f605a0090816d0246000003000e502e2032009a816e02d4059c0bb0187⟩, ⟨0x2020eb07083601a00c0058821c0c0041,31,0xb807a0141010402a00a9005701ee03640c080310080062405b01880100049008e806001ca032007f012f02dc05a80b38176030e03400c78171⟩, ⟨0x3647a6f08083e41d60e106c034019e0b104381c40c004d,38,0xa4015101c2035406680da0168022002f808901620168058006a012e02540638062014a045808b80fd02320468092011d02d004840b6812300c003940b880c8026a04e40b7016a⟩, ⟨0x3757a6f08083fc1d60e106c034019e09104381c40c004d,15,0x22000980d60210025c04a80a8014c04440b4012100000394099016e⟩, ⟨0x3647a6f13803ac1c20d8068033c12208704001fc0fa079038818009a030,30,0xad006201ec002c07b80420150004806b00b0011002c4044805f00ba025c08c811a024804740b401210000039409a816e02d402cc0b68123⟩, ⟨0x10107583841b00d006002c410e060,47,0x53c06a8156011001b400a001001ee009c0540062020404400ae80c5018c064c06381920180064405b018c004405800c70083010806400c780fb024804740b40121000001800728171019003f8094016e02d4059c0bb0187⟩, ⟨0x359210107583841800b104c02440c2041,34,0x290050016c058003e8055022c044c01100c700f402fc0118179007000e801b803c0100049008e816802420180064012f02dc05a80b3815e00c4057005700fe⟩, ⟨0x6c8f4de1c808083e41d60e10680318152088038818409e030,11,0x5c004e0088018a031c0700116022e05a0090816a⟩, ⟨0x2020eb07083601a00c0058821c09e04c,47,0x1d00370027005202cc060019601f205600a281480194034c0a6814e0296062804680fc02da048c03000c8027005b80b5006202b802b807f0163010802d80c6002202c0020c0ca8194030e03ec0b4012102e200000b38176⟩, ⟨0x10107583841b00d006002c410e04f,43,0x45806280bf012e016002d00b0002a026004a0197023204680b6812300c00320099013502dc05a8057009e016c06300110167010800740af8160010606540ca018702ec05c407d81680242001400000d7⟩, ⟨0x8083ac1c20d80680300162087,71,0x4001380bd0180031c061811601c4030806280dd012e033002d00f90160051409d8157002a05480a80098012802ac068008b0136066004f00b603180074011015f02c0058c0418084032a03fc031015c015a02b80ca0187026a04c80b7016a02ce05d807d80fc0232046808d811d02d004840b6812301ae0014000006001ca05c406400fe⟩, ⟨0x1ba907e02a00f2058024810407003501800a4048008,7,0x1a409b80c4025404ac00b804d⟩, ⟨0x353810107883ac1c20d90588244082005,43,0x2bc025804c002e04ac0b7016c017002e40cd0003010e03b4011000a02ea011c0b0011e02c6046408d00ba02d6048805e011c02cc05900b1012000c00284033810e01cc01880ae8125022803f8092011d⟩, ⟨0x2020f107583841b20c00588244082005,33,0x7f010200f403b0057007001b009c8138025e0314063816e02d403000b381650336019c04000600190028408700e6022a01880ae8125022803f8092011d⟩, ⟨0x10107883ac1c20d906002c4122005,29,0x77018a0088027804a02d40630060016702ca011c0b00163010602100ce006202ba049408a00e601f6049008e81680242032007f010e⟩, ⟨0x1ac81560a404e00eb07083501a00c804c824410e04c,18,0x2700f6004204f406780d1012005d0072811e02c6059401500cb01fe0574092011d⟩, ⟨0x33700eb06f03701b60a004c824410e01e,8,0x28203c801600f3019e00bc08e8107⟩, ⟨0xd6409c01e00eb07083781b80db06a03401900c0058826410e04c,20,0x1c603a807480f901ec03c40a2013d019e03440a4809002e8023807d80fc023a041c0658171⟩, ⟨0x6eab59010107583841a00c0058826410e041,57,0x18000404c000c81340266016c008808900a600100d0005102c201f00190035007400c40cf8109010e03bc07700ed01f603f0080816402c4048003000e501900284086010d010003f8092011d02c004780b1816502d402d408700b70176047005e019d033205c40000122⟩, ⟨0x3755ac808083ac1c20d006002c410e041,55,0x27c0500106020a030400b0087009001d000f0009003e003409b0127024c0208097012d025e00e80140024004a001801101a1016e05a405c00b5017605a808e00bc02d604880b201620240000403000c801fc0284087010d033a06640b8800002c004780b18165⟩, ⟨0x6c8b59010107583841a00c0058826410e041,45,0xde01d204f80b780d802a2054003900dc0066026801c803a007600c40d0019f021205900b1012001ae0394064010c021a0674000008001fc049008e8160023c058c0b2812f02dc0688065817101da03b80778199⟩, ⟨0xd6409c01e00eb07083781b80d606a03401900c0058826410e04c,7,0x39c0a481a0011c047006b8171⟩, ⟨0x359010107583841a00c0058826410e041,36,0x160021804b005c00b6021404480110348022805b01a3010e03bc07700ed02320468090016d0246018006400fe01420430086819d033205c40000165026204d40b701a2⟩, ⟨0x1ac808083ac1c20d006002c410e041,28,0x6000d80ad00c700c4046001301250070008c01d002500440694097816e0344058008f016302ca01800b880c8010003f8092011d⟩, ⟨0x1ac908083ac1c20c0058824408201f,11,0x31c01b0179007400c4092011d00c003f80b50167⟩, ⟨0x8083ac1c20d006002c410e041,45,0xb20160029c0358082018a010403a807400ae01a401b806600c4056801801a7027004bc0b700b3016c05a80600167034c020008c811a024804740b6812300c0039406400fe01420438056010c033a06640b88000⟩, ⟨0x10107583841a00c0058826410e04c,49,0x4501f001ec0a10104004203440690078029605500a1813d0314023404781190234039408600b3018004380b681230054032c0770047001c022007680a1016c059c0ce8000014403c00cc816502e2058c0420083035003ec0b40121⟩, ⟨0x8083ac1c20d006002c4132087,37,0xb0010c025802e005b010a022400881a9011003b408c811a02d0048403000c8014202cc060010e02da048c05b019d033205c40000131026a05b80b5016702ca058c04201a8⟩]
def os : List (Nat × Nat) := [(375,0x1ac907c03ac1b00c005a82a0140099044021c10007f03e810006a030), (376,0x2020f107583841b00d006002c4132087), (377,0x35922aa13804041fe0e10600104060020), (378,0x4041d60e106c03401800b104c821c082020), (379,0xa4039a10107583841b00d006002c4132087), (380,0x1ac908083fc1d60e106c0340140071030014009e030), (381,0xd4e84041d60e106c03401800b104c821c0c004f), (382,0xd4e89381e00eb07083601a00c004c824410e04c), (383,0x4041d60e106c034019c0c0058826410e040), (384,0x1b2314809c039810107583841b00d00600264122087026010406001e), (385,0xd9189c02020eb07083601a00a00388104072021), (386,0x2020eb07083601a00ce06002c4132087), (387,0x4041d60e106c03401800b104c821c0c0041), (388,0x3647a6f08083e41d60e106c034019e0b104c821c0e2060), (389,0xa4039e10107583841b00d006002c4132087), (390,0x2020eb07083601a00c0058826410e060), (391,0x10107583841b00d006002c4132087), (392,0x1ac908083c41d60e106c03401800b104c02440c0041), (393,0x1ac908083ac1c20d806803001620910388180082020), (394,0x353a0f007583841a00c0058823810e04c), (395,0x4041d60e106c034019c0c0058821c0c0041), (396,0x35939e608083c41d60e10588244032005), (397,0xcdc047813c09803f817806e00e), (398,0x4041d60e106c03401800b10438180098040), (399,0x2020eb07083601a00ce06002c410e060), (400,0x2020eb07083601a00c0058821c0c0041), (401,0x3647a6f08083e41d60e106c034019e0b104381c40c004d), (402,0x3757a6f08083fc1d60e106c034019e09104381c40c004d), (403,0x3647a6f13803ac1c20d8068033c12208704001fc0fa079038818009a030), (404,0x10107583841b00d006002c410e060), (405,0x359210107583841800b104c02440c2041), (406,0x6c8f4de1c808083e41d60e10680318152088038818409e030), (407,0x2020eb07083601a00c0058821c09e04c), (408,0x10107583841b00d006002c410e04f), (409,0x8083ac1c20d80680300162087), (410,0x1ba907e02a00f2058024810407003501800a4048008), (411,0x353810107883ac1c20d90588244082005), (412,0x2020f107583841b20c00588244082005), (413,0x10107883ac1c20d906002c4122005), (414,0x1ac81560a404e00eb07083501a00c804c824410e04c), (415,0x33700eb06f03701b60a004c824410e01e), (416,0xd6409c01e00eb07083781b80db06a03401900c0058826410e04c), (417,0x6eab59010107583841a00c0058826410e041), (418,0x3755ac808083ac1c20d006002c410e041), (419,0x6c8b59010107583841a00c0058826410e041), (420,0xd6409c01e00eb07083781b80d606a03401900c0058826410e04c), (421,0x359010107583841a00c0058826410e041), (422,0x1ac808083ac1c20d006002c410e041), (423,0x1ac908083ac1c20c0058824408201f), (424,0x8083ac1c20d006002c410e041), (425,0x10107583841a00c0058826410e04c), (426,0x8083ac1c20d006002c4132087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 375 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x27f93f49f04ea25892b094e49624991808b645922c113889443d21d90cc84c4252118fbc7d63dd1ed0f647983c51e18ef873a3311968c9862e2bc14689384921c30db04c823811908b044821c10907f83e81ec0ee076039c1be0ce061830416a08d03d01e4056028 else (if page<2 then 0x3e49eecf487a13cb9e50f1277c3bd9de0eee7763a11cece647303929c40e1e70e3849c14df46f83741b9cdcc6e336f1b60d6069f33c19dccea67333919c0cd866a32e1968c9062b3131884c065fa2f09758ba85d22e896f8b7a5a82d39694b26562299145ca16507 else 0x5aaad45698b3e59aacd1666b325922c895b8adb56aab35592aa8553aa79538a9a5472a014d6a4c51f28ed472a3851628013d29bc4d2a61d2e29704b0257d2b895749ea4ed274938494249524692048fa4512248fe470a32515a8a8453a2650c48294131ffcff67d3)) else (if page<4 then 0x7bb3d95ebcf457973be5dccebc745b9e1ce0e6d731b975cb0e4b724b91dc86e35719b8c9bd0de56dbb659b20d886c0b4b9962cab64c325d90ec8364131f18dcc57625b129892c40619b0c585ac2c614b09d82ec1660ab05181cbe55e52e8173cb9d5c42e096deb57 else (if page<5 then 0x91a48ce46523191548a24171fd8fe47e63d51e88f2c6c63471a18c846323151768b1c58a2a11498a2c4f624f123884441a20b102880c4021fb0fc87d43b21c90d4869c34a19f0ce866c3321870bb85d429a1490a384e425610305d826c0d60670297f2bf4df7af83 else 0x527292b490a4752228e33de9ec4d1a6853419a04cfe67933a99cccde66b334999ccc665b3249914c4e615309980cbe65eb2e99734b965a72b69594a7253329894bca5a52b294949ca4a523287936c9864a925092548fe479235))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4935 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4935 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4935 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4935 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4935 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 47, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 367) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
  by_cases hh192 : i<192
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hh128 : i<128
      · have h := origin0Pg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := origin0Pg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hh256 : i<256
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg367 : ∀ k : Fin 2, 5050 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 5104 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (367+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 369) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg369 : ∀ k : Fin 6, 5213 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 5277 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (369+k.val)-5213) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 375) : 5213 ≤ seedRef (i) ∧ seedRef (i) < 5277 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5213) := by
  have h := origin6Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5213 ≤ i) (hi : i < 5277) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5213) := by
  simpa only [show 5213+(i-5213)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5213) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5277, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs367 : i < 367
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs369 : i < 369
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<5277
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5277 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5277) hj
    change Sat f (wantedMask (i-5277))
    rw [q]
    exact outGood f good _ hj
