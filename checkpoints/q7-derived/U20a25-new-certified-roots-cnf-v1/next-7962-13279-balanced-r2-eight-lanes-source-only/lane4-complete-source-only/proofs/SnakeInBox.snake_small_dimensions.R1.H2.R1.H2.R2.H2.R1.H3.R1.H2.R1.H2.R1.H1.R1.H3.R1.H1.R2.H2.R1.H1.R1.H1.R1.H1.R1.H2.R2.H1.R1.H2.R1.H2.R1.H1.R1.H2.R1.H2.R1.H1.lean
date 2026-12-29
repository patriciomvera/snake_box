import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x6c901c0086030002800c004, 0x54012005, 0x7402a005, 0x1bd705b816007003701800a4032005, 0x24c06601b00b804e006, 0xf806402e007, 0x1b806402e007, 0x1b80a404e007, 0x8c010407001d00c8058028008, 0x4600b003800c8058028008, 0x4600b00380100064028008, 0xcd1046013005801c0080028008, 0x4600b0038010006402c008, 0xd360460126058010007c032008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x4a00d003801800a4048008, 0x4a00d004101800a4048008, 0x9403a812606801b80c0052008, 0x25007903280c0052008, 0x930148064014009, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x2480a4032009, 0x112009, 0xdeb824c0d0030014808003200a, 0xcd1046013009302c012403e00a, 0x334411804c024c0b004901c00dc04000a, 0x2500ea04981c40d004901b80c005200a, 0xd3702a005000b, 0xd600b, 0x34d800b, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x308104042011, 0x126013, 0x37afa6c13381d00d004101800a4048014, 0x6f5c0e803c01c00c8048014, 0x20905901d007803a01c00d8048014, 0x74032015, 0x4a015, 0x7a015, 0x1b807c032017, 0x6688130018, 0x20808403e019, 0x308104042019, 0xce806d81ec0b8053024c042019, 0x5000fa06102080f8060019, 0x334410005f02e01600a004d025011801c, 0x668813801c, 0x20808403e01d, 0xdd489282520bd01f80b403e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81740b601d, 0x13a01d, 0x19d010e83f81c00be05b828012601e, 0x674013c01e, 0x30810404201f, 0x2080fc05e01f, 0x2080fc07601f, 0x375610107c830408203c01c00dc060020, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x1ba90bc83f00c204101f00e0060020, 0xb0038010006102f01600a0020, 0x6eaf3a02670db06782c00f9053028012608003081700b0020, 0x60810407a021, 0x408184082021, 0x608204082021, 0x19a20cc03a817c0bc05c02c414009f04e824c0c2021, 0x194052025, 0x7a025, 0x4a00d006501c00c0052026, 0x5b80dc066027, 0x14e027, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0x69b0150028, 0x104072029, 0x348194092029, 0x3881a40ca029, 0x3c81a40ca029, 0xd3600e805c02c, 0x15a02d, 0x6eac4941f807c83601700b704081c406e030, 0xdebeeaf6a1b23d646a6c4941fe0fc07801f20e907083601700a00388180092030, 0xdb03d81700b7059029812c036, 0x4ce036, 0x104072037, 0xd9184001e20ea06c030417c0bc05b82c014009603c01c80d4037, 0x5f82dc14e037, 0x99816e037, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0xbe02000fe07d03a01700b603c, 0x5f00fa07a03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x1f408203d, 0x60820408203d, 0xea03d, 0x34d80e1060827c12603f, 0x17e03f, 0x494040, 0x5e010007903a01a00b0041, 0x5f010007d03601940b8041, 0x20904001f40e406c03501980b8041, 0x2f807d03a01ac0b8041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37560fc04001d00d6041, 0x4081f40e2041, 0x4081fc0fa041, 0x6082fc17a041, 0x80830417e041, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x1cc0e503b01b80da066831011804c, 0x1ac60e607281d80dc06d031011804c, 0xd646a6c19804c, 0x6b1819804c, 0x3e81840ba04d, 0x3e81b40ca04d, 0xcd106601700a004981e40c2059, 0x1b2059, 0xdeb83a412605a, 0x17c0ba05b, 0x1ba05d, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x1f80f004982040e4061, 0x7083741b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda76c841c8064, 0xce065, 0x1d40d2065, 0x3e81c40da065, 0x1e40ea065, 0x1f40ea065, 0x1ce067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x34d806b, 0x1da06d, 0x6c8f4d810106081e00e4070, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x126087, 0x13303f417809d04d026412c088, 0x43a0ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x56827412208d, 0x66827412208d, 0x2b414a08d, 0x788304162091, 0x12a093, 0x12e093, 0x3300f90708280132093, 0x136093, 0x21d075030417c0ba058828013e093, 0xef06781fc0e005f028013e093, 0x8741f80fb07082f813e093, 0x33c0ff07082f813e093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x1aa093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7c8364192099, 0x7c83841b2099, 0x8741f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x7f83f41ec0ee05f02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x21c07202b01500a5, 0x23107202b01500a5, 0x2c415a0a5, 0x3b415a0a5, 0x7382dc15e0a7, 0x3a41ce0a7, 0x3bc1ce0a7, 0x7883041620ad, 0x3041720b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7e01fa0f907b03601820b8, 0x7e02000f907b03d01920b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x7f02000fd07d03d01d80bc, 0x1ea0bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083e41c20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1c407203501900c5, 0x7c83841b20c9, 0x7c83a41ce0c9, 0x7701f80e006e83681a80cc, 0x3f010007c83d81d00d8, 0x9984940e0, 0x21d07903a81cc0e4, 0xda76c841cc0e4, 0x7c83c41d20e7, 0x7f83c41de0e7, 0x36fdb2307c83c41d40e9, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x34d80eb, 0x3f41f20f5, 0x410119, 0x41a119, 0x42a119, 0x37ae119, 0x37ae11d, 0x410127, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x418141, 0x37ae141, 0x37ae161, 0x41a179, 0x420179, 0x430179, 0x37ae179, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45a19d, 0x46219d, 0x43a19f, 0x43a1b7, 0x4581c1, 0x4621c1, 0x4601c5, 0x43a1cb, 0x4601cd, 0x4421dd, 0x43a1df, 0x4481e1, 0x4601e1, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0x19a208c0260070037010007c03a008, 0xd3602e815c0ac, 0xdeb899c126030014808003200a, 0x4480fb07502fc16e093, 0x19a204e0260082021, 0x9300c8044014009, 0x39416e093, 0x3e41d40b70500264126036, 0x1bd7074824c078030014808003a019, 0x69b043a0ea05f02dc126036, 0x6701fa0e105e028013a093, 0x11c010007402800b, 0xdd5e74016e0a8050024c06c030]
def ts : List Step := [⟨0x6ea74d99d010e83e41ce0bc05b828012603e01b00c0052024,46,0x8f012e028603d801980aa010a00dc018800e00ea043408180ac0210042808600100078038002780e401b0016c0a1012001740308071805301de03b807b80e5005e023002e006d01ac02f000a802d028003fc0990020⟩, ⟨0xdd4edf03f019c07c83d81ce0e105e028013a09303901a80ca06101800a403200a,27,0x1c004a0107015402800468011003403e804c00f6011c02200668143017203280298092009603bc077002f00da035805e0015⟩, ⟨0xdeb87e02000f907b024c0600290100074032008,11,0x21407b000b02820410029803800da035805e0029⟩, ⟨0x6f5b753b7c0fc04001f20e705b824c102061,11,0x39807d00aa014001d003900ca00da035805e00e5⟩, ⟨0x3753b7cd3667401f20bc05b828012607201f00d8060029,41,0xf6010a02600058012020404200868037029205200148033028e04a808d014600a6012c04880ef01dc03dc07280f901360274065013f005e023002e006d01ac02f000a802d028003fc0990020⟩, ⟨0x1ba9dbe69b33a00f905b828012607201f00d8060029,41,0x103021400300088085013003a4075012a00520508019807901ae03b00a50015005e00b4072814001de038c0770132011803dc02e002000a601b406b00bc01f2012c048809b01fe0274065013f⟩, ⟨0x1bd70db02dc12607903280d8060029,20,0xb602980278062009a044c08600ba0184038c077005300e6023002e006d01ac02f004a8056⟩, ⟨0x37adba9cd104a41c20bc05c028013a09303c81d00d006101f00e0060020,15,0x46c08b0143010802a8037004302220434084810800e601b406b00bc⟩, ⟨0xdd4e68836c0bc05b828013a09303c819407c03601800a404000a,28,0xc4011005300b100b600b4027801500320134009014d0174030807180ee01ee014c02580730118017003680d60178025402b014c⟩, ⟨0x3753a6cce808741780b7050024c0f206501f00d8060029,32,0xb602980278062009a0440084010d006e00cc0a7003d007803600a101200174030807180ee026403fc010005300e6023002e006d01ac02f004a8056⟩, ⟨0x66883300b8050024c0f206503080c005200a,13,0x10b0224005003080170108014c039806d01ac02f004a8056⟩, ⟨0x1baace802dc14009301f00d8060029,29,0x79029e050808a8150014e052c03680e301dc04c8046005c01ac02f00658020014803f4048809b018e03fc04e8133026a0324065013f⟩, ⟨0xdd4edf334421c07c83d81ce0bc05c029014009303901a80ca03c01d00d806002e014807c03200a,28,0xa00180080009020e04040830028005200cc0528147019c02e4061008c01ee0170029806d01ac02f0049004b023404a800b8115⟩, ⟨0x674016e0a8050024c06c030,56,0x2200d404c003301d4035c0760152005a036c072814001de0160053805702a0005c01f003f0254045401e014200d6019c0360151009603e404880a400a6026c07e8052018e008004e80ff026604d406580c9028a03dc046005c019401b407180ee01ac02f009f8132⟩, ⟨0x3757a6c0db03e41ce0bc05b828013a093040818406e030,29,0xb70168033c08f013a025c035402080e101c0037c08000c101c802ac0568069009001d003a80b90184038c077005d00da035805e00e5⟩, ⟨0x6eaf4d99a207c83d816e0a004982000c203e01b80c0052020,25,0x12d023003a800b809801e004000078026015601a8026002b0086010807180ee00ba01b406b00bc00c0043809c0020⟩, ⟨0x668846210007f83a81c00be05e02e014009f04e824c0c2021,7,0x3680250122023203b806b00bc⟩, ⟨0x358c1cc0e503b01b80da062027412204c,3,0x2d803f8081⟩, ⟨0xdd5e9b33a021d07c83a81780b7050027412606101f00dc060029,49,0xda0094048408b811d023803340440065014a02ac07500e6025c055805480ed01c2038007880d0017c036001e0047007a05540aa00b90174030803680e301dc035805e0132022804e008f8120024e04c007280f8027e03180478060⟩, ⟨0x6eaf4d99d010e83e41d40bc05b828012606101f00dc060029,42,0x6e80da019e048809d012e01aa039807080e001be03040720100015a02ac03a8043008000dc01b00380066056005c80c201c603b8099005d00da035805e010e0270048007280f8027e03180478060⟩, ⟨0xdd5eb1c43a0f907503801780b7050024c102061,35,0x3680710122016404b806f80d501cc030407200fb01f802ac05680a100e801d403900ae0166030803680e301dc035805e012001ca03e009f80a2014604dc06400c6⟩, ⟨0x11883d01780b7054028013a093,12,0x16e037005a00cf023c02e406100e301dc035805e013f⟩, ⟨0x6eaf539a6dce806d833c0f907382f016e0a8050027412608003080f8060020,39,0x114043807d008c028403d8085010c038007d00e801ce0398097015b01e00400055804301c603b802e806d01ac02f0087010f02700394047806002a602880518137019004d409980c6⟩, ⟨0x6eaf3a021d07c83a81780b7054028013a09303080f8060029,55,0x150026809000f601d806880a501ec03a8073012e02ac038002780f101a002f806c002d007800bc01e815c0174030807180ee0264017403680d60178043007f0138026c031408f8120024e025c07280f8027e031805181370190056809a813302b2023c0300153⟩, ⟨0x37579d010e83e41d40bc05b82a014009303080f8060029,17,0x33006e05740ad013502660564099005d00da035805e010e0270023c0300153⟩, ⟨0x1babce808741f20ea05e02dc1500a0049818407c030,71,0x1f805b0080013c020804400f200cc019406880a5015603d807500e6015204b8092812301da055807080e001e2034005f00d8005a008801e0047005e009001e815c006600dc0ad0135026601480af008f0186031005d00c201c603b8098813200ba01b406b00bc00c0054c0870114027004d8062811f02400490093813001ca03e009f80c6⟩, ⟨0x1f907c83801780b7054028013a093,13,0xf502000334066012602b60478095812e018602f006200b9⟩, ⟨0x1b23d4d07e025010007e83e41ec0ea05b824c0e406a01b80c005200a,13,0x1d00f8026404c00e801cc040006300e301dc035805e00a8⟩, ⟨0x6eaf4d81b607c83d81d40e005e02dc1500a004e8264126081033018006e030,36,0xa801f002680d1009e03d80608099015a01dc03c00ab02c2058004801350112022c09b808a0160031807180ee00ba01b406b00bc021802a007f0138013a008002900ae⟩, ⟨0x1babd36668836c0f9075039c1780b7054028013a093040818006e030,29,0xad018201e007000ab01ec050c096811b0230045806900bb02c400b409d8049015c01b407180ee01ac02f00300138012e03940100052⟩, ⟨0xd91ea683f012807e83e41ec0ea05b824c0e406a01b80c005200a,5,0x16101e003b806b00bc⟩, ⟨0xd4d66882500f906c824c0ca03801800a404c00a,8,0x1a200b403e001500a80040026804b⟩, ⟨0x6f5f3a01b607c83d81d40e006c82dc126074032818007803701800a404200a,27,0x15003e001301a200080168001004e00c0004004e009e059407180ee0264017403680d60178043009a808b026e0228058004b⟩, ⟨0x3647a9a09403e41d40e9073824c0e406a01b80c005200a,7,0x7403e009901e8026006300a8⟩, ⟨0x6eaf4d99d010e83e41d40e005e02dc1500a004e824c07c030,48,0x9a013c02a80d0013e01e807b016702cc010804b00680156059004801350112022c09b8160011402c005d00c201c603b802e806d01ac02f0086010e015003f809c009701ca0274010005202c6057c07c013f018c04800a98132⟩, ⟨0x1babce808743f20f907503841780b7054028013a09304000c005200a,42,0x5e80d401b202a401e005f00ca01a0017003002760220055802d014a03340a180bb02b6048808f0119025804b805c80c200da038c099006002a6045009c012001ca03e009f80c601de03b806b00bc⟩, ⟨0x19a20fc04a01fa0f907b03a81c20bc05b828013a09301b80c005200a,12,0x2e004c08b8098023803980a180e301de03b806b00bc⟩, ⟨0x37af9d00db03e41ec0e106c82dc12603701800a404200a,23,0x280150007002000000278004002a00c001680d2010a009405980e301dc04c802e806d01ac02f0082010c⟩, ⟨0x3757a6cce808741f20ea05e02dc1500a004e824c07c030,45,0xcd0110046c0318116015a005c0608013014a0218070009801d203d80b5804200d002ac0b5016901de05a00b18052004002e407180ee026401740a9806d01ac02f0086010e022804e009000e501f004fc063015f⟩, ⟨0x6eaf5362310ff04001ec0ea07383841780b7054028013a093,37,0xfb01da039004d00ad015201dc03c006400de020c048006800e2022004000ab014a0334066014302b6047805c806d01dc035805e0114018a03f809c0097014604dc0640135⟩, ⟨0x34db9a20fc04a01fa0f907b03a81c20b704980dc060029,17,0x18005a004c03d80d2013003a007380e60200038c09b00c501de03b806b00bc⟩, ⟨0x3757a6dce808743f00f9075038416e09304081f406e029,40,0x1a0060016007b005a03cc069008501ec00f007e00c001c80284056807700f00124099005d00da041009c0136018a047c07280f8027e03bc07700d6017802880518137019004d409980c6⟩, ⟨0x6f5f6a5a6dce808741f20ea070836416e09301b80c0052021,33,0x4b0020013c04800180060007c03d802d02d603cc06900e301dc04c802e806d01ac02f00860136018a048004b80e501f004fc06300a3026e032009a8133⟩, ⟨0xdd5e9b73a021d0fc07801f20ea05b828012606001f00dc060029,42,0x4e005a00ec01ec05080a501e803e807480f602e00108034016f015605b8071813200ba01b4086010e01fc04e009b00c50260039407c013f01de022c07700d6017802880518137019004d409980c6⟩, ⟨0x6a734db9a208c03e41c20d904980dc04000a,9,0x7b003803cc069008500ba01b406b00bc⟩, ⟨0x6eaf4db9a20fc03e41ec0ea07082dc12608103500dc06000a,22,0x4c80f600b205c802480c600da038c0820138015004d806280a3026e032009a813301de03b806b00bc⟩, ⟨0x1a6dce808743f011807c83a81d00e105e02dc1500a004e824c06e028,38,0x1900b5017a014406980bf0078008806f805f005c008c018002d02e4034807b00e60172030803680e3026204c809000e501f004fc063003a01de03b806b00bc003c04d009b00c5⟩, ⟨0x1babce808741f20ea05e02dc1500a004e824c07c030,49,0x1b0078034804280d800b4034003d809901c003d00ba009c003c01400b8812e025205b405100ef0146022c09b80c8026a04cc0b600ba0184038c07700d6017804c80a98104027002a009a0136018a048009800e501f004fc063015f⟩, ⟨0x1bd7075038016e093032818006e0300148074014008,18,0x18001004e002002700930020004c02e810c007001b406b00bc026e0228058004b⟩, ⟨0xdd5e74043a0f9075038016e0a004981a80c003701800a403a00a,39,0xd001d804001e201e807b012d01a201f008c002d002c005c00a817602ce024009a8089011604dc04500b001c603b8099005d021803f809c009701ca03e009f80c6007001b406b00bc⟩, ⟨0x1bd7cd1099c13809804980c005200a,6,0x9d813d005a01b406b00bc⟩, ⟨0x1babd36674043a0f907502dc1500a004e024c0c0030,39,0x18c03c00ad0072030405280ab010c038007480e701ec04b408c00d2017605e0077817700a4008004e80e301dc01800a981140270048007280f8027e031801c0033026401b406b00bc⟩, ⟨0xdebe6884ce09c04c024c060029,10,0xa2002902f004f4016806d01ac02f00828033⟩, ⟨0x6eaf4db9d010e83e41d40b7050027012606001f00dc060029,15,0x5c4094012d022e046005d817a0264018009c008b026e032009a8133⟩, ⟨0x3f210007e83e41d40bc05b82a0140093,20,0x278036407580dd01bc037006781000172030807180ee01ac02f009f812c024404b8097812b⟩, ⟨0x1babce808743f20f907502f016e0a8050024c07c030,58,0x9f0021027202e001e005e0180039005080ad00ee01e0055817c02e4010809e802d0176046409700ba015e02cc058013100ba041008701380150047c01c0033026401b4077808b01dc035805e00a2014604dc064013502660318028001e02f605e40ba815f02a604d009b00c5⟩]
def os : List (Nat × Nat) := [(326,0x6ea74d99d010e83e41ce0bc05b828012603e01b00c0052024), (327,0xdd4edf03f019c07c83d81ce0e105e028013a09303901a80ca06101800a403200a), (328,0xdeb87e02000f907b024c0600290100074032008), (329,0x6f5b753b7c0fc04001f20e705b824c102061), (330,0x3753b7cd3667401f20bc05b828012607201f00d8060029), (331,0x1ba9dbe69b33a00f905b828012607201f00d8060029), (332,0x1bd70db02dc12607903280d8060029), (333,0x37adba9cd104a41c20bc05c028013a09303c81d00d006101f00e0060020), (334,0xdd4e68836c0bc05b828013a09303c819407c03601800a404000a), (335,0x3753a6cce808741780b7050024c0f206501f00d8060029), (336,0x66883300b8050024c0f206503080c005200a), (337,0x1baace802dc14009301f00d8060029), (338,0xdd4edf334421c07c83d81ce0bc05c029014009303901a80ca03c01d00d806002e014807c03200a), (339,0x674016e0a8050024c06c030), (340,0x3757a6c0db03e41ce0bc05b828013a093040818406e030), (341,0x6eaf4d99a207c83d816e0a004982000c203e01b80c0052020), (342,0x668846210007f83a81c00be05e02e014009f04e824c0c2021), (343,0x358c1cc0e503b01b80da062027412204c), (344,0xdd5e9b33a021d07c83a81780b7050027412606101f00dc060029), (345,0x6eaf4d99d010e83e41d40bc05b828012606101f00dc060029), (346,0xdd5eb1c43a0f907503801780b7050024c102061), (347,0x11883d01780b7054028013a093), (348,0x6eaf539a6dce806d833c0f907382f016e0a8050027412608003080f8060020), (349,0x6eaf3a021d07c83a81780b7054028013a09303080f8060029), (350,0x37579d010e83e41d40bc05b82a014009303080f8060029), (351,0x1babce808741f20ea05e02dc1500a0049818407c030), (352,0x1f907c83801780b7054028013a093), (353,0x1b23d4d07e025010007e83e41ec0ea05b824c0e406a01b80c005200a), (354,0x6eaf4d81b607c83d81d40e005e02dc1500a004e8264126081033018006e030), (355,0x1babd36668836c0f9075039c1780b7054028013a093040818006e030), (356,0xd91ea683f012807e83e41ec0ea05b824c0e406a01b80c005200a), (357,0xd4d66882500f906c824c0ca03801800a404c00a), (358,0x6f5f3a01b607c83d81d40e006c82dc126074032818007803701800a404200a), (359,0x3647a9a09403e41d40e9073824c0e406a01b80c005200a), (360,0x6eaf4d99d010e83e41d40e005e02dc1500a004e824c07c030), (361,0x1babce808743f20f907503841780b7054028013a09304000c005200a), (362,0x19a20fc04a01fa0f907b03a81c20bc05b828013a09301b80c005200a), (363,0x37af9d00db03e41ec0e106c82dc12603701800a404200a), (364,0x3757a6cce808741f20ea05e02dc1500a004e824c07c030), (365,0x6eaf5362310ff04001ec0ea07383841780b7054028013a093), (366,0x34db9a20fc04a01fa0f907b03a81c20b704980dc060029), (367,0x3757a6dce808743f00f9075038416e09304081f406e029), (368,0x6f5f6a5a6dce808741f20ea070836416e09301b80c0052021), (369,0xdd5e9b73a021d0fc07801f20ea05b828012606001f00dc060029), (370,0x6a734db9a208c03e41c20d904980dc04000a), (371,0x6eaf4db9a20fc03e41ec0ea07082dc12608103500dc06000a), (372,0x1a6dce808743f011807c83a81d00e105e02dc1500a004e824c06e028), (373,0x1babce808741f20ea05e02dc1500a004e824c07c030), (374,0x1bd7075038016e093032818006e0300148074014008), (375,0xdd5e74043a0f9075038016e0a004981a80c003701800a403a00a), (376,0x1bd7cd1099c13809804980c005200a), (377,0x1babd36674043a0f907502dc1500a004e024c0c0030), (378,0xdebe6884ce09c04c024c060029), (379,0x6eaf4db9d010e83e41d40b7050027012606001f00dc060029), (380,0x3f210007e83e41d40bc05b82a0140093), (381,0x1babce808743f20f907502f016e0a8050024c07c030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 326 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26c93349964c425f92a094849a24a924891448824312007ec3f01f68f947b439f1bb0dcc6d635c1ac8d4467c2f81730b7c5bc22a111887841a20910408184041ed0eb87543a61c50e106e83721b20d706a834c1a30cc064431c1660ad85682540d305b8168008003 else (if page<2 then 0x447a2390a48494239ff0ff47eb3f39f8cfc07df3ef1f74fb67da3ec9f58f9e7a83d11df4ef47793bc1dd8ee87723b89ce4e6271c38a9c24dd66e836c19e4cde6483089808c025fc2fd1780bb05ca2d01650aec56f2b49548a8253d29d14aca4e50a28414109fa4fc else 0x67fb3f59f8cf6679b3b19d4ccc62db131896c31610b051776b655762b855bcadd56d2b65592abc55b2abd558a94549aa2d4f2a7853aa9bd4d0a5552a291d488a425192849420a0c50428154009e94f3a78139c9c84d826a53469944baa5c12cc95c456a2a5132897)) else (if page<4 then 0x83ec1d20e706a832c18a0a5049821406df88fb37d6bdb5ec8f637ae3d61e8ef3d79c3c71e36f147893c41e1cf097813a8dcb6e5a729b8d1c64e2c713b809c02ded6e936a5b44d9e6ce3665b26d5a698b4b1a56d2a694349da4ad24691b489a42d2068f3461a1cd00 else (if page<5 then 0xa1e50ce8173da988cc0e601290942c9e64f127693a499e4cb256928c926491246922c91244b22290d48564031f68f4c78e3c51d28da46ce3651b08d7c6ba34f1a68d2468e3451778b545a62cf1668a244061fb0e787343961c90e3871437219b0c085f42f2177097 else 0x28c345ea2c515e8a343e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4753 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4753 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4753 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4753 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 57, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4753 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 313) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg313 : ∀ k : Fin 3, 4855 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 4908 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (313+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 316) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg316 : ∀ k : Fin 1, 5075 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5112 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (316+k.val)-5075) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 317) : 5075 ≤ seedRef (i) ∧ seedRef (i) < 5112 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5075) := by
  have h := origin7Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5075 ≤ i) (hi : i < 5112) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-5075) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5075+(i-5075)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-5075) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg317 : ∀ k : Fin 1, 5112 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 5163 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (317+k.val)-5112) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 318) : 5112 ≤ seedRef (i) ∧ seedRef (i) < 5163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5112) := by
  have h := origin8Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5112 ≤ i) (hi : i < 5163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-5112) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5112+(i-5112)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-5112) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg318 : ∀ k : Fin 8, 5163 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 5218 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (318+k.val)-5163) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 326) : 5163 ≤ seedRef (i) ∧ seedRef (i) < 5218 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-5163) := by
  have h := origin9Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5163 ≤ i) (hi : i < 5218) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-5163) := by
  simpa only [show 5163+(i-5163)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-5163) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5218, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs316 : i < 316
  · by_cases hs313 : i < 313
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs317 : i < 317
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs318 : i < 318
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<56) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<56) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10]
  by_cases h : i<5218
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5218 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5218) hj
    change Sat f (wantedMask (i-5218))
    rw [q]
    exact outGood f good _ hj
