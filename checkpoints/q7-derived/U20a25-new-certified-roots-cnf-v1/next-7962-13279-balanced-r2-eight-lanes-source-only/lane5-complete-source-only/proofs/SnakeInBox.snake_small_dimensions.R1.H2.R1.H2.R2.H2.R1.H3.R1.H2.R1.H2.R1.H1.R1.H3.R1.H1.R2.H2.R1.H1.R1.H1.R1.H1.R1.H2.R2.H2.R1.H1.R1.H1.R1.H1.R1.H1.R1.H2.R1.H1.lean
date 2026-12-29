import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x8003a81c00d80300104032005, 0x8c00e006e02000c8050022007, 0x334411804c024c0b003801b8080014008, 0x112009, 0x19a208c0260126058010005002200a, 0x11c010007402800b, 0x34d800b, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x14004001c408203e01e00e003a011, 0x20808403e011, 0x30814409a011, 0x126013, 0x4700b803c0100074034014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x72015, 0x7a015, 0x334419806c02fc126018, 0x6688130018, 0x3a81c00d8030010403c019, 0x5e023008003c81d80c203801b808003e019, 0x20808403e019, 0x308104042019, 0x104072019, 0x364409303081680b2019, 0x3c81840b2019, 0x2d807c03a01b, 0xcd106701780a004d025011801c, 0xcd104001d00c105f02e01600a9053028013e09a04b025012201c, 0x668813801c, 0x20808403e01d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3081740b601d, 0x3e81840ba01d, 0x13a01d, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0xdeb899c1d209304001ec0f207401f00e004001f, 0x30810404201f, 0x2080fc06e01f, 0x3f810407e01f, 0x3f81840be01f, 0x14003f81c408203c01c00dc060020, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xb0038010006102f01700a0020, 0x14a025, 0xda86c8f4d81c107903a81920b805b82c0110028, 0x1a6c0e004001820be05e0280122028, 0x152029, 0xd3600e805c02c, 0x15a02d, 0xd36010407a02e, 0x3f81c40de02f, 0x6eaf6479d007502dc14009303c80f806c030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5b80fc06e033, 0xe805f02dc1600a90530290126036, 0xd3603a017a0b70548290126036, 0x36c0e705f02dc126036, 0x69b043a0ea05f02dc126036, 0xdb03d81700b7059029812c036, 0x4ce036, 0xdd583f81f808003c81a0070037, 0x104072037, 0x3f810407e037, 0x5b81dc07e037, 0x6eac2fc0fe03c81ac082037, 0x3f81e40ee037, 0x4001e80e805e02dc1600a90520280126037, 0x5f82dc14e037, 0x99816e037, 0x1ac707e03e01d40e104982000f40740390184078038, 0x5e00fa0790340160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x2f00fc075038412607903a01cc0c2038, 0x5e010007903b01d00d0038, 0x1e4082039, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00d803c, 0x1f408203d, 0x1b7ed9189282020ea03c81d80d403d, 0xea03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80bc03e, 0x2670d405e01d40d805e82dc1520a404981e40e803f, 0x3841820bd04f824c0f603f, 0x8003c01d40e1060827c12603f, 0x34d80e1060827c12603f, 0x17e03f, 0x494040, 0x2f007903b01c40ca041, 0x37560fc04001e40d6041, 0x4081f40f2041, 0x4081fc0f2041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x38814409a049, 0x3881840a2049, 0x3c81840b2049, 0x3c81a40b2049, 0x3c81a40ca049, 0x6b1819804c, 0x3881840a204d, 0xe703b81bc0d0067831811c04e, 0x6b1819c04e, 0x3f81c40de04f, 0xcd106601700a004981e40c2059, 0x1b2059, 0xdeb83a412605a, 0x1ec0ba05b, 0x3f81840be05b, 0x1ba05d, 0x1be05f, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20de06e0360140060, 0x998494060, 0x7083641a2061, 0x70837c1b2061, 0x99c1c2061, 0x7903a81cc0e403901a80cc064, 0x6d4b6460ea03901a80cc064, 0xda76c841c8064, 0xce065, 0x1b40d2065, 0x3e81c40da065, 0xe6065, 0x1f40ea065, 0x1b2107c03c01d407803901c00d4066, 0x36460ea03c81d40d4066, 0x36a5b2303c81d40d4066, 0x1ce067, 0x1d2069, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x34d806b, 0x1da06d, 0x36fdb2307503a4152070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0x1f2079, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x31c0ae04f024011e086, 0x126087, 0x3300b80500264126088, 0x3500e805802a414c088, 0x48823c11a089, 0x548264122089, 0x6482a4122089, 0x5882a414a089, 0x8901d40c105d02c415208a, 0x43a0ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x3d41d00bc05c02c01520a6050027413408c, 0x18c06602b012008d, 0x56827412208d, 0x3180cc06082c415208d, 0x8a41dc0be05802bc14c08e, 0x3300a90500264126091, 0x10e83a817c0bd050027c126091, 0x6082c4152091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x8941f00e005c0280132093, 0x136093, 0x6701fa0e105e028013a093, 0x87417c0b1054828013e093, 0xef06781fc0e005f028013e093, 0x166093, 0x39416e093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7601f00e006c83581a8098, 0x8741f40be05e02ec16409a, 0x8b01f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x2b41520a5, 0x17a0a5, 0x6a01d00b805802b41520a6, 0x7382dc1520a7, 0x1a6c06082e81620a9, 0x7883041620a9, 0x1b4ed9083a41920a9, 0x1b4ed9083c41d20a9, 0xd3602e815c0ac, 0x7e83b419a0ad, 0x4941fa07f03ec1b40ad, 0x6082fc16e0af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7f83dc1ce0b7, 0x7f83f41f60bb, 0x3f41820bd, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x3dc1ce0c7, 0x7883841a20c9, 0x7701f80e006e83681a80cc, 0x4380fc07c03d41c80d4, 0x4600fc07c03d41c80d4, 0x3f810007e83e81d80dc, 0x8083f41f60dd, 0x9984940e0, 0x21d07903a81cc0e4, 0x22507903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x3dc1d20e7, 0x3dc1de0e7, 0xdebeeaf6a60ea, 0x37ae119, 0x37ae11d, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x43818d, 0x44218d, 0x44818d, 0x43a18f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43819d, 0x44219d, 0x44819d, 0x45a19d, 0x43a19f, 0x44819f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x43a1cf, 0x4381d9, 0x4421dd, 0x4481df, 0x4401e1, 0x4521f1, 0x43a1fb, 0x4581fd, 0x3345977, 0x33a19a3, 0x3535a6d, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0x6a6f34421d08003a81c00c905b828013a09303c81a806e030, 0x36c0ff07382dc14c093, 0x19a20a0027013008002080f8070030, 0x33a00b70540280126030, 0x1a6c08003f41e20ea074039c1c20bf05b82a4140093, 0x8902000ff07e83d81d40b70548298140093, 0x37579d008003a816e0a004982040f0030, 0x6eaf6459d007e038016e0a004982000fe030, 0x1b5207503901c008603501980c8060, 0x1fa07f03f01f6093, 0x44810007d03a817c0bc05c02a4140093, 0x37579d008003e41d40b7050024c100030, 0xdd5e9b33a022408003f41f00ea07002f81700a9050024c10007803901980c2030, 0x1babce808902000fd075038417c0b7050024c0f0030, 0x6688330140054828013809304000f8070030, 0xdd5e7402000fd07503a017c0b7050024c0f0030, 0x2f810007f83e01d40be05e02dc1520a004982000fa078, 0x8902000fe07e03a817c0bc05c02a4140093, 0x358c19c0be02f014009d04982000fa065]
def ts : List Step := [⟨0x6eaf34410007e03e01d40be05e02dc1520a004982000f0030,40,0x1cc0368070014e026804ec091812002ae054c0240047008404b808e815601500554064806301de03d806d80c5022204540a2008b0216026004d013f0280034005200cf0146034406500a7⟩, ⟨0xdd5e9b33440e807382f416e0a9050024c100030,22,0x2400a802a6051808f812c0254049802380e1008201a006e00e300c603bc07b00db018a04440a200e5⟩, ⟨0x6eaf3a010007503a017c0b7050024c0f0030,18,0xac015402b2042c04c009a0146034409f814001a002900a800ca019e052c0a4013e⟩, ⟨0x37af9a208003e01d40e805f82f016e0a9050024c10007f03c00d806001f,69,0x780156021804380bc002a005803c801b00f4054c048805c018c0524017810d0200028808380850088011405600c00222045804f808c0116018806f012c023404d40930121023e04a808200d5024e038806480bf0256039007500f001da01a403180ef01ec036c06280e50216026004d013f0280034005200cf0146034406500cb⟩, ⟨0x37579d008003a81d00b7050024c0f0030,67,0x380198008005e00b005c808000ec020805b00d301a403180a9804702b6041008f80d5024204ac095012701c8038807500a8005403c007880ed01bc01a4031015a02b2032c05f80c9015402d4056006301de03d806d80c5027a04f80888112028803940858098013404fc0a000d00148033c0518150029603440650148⟩, ⟨0x6eaf3a010007e83a817c0b7050024c0f0030,32,0x2a202080a900ac013e0230045812e01ae03bc07b00db018a0300086015c019203940858098013404fc0a000d00148033c0518150029603440650148⟩, ⟨0x5f010007d03881940b6041,6,0x3f005800ae02380480059⟩, ⟨0xdeb892810005b01f00c003e01d,13,0x85004a01140080047002600c800f00220048018c0880111⟩, ⟨0xdebec881c009304001fc0e206802480c005801f,19,0xec01c003e0062011c039002c008a020808380ac00c6036c0628111022604fc0a000d0⟩, ⟨0x1babce804001d40b7050024c0f0030,61,0x7100ec00f4075809b020a03b009e013b0246048006e80c602c000840af803901d402a001500f001e203b406f006202ba03d4053815e012201b803e80e901d002540ae008c0116026004d013f0280027c06800a3014805400a580cd019e034403180f601b60314065013e0290044c08a8144⟩, ⟨0x1babce804041f20ea05b8280126030,42,0x8100d301a4054c08f8137024204bc09680d701ca03c808500470298012002280a8020e03f407f00f80196033405f80c00192033c07780ca027c0520088810e028802a4036806c00c603d806d80c5⟩, ⟨0x6b1b3a02240b003f81c00be05e028013a09304001fc0e2061,17,0x33005e00b003b802a010001d806400d301a404e00910125017e018c06d80c5⟩, ⟨0x1babce803f41d40b7050024c0f0030,67,0xc002001c015c01fc086005c007600e8018001a0144005806b80c4025004b80b180210046011c024004501500244041010701fe03ec07c80ac01800324077813e021e04440890116028802a4036806c00d4018c07b00db018a027c003808c011603940858098013404fc0a000d00148033c051816202c203440650148⟩, ⟨0x1babce803a81c00b7050024c0f0030,45,0x260042015c0ab808e0242024409680fc028c02a00a60082015804f808a8144015201b007b009f01180394085814800b2018c06d80c50120029c0b2008b0130026809f814001a0029006780a302c4058406880ca⟩, ⟨0x358d9a20be03a817c0bc05b828012608003e81940ba036,11,0x840ab802602400214021804501b6031409f8140⟩, ⟨0x66883300a9050024c04201f,9,0xbc002c002400c800d00c6036c062813d⟩, ⟨0xd63674033a17e07082f816e0a9053028012608003f81c407c021,22,0x3d005c00f2020406f80290054059c05100d7023a04b009201220240030006480ef01ec036c062813e⟩, ⟨0xdd5e7401d40b7050024c0f0030,60,0xfa02b8058012900120478006014702a600840ab816800600120023816600ae02380af00a8012203e807b816501200164053816401ca0230085808b0130026809f8140013e034005180a402c401a8036006d0152058406780d100c603d806d80c5019404f409f01480222045408b0144⟩, ⟨0x10007f83f41d40e705b82a4140093,5,0x12e0294051807980e5⟩, ⟨0x1bab08003a816e0a9050024c102079,21,0xb301e803800a78132021205a807880f50150029c0338066016a033c03180ef01ec036c06280ca⟩, ⟨0x334422408002f81780b8054828012601c,12,0x1740380069001f0264048808c80bf01ec036c0628021⟩, ⟨0xdebe6882000e005f02f01700a9050024c10007903b018407c030,17,0x3200b60068029801600f6031008e816c0046044408a00a500ac018c06d80c5⟩, ⟨0x6f5f6a59a208003a81ce0e005f02f016e0a9050024c10007903b01a807c030,47,0x2e005b00d201c8054c0588121023004a008e8035026204c8070007001ce026403a8095012c027402a8064011e024c0a680e5012802fc06780ca006e044408a005600c604fc0a0008302840208056016d01de03d806d80c5⟩, ⟨0x37579a208003f81d40e005f02f016e0a9050024c0f2030,22,0x85016e010405b4025804a0090011408380ac019e018c07780f601b603140650116021c05100b580a8⟩, ⟨0x34d99d0070824c0fe03f,7,0xa8017006100c603d806d80c5⟩, ⟨0xcd108702800fd07082a414009304000f8070030,8,0x18c054c090011b01ea03d806d80c5⟩, ⟨0x37afa6cce804001fa0e105f02e01520a004e824c10007f03c81d80c0030,40,0xf80210029808100b6017401900a6001a00a806c8008018e039801b00e0027204d00908123018c037406480aa016a02b009e80370228045807a80f602e205c002b006301b60314088813e⟩, ⟨0x6f5f4d99d008003f41d40e105f02dc14009304001fc0f2030,28,0x1200d800581340064047c0120153004205c8044004b009c010c0b8817001de04f409f00370290044402b006301ea03d806d80c5⟩, ⟨0x3757b23ce804001d40e105f02f016e0a004981fc06c030,21,0xe701c00180098002a025800b8021003c00c603bc07b00db018a05200b4810a021c051006780ca⟩, ⟨0x6eaf3a010007f03f41d40be05b8280126030,58,0x9d013301dc038008080e7021a01bc04e009701ae01d402a805102580228049809902e2012c025004802e802740728094013c04280a1014301a0050009f817302de02a006000c9019e03bc065013e0222045008b010e02880504067005600c605ac0b4814801ea03d806d80c5⟩, ⟨0x37579d008003f41d40be05b8280126030,22,0x73013f01e803800a0014f02640340084810a02d405d406780ef01940520087014401ea03d806d80c5⟩, ⟨0x1bd7d9166881c00ba05c02c015c0a9050024c10007f03c80f806001f,30,0x3800730182014c071002b002c016c075005d003000c809f802f0058050004100d00158043c0888114022c0158031804b008a041c06d80c5⟩, ⟨0x37afa6ccd104001d40e807002fc1780b7054828012608003c816406001f,40,0x4002000000140172000401900b7002a01ec0b38153023e04a802600e401c403a8003800f015402d405600ef027a043c088805600c401a403180ed01e003d80268045020e036c062807c⟩, ⟨0x37579a208003a81c00bf05e02dc1520a004981e406001f,45,0x1450236008403d802301060500037813f02f001d004a805300aa024804a010a028405dc025804a008a041c06780ef0194044408a0116021c05100a080ce00ac05ac031006900c603b407800a801e203d806d80c5⟩, ⟨0xcd105001fa0e707082dc1600ad054828012608001f00e006c030,21,0x121018c049c01080e4004604300428044008a0300064806301de03d407b00db018a04b00b880e5⟩, ⟨0x11285e01780b805802b41520a604982000f2076,13,0x55012a028407200d6025002fc064805600c6036c06280e2⟩, ⟨0x1babce804001fa0ea05b8280126030,40,0x6400880120021018c04880bd804b02f4039405a010802e205e4054002a01e003c407680de00d201880bb00f5016a033c07780f6019404f808881140288015803180db018a05ac0b48148⟩, ⟨0x43a0ff07502dc152093,6,0x728146021004b006780ca⟩, ⟨0xce06301780b1054828013a093,7,0x2e805b00d2017e03d806d80c5⟩, ⟨0x37579a208003f01d40e005f02f016e0a9050024c0f2030,38,0x8803f0024054c010817e0068005806a00c301c0040c09b01300240046c08b817d008a05bc08380cb017e032407780f6019404440a200a500ac05ac02c806301b6031405000a7⟩, ⟨0x6eaf3a010007f03a817c0bc05b8280126030,46,0x1000be0012002800b00c2005401f00138167012a014c0a98032008c012c02400e500840424097011d02ac02a005f80c0019e03bc07b00ca027a04f80888114028801580b5814800b2018c06d80c50140029c0be0169⟩, ⟨0x37579d008003a817c0bc05b8280126030,53,0x85003a01140028006005a0048015001600c0002c056815300420020059017e017c039c06a00e0020604c0090011b022e05f40c0017f019602fc06480aa016a02b007780f6019404f409f010f022004440a200a500ac018c06d80c502d605a40a4017c⟩, ⟨0x33a014007f038017c0b7050027012608003f80f0070030,14,0x14011b0044054c0190048008a041c03180db018a0520010813e⟩, ⟨0x19d00a003a817c0bd054828012608001f00f0070030,16,0x17a00a8004811b0044002c0a9803200c604f401080dc01ec036c062813e⟩, ⟨0x37579d008003f81d40be05b8280126030,32,0x9e01500a0005f010a04fc015004502e000b802401820150045005280a001b803d80c1818100b2029c0be016b00ac05a403180db018a04440a20148⟩, ⟨0x3b01a80cc05e01d40e005e82dc1520a004981e40e803f,12,0x1b0017806181070196033007780f601b6031405280e3⟩, ⟨0x6f5f34419807e03a81c20be05b82c01520a4050024c10007d03c81a806c01d,25,0xe501120100046809500ae0148028002600f601500428045019e03bc07b00ca0228045402b005900c6036c06280a0⟩, ⟨0x1babce804001d40be05b8280126030,35,0x1f0029805e009201380c30185026c049808d817d0308060c010806801b8038c0c080f6027c044408a014400ac01940b5814800b2018c06d80c50140029c0be0169⟩, ⟨0xdd5e7402000ea05b8280126030,36,0x17202d809080b40012008408e011b001a00880b3802a006403c007680de00d601880c38059014e05f00b580b5017e03d809e813e029004440a2005602d2018c06d80c5⟩, ⟨0x37afb52cd106602020ea07002dc1520a004981e40ec06a03300f806001f,22,0x4e808f00b40534041007b00a6016c01901670158033c07780f60194044408a005600c6036c06280a9⟩, ⟨0xdebed4b3a021d08083f41d40b7050027412607903b01a807c030,44,0x16802ec06c80af020c02e005700e401a6034800f81290242046008f011c0312043408600d701ca02500140108025802d405f80c00192033c07780ca027c0520036806c00d4018c07c80ff01ec036c0628027⟩, ⟨0x334419807503801b00a9050024c042019,6,0xb801a02ce018c06d80c5⟩, ⟨0xdebed4b34421c08083a81c00b7054828012607903b01a807c030,30,0x4a01890214005c041007b00a6016c019018b01b0005806181360236032c05600cc019e03bc07b00ca02220450052805600c6036c06280a9⟩, ⟨0xdd5e7401fa0ea05b8280126030,28,0x480608010818a0318012c0250048008a02a008380ff01f204f80a40111022c04380a2005602d202a4036818801ec018c06d80c5⟩]
def os : List (Nat × Nat) := [(344,0x6eaf34410007e03e01d40be05e02dc1520a004982000f0030), (345,0xdd5e9b33440e807382f416e0a9050024c100030), (346,0x6eaf3a010007503a017c0b7050024c0f0030), (347,0x37af9a208003e01d40e805f82f016e0a9050024c10007f03c00d806001f), (348,0x37579d008003a81d00b7050024c0f0030), (349,0x6eaf3a010007e83a817c0b7050024c0f0030), (350,0x5f010007d03881940b6041), (351,0xdeb892810005b01f00c003e01d), (352,0xdebec881c009304001fc0e206802480c005801f), (353,0x1babce804001d40b7050024c0f0030), (354,0x1babce804041f20ea05b8280126030), (355,0x6b1b3a02240b003f81c00be05e028013a09304001fc0e2061), (356,0x1babce803f41d40b7050024c0f0030), (357,0x1babce803a81c00b7050024c0f0030), (358,0x358d9a20be03a817c0bc05b828012608003e81940ba036), (359,0x66883300a9050024c04201f), (360,0xd63674033a17e07082f816e0a9053028012608003f81c407c021), (361,0xdd5e7401d40b7050024c0f0030), (362,0x10007f83f41d40e705b82a4140093), (363,0x1bab08003a816e0a9050024c102079), (364,0x334422408002f81780b8054828012601c), (365,0xdebe6882000e005f02f01700a9050024c10007903b018407c030), (366,0x6f5f6a59a208003a81ce0e005f02f016e0a9050024c10007903b01a807c030), (367,0x37579a208003f81d40e005f02f016e0a9050024c0f2030), (368,0x34d99d0070824c0fe03f), (369,0xcd108702800fd07082a414009304000f8070030), (370,0x37afa6cce804001fa0e105f02e01520a004e824c10007f03c81d80c0030), (371,0x6f5f4d99d008003f41d40e105f02dc14009304001fc0f2030), (372,0x3757b23ce804001d40e105f02f016e0a004981fc06c030), (373,0x6eaf3a010007f03f41d40be05b8280126030), (374,0x37579d008003f41d40be05b8280126030), (375,0x1bd7d9166881c00ba05c02c015c0a9050024c10007f03c80f806001f), (376,0x37afa6ccd104001d40e807002fc1780b7054828012608003c816406001f), (377,0x37579a208003a81c00bf05e02dc1520a004981e406001f), (378,0xcd105001fa0e707082dc1600ad054828012608001f00e006c030), (379,0x11285e01780b805802b41520a604982000f2076), (380,0x1babce804001fa0ea05b8280126030), (381,0x43a0ff07502dc152093), (382,0xce06301780b1054828013a093), (383,0x37579a208003f01d40e005f02f016e0a9050024c0f2030), (384,0x6eaf3a010007f03a817c0bc05b8280126030), (385,0x37579d008003a817c0bc05b8280126030), (386,0x33a014007f038017c0b7050027012608003f80f0070030), (387,0x19d00a003a817c0bd054828012608001f00f0070030), (388,0x37579d008003f81d40be05b8280126030), (389,0x3b01a80cc05e01d40e005e82dc1520a004981e40e803f), (390,0x6f5f34419807e03a81c20be05b82c01520a4050024c10007d03c81a806c01d), (391,0x1babce804001d40be05b8280126030), (392,0xdd5e7402000ea05b8280126030), (393,0x37afb52cd106602020ea07002dc1520a004981e40ec06a03300f806001f), (394,0xdebed4b3a021d08083f41d40b7050027412607903b01a807c030), (395,0x334419807503801b00a9050024c042019), (396,0xdebed4b34421c08083a81c00b7054828012607903b01a807c030), (397,0xdd5e7401fa0ea05b8280126030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x35599d4ce66653319920c7e6083019720b8e56928f13e49f04f2272936c9a24c8263130897c4bd254129494649a24a922090e48424190fc8304151fe0fc07d03e61f28f707aa37a1bc8dbc6b834a1a08c845e42f01768b9c5c02df116887c4021fe0b885301aa003 else (if page<2 then 0x4b7a5b92ce95d4a9a3551888bf44c22410bc85a42ba12508884041f20e0fe87f33f91fbcfdc7ed3f11f84fb87da3e41e84f3879b3cc9e50f087813bc9ddcee67703b69ce4e687323971c9ce3c71c38b9c58e1e7073819be0dde6ec3729b8cdc26d13661b2cd8c6c5 else 0x66cb2cd934c98631b12d874c37612b081820c036002f917b4bd55e72eed746b5656fab795a6ad05662aed55caa5551aa8153aa975432a154faa69530a96948ea4651e28e546aa25505a829412a0750228053f69fa4fa277d3bc9dd4eba7493809b44d4268532a98b)) else (if page<4 then 0x7a7bd39e9af4c7a5bd21e8ef467a2bd09e48f1977cbbe1de6eee7763b1dd5ce9b74cba01cf8e6d72cb961c72e28710b859c06de96ef3755b88dba6c8b621b08d696a13459a2ad14689b449a1ed0c6853425a10d0768334059fecee675b3a59cace066fb3799b8cdb else (if page<5 then 0x92dc93e49b23c919488e4132048fec7da3d71cb8e547263911c78dfc6f63791bb8da46ce3651b18d846be33f19d8cdc6663311978c7c63a31b18c8c5c5ea2ed1758ba459e2c11538a344b61d50b6854c17609f04c81dc0e606b033816408a036fed7f43eb9f1ef83 else 0x98d4c6663131798b4c5662130f9844c1e6052fc97dcbe65ef2e896c4ade53f27693649ae4c125f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4727 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4727 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4727 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4727 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4727 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg325 : ∀ k : Fin 1, 4727 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4779 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (325+k.val)-4727) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 4727 ≤ seedRef (i) ∧ seedRef (i) < 4779 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4727) := by
  have h := origin1Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4727 ≤ i) (hi : i < 4779) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-4727) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4727+(i-4727)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-4727) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg326 : ∀ k : Fin 2, 4779 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4832 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (326+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg328 : ∀ k : Fin 16, 4832 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 4891 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (328+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 344) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4891, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs326 : i < 326
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs328 : i < 328
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4]
  by_cases h : i<4891
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4891 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4891) hj
    change Sat f (wantedMask (i-4891))
    rw [q]
    exact outGood f good _ hj
