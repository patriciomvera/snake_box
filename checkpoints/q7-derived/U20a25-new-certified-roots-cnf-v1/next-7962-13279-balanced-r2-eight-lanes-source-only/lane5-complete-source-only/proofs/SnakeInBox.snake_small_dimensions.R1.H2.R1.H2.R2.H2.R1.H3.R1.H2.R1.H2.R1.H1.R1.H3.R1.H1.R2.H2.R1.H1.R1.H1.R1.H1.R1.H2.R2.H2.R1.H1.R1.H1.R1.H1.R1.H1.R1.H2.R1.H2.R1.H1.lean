import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x4700b803c010007402800c, 0x4700fa061010007402800c, 0x16807402200d, 0x1b405a00d, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x20808403e011, 0x308104042011, 0x3881840a2011, 0x4600b0038010006402c014, 0x4700b803c0100074034014, 0x37ae0c103c81d80e806802080c8048014, 0x74032015, 0x72015, 0x7a015, 0x2f011804001e40ec06101c0080032016, 0x99c07e017, 0x99c0ee017, 0x6688130018, 0x3a81c00d8030010403c019, 0x5e023008003c81d80c203801b808003e019, 0x20808403e019, 0x308104042019, 0x7883ac1c20a00498244042019, 0x5000fa06102080f8060019, 0x104072019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x2d807c03a01b, 0xfc07601b, 0x1ec0b601b, 0x67401fc0fc07002f81780b7050024c03c01c, 0x334410006082f81700b0050027c13409604a024010c01c, 0x334410005f02e01600a004d025011801c, 0x668813801c, 0x20808403e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x13a01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0xdeb899c1d209304001ec0f207401f00e004001f, 0x30810404201f, 0x2080fc06e01f, 0x37560f907b82dc10007d03080f807601f, 0x3f810407e01f, 0x3f81840be01f, 0x375610107c830408203c01c00dc060020, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0xa0020008203e01e00e0060020, 0x6bdb58f9a204e026012607d03080f0070020, 0x608104072021, 0x60810407e021, 0x608204082021, 0x7a025, 0x67f015802c, 0x3e81c40da02d, 0xd2067f415c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x3f81c40de02f, 0x1babcd1030417a06102080f8070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0xdd589281f20eb07482040e2030, 0x7a033, 0x8741f00e605b8298126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xdd583f81f808003c81a0070037, 0x104072037, 0xfc076037, 0x3f810407e037, 0x674033c0e105b824c07e037, 0x3f81e40ee037, 0x5f82dc14e037, 0x7b82dc14e037, 0x7b82fc16e037, 0x1ac707e03e01d40e104982000f40740390184078038, 0x5e00fa0790340160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903b01d00b0038, 0x2f00fc075038412607903a01cc0c2038, 0x60810407e039, 0x1e4082039, 0x608204082039, 0xea039, 0xd37690417403a, 0xbe02000fa074038818409a03c, 0xbe02000fe07d03a01700b603c, 0x5f010007d03a01b00b803c, 0x1f408203d, 0x60820408203d, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80bc03e, 0x3f81ec0ee03f, 0x1b605b824c0ee03f, 0x99c0ee03f, 0x1bab0fb06d81fc0f807302dc12603f, 0x17e03f, 0x494040, 0xda96c8c2f00e607202000f206f0340184092041, 0x5e010007903a01a00b0041, 0x37560fc04001cc0b8041, 0x4081c40c2041, 0x4081e40c2041, 0x37560fc04001e40d6041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0xd4e69b4190048, 0xd646a6c19804c, 0x38814409e04d, 0xd646a6c19c04e, 0x3881840a204f, 0x1af406b03500ac054, 0x2f008003c81d80d0058, 0xcd106601700a004981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd916bd41b405a, 0xd926bdc1b405a, 0x3f81840be05b, 0x3f81f40f605b, 0x2f808003e81e80d805c, 0x1ba05d, 0x5f810007f03d01d80dc05e, 0x1b24d638380126060, 0x998494060, 0x19f07082f01700a004e8264126061, 0x70837c1ba061, 0x8083841be061, 0x36a5b2307303900cc064, 0xda86c8c1c8064, 0x1b40d2065, 0x36a5b2303c81d40d4066, 0x3f81c40de067, 0x1dc0de067, 0x1ce067, 0x6d4b6460e607201e40e2069, 0x1d2069, 0x36460f007501c80e006a, 0xdbf6d441d406a, 0x1d606b, 0x3757ac8d4d86701c20a004e824c0e206d, 0xdd5eb235360e106f827c0e206f, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x1f40f2075, 0x1ee077, 0x1b2307c03c81c8078, 0x1f2079, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x31c0ce057024011e086, 0xd9165d81d6086, 0x126087, 0x19907403981c80d80660324126088, 0x6a01700b00548298148088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x48823c11a089, 0x548264122089, 0x6482a4132089, 0x10007f83e81c20be05d02b81580a004f826812c08a, 0x43a0ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x18c06602b012008d, 0x66827412208d, 0x67817c0a004f826812c08e, 0x8901dc0be05802bc14c08e, 0x57827c12208f, 0x3300a90500264126091, 0x4001e20ec07403841820be05e02e0140091, 0x6082c4152091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x8941f00e005c0280132093, 0x3300f90708280132093, 0x136093, 0x6701fa0e105e028013a093, 0x87417c0b1054828013e093, 0x23108003d01d20be05e02a4140093, 0x2000fd07c83ac148093, 0x166093, 0x39416e093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x2000ff07d03b81c20be050027c134096, 0xdb03d817c0b805b82c814c096, 0x7601c00d906b0350190098, 0x7c83841b2099, 0x10006f030417c0b8058027c13a09a, 0x8741f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x70837c19e09f, 0x7f837c19e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x5882a414e0a5, 0x2b41520a5, 0x17a0a5, 0x1ea0a5, 0x7482c41520a7, 0x7382dc1520a7, 0x7b82fc16e0a7, 0x7883041620a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x3e010007883ac1d00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e01fa0f907b03601820b8, 0x7e02000f907b03d01920b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03b81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083fc1c20c1, 0x3f810007e83e41d60c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7701f80e006e83681a80cc, 0x7f02000fd07d03b01c20cd, 0x70837c1ba0d1, 0x4420fc07c03d41c80d4, 0x44a0fc07c03d41c80d4, 0x3ec0fe07c03dc1cc0d6, 0x3f010007c83d81d00d8, 0x3f810007e83e81d80dc, 0x8083841be0dd, 0x9984940e0, 0x21d07903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda86c8c1cc0e4, 0x1d60e7, 0x3dc1de0e7, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x34d80eb, 0x364a0eb, 0x3f41f20f5, 0x37ae119, 0x37ae11d, 0x37ae141, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x43818d, 0x44218d, 0x46218d, 0x44818f, 0x46218f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45a19d, 0x46219d, 0x43a19f, 0x44819f, 0x46219f, 0x4521a9, 0x43a1b7, 0x44a1b7, 0x4501b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x44a1d9, 0x4381dd, 0x4381f1, 0x4481f1, 0x4521f1, 0x43a1f7, 0x44a1f7, 0x44a1f9, 0x4581f9, 0x43a1fb, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x4481ff, 0x4501ff, 0x4601ff, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36fdb53, 0x37adbab, 0x19a20a0027013008002080f8070030, 0x1babce806781c20b704982000f207403400dc06001d, 0x33a00b70540280126030, 0x6eaf6459d007e038016e0a004982000fe030, 0x1b5207503901c008603501980c8060, 0x1fa07f03f01f6093, 0x6688330140054828013809304000f8070030, 0x358c19c0be02f014009d04982000fa065, 0x5f010007d03881940b6041, 0xdeb892810005b01f00c003e01d, 0x66883300a9050024c04201f, 0xdd5e7401d40b7050024c0f0030, 0x334422408002f81780b8054828012601c, 0xdebe6882000e005f02f01700a9050024c10007903b018407c030, 0x34d99d0070824c0fe03f, 0x11285e01780b805802b41520a604982000f2076, 0x43a0ff07502dc152093, 0xce06301780b1054828013a093, 0x33a014007f038017c0b7050027012608003f80f0070030, 0xdd5e7402000ea05b8280126030, 0x37afb52cd106602020ea07002dc1520a004981e40ec06a03300f806001f, 0xdd5e7401fa0ea05b8280126030]
def ts : List Step := [⟨0x37579d007f03a81c00b7050024c07c030,42,0xb4813401220598097002f02ec008804e002b022c057c028817402ca02b405900d501a205680b20126023401fc03f010400e600d805701750246058402d816d00c402b00bb806d0096045007100cb⟩, ⟨0x1babce803a81c00b7050024c07c030,26,0x8580d901b005a00a38133025a05c80bc00d201a803180ad01640246058402d816d015c01f80ba806d020803880658177⟩, ⟨0x19d00a004041c20b7050027412607d03080f8060021,14,0x498014005800bc00d0095018e03e00ad007e00da041007100cb⟩, ⟨0x19d010e86602f010107503841b00ba05b82a414009d04981e40ec021,33,0xbb02e2030809a800501b2001808980c0002800b001680c802d802f006300c701f005640ad00ae00fe01f803e006d02080388065813801de045406880d5⟩, ⟨0x19d010e85e02020fc07503a01c20d805b82a414009d04981e40ec021,42,0x6080b7017602f805b00eb017a036009d80da021c04d0094812f026004b80bd811901ba03840778167022a053c09e00d20178031806380d001aa03e006880ab00fe01f803e006d020e041007100cb⟩, ⟨0x1babce803a816e0a004e824c07c030,57,0x970140022804c00a6010a0180030807000380074047801401b20320099812d02f8022002c009e00a20130025809202f4034806a00d3018c035407c00d102b40590092812600fc01cc0540036015c048c0b0805b02da0188056017700da02b4083817902ea041007100cb⟩, ⟨0xdd5e7401d40b7050024c07c030,41,0xb6013c03bc0b180b8009604ec08a8138000a0248098012d000e00a00b10168004a05f40bc803601aa03440ac815a02c8048c0b0805b015c01f00ba810400c401b407100cb015002b00bb816d⟩, ⟨0xdd5e6881d40e005b82a414009304001e40e803f,22,0xa8014010e03200968172011002b402c0030009e01a8025811401f00410092816100b601b407100cb⟩, ⟨0x6eaf3a00ea05b8280126030,38,0x2b80a000d0027c053005501ac01640ae809202b6012c0b8004f015a041c082817f02fc02a003100ac00e605dc057017500b602ac0b680d500da041007100cb02b405900928161⟩, ⟨0x7c02000f907883ac1820a9,5,0xf701e403c408d811c⟩, ⟨0x6eaf6fdb5112503f41f20eb05b82a4102030,20,0x9600d40490076008c01c40528181029405340a9015102100480057005c00c600e8082006d⟩, ⟨0x6eaf6fdb51d9189281f20eb05b82a4102030,17,0x1550290040c0c080fa01f20290056807500f202b00c100ae00da041008e011d⟩, ⟨0xfc076038019c0cc06302000fd07c838016e0ac054828013a093,21,0xde01f603f00618054017c03a005e80d802e6034806980c601f0040008201200096045007100cb⟩, ⟨0x6eaf649ac7cd108c43f01d808003f41f20e005b82b01520a00498200070030,24,0x6a0338027806c004e00a40b400250308012c048811400da048c0b08100020803880658120026404dc0950145⟩, ⟨0x37579d008003f41f20b7050024c070030,46,0x7500e80092014003601680198061406380d001f0048c0b080f303060298053815d02b6047808f80d5022e046006880b1016405640ad01640200033c099013a027e04dc0a28154028c05340a88108020803880658180⟩, ⟨0x1babce804001fa0f905b8280126030,16,0x22803280258014009a006c0c3013202a80420036810401c4032c0ad0180⟩, ⟨0xdd5e7402000b7050024c10007d03080f8070030,24,0x25e05b806180e5000a00b400a0009005e00a000d0042006c03e0082015902b40590091816100c401b407100cb⟩, ⟨0x37579d008003e41c00b7050024c070030,76,0x6a040404f00e800860314042003d0160020c05280e703020300016014a029a0514096013a02ae05580ac003c020600f807d002d00bc02b401f8030009c013c01c806c0310012c0488114018e03e0082012402c203cc07a00ff023804740ae015e01ae060c05300a702ba056c08f011f01aa045c08c00d1016202c80ac815a0300059003100ac030e01b407100cb⟩, ⟨0x6eaf6a39d00cc04001f20eb07082f81780b8054828012608001f00e0060021,42,0x228082014402040418134014602fc0730141014a009007000e8003203140028006002800b401580ca02d805a0063006d02080388065815902b4048c092016101ae0298053815d02b6047808f80d5⟩, ⟨0x3757b51ce804001f20eb07082f81780b8054828012608001f00e0060021,15,0x14062800701d005b80a2012f02620628036810401c4032c0ac815a⟩, ⟨0xcd105002000f907082f416e0a9050024c10003e01c00dc060021,24,0xa602d007f00b8029c04ec00280df026204c0003816202d0009403d00e301d8040403680f8020803880658159⟩, ⟨0x37579d008003e416e0a004980f8070030,53,0xed01fc02d006f80b8029c04ec00a0005026204c000b800802d800b4029005401ca01ec0c5818c009602480c4003601f00410091816103060298053815d02b6047808f80d5022e046006880b1016405640ad018002c80188056018700da03880658189⟩, ⟨0x4001c20be05e02e01600a004f8274126061,10,0x6c81340128050407000e8018c041007100cb⟩, ⟨0x1babce804001f20e105e02dc1520a004e824c07e036,24,0x2e604cc09400cd031c00b401900ad01f4012809e816e0056031c068006d01f004100ad006c0124012c07100cb⟩, ⟨0x6eaf649ac7ce804001f40e105d02b81580a004e026012608003e818407e038,37,0x3e008000f0056800301740238016805e0042007c01000000018022c00700370028035005e00c7024404980b0815c02bc035c031006c007201b408200e2019600a8012815a⟩, ⟨0x1babd926b1f3a010007d03e41c20bc05d02dc15c0ac054828012608003e80fc070036,24,0x6400b405680cd01f403a00250144027804c409680ca0320063c06380d000da03e0082006c0124012c07100cb⟩, ⟨0x6eaf3a010007c83ac1c20b7054828012608003e80fc070036,58,0x4d0090012c0230046816a015a022405280fa01fa06040250069029c052809e0131026004b406f80ca0320038c08081910124012c06380d000da03e008200e201960498093816101e603d007f811d022e02c4059015902b404600688160014c029c0ae815b023c047c06a806c⟩, ⟨0x1babce804001f20b7050024c070030,34,0x6e002d015a00c0027819200d806340c480c700da047008e8183014c029c0ae815b023c047c06a81170230034405880b202b205680c0016401c4032c0560187⟩, ⟨0x1babd37674044821d0e004001f20f705f02f01740b705702b01520a004982000fa07103080f8040014,30,0x20803e00bc019801e003100660008016800400020334062816e01d002bc05e00b201f0041007100cb02b20568091012702c202a405680fa⟩, ⟨0x3757a6ece8089043a1f80e004001f20d805f02e816e0ae05602a414009304001f40e807101f00d8040014,25,0x600054022401280fd01c604040ca00ad01f4012806380d001f004100ad012602c20188036809200960388065813c⟩, ⟨0xdd5e7402000f905b8280126030,75,0x3a407800ed022203f4044816b004a00b406c00e500f601f40ca808100be02940c08144029c052809d8134025e04c4098012e025a037c06501140124012c00a004d00b4006c01c005d001e064c03100ac030e031803680f8020804980b080f301e803fc0ae015e01ae060c05300a702ba056c08f011f01aa045c08c00d1016202c80ac815a0300059007100cb⟩, ⟨0x6eaf3a00f905b8280126030,41,0x22005e00a00278034009a018802580ac015a024408a01090214041803f007f032c060c036810401c4032c0b2012302c2045c05880b202b2056808c00d1014c029c0ae815b023c047c0c000d5⟩, ⟨0x3757b24d91eb1c2000fa07703b016e0a9050024c102079,30,0x8680f5022404080a5015002aa050c0a0814001d003c407c8100014802b4056009100e801e003b807200da03e008200e20196029805380d5⟩, ⟨0xdebe6882000f807002f81780b8054828012608003c818407c030,19,0x4000580360030005004380c9025e004c0b7016f02420450014012300b601b407100cb⟩, ⟨0x1babce804001c00b7050024c07c030,61,0xf70148052404e80c9001a005001700640076011c008001600ce00d80288033005e02b401680f901ca01ec0cc804201f004100908123024a049c0b0811802c00298053805b00da0660055019701a2035405880b202b2056808e811c02360590048815d02b6047808f81800096045007100cb⟩, ⟨0xdd5e7402000e005b8280126030,62,0x5a013b01d804c007400b801860314058005301ce040c060002c02ac050809581390192005001680ad002200c0027801200d400e4036019a0096024408a00c701f00410090812502c203d002d806d01c4032c0cc00aa032e034406a815d02b6047805880b202b2056808f811d0238046c0c00164⟩, ⟨0x37579d008002f016e0a0049818407c030,34,0xa98136022403300720025015800a00c4012302c2016c03680e201960660055019701a203540ae815b023c02c4059015902b4047c08e811c023606000b2019b⟩, ⟨0x8003f41d60e105e028013a093,7,0x54c09b01120198039008d811d⟩, ⟨0x334414008002f81780b8054828013809304000f8070030,15,0x31400280e8000e051001b0131005205a0012806d020803880658159⟩, ⟨0x37579d008002f81780b7050024c07c030,67,0x31001180a401d4027404f00dd0098044005d002d02d800d806d8062021e053009e812f015805b80ce802b033c012c049019c01a4034c05e00c6018e034007c01040246058407980f401fe04600b000a6014e016c03680e201960660055019701a203540ae815b023c02c4059015902b4047c08e811c023606000b2019b⟩, ⟨0x1babce8040017a0b7050024c07c030,51,0x27805a8163017004ec09c0005009604c009680a8000e02480b10168004a02b001b004200f4038c08000ec00ca03e0082012302c2016c03680e201960660055019701a203540ae815b023c02c4059015902b4047c08e811c023606000b2019b⟩, ⟨0xa0020008203e01c00c003e01d,3,0xd80130029⟩, ⟨0xdd5e7402000b7050024c07c030,53,0x14a026003d80b600a4006c027404f0062009802b00ce8025034200b402580f901ca01ec049019f03380680082012302c204600b000a6014e016c03680e201960660055019701a203540ae815b023c02c4059015902b4047c08e811c023606000b2019b⟩, ⟨0x37561c108003f41f40f807703b01cc0e105b824c0c203f,11,0x250081011200d605400aa814b027805040a0006c⟩, ⟨0x36a5b230bc02000f206f03501a00b0041,4,0x13602640378086⟩, ⟨0xdd5edfb647a9cd36e6882000fd07d03e01dc0ec07303841780b7054828012608003500fc06c030,44,0x16604300770150009002e400a012e025a020000f0087011001b80d200440014027400200a5018a03c407401a30124012c05780bc016401b407c010401c4032c0ac8124024a058408b81600154034406a806c⟩, ⟨0x37579d008003e81dc0e1050024c07e037,10,0x6e002d015a00c002780c700da0388065806c⟩, ⟨0xd9185e02000eb05b82a412608003e81e40b003f,26,0xa500f601e204f80520069013a027802c00560208034408c0160014c029c0ae815b023c047c06a805b00da038806580a8⟩, ⟨0x37579a208003e01d60e105e02dc1520a004980fc06c030,45,0xea01d003680a2010e009004c4097012d010e069c05601a501a4031806800f8020804940b080a10230057806b80a6014e066005500d101aa05740ad811e016202c80ac811f023a047008d806c0124012c07100cb⟩]
def os : List (Nat × Nat) := [(376,0x37579d007f03a81c00b7050024c07c030), (377,0x1babce803a81c00b7050024c07c030), (378,0x19d00a004041c20b7050027412607d03080f8060021), (379,0x19d010e86602f010107503841b00ba05b82a414009d04981e40ec021), (380,0x19d010e85e02020fc07503a01c20d805b82a414009d04981e40ec021), (381,0x1babce803a816e0a004e824c07c030), (382,0xdd5e7401d40b7050024c07c030), (383,0xdd5e6881d40e005b82a414009304001e40e803f), (384,0x6eaf3a00ea05b8280126030), (385,0x7c02000f907883ac1820a9), (386,0x6eaf6fdb5112503f41f20eb05b82a4102030), (387,0x6eaf6fdb51d9189281f20eb05b82a4102030), (388,0xfc076038019c0cc06302000fd07c838016e0ac054828013a093), (389,0x6eaf649ac7cd108c43f01d808003f41f20e005b82b01520a00498200070030), (390,0x37579d008003f41f20b7050024c070030), (391,0x1babce804001fa0f905b8280126030), (392,0xdd5e7402000b7050024c10007d03080f8070030), (393,0x37579d008003e41c00b7050024c070030), (394,0x6eaf6a39d00cc04001f20eb07082f81780b8054828012608001f00e0060021), (395,0x3757b51ce804001f20eb07082f81780b8054828012608001f00e0060021), (396,0xcd105002000f907082f416e0a9050024c10003e01c00dc060021), (397,0x37579d008003e416e0a004980f8070030), (398,0x4001c20be05e02e01600a004f8274126061), (399,0x1babce804001f20e105e02dc1520a004e824c07e036), (400,0x6eaf649ac7ce804001f40e105d02b81580a004e026012608003e818407e038), (401,0x1babd926b1f3a010007d03e41c20bc05d02dc15c0ac054828012608003e80fc070036), (402,0x6eaf3a010007c83ac1c20b7054828012608003e80fc070036), (403,0x1babce804001f20b7050024c070030), (404,0x1babd37674044821d0e004001f20f705f02f01740b705702b01520a004982000fa07103080f8040014), (405,0x3757a6ece8089043a1f80e004001f20d805f02e816e0ae05602a414009304001f40e807101f00d8040014), (406,0xdd5e7402000f905b8280126030), (407,0x6eaf3a00f905b8280126030), (408,0x3757b24d91eb1c2000fa07703b016e0a9050024c102079), (409,0xdebe6882000f807002f81780b8054828012608003c818407c030), (410,0x1babce804001c00b7050024c07c030), (411,0xdd5e7402000e005b8280126030), (412,0x37579d008002f016e0a0049818407c030), (413,0x8003f41d60e105e028013a093), (414,0x334414008002f81780b8054828013809304000f8070030), (415,0x37579d008002f81780b7050024c07c030), (416,0x1babce8040017a0b7050024c07c030), (417,0xa0020008203e01c00c003e01d), (418,0xdd5e7402000b7050024c07c030), (419,0x37561c108003f41f40f807703b01cc0e105b824c0c203f), (420,0x36a5b230bc02000f206f03501a00b0041), (421,0xdd5edfb647a9cd36e6882000fd07d03e01dc0ec07303841780b7054828012608003500fc06c030), (422,0x37579d008003e81dc0e1050024c07e037), (423,0xd9185e02000eb05b82a412608003e81e40b003f), (424,0x37579a208003e01d60e105e02dc1520a004980fc06c030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 376 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x32b193cc7861e2b194d4a6052b28793e49ea4f4272936c9a84d126413189844be2541294934495249122090e48224091a88ba45121f906082440e1fe0fe07e43f01f40f987ca3dc1df0ee470437a1bc8dbc6ba34a1a28c945f62f21768b9c5c02df138897447a23b else (if page<2 then 0x3fa1fccfe47ef3f71fb4fc67e23f09f80fbe7de3ee1f58faa7d43e79f2cf907a13cf9e5cf2c7953c21e04ef87793ba1dcceda76b3b49d44e8073a39c9ce0e6472e38f1c70e2e7153881c3ce066f13761b9cdca6e33709b50da06c735899f4cee67533999a8cc6659 else 0x61db0dd840c10601aff17c2bd55e72eed76abb35d32d595eeae156f2b4d5a0acc5572a95540a97542a9f54daa6b531a9754aaa4751ca8d545ea2550fa8794169fb4faa7ad3b69d94e6a70135098d4c5a5f12e496f4b525a52ce95d4a9a52520a8c9461225111c83e)) else (if page<4 then 0x78c3c15e04efe77e3bedde6eec7663b2dd92eba74fb9edcb2e4171cb8e1c4ee2170b3839c06de96efb779baadc46dd3645b08d826c0b599a84d3e68b3455a26d126873431a14d08683b419a02cff67ab3c99d6ce9672b3899c0cde66db365966ca964c31a98c4c59 else (if page<5 then 0x8e046fa37b1bb8d9468a33f19d8ce466e3331988cbc64231f18e8c6c63231717f8be45e62eb1748b3c5822a714687542da153080833c19a0c305f82f417609f04d81e40e606702c80e406e00aff97f53fa5fb0fbf7d73d39e9af497a43d19e8af42798bcb9e4ef24 else 0x9a84d326973459a0cd0267d3339984cbe65932a9914c86635316983cc0a5f92e896ecb624ed272935c9824bf25d92dc93e49b243920c90247d23d91e48ee47523991948c245d228913488e4452208fe47e23991cb8e547263911c7))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 34, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 354) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg354 : ∀ k : Fin 2, 4779 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 4832 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (354+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 356) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg356 : ∀ k : Fin 6, 4832 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 4891 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (356+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 362) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg362 : ∀ k : Fin 14, 4891 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 4945 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (362+k.val)-4891) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 376) : 4891 ≤ seedRef (i) ∧ seedRef (i) < 4945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4891) := by
  have h := origin4Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4891 ≤ i) (hi : i < 4945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-4891) := by
  simpa only [show 4891+(i-4891)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-4891) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4945, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs356 : i < 356
  · by_cases hs354 : i < 354
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs362 : i < 362
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<4945
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4945 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4945) hj
    change Sat f (wantedMask (i-4945))
    rw [q]
    exact outGood f good _ hj
