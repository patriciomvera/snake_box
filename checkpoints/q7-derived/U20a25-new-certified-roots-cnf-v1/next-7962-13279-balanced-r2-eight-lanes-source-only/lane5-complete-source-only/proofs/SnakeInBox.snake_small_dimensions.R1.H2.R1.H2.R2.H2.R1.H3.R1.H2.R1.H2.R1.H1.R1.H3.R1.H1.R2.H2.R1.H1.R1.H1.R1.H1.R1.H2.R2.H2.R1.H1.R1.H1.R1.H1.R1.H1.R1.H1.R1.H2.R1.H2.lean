import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x54012005, 0x1b80a404e007, 0xd6365d82200f107083441200300100074022008, 0x19a208c0260070037010007c028008, 0x4600b0038010006402c008, 0x1bd7d91038412606100f8074032008, 0x9403a812606801b80c0052008, 0x25007903280c0052008, 0x4a01d609303400c0052008, 0x9300c8044014009, 0x930148064014009, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x112009, 0x19a208c0260126058010005002200a, 0x334411804c024c0b004901c008002800a, 0xcd1046013009302c012403e00a, 0x6f5f34409804981c40d005802480e004000a, 0x1a6e05d02b815800b, 0x34d800b, 0xcbb6524120010, 0x65d8120010, 0xd360460126058010007c032011, 0x20808403a011, 0x20808403e011, 0x1a6c088024c0c204901d00c003e011, 0xce80184042011, 0x126013, 0x6f5c1820b703c81d00d004101b80a4048014, 0x8640e803c01c00c8048014, 0x74032015, 0x7a015, 0x1b807c032017, 0x6688130018, 0x20808403e019, 0x308104042019, 0x5000fa06102080f8060019, 0x104072019, 0x1a6c0a0024010004101f00f0074019, 0x364409303081680b2019, 0x67401fc0fc07002f81780b7050024c03c01c, 0xcd106701780a004d025011801c, 0x668813801c, 0x20808403e01d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0x3f81840be01f, 0x6eac1f60bb038810407c03c01c00dc060020, 0x14003f81c408203c01c00dc060020, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x608204082021, 0x19a204e0260082021, 0x194052025, 0x4a00d006501c00c0052026, 0x5b80dc066027, 0x99c0ee027, 0x1a6c0e004001820be05e0280122028, 0x1a6e07582e8150028, 0x69b0150028, 0x6f5c10007903380dc060029, 0x3c81a40ca029, 0x6d4b6460e607201e40d2029, 0x152029, 0xd36010407a02e, 0x3f81c40de02f, 0x674016e0a8050024c06c030, 0x6eac4941f807c83601700b704081c406e030, 0x1babcd1030417a06102080f8070030, 0x3e41d40b70500264126036, 0x36c0e705f02dc126036, 0x69b043a0ea05f02dc126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0x3f810407e037, 0xce806781c20b7050024c07e037, 0x674033c0e105b824c07e037, 0x3f81e40ee037, 0x4001e80e805e02dc1600a90520280126037, 0x5f82dc14e037, 0x7b82fc16e037, 0x99816e037, 0x5e010007903b01d00d0038, 0x608204082039, 0x1a4006082c415203b, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x1f408203d, 0x60820408203d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01b80bc03e, 0x5f810007f03d01d80dc03e, 0x60820408203f, 0x37afb2213387703380fc04c024c0b003f, 0xd91024c0c003f, 0x34d80e1060827c12603f, 0x17e03f, 0x494040, 0x5e010007903a01a00b0041, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37560fc04001d00d6041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6f5b753b2107e03e0102041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x6b1819804c, 0x3e81b40ca04d, 0x1b2059, 0xdeb83a412605a, 0x1ec0be05b, 0xe605b, 0x1ba05d, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x998494060, 0x70837c1b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x36a5b2307303900cc064, 0xda76c841c8064, 0xd9e6c941c8064, 0xce065, 0x3e81c40da065, 0xe6065, 0x1e40ea065, 0x1f40ea065, 0x1b2107c03c01d407803901c00d4066, 0x1ce067, 0x1d2069, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xea073039012606b, 0x34d806b, 0xdbe6c841e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0x3f40fe07e03ec1b407a, 0x9281f607b, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x1fe07f, 0x202081, 0x3100c804c0240112086, 0x6520114086, 0x34c0e605702a014e086, 0xd9165d81d6086, 0x126087, 0x7402f01700b005682a414009d04d0250122088, 0x3300b80500264126088, 0x6a01d00b80548298148088, 0x3500e805802a414c088, 0x548264122089, 0x5882a414e089, 0x8901d40c105d02c415208a, 0x4480ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x12608b, 0x8841d80bc05802b414808c, 0x18c066027012008d, 0x3180cc06082c415208d, 0x3300a90500264126091, 0x6082c4152091, 0x7883841a2091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x8941f00e005c0280132093, 0x3300f90708280132093, 0xcd108703f01b60cc03e41d20d805b82a4132093, 0x136093, 0x6701fa0e105e028013a093, 0x87417c0b1054828013e093, 0xef06781fc0e005f028013e093, 0x33c0ff07082f813e093, 0x23108003d01d20be05e02a4140093, 0x2290db03d81d40b805b82b014c093, 0x6d81fe0f905c02dc14c093, 0x23107502f415c093, 0x166093, 0x4480fb07502fc16e093, 0x39416e093, 0x1b6093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7e036c10007c83d81b00be05c02dc14c096, 0x708364192099, 0x7c83841b2099, 0x8741f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x7f83f41ec0ee05f02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x6a01d00b805802a414c0a4, 0x2b41520a5, 0x17a0a5, 0x1ea0a5, 0x6a01d00b805802b41520a6, 0x5b82bc1520a7, 0x7482c41520a7, 0x7382dc1520a7, 0x3a41ce0a7, 0x1a6c06082e81620a9, 0x7883041620a9, 0x7c83a41920a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x1b4ed9083c41d20a9, 0x1b4ed9083e41d20a9, 0xd3602e815c0ac, 0x7883041620ad, 0x1d60ad, 0x7e83c41da0ad, 0x7883041620af, 0x6082fc16e0af, 0x1d60af, 0x7c02000f1076039c1a00b0, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7f83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x7f83f41f60bb, 0x3f41820bd, 0x1ea0bd, 0x4940c0, 0x7c83841b20c9, 0x7f02000fd07d03b01c20cd, 0x3f010007c83d81d00d8, 0x7c83d41d20d9, 0x7c83dc1d20d9, 0x9984940e0, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0x23007903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x3dc1d20e7, 0x1d60e7, 0x7f83c41de0e7, 0x3dc1de0e7, 0x7c83dc1ea0e9, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x34d80eb, 0x364a0eb, 0x3f41f20f5, 0x37ae111, 0x42a119, 0x37ae119, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x418141, 0x37ae141, 0x420179, 0x430179, 0x37ae17d, 0x37ae17f, 0x452189, 0x44218d, 0x44818d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45a19d, 0x43a19f, 0x44019f, 0x44819f, 0x45a19f, 0x43a1a7, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4421c5, 0x43a1c7, 0x4521c9, 0x4481dd, 0x4481df, 0x45a1df, 0x4481f1, 0x4521f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4601f9, 0x4481fb, 0x4421fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36a5b3d, 0x36fdb53, 0x37adbab, 0x67401f20b70540280126030, 0x1bd705b82000f206501c00dc060029, 0x67401c00b70540280126030, 0x11083e01c20b7054028013a093, 0x36c0ff07382dc14c093, 0x8742000ff07e83c41d40e807382dc140093, 0x19a20a0027013008002080f8070030, 0xdd5e7401d40b70540280126030, 0xdd5edfb6461fe0fe072038c1c40db04001f40ee07603981c20d806482dc14c09304402040f2037]
def ts : List Step := [⟨0xdebed4b6460e607202dc10007901c00dc060029,3,0x2300ba8044⟩, ⟨0x6eaf3a00b70540280126030,61,0x17c015605f405700e202b8059c0ad016802b605280a7802300f804fc09e813c00180034007000f001401180b90014008402740b6809e02de05b805180d902d802bc09501290250049c0930120021c040807f017b026405cc05800d5020a0448069816902d4014c025006b01ce03200ba0176⟩, ⟨0x1baa10e84001fe0fd07882dc140093,14,0x7a017802f2053c08f009901ac04a404d816c02dc036006d00d3⟩, ⟨0xdeb6ea82000f805b8280126081,34,0x7e00fd020003a80aa817f01cc04840848107022002a003b80d1020a044806d811e013204a404d80d300ea0270039006b01ce032005200d602d805b806c00da⟩, ⟨0x1bd705b824c0f206501b80c005200a,17,0x6000801f0009003c04c800e80ba0224014c03580e7019000f40228092⟩, ⟨0xce8066016e0a8050024c100030,57,0x210072001401200330198051c0bb817a0046041c06200a80100015c036005c026a04cc0968130025e04c4004000e020a04480b5005300d6039c06400db00d00490045017600b601140490181011a026406b01290136034c021801502d805b806c00a402fc03680ba004a⟩, ⟨0x2f20b704981e40ca03c01b80c005200a,17,0x20002007c001803f007c00240980136026a014c03580e7019000f40228092⟩, ⟨0x674016e0a8050024c100030,51,0xb401c803302660330083812f015000f802b804000b8060c017802c02ee051809e813c030404480b5005300d6039c06400db00d00490045017600b601140490181011a026406b01290136034c021801502d805b806c00a402fc03680ba004a⟩, ⟨0x33a00b70540280126030,20,0x30002ac0c20181011a026402180d6002a026c094816c02dc029006c017e02e8012806d00d3⟩, ⟨0x1bab08003e41d40b7054824c102036,25,0x10d01f0058808d014f02a00144095810b020e029c054806f00e0022002900c201a2035403581050224039c06400d3⟩, ⟨0x375610007c83d81d00b7053024c102061,13,0x162029e042806780a7015201bc038006b020a044807380c8⟩, ⟨0xdd5ec8c2000f907b03a81d00b7054829814009304081fc0e406a,20,0x1da03380aa005802c8059407b010a0256044004b80a700e801d803581050224039c0640186⟩, ⟨0x6eaf64610007c83d81d40e805b82a414c0a004982040e406a,20,0x12e03d803980ea014e0444085010d02c405540a780cf020e02a40c4006b020a044807380c8⟩, ⟨0xdd584001f20ea074039c1c00b70548280126081,9,0x85031202180b80087030e03cc08400b0⟩, ⟨0xdd584001f20ea074038016e0a9050024c102030,23,0x4ac053803800de01c00b18087023404740c500b001aa034c092817300ba018801d811200d6039c0640186⟩, ⟨0x10007e83e41d40e807382dc152093,17,0xed019c037c0aa016402ca0428095811001820344082811201ce032008400f3⟩, ⟨0xd4d66882300c804c024c0b001f,4,0xfa004800a816c⟩, ⟨0xdd5e7402000f907503a01ce0b7050024c102030,41,0xf000c02cc011008001de008c0198115007003180660162028005240a6814f02a605480678107015201d8053818c01e60420082816a025c05cc02e80620076044803580e7019006180c58185⟩, ⟨0x1babdbf6d3c4941f80e004001f20ea07402dc1520a004081fc0d4037,12,0x1d4016807b010a02200260053807400ec01ac0828112⟩, ⟨0x6eaf3a010007c83a81d00b7050024c102030,53,0x1801000058019811500820444066010b020e00e0054818f004605b0063009d02dc058c0a081570290027c06b809a0234047008d811e023a06380c580d501b402b405d00b001a605a40b50047025c04940b9805d00c400ec089006b01ce03200c30185⟩, ⟨0x37579d008003e41d40b7050024c102030,41,0x1301c602000438015009601b803e816c013005b804e816301ae020c04d011a023a020407b80f901f603e004b0190030c02c006a80da020a034c0b50185024a05cc02e803b022401ac07380c8⟩, ⟨0x37579a208003e01d40e807002dc1520a004982040f0030,34,0xaa80eb02f203d805380a901280130037807000dc021c058010500ba0198035811201ce032004f811e011e023404c809b02d805b806b80a301aa028806d00d3⟩, ⟨0x10007b02f81780b70580298140093,10,0xab815101d4038006100d1020a044807380c8⟩, ⟨0x1a6c08003f41e20ea074039c1c20bf05b82a4140093,26,0x5e00c00228040c06480d202c002ec0b38143027405300a580f001fe03b407e010602020414079811001ec044807380c8⟩, ⟨0x37579a208003e01d40e805b82a414009304081fc0f0030,52,0x80058016000f0180032405a010402c2050c0a6012202b005580ab819301d4065007b01100128029c03a0076015a02e8058010502d204b00b9803b022401ac07380c8013e023c04680f3023c026404d816c02dc035c05180d5014403680698192⟩, ⟨0x8902000ff07e83d81d40b70548298140093,11,0x43c07280b70326044005d00d1020e044807380c8⟩, ⟨0x1babcd104001f00ea07402dc1520a004982040f0030,38,0x7700ec01d403d804a0073014e06580aa814d02a2053c0a901780212041c054819500d6041408900e70190027c047808d01e6047804c809b02d805b806b80a301aa028806d00d3⟩, ⟨0x37579d008003a816e0a004982040f0030,29,0x15102f0065805480a700e801cc04e00fa023e065c079811e0132026c0b6016e01ae0288051819101aa036803580e70190034c0b50185⟩, ⟨0x6eaf6459d007e038016e0a004982000fe030,22,0x748033005400d0017004c007401500298052010e0460058006b0224039c064016a026805cc05380aa⟩, ⟨0xce804001fc0f9073838017c0b70548280126021,26,0x5f8017032600680888033021a032c0b1015f0292053c0a980e00184034403581050224039c064016902d4042007c00f3⟩, ⟨0x33a014008003e41d40e707002dc14009304001fc078030,35,0x2e009f00b1016a02f800b802c0046006801680240066041808080e900f201e80cd003900a8014c02901180174030403581050224039c064016902d403e00c280aa⟩, ⟨0x10007c839c1c20be05b82a4140093,28,0x15802fc0598193022603bc0888115021a03180b10140029a04e40a7815302a4038005800c201a2041408900e70190042007c00f3⟩, ⟨0x66882800f907502dc14009303e80f806c030,8,0x4c008c044004d00a401ac07380c8⟩, ⟨0x19d00a004001f20ea073838416e0a004982000fa030,34,0x5c013e016202d406300170058008c00d002d004800e4029819d0066041808080e900f201e8035019c01740304082811202d205a807c018500c201ac07380c8⟩, ⟨0x1b5207503901c008603501980c8060,5,0x8b010c02380b88087⟩, ⟨0x6eaf3a010007c83a81ce0b7050024c100030,53,0x97012202400cf8087006000b006e808400c0017c05300e5016e03d80c98071022202800868162028605440a78150019e041c054819b033c0184053818c01e603e00840095016002e806080d100d6041408900e70190034c0b50185026804dc0928173⟩, ⟨0x1babd9167403f01c00ce06302000f9074038016e0a004982000fe030,26,0x5e80dc01d400ac016005a005c0428088005403320304082811202d4061409a0173010e02c00298052023001ac07380c8⟩, ⟨0x6eaf6459d00fc07703801b60ce066031810007c83a01c00b7050024c100030,41,0x3900ce00700590016016c01040758061010004440538115021a0428067810b020e02a40d0805300a4021c08c00ad017402c003581050224039c064016902d4011c0c2813402e605b00b700d7⟩, ⟨0x35359a20fc067023010007e83e41d00e105c0280130093,19,0x4403e80200226020001e002c021803240958110022400540b60027004601ac07380c8⟩, ⟨0x1fa07f03f01f6093,5,0xa5014c035007380c8⟩, ⟨0x44810007d03a817c0bc05c02a4140093,9,0xb701ca03a805d00d10224039c0640157⟩, ⟨0x8c41d40e805e82dc152093,11,0x3c407600d000f003b803581050224039c064014e⟩, ⟨0x33442240d405001f20ea07402fc16e0a9050024c0fa030,12,0xb203c00ce80b900f201a805d006b020a044807380c8⟩, ⟨0x6eaf3a010007c83a81d00b7050024c100030,52,0xaa0144014010b00bc069002080ea034a069c0d30061014e068c01180c603440308068806b020a044807380c802d4011c0c2812e0268052009d814402ae05740b3011b028205500a7011c02c604680b5816c02dc035c08e81a0024a05cc06a80d3⟩, ⟨0x118889043810007e83e41d40e905b82a4140093,13,0xed01720378066812b022002e806080d1020a044807380c8⟩, ⟨0x11887e038010007c83a417c0bc05b82a4140093,12,0x1c203c8091811601d4033406101050224039c0640154⟩, ⟨0x1babcd108c44381f80e004001f20ea07482f816e0a9050024c100030,24,0x2f4031c02a0053022e02a402800e0019e03c406800e803540308068806b020a044807380c8026805cc0a08154⟩, ⟨0x37579d008003e41d40b7050024c100030,44,0x4603180120199006e014c0548033033a041c074806a0356018405381a9013003e40d4009d02c605040ab809f0134046408d011c0236047808e81a001aa0368035811201ce0320069816a030a04d00928173⟩, ⟨0xdd5e9b33a022408003f41f00ea07002f81700a9050024c10007803901980c2030,41,0x64009200d40240033006e015006580a90038043c04a0016016e03d8053004101d406940af01570290036805680ba016005a40b50047026804e00b9809b022004480298052023001ac07380c8⟩, ⟨0x33a01a808c04001fc0e807002f81780b705802a414c0a004c024c040014,15,0x14018800f02aa02d00750105022405a80298052023001ac07380c8⟩, ⟨0x1babce804001fa0ea074038017c0b7050024c0f0030,65,0x820052018c03280100092005804a00bf01ec06b802400210072015001280a10152008c0700178018a05300a881ad00a6014804381180184034405680ba016001ac082816902d404b809a013802e6027c00a808f011a03cc08f0099013605b00b700d70146035405101ac0330036806981850220044807380c8⟩, ⟨0xce8067833011007c03a81c20b7050026412607803080e8060011,17,0x1b006401ec04480c301880308082811201ce03200b6016e01ae028c06980d5⟩, ⟨0x1bd7ce806781f00ea07082f816e0a0049824010007801d00d806001d,31,0xcc03480070050002c01181b0027802200278052022404b009a001502d805b806b80a301a6035400b016902d402b405d00b0005e01ac07380c8⟩, ⟨0x1babce808902000fd075038417c0b7050024c0f0030,49,0x3600ac014c0d88094003200bc00b005e016e03d8016004101d403240d281570288052005680ba016001ac082816902d4011c0c28173013e05ac047808d0132026c0b6016e01ae028c06a80a20358066006d00d30220044807380c8⟩, ⟨0x6688330140054828013809304000f8070030,14,0xc8016007202f8017817a005802b405d00b000d6039c0640169⟩, ⟨0xdd5e7402000fd07503a017c0b7050024c0f0030,66,0x240049006e019400d00a60066039004a0016019403d407b004101d405640a28142019206cc050805400a602a4070004e02f0054409f01b2035e044006100d1015a02e8058006b020a044807380c802d205a80238134027005cc04f808f011a03cc08f0099013605b00b700d70146035405101ac033003680698185⟩, ⟨0x2f810007f83e01d40be05e02dc1520a004982000fa078,32,0xc002400530094034a03d80a8819302f004240828112013e023c079811e00c201ac07380c80126023404c809b02d805b806b80a301aa028806d00d3⟩, ⟨0x8902000fe07e03a817c0bc05c02a4140093,3,0x6900d28166⟩, ⟨0x358c19c0be02f014009d04982000fa065,10,0x36807f010801f806e80dc018201ac07380c8⟩]
def os : List (Nat × Nat) := [(381,0xdebed4b6460e607202dc10007901c00dc060029), (382,0x6eaf3a00b70540280126030), (383,0x1baa10e84001fe0fd07882dc140093), (384,0xdeb6ea82000f805b8280126081), (385,0x1bd705b824c0f206501b80c005200a), (386,0xce8066016e0a8050024c100030), (387,0x2f20b704981e40ca03c01b80c005200a), (388,0x674016e0a8050024c100030), (389,0x33a00b70540280126030), (390,0x1bab08003e41d40b7054824c102036), (391,0x375610007c83d81d00b7053024c102061), (392,0xdd5ec8c2000f907b03a81d00b7054829814009304081fc0e406a), (393,0x6eaf64610007c83d81d40e805b82a414c0a004982040e406a), (394,0xdd584001f20ea074039c1c00b70548280126081), (395,0xdd584001f20ea074038016e0a9050024c102030), (396,0x10007e83e41d40e807382dc152093), (397,0xd4d66882300c804c024c0b001f), (398,0xdd5e7402000f907503a01ce0b7050024c102030), (399,0x1babdbf6d3c4941f80e004001f20ea07402dc1520a004081fc0d4037), (400,0x6eaf3a010007c83a81d00b7050024c102030), (401,0x37579d008003e41d40b7050024c102030), (402,0x37579a208003e01d40e807002dc1520a004982040f0030), (403,0x10007b02f81780b70580298140093), (404,0x1a6c08003f41e20ea074039c1c20bf05b82a4140093), (405,0x37579a208003e01d40e805b82a414009304081fc0f0030), (406,0x8902000ff07e83d81d40b70548298140093), (407,0x1babcd104001f00ea07402dc1520a004982040f0030), (408,0x37579d008003a816e0a004982040f0030), (409,0x6eaf6459d007e038016e0a004982000fe030), (410,0xce804001fc0f9073838017c0b70548280126021), (411,0x33a014008003e41d40e707002dc14009304001fc078030), (412,0x10007c839c1c20be05b82a4140093), (413,0x66882800f907502dc14009303e80f806c030), (414,0x19d00a004001f20ea073838416e0a004982000fa030), (415,0x1b5207503901c008603501980c8060), (416,0x6eaf3a010007c83a81ce0b7050024c100030), (417,0x1babd9167403f01c00ce06302000f9074038016e0a004982000fe030), (418,0x6eaf6459d00fc07703801b60ce066031810007c83a01c00b7050024c100030), (419,0x35359a20fc067023010007e83e41d00e105c0280130093), (420,0x1fa07f03f01f6093), (421,0x44810007d03a817c0bc05c02a4140093), (422,0x8c41d40e805e82dc152093), (423,0x33442240d405001f20ea07402fc16e0a9050024c0fa030), (424,0x6eaf3a010007c83a81d00b7050024c100030), (425,0x118889043810007e83e41d40e905b82a4140093), (426,0x11887e038010007c83a417c0bc05b82a4140093), (427,0x1babcd108c44381f80e004001f20ea07482f816e0a9050024c100030), (428,0x37579d008003e41d40b7050024c100030), (429,0xdd5e9b33a022408003f41f00ea07002f81700a9050024c10007803901980c2030), (430,0x33a01a808c04001fc0e807002f81780b705802a414c0a004c024c040014), (431,0x1babce804001fa0ea074038017c0b7050024c0f0030), (432,0xce8067833011007c03a81c20b7050026412607803080e8060011), (433,0x1bd7ce806781f00ea07082f816e0a0049824010007801d00d806001d), (434,0x1babce808902000fd075038417c0b7050024c0f0030), (435,0x6688330140054828013809304000f8070030), (436,0xdd5e7402000fd07503a017c0b7050024c0f0030), (437,0x2f810007f83e01d40be05e02dc1520a004982000fa078), (438,0x8902000fe07e03a817c0bc05c02a4140093), (439,0x358c19c0be02f014009d04982000fa065)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 381 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2c415a8aba53829a93f49f24f527913c49ca4c826112f897a4a524d125491048724191a882a4001fe0fe07e03e81ee0e886f436f1ad8d546822ff17b0bc85da2e41700b7c45a22a10688204042010ff07503a61d10e7870c3841bf0d2068c33a1830b0815c00a003 else (if page<2 then 0x452224108083e41c1fc8fdc7ed3f29f8cfc47e03ef9f78fb67d83eb9f54fa47cf3e41e84f387903c59e28f0e7823c09dd0ee67703b71d88e7473438b1c54e1e7073819bc4de06ec3729b84da86d03661b2cd8866a3341998cc66483019808bf25df2ea1738b90593 else 0x659b261896c36614b041812c056002f997aabbb5da2e8d740b5657babc55bcad5569ab455a0acf5662aed566aa8552aa8d540a9d5432a154faa6a52d294548ca3c51ca8d544aa09503a815408a014fd27d93e89eb4efa7753ae9c04d0a66d33098b4b8a5c12ce95d)) else (if page<4 then 0x7503a7dd1ae8073eb9f1cf6e777363965cb0e4371cb8e1c68e28713b885c2ce036f537a5baadba6c8b629b0cd846c0b5e9a86d4268cb451a26d12688343da1cd0d686342da14d08680b4019fecfd67bb3d99e4cef67733ad9d2ce5671b3899c0cde66eb36d9b2cc8 else (if page<5 then 0x8c7463631918b8bb45d62e31678b0454a2a10ea873434219d0cd86642a614f09c840419e0cd06182fc17a0bb05c82c413e09d04d82640ee07303881ac0d206702c806402e00afbf7cbbd09e4ef2478cbc61e0cf0277dbbe9df2ef8779bbb9dd8ec77613ae9d5ceab else 0x12df96f4b625ad2b79594ac253327b93b49ca4df26b930497e4bb25b92cc93e49b23e91cc8d246322f916c8b244722290348123fd1dc8e9c73a3971ca8e4c72238f1c08dfc6fa37b1bc8ddc6d23651b18d846a634319f8cf46763371998cc465e32118f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 52, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 372) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg372 : ∀ k : Fin 2, 4727 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 4779 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (372+k.val)-4727) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 374) : 4727 ≤ seedRef (i) ∧ seedRef (i) < 4779 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4727) := by
  have h := origin1Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4727 ≤ i) (hi : i < 4779) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-4727) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4727+(i-4727)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-4727) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg374 : ∀ k : Fin 7, 4779 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 4832 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (374+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 381) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4832, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs372 : i < 372
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs374 : i < 374
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3]
  by_cases h : i<4832
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4832 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4832) hj
    change Sat f (wantedMask (i-4832))
    rw [q]
    exact outGood f good _ hj
