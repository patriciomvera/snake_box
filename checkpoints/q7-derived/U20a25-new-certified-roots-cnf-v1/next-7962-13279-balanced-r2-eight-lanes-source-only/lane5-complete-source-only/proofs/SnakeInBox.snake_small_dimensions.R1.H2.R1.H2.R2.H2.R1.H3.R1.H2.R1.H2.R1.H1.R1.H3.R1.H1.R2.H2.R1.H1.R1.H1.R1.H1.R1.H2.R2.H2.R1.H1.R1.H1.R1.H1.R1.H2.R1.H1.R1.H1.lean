import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x7402a005, 0x1b807c02e007, 0x1b80a404e007, 0x334411804c024c0b003801b8080014008, 0x4a00d00380148098048008, 0x5200d00580278124088008, 0xcd106601700a004980a4014009, 0x112009, 0x19a208c026012606102480dc04000a, 0x34d800b, 0x10481f40e203c01800b404800c, 0x2e808403a00d, 0x65d8120010, 0x1a400540104062011, 0x126013, 0x1bd702d80f807803b019008003a014, 0x6f5c0e803c01c00c8048014, 0x2c806402e015, 0x4a015, 0xea015, 0x4780bc03e010007c034016, 0x1bd702d80f807803b019008003e016, 0x5b80dc04e017, 0x334419806c02fc126018, 0x6688130018, 0x308104042019, 0x3c8164092019, 0x364409303081680b2019, 0x3c81840b2019, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x668813801c, 0x1bab0fc04001f20f6074038016e080030817804001d, 0x30810404201d, 0x1bd704001f40b805b01f00f007601d, 0x3e81840ba01d, 0x19d010e83f81c00be05b828012601e, 0x674013c01e, 0x30810404201f, 0x2080fc06e01f, 0xdeb83800f405b02080f807601f, 0x37560f907b82dc10007d03080f807601f, 0x37560fe035818408201f, 0x3f81840be01f, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x1ba90bc83f00c204101f00e0060020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x608104062021, 0xdd485241f806c0340194088024, 0x194052025, 0x19405a025, 0x1a6e07582e8150028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x1a6c02080e8062029, 0x388104062029, 0x348194092029, 0xd3600e805c02c, 0x1a6c02080fc06e02c, 0x67f015802c, 0x1a6c06082f415c02c, 0x3e81b40ca02d, 0xd36010407a02e, 0xd2067f415c02e, 0x3f81c40de02f, 0x5c010007103701b00d0030, 0x608104072031, 0x34dc0a80388104074031, 0x60810407a031, 0x60810407e031, 0x1a4005401c4082031, 0x608204082031, 0x12505801c006102d81600a0031, 0x162031, 0xec06e033, 0xea033, 0xdb03d81700b7059029812c036, 0x4ce036, 0x104072037, 0xfc076037, 0x3f810407e037, 0x3f81dc0ae037, 0x6df02f00ea07482a412607903a01a80b0037, 0x3f81e40ee037, 0x7b82fc16e037, 0x99816e037, 0x5e01000790328184092038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x1e4082039, 0x2f40fa03f01ec0b403a, 0xd37690417403a, 0xbf02000fe07d03b017807c03b, 0x3f81ec0b603b, 0x3f81f40f603b, 0x17603b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x1f408203d, 0xd91024c0c003f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x5e010007903a01a00b0041, 0x5f010007d03601940b8041, 0x20904001f40e406c03501980b8041, 0x37560fc04001d00d6041, 0xda76c842f007903b01d00e2041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x328134092045, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x364409303c81680b2049, 0xd646a6c19804c, 0x6b1819804c, 0x3081740a204d, 0x3e81840ba04d, 0x6b1819c04e, 0x1a2051, 0x1b2204981680ac054, 0x3e81840ba055, 0xcd106601700a004981e40c2059, 0x1b2059, 0xdeb83a412605a, 0x3e81840ba05b, 0x1ba05d, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x6eaf3440c105e82000d6061, 0x6d4b6460ea03901a80cc064, 0xda76c841c8064, 0xd9e6c941c8064, 0xce065, 0x1b40d2065, 0x3c81c40d2065, 0x1d40d2065, 0x3e81c40da065, 0x1e40ea065, 0x1f40ea065, 0x1ce067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36fdb4f07803a80e006a, 0x1baad9083c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0x6d4c1d406a, 0xea073039012606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x34c0e605702a014e086, 0xd9165d81d6086, 0x126087, 0x3500e805802a414c088, 0x6482a4132089, 0x43a0ea05d02b815808a, 0x4480ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x8a41d80bc05802b414808c, 0x56827412208d, 0x6682b413a08d, 0x2b414a08d, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x12a093, 0x12e093, 0x8941f00e005c0280132093, 0x136093, 0x1f907c83801780b7054028013a093, 0x21c07c83801780b7054028013a093, 0x11883d01780b7054028013a093, 0x6701fa0e105e028013a093, 0xef06781fc0e005f028013e093, 0x10007a02f81780b80580290140093, 0x3f210007e83e41d40bc05b82a0140093, 0x10007c83d81e80f107603a01cc0be05b82c0150093, 0xfd07c83ac150093, 0x23107502f415c093, 0x166093, 0x39416e093, 0x1fa07e03ec174093, 0x1aa093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x49609a, 0x7701c00dd06d035019809c, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x22107202b01500a5, 0x22507202b01500a5, 0x2b41520a5, 0x3b415a0a5, 0x1ea0a5, 0x6a01d00b805802b41520a6, 0x21c07c83d81d00d805c02c01520a6, 0x7382dc1520a7, 0x7382dc15e0a7, 0x3a41ce0a7, 0x3bc1ce0a7, 0x74839c1920a9, 0x7883a41ce0a9, 0xd3602e815c0ac, 0x30417a0ad, 0x7883b419a0ad, 0x4941fa07f03ec1b40ad, 0x7f02000fd07a03c41b80ad, 0x1d60ad, 0x7e83c41da0ad, 0x1fe08003fc1f40f907882f816e0af, 0x6082fc16e0af, 0x7883bc1ce0af, 0x1d60af, 0x7c02000f1076039c1a00b0, 0x7c02000f107703a01a00b0, 0x3e010007883ac1d00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e01fa0f907b03601820b8, 0x7e02000f907b03d01920b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x1d60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x7883a41ce0c9, 0x7883b41a20cd, 0x4420fc07c03d41c80d4, 0x3f010007c83d81d00d8, 0x3f810007e83e81d80dc, 0x9984940e0, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x7c83c41d20e7, 0x3dc1d20e7, 0x1d60e7, 0x36fdb2307c83c41d40e9, 0x7c83dc1ea0e9, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x34d80eb, 0x364a0eb, 0x3f41f20f5, 0x42a119, 0x37ae119, 0x37ae11f, 0x37ae129, 0x410141, 0x432141, 0x37ae141, 0x42a161, 0x37ae161, 0x422171, 0x408179, 0x410179, 0x420179, 0x428179, 0x430179, 0x37ae179, 0x40a17b, 0x41217d, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x44819d, 0x45019d, 0x45a19d, 0x46219d, 0x44819f, 0x45a19f, 0x43a1a7, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4421dd, 0x4481df, 0x45a1df, 0x4381f1, 0x4521f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4601f9, 0x43a1fb, 0x4481fb, 0x4601fb, 0x4421fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x4481ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36f9b23, 0x36a5b3d, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x7f03c81d00d006102080dc06001d, 0x36c0ff07382dc14c093, 0x8742000ff07e83c41d40e807382dc140093, 0x33a00b70540280126030, 0x10007b02f81780b70580298140093, 0x1a6c08003f41e20ea074039c1c20bf05b82a4140093, 0x6688330140054828013809304000f8070030, 0x358c19c0be02f014009d04982000fa065, 0xdeb892810005b01f00c003e01d, 0x6b1b3a02240b003f81c00be05e028013a09304001fc0e2061, 0x66883300a9050024c04201f, 0xd63674033a17e07082f816e0a9053028012608003f81c407c021, 0x34d99d0070824c0fe03f, 0xcd108702800fd07082a414009304000f8070030, 0xa0020008203e01c00c003e01d, 0x37579d005b8280126030, 0x37539a20ce06601fc0fc07002f01520a004982000f806102c00f806001f, 0x67402000b7050024c0f0030, 0x37afb7cd4d66884ce0b805802a41480a004982000f206502c00f8060020, 0x67402000e005b8280126030, 0x67402000be05b8280126030, 0xdd4edf34d810007082fc16e0a9050024c102079, 0x6df35359a208003f41c20bf05b82a414009304001e40c2030]
def ts : List Step := [⟨0x1ba9dbe69b334417808003f41d00e105f82dc1520a004981e406e030,37,0x143032602e0069005902ac056003a016302c002940778192021803dc098006001320248050013a0146039006d006e00ee01d4037810e01e403f40868105023603a406701a2⟩, ⟨0x1ba9dbe6c8b5359a20bc04001fa0e105f82dc1520a004981e406001f,38,0x6901580040054c0ca80180170006c03f8059011201f402f805801f602700d2013000c0026404900a00274028c07200da00dc01dc037810e0236014c04781a30344060c07480ce⟩, ⟨0xdd4edf3645a9acd104001fa0e105f82dc1520a004981e406001f,53,0x46008e029402200a401f80270016812a01ea065c0be016102a8056c0ac80ec01a404000100178033606680a101460170052c0a4814c034a037408600f70260028009d00a301c80368030006e00ee01d4037810e01fa0434082811b01d203380d10183⟩, ⟨0x8841f80f805e02dc148093,10,0x9400e701b8032c06c810c023603a406700da⟩, ⟨0x66883300bf04981e40b2049,3,0x6000d8089⟩, ⟨0x33a010005b8280126030,61,0x2d028401ac0a580b600e0067c0d4005b00fa014807d8132013803d40cb816002a605940d381a6034403c807e8026021a0414076807500ee01b80d081a001320180059819e01980364037810c023603a4067018101ca04d804900f702600280070013a0146060c0c280e20338039006d0190⟩, ⟨0x33a00b7050024c0f0030,68,0x4000900ca0072029c050404c002e004e067401400260112034c02a00f602de05580af015800a605900b38165014a023409580e80240048c092011d021e02c804f80bd0198036406f810c0302039405601360128024807b81300140038009d00a303060614071019c01c803680c800ba00f201e003b01a900de046c07480ce⟩, ⟨0xda766882f00be05b829814009304001e40e2061,20,0x2c803a00a900af011001d002e80cc01b2043008d806000de03a40670099012c024807200da⟩, ⟨0x67401fa0e005b8280126030,63,0x2000200be003404c800c80e8011003340b0816602a80658010018d027a051005c014a029806ac04b00a5024a048406600d902180604072800a01ee04c00c800ba00f201e003b01a9023602cc030006f013206a804900a001c0028c07200da011a02f409b013a03060614071019c00a604ac07480ce⟩, ⟨0x1ba9d63668833017807f03f017c0bc05b82a414c0a004982000f206503080f806e030,22,0xca019302b0053c0a18165017002d40740059015e017804400cc01b2043008d806000de03a40670099⟩, ⟨0xdd4edf358d9a20bc04041f80b7054828012607903080f806e030,41,0x1d0032017805f80af017c03a00b1016402aa05480d6812201f6029403e81ab00b8033006c810c01ee04c005d007900f001d808d806000de03a406700990124028009d00a30306061407200da⟩, ⟨0x6ea76f9ac6cd104041f80e005b82a414009303c818407c030,32,0x2b203340ca001900400068011014e016c00bc0a4014c035c043004900a00274028c0c1818501c8036805d0078023602cc030006f00a604ac07480ce⟩, ⟨0x67402f00e005b8280126030,43,0x940a901220110029402f01ab021803dc09800ba00f2046c03000990124028005180e401b401b401401af0358023405e8136027406a80d480e00306061407280e2033806400c08053025601bc07480ce⟩, ⟨0x33a00e005b8280126030,46,0x4580610168019c0348043029c053405b0148028e05300d8004000aa015803501af0358014c046812b017a01bc08d80e9019c06040c800e5026c02e80d480990354024805000e00274028c0c1818501c4067007200da⟩, ⟨0x3753b4ed916b1b34417807f03f017c0bc05b82a414009304001e40e2030,32,0x32606500a7814302ac056005a80b802ce059402c80e800a602bc036008f00e806ac06600d90218046c07b813000c001bc07480ce0132024807200da⟩, ⟨0x19d005b8280126030,64,0x180080005803701cc00fc0cc004601180194016804700ce01a40cc809800d605080a3014e02a002e005b014b029205200a3814c03640258052811f023c04700d8809900c006a803c0079017406a407b81300124028009b00e0014604e80c1818501ca03880ce019001960390037811b01d2033806d0181⟩, ⟨0x36fa21d0fc04001fa0ea05f02dc126078,15,0x3e408800e8021e02c009600cc01b2037c086011b01d2033806d0164⟩, ⟨0x65d81fa0eb07202a0126078,5,0xb101ae02f005e80df⟩, ⟨0x10007e83d01e20e707002f816e0b00540280126091,25,0xc901d40420061810101e6031c07800d401b8037406580da02b005b40bd816a02e205b007701180218046c07480ce⟩, ⟨0x33a010007e838017c0b70540280126078,65,0x18f004a049800b007b003800480048004002204f800c818c019a02c809e00ae036c00d8049000d014a014000380a0001c013001e00390014028c0c10183030a02340708188036804b00da817502a805ac0b480ee023002f406f80e4021803680c00181009e012001a004a009606cc037811b00a604ac07480ce⟩, ⟨0x6df74d99d008003f01ec0ee07002f81780b70540280126074,39,0x398010008c003e01a000f0065004a02e408d00db029e014003300b7031800f001c80e001960604026804a009601bc029812b02f005f80b4815802d403b8086011b01d2033802781b3⟩, ⟨0x6b235361f00b004001e20ee074038016008003e81840b0020,7,0x20c0400030024e02140858109⟩, ⟨0x1b7dce804001f80f9075038017c0bc05b82a0140093,62,0x5c811a00ca036c03480660130012405301b9015002440a78145011c02ac03980b7026e06300c380e201c206140c181b8011202b8094811401f403e4074010f013605c40ba812c02fc05e00b2016c02d605a407700cc01b2037c08600da009e013401a004a036601bc08d80e9019c06100c300de⟩, ⟨0xdebe9b02000f907a039c17c0ba05b82b015009301900c403a014,21,0x17302c80450074008a01f0004007e803c0072033006c810c00680128025806f023603a4067010f⟩, ⟨0x6df734410007e03e41d40e707002f817a0b7054024c0ea031,31,0x240048808e01c206140c181bb012602680c480b70318062c05380a800a2005005500df01b40134037811901fc045401000eb023603a4067009b⟩, ⟨0xdbee9b33a010007c83d01ce0be05d02dc1580a8050024c06e01d,36,0x138001408a0007000605cc0ab000002c8059c000801301d006ec0a000f800a0063007e803c00720380005000f0184033006c810c030201200d9811b00de03a4067010f⟩, ⟨0xdbee7402000ea073838017c0b70540280126078,49,0xf801d003600b401770228027404c0067004802440a7808e015601cc05b81370318061c07100e1030a060c0de81bc021e026c06600d901be0430026804a036601bc029812b023203f808a802001d606e805801b7023603a40670181⟩, ⟨0x6df73a0100075038017c0b70540280126078,59,0x9801500d302280410045009e00460130012003c0072060805b818c0306029c0540185011a02b0070812f01b602840ba00c102fe05e40b7015d014404b40970130037c008008a80eb01fc04640dd00b0017a030806f80e4021803680c0804d0094012c0d9806f023603a406701b7⟩, ⟨0x4001f20f107703b01cc0be05e02dc1600ae05602a0140093,18,0x9a81910216035005d817101e2057c0b6016b02d203b805e810c023603a406700da⟩, ⟨0x33a0100075838017c0b70540280126078,57,0x25005404440b800d6021402280118024004003ac08c81c000c401140530041007a00e801d8038015002dc0c60184011c02ac0710186030a02c40718183017804ec09d0139027004cc08b0107020402f406f80da03000604027804d0094012c0d9806f023603a406701b7⟩, ⟨0x1babd6366883380fc05e0280126080032818407803801b80c8052008,24,0xa025400180710000009000080200022065004d014f028002dc0c6000f018401bc07480ce0014060c0c28036⟩, ⟨0x3753ac6ce804001f80f107382f81780b7050024c122078032818406e029,51,0x1801a803e00f4021003e80810194032007f80a40212042c07e80fa01f002240c88129021e04c405901c2000e05c40ac017502a805b00b5016b01dc03900860181009e0120026804a0236002803300500078060c0c281b300de03a40670036⟩, ⟨0x375610007e03c41dc0e705b829812606503080ec06201d,24,0x2d005c80c7010b017202280520065004601c403400240134053c05b818c009e0134025004b00de046c07480ce⟩, ⟨0x19d0080038017c0b70540280126078,53,0x17302c80450074010f026202c80e2010601f0008002100eb0232070c0980092001a029401d00a0001c013001e0039014606080c181850152023407080ad031006280df81c1036e02f406600d901c801bc086011b01b406000c081b300a604ac07480ce⟩, ⟨0x1b7dd3603f81d20e0054024c06201f,13,0x640052022805c818c007800e4070004b00de046c07480ce⟩, ⟨0x6df42000fe07e83e41ec0ea07002f016e0a8050024c06201f,30,0x53013400fc0138054008a028a0238055818c030e0388070818500f8060c0e300890220044c089013c01aa037c086011b01d203380c300de⟩, ⟨0x1b7dd3667402000fe07e03e41ec0e005e02e816e0ae054028012601f,42,0x5200c400d2056807a00ae0186045006280cf0040007c00f0065029e003402800b9016e063000701c601fa00f001c80e00304032c08601800302013c026804a009606cc037811b00a604ac07480ce⟩, ⟨0x33a01f90be05802000f9078839c1c00bc05b82a014009303e81d00c205e,20,0x2100214052003200ce00900100171019e05d80c0804f009a00d002501b300de046c07480ce⟩, ⟨0x6a6f3a010007c83d81e20ea07403801780ba05b82b81500a004981f40e805e,44,0x188056806300ff01cc0200060008c010403400198031004003d00448021022804a40e480c2019604300c0804f009a00d00d9811b00de03a406700de011c061c0a2814f025e04dc0c600e201c2061406f80da⟩, ⟨0x69b82f80a804001fc0fa0710328104078031,5,0x6900ca0260024809a⟩, ⟨0x36fb9d008003a81c00b70540280126078,48,0x394029804e81cb0134024404d802c005602a0097814f011c02ac05c80b7026e06300c380e201c206140c181c8038e02c006f80da009a01280d9807700de0414087010d00b4014c095802601da071408d80e9019c06100c300de⟩, ⟨0x8003f41f20f607883a81ce0bc05b82a0140093,3,0x44006a8131⟩, ⟨0x23008003f81fa0f407602f015a093,7,0x45c080017d02f4037407480ce⟩, ⟨0x19d009404782000fe07e83b01780b705682a014009303a81940bc03b01b80a403e00a,22,0xa8017003e0014010000701a2055c0e70097015c04300c080480068012c0d9806f023603a40670036⟩, ⟨0x4001fc0fd07602f01600ad0500274126091,9,0xf4039c03100ae015a0186031406700cb⟩, ⟨0xdd5e7402000fe07e83b01780b705682a01400930328184076037014807c03a00a,25,0x2000000540008011039e00b00a0013f0172063000780c2009000d0025004b036601bc08d80e9019c014001b001f⟩, ⟨0x67402000fe07e83d81e20ea07382f016e0ad054028012609103c01940c203b01b80a403e00a,10,0x5901d1004007400e6810301c8060402781b3⟩, ⟨0x3757b2207f03f01c009303280ec06201f,25,0x86010e015c034002900c60194016009a02a2053c05c80b703180134025004b00de046c029812b01d2033804680bd⟩]
def os : List (Nat × Nat) := [(420,0x1ba9dbe69b334417808003f41d00e105f82dc1520a004981e406e030), (421,0x1ba9dbe6c8b5359a20bc04001fa0e105f82dc1520a004981e406001f), (422,0xdd4edf3645a9acd104001fa0e105f82dc1520a004981e406001f), (423,0x8841f80f805e02dc148093), (424,0x66883300bf04981e40b2049), (425,0x33a010005b8280126030), (426,0x33a00b7050024c0f0030), (427,0xda766882f00be05b829814009304001e40e2061), (428,0x67401fa0e005b8280126030), (429,0x1ba9d63668833017807f03f017c0bc05b82a414c0a004982000f206503080f806e030), (430,0xdd4edf358d9a20bc04041f80b7054828012607903080f806e030), (431,0x6ea76f9ac6cd104041f80e005b82a414009303c818407c030), (432,0x67402f00e005b8280126030), (433,0x33a00e005b8280126030), (434,0x3753b4ed916b1b34417807f03f017c0bc05b82a414009304001e40e2030), (435,0x19d005b8280126030), (436,0x36fa21d0fc04001fa0ea05f02dc126078), (437,0x65d81fa0eb07202a0126078), (438,0x10007e83d01e20e707002f816e0b00540280126091), (439,0x33a010007e838017c0b70540280126078), (440,0x6df74d99d008003f01ec0ee07002f81780b70540280126074), (441,0x6b235361f00b004001e20ee074038016008003e81840b0020), (442,0x1b7dce804001f80f9075038017c0bc05b82a0140093), (443,0xdebe9b02000f907a039c17c0ba05b82b015009301900c403a014), (444,0x6df734410007e03e41d40e707002f817a0b7054024c0ea031), (445,0xdbee9b33a010007c83d01ce0be05d02dc1580a8050024c06e01d), (446,0xdbee7402000ea073838017c0b70540280126078), (447,0x6df73a0100075038017c0b70540280126078), (448,0x4001f20f107703b01cc0be05e02dc1600ae05602a0140093), (449,0x33a0100075838017c0b70540280126078), (450,0x1babd6366883380fc05e0280126080032818407803801b80c8052008), (451,0x3753ac6ce804001f80f107382f81780b7050024c122078032818406e029), (452,0x375610007e03c41dc0e705b829812606503080ec06201d), (453,0x19d0080038017c0b70540280126078), (454,0x1b7dd3603f81d20e0054024c06201f), (455,0x6df42000fe07e83e41ec0ea07002f016e0a8050024c06201f), (456,0x1b7dd3667402000fe07e03e41ec0e005e02e816e0ae054028012601f), (457,0x33a01f90be05802000f9078839c1c00bc05b82a014009303e81d00c205e), (458,0x6a6f3a010007c83d81e20ea07403801780ba05b82b81500a004981f40e805e), (459,0x69b82f80a804001fc0fa0710328104078031), (460,0x36fb9d008003a81c00b70540280126078), (461,0x8003f41f20f607883a81ce0bc05b82a0140093), (462,0x23008003f81fa0f407602f015a093), (463,0x19d009404782000fe07e83b01780b705682a014009303a81940bc03b01b80a403e00a), (464,0x4001fc0fd07602f01600ad0500274126091), (465,0xdd5e7402000fe07e83b01780b705682a01400930328184076037014807c03a00a), (466,0x67402000fe07e83d81e20ea07382f016e0ad054028012609103c01940c203b01b80a403e00a), (467,0x3757b2207f03f01c009303280ec06201f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 420 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x30417ccbd25e72eb9754ba85ce2af9574aac5292901478a3a51c27f93f49f24e526e13509a64d1264130897a4a524c124892248721f10a08304152040fc07b83d51d80e2070a37d1bb8db86b834d1a08c585c026a12508b44141fe0ea07243621710b08560166003 else (if page<2 then 0x42a212508083e41c200cfe87f33f91fbcfdc7dd3ed9f4cfa47cf3e41e84f2e7903b99dc8ee076e3b69d94eb67583aa1d44e9873939a1cb8e5672138b1c54e066ff37e9bb0dce6e53709b44d666a934d9a40d1e68e3461a24d0668233e198cc9e64831c987cc3c615 else 0x5f0aeed6acaf7578ab4d5a0acf5662b2d57eabb5572aa154aaa35502a7550ea86542aa09500a7d53e29ad4d4a6152d2945490a4651fa8f146ca35512a81d40aa014fea7f13f69fa4fb27d13be9c24e026a134298b4b6a59d2ba95349023f91f68c4450225512088e)) else (if page<5 then (if page<4 then 0x74c3a4dd00e767343911c86e3c71cb8a9c50e2770eb859c24e11701b7a5baadc46dd36c1b22d4268ab44da20d0f6873435a18d0b6853425a10d0668234059fecfd67d33e19e2cf067733a59d0ce767333959c0cdb66cb31d98acc26253121874c2b610304180ac03 else 0x85ec2a614f080833c19a0bf05e82ec1720b1053826c13209703b81cc0d6069033816406e00afe97dc3e71e9ef4e7a6bd31e96f4a7a43d1de8cf457a13cc5e4ef247913c61e20f0677f3bf1df6efa77c3bcdddceec7663b2dd8eec275d3ae1d5cead7503a7dd38e9b) else (if page<6 then 0x92048fa47b23c91cc8de469232918c8be45d22d916489644722090348123fb1ca8e4c72238f1c08dfc6f63791bb8d9c6ca3631b08d4c68633f19c8cdc66a3331988c8463e31d18d8c6462e2cf1618b0456e2a91538a945462a114e8a6c50e25b12b87543a61cb0d0 else 0x9d64eae75539c9c94e3a7173869bd4cd266732b9954c9a64531a98b4bde5ed2e896b4ade55d27693949c64df26d935c9824bf25d92dc96649f24d))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 13, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4727 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 397) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg397 : ∀ k : Fin 3, 4779 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 4832 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (397+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 400) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg400 : ∀ k : Fin 5, 4832 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 4891 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (400+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 405) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg405 : ∀ k : Fin 6, 4891 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 4945 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (405+k.val)-4891) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 411) : 4891 ≤ seedRef (i) ∧ seedRef (i) < 4945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4891) := by
  have h := origin4Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4891 ≤ i) (hi : i < 4945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-4891) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4891+(i-4891)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-4891) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg411 : ∀ k : Fin 1, 4945 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 4994 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (411+k.val)-4945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 412) : 4945 ≤ seedRef (i) ∧ seedRef (i) < 4994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4945) := by
  have h := origin5Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4945 ≤ i) (hi : i < 4994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-4945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4945+(i-4945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-4945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg412 : ∀ k : Fin 8, 4994 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 5037 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (412+k.val)-4994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 420) : 4994 ≤ seedRef (i) ∧ seedRef (i) < 5037 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4994) := by
  have h := origin6Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4994 ≤ i) (hi : i < 5037) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-4994) := by
  simpa only [show 4994+(i-4994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-4994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5037, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs405 : i < 405
  · by_cases hs397 : i < 397
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs400 : i < 400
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
  · by_cases hs411 : i < 411
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs412 : i < 412
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<5037
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5037 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5037) hj
    change Sat f (wantedMask (i-5037))
    rw [q]
    exact outGood f good _ hj
