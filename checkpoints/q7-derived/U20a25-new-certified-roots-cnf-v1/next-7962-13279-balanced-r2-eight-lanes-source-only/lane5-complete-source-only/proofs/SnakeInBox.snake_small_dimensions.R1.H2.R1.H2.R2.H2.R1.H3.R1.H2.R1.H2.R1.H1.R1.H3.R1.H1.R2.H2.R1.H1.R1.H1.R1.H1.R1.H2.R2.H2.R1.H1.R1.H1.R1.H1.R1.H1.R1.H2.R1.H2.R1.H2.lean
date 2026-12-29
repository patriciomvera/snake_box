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
def ws : List Nat := [0xd6365d82200f107083441200300100074022008, 0xd360460126058010007c032008, 0x112009, 0x8640d803c01800b404800c, 0x16807402200d, 0xcbb6524120010, 0x20808403a011, 0xce80184042011, 0x3881840a2011, 0x4600b0038010006402c014, 0x2000e804101f00f00700320180090040014, 0x74032015, 0x7a015, 0x99c0ee017, 0x6688130018, 0x5000fa06102080f8060019, 0x3c81840b2019, 0x668813801c, 0x69b01fc09804981e40c203f01c00dc04001d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f81840be01f, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0x14003c81d40b204101f00e0060020, 0xa001f40c204101f00e0060020, 0x1ba90bc83f00c204101f00e0060020, 0xcd103e01d409c04c024c0f606102e0164078020, 0xb0038010006102f01700b0020, 0x60810407e021, 0x608204082021, 0x30817c0b2021, 0x19405a025, 0x14a025, 0x1a6c0e004001820be05e0280122028, 0x152029, 0xd3600e805c02c, 0x1a6c02080fc06e02c, 0x3881b40ca02d, 0x15a02d, 0x36f9b21d2005e01820b104001e40ec074032810407002e, 0xd36010407a02e, 0x2080fc06e02f, 0x3f81c40de02f, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5b81dc06e033, 0xd3603a017a0b70548290126036, 0x8742020e605f02dc126036, 0x69b043a0ea05f02dc126036, 0x69b036c0e705f02e0126036, 0x4ce036, 0xdd583f81f808003c81a0070037, 0x104072037, 0xbf02000fe071033817807c037, 0x3f810407e037, 0x6df02f00ea07482a412607903a01a80b0037, 0x3f81e40ee037, 0x4001e80e805e02dc1600a90520280126037, 0x99816e037, 0x5e00fa0790340160082038, 0x5e01000790328160092038, 0x5e01000790328184092038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x6eac1f808003c81d80d0038, 0x1e4082039, 0x2f40fa03e01ec0b403a, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x1f408203d, 0x17a03d, 0x5f810007f03d01d80bc03e, 0x5f810007f03d01d80dc03e, 0xd91024c0c003f, 0x1b605b824c0ee03f, 0x99c0ee03f, 0x34d80e1060827c12603f, 0x17e03f, 0x494040, 0x5e010007903a01a00b0041, 0x4081e40c2041, 0x37520fe07e02040c2041, 0xda76c842f007903b01d00e2041, 0x4081e40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0xd4e69b4190048, 0x6a68190048, 0x364409303c81680b2049, 0x3c81840b2049, 0x3c81a40b2049, 0x2f008003c81d80d0058, 0xcd106601700a004981e40c2059, 0x1b2059, 0x1ec0ba05b, 0x1ba05d, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x1f80f004982040e4061, 0x99c1c2061, 0xda76c841c8064, 0x1b40d2065, 0x3c81c40d2065, 0x3e81c40da065, 0x1e40ea065, 0x36a5b2303c81d40d4066, 0x6d4b6460e607201e40e2069, 0x1d2069, 0x1baad9083c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0x1d606b, 0x34d806b, 0xdbe6c841e0070, 0xdbf6d441e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1ee077, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x1fa07d, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x3100c804c0240112086, 0x6520114086, 0x31c0ce057024011e086, 0xd9165d81d6086, 0x126087, 0x6a01700b00548298148088, 0x3500e805802a414c088, 0x12608b, 0x67817c0a004f826812c08e, 0x8a41dc0be05802bc14c08e, 0x57827c12208f, 0x6082c4152091, 0x7883841a2091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x8941f00e005c0280132093, 0x3300f90708280132093, 0x136093, 0x6701fa0e105e028013a093, 0x2000f907b03d01d40e805e82dc152093, 0x166093, 0x39416e093, 0x1fa07e03ec174093, 0x1aa093, 0x1b6093, 0x1e6093, 0xdd56df74d8093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x8741f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0x7f837c19e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x2b41520a5, 0x17a0a5, 0x6a01d00b805802b41520a6, 0x7382dc1520a7, 0x6082c415e0a9, 0x1a6c06082e81620a9, 0x7883041620a9, 0x74839c1920a9, 0x7883a41ce0a9, 0xd3602e815c0ac, 0x1d60ad, 0x6082fc16e0af, 0x7f83bc1ce0af, 0x1d60af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7f83dc1ce0b7, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x1d60bb, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1fa0c1, 0x7883841a20c9, 0x7c83841b20c9, 0x7701f80e006e83681a80cc, 0x4420fc07c03d41c80d4, 0x4600fc07c03d41c80d4, 0x3f010007c83d81d00d8, 0x9984940e0, 0xda76c841cc0e4, 0xda86c8c1cc0e4, 0x3bc1d20e7, 0x3dc1d20e7, 0x1d60e7, 0x3dc1de0e7, 0x6eab6460ea, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x34d80eb, 0x364a0eb, 0x37ae111, 0x42a119, 0x37ae119, 0x410141, 0x418141, 0x428141, 0x432141, 0x37ae141, 0x42a161, 0x37ae161, 0x422171, 0x430171, 0x408179, 0x410179, 0x41a179, 0x420179, 0x428179, 0x430179, 0x37ae179, 0x40a17b, 0x41217d, 0x40a17f, 0x37ae17f, 0x438189, 0x43818d, 0x45218f, 0x438199, 0x44a199, 0x45a199, 0x43819d, 0x44219d, 0x44819d, 0x45a19f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4381d9, 0x4481dd, 0x4521f1, 0x4601f1, 0x4381f9, 0x4501f9, 0x4421fb, 0x4481ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x358da9b, 0x3591a9d, 0x36fdb53, 0x37adbab, 0x36c0ff07382dc14c093, 0xdeb6ea82000f805b8280126081, 0x33a00b70540280126030, 0x10007e83e41d40e807382dc152093, 0xd4d66882300c804c024c0b001f, 0x10007b02f81780b70580298140093, 0x1a6c08003f41e20ea074039c1c20bf05b82a4140093, 0x10007c839c1c20be05b82a4140093, 0x19d00a004001f20ea073838416e0a004982000fa030, 0x44810007d03a817c0bc05c02a4140093, 0x8c41d40e805e82dc152093, 0x6688330140054828013809304000f8070030, 0x8902000fe07e03a817c0bc05c02a4140093, 0x358c19c0be02f014009d04982000fa065, 0x5f010007d03881940b6041, 0xd63674033a17e07082f816e0a9053028012608003f81c407c021, 0x10007f83f41d40e705b82a4140093, 0x334422408002f81780b8054828012601c, 0x34d99d0070824c0fe03f, 0xcd108702800fd07082a414009304000f8070030, 0xcd105001fa0e707082dc1600ad054828012608001f00e006c030, 0x43a0ff07502dc152093, 0xce06301780b1054828013a093, 0x19d00a003a817c0bd054828012608001f00f0070030, 0x6eaf3a00ea05b8280126030, 0x6eaf649ac7ce804001f40e105d02b81580a004e026012608003e818407e038, 0x6eaf3a00f905b8280126030, 0x3757b24d91eb1c2000fa07703b016e0a9050024c102079, 0xdebe6882000f807002f81780b8054828012608003c818407c030, 0xdd5e7402000e005b8280126030, 0x334414008002f81780b8054828013809304000f8070030, 0xdd5e7402000b7050024c07c030, 0x37579d008003e81dc0e1050024c07e037, 0xd9185e02000eb05b82a412608003e81e40b003f, 0x37579a208003e01d60e105e02dc1520a004980fc06c030]
def ts : List Step := [⟨0x6eaf3a010005b8280126030,53,0x4b00fe015c052811e00d20444036006f02b005400488064017c0368062015900ea00f00ab815602a8054806900dd0272042409b00cd01a0036407900f301e804cc09900f5026802d407b004c0116054404c814f013404bc09800ae0164016c05e80aa⟩, ⟨0x3757b7ed9189282020fd07303900f206a03080f806e030,22,0x14003f004201f4025006e008401f804a008501c6038406e80fe0212043409b00ec026a013002d8095⟩, ⟨0x6eaf6fdb23cd104041f00e607002dc140093035018407c030,30,0x7300b9017004a008b00a8001c003c048815b0022005005800b10146034807f01360098022c05700b2012a019c02d80dd007803a805e80aa⟩, ⟨0x3757b24d91eb1f34410107c03981c00b7050024c0d4030,25,0x7e0096021407180e20128010002c015c007801d007500dd01d804d404300870098022c05700b200b602f40550095⟩, ⟨0x37579d005b8280126030,44,0xde044403a80390078011401e807e0122021407000df01bc0574034009502b401300458151026a0218043813301d804c804c80f601ea03bc041014f021204d804d00b200b6034806e80bd015402b80978130⟩, ⟨0x10007c83d81d40e805e82dc152093,2,0x5600db⟩, ⟨0x1ba908003f01ec0bc05b82a414c0a004982040e4061,9,0x13c01a8032402f007600b6037405e80aa⟩, ⟨0xce8040016e0a004982040f0030,53,0x630126024007c813b01ca01c007480a90258044c08d811c018a033000c80d301a8033805f8065027c01cc0b0009a00b6034806e80bd015404c005b80c60274057c06a80eb010202cc057008c010002c804180b6011003c407a8132026602d00af0139⟩, ⟨0x6ea734410007e03e41ec0ea07402f816e0a9053028012608003080f8070030,25,0x4f002c042c04800fa01fc022400a0015011c035c0a401400256048008f00bb014802b402d80d201ba02f4055015f⟩, ⟨0x37539a20ce06601fc0fc07002f01520a004982000f806102c00f806001f,17,0x72017200940a1001e020003f80478090014600f801e00ea0034016c05e80aa⟩, ⟨0x19d0080038016e0a004981e007c030,66,0xb0011004a051000f00ff0216024c07e00fa01fc00880b1807001d204b008981150236047008c80c50034033000c80d301a8033805f806502c4034806e8130016e01e0063013a02be03540758081016602b804600800164020c05b008802720584039809a01e203d409901330168057801f003c01d4016c05e80aa⟩, ⟨0xce804001c00b7050024c0f0030,49,0x980180027800c0143022e044005080c7024004880908019027802ec00e005a02c800f0075009a014802b402d80d201ba02f405500c60274057c06a80eb010202cc057008c010002c804180b6011003c407a8132026602d00af0139⟩, ⟨0x67402000b7050024c0f0030,51,0x4fc07e009001f003e409d80e500e003a4054812c0226046c08e00c50198006406980ce017e019409f016502c2035409d008c010002c802d80d201ba02f40550130016e022007880c601d6020405980f5010604c809980b402bc02d80570139⟩, ⟨0x67402000fd07002f816e0b0050024c0ec030,48,0x1f0000408380020092003804e006f003402a008d0112002e03b80928123027803040690130018c0234026007c00f00174039809a01e2059802d80da01ba02f4055014701d602040598083016c02b807a8132026602d00af0139⟩, ⟨0x33a010007e838017c0b7050024c07c030,55,0xc801a0020006c03f40808108020c0020003807a00be001404200a10192059c021009302a6025c04e80d2025e04c005b808d009801f003c003c01d40174039809a01e2059802d80da01ba02f4055014701d602040598083016c02b807a8132026602d00af0139⟩, ⟨0x19d008003f41c00be05b8280126030,37,0x1090062024c0b38033008001600b400dd016e04c4026007c00f000f0075005d00e60268078816600b602f4055014701d602040598083016c02b807a8132026602d00af0139⟩, ⟨0x37afb7cd4d66884ce0b805802a41480a004982000f206502c00f8060020,22,0x70009014a0034035000c008201240230020021203f807c80f5010604c8026005b017a02a803e003c⟩, ⟨0xdd4edf35359a207f03801700b0054829014009303e01e40ca06102c00f806001f,27,0x1c4026808e003e009402a00fd01fe04280860108020e040c024801e0084024c0b5004c00f800f0075005d0034016c05e80aa⟩, ⟨0xce804001fa0e005b8280126030,42,0x5280ca00d40038036001002d6030c066001901a6033805f806500b405a40a3809200b6034806e80bd015404c009c80b700f003ac04080b3010602d8057016600e6026807880f5026404cc05a015e⟩, ⟨0x67402000e005f02f016e0b0050024c07c030,41,0x49004601bc00d0112002e03580450125024604f006080d201ba04c005b80c601d604e4026007c00f002040598083016c02b802e8073013403c407a8132026602d00af016600b602f4055016c⟩, ⟨0x33a010007002f816e0b0050024c07c030,52,0x48029402280ca00f201a8027804e008e0058082810b0120004c07d80fa01fc00440a700be0188014c0b680d201ba04c009c80b701d60234026007c00f002040598083016c02b802e8073013403c407a8132026602d00af016600b602f4055016c⟩, ⟨0x19d0080038017c0b7050024c07c030,46,0x7e8102004400d4004000700f601e804800050108054c05080c900c805b804b809d01a403740978130027202dc03c00810166020c05b00ae011a013002e8073013403c407a8132026602d00af016600b602f4055016c⟩, ⟨0x33a010007002f81780b70580280126030,27,0x5c06b01230278030406900dd018c03ac04080b301ea020c09901330168057805b00ae027200700b7803c01d4016c05e80aa⟩, ⟨0xd3667401fc0e005f02dc14009303c818407e01d,16,0x14e049c0888012002e0348046804c004c037400e003c01d4016c05e80aa⟩, ⟨0x19d0080038017c0b70580280126030,53,0x9601940280053809b0184027c09081270230044408700cf026e05300b880cc0022036005f00c402e0034806e8130018c03ac04080b3010602d80570139011a0598039809a01e203d400c801c006000b80b7803c01d4016c05e80aa026404cc05a015e⟩, ⟨0xce804001c00be05b8280126030,46,0x1a8101001000bc03d0106000a021001880a1019205c8017003300b005bc04b809d01ba04bc09801390262013003e0078010202cc04180b6015c00f0075005d00e6026807880f5026404cc05a015e02cc016c05e80aa⟩, ⟨0x67402000e005b8280126030,50,0x8e80e80184010c065006a008e008c061801a0198006406980ce017e0194033005a02e605b002e803c00e603a8058009a01a4037405b80f100f003180758081016603d40418132026602d00af00b6015c04e4046804c02cc016c05e80aa⟩, ⟨0xce802f817a0b7050024c10007902c00f806c030,23,0x114082809000fe03ec07f0038029c0368062005301ba04e405b80f5026404cc05a015e0098016c05e80aa⟩, ⟨0x19d008002f816e0a0049818407c030,41,0x5c020a01e807d8084028403240a680c102ea01bc09181140222043c01d004400ba01dc06900dd026004e4026005b017a02a803e016600f0020405980f5010604c809980b402bc02d80570174⟩, ⟨0x3753ac6cd104402000f1073838417c0bc05b82a414009303f01f0060020,30,0x11000a000805580a20138023c0688129022a046806b00f0024c0490092813c0182025c04e809a01a404bc06300cb0192037405e80aa⟩, ⟨0xdd566882000e105f02dc1520a004982040f2030,34,0xa60118011e030806d00c402ee032406580f7010804e00300062004e018402d80d201ba02f405500b7018c03ac04080b301ea020c0990133016802d8057008d⟩, ⟨0x1baa0f805e02000ee074038416009304001e40ec074,20,0x1c801a8068806d01080124025005f016c020405980f5010604c809980b40098016c05e80aa⟩, ⟨0x37559a2080038417c0bc05b82c01520a004981e407c030,42,0x4800ab0288050807e810b0210041008481790252045408900f001dc02280930124024a04f006080d201ba02dc06300eb0098016c05e80aa00f801e004080b301ea020c0990133016802d80570178⟩, ⟨0x1baa0bc04001d00e105f02f416e0b0054824c100079,29,0x17901e0022805d811e023004a80610141014802b406900dd017a02a806300eb00f801e004080b301ea020c0990133016802d805700c4⟩, ⟨0x19d008002f816e0b0050024c07c030,46,0xa2806b010801a802080cb019405ec082810b012003ec07d00fe029c0368029817a01ba02dc07880eb0098016c03e0078010202cc07a8083026404cc05a00b6015c05e00ba016602bc04e4098003c00ea05d805e80aa⟩, ⟨0x1ba9cd103f81fa0e105f02dc1520a6050024c10007903b80f806e030,15,0x52807f011e012602ec021008a014802b406900dd0098016c05e80aa⟩, ⟨0x19d008003f417c0b7050024c07c030,54,0x1a003200aa00800470146017802ac0a5015501fa043004981080206042402f817d028e02b406900b7018c03ac026007c00f0020407a8083015c05e00ba0166026000f003a817600c8016c0640084019205f006e80bd015404e40598132026602d00af00b6⟩, ⟨0x369d9a20bc04001f80be05e02dc1520a004982000f207101f00dc060011,39,0x2c005000e0054001800a80a60174052008980e702400478091011f017601c001b808a00b8017c05800a3014802b406900dd018c03ac046804c00b602f4055007c00f401e005b00ae⟩, ⟨0xce8040017c0b7050024c07c030,55,0x2f008a008e028801400aa807b00a403f4085809002100410084817f02fc001404200c801420324032017c007801d40bb00ad012e027404d00d201ba04bc05b804c00b602f4055007c00f0020405980f5010604c809980b4016c02b80bc017402cc057809c8130⟩, ⟨0x6df34d99a211207002000be05e02e01520a004982000f206503080f006002d,23,0x40801a8003005e01e800200080108001406481480056030405b0097013a026806e80bd015404bc0160029⟩, ⟨0x67402000be05b8280126030,59,0x424049804801b803b4077007f015e00e006c00da01880604097012d00de048008f8123022200b401d803a00360074022001900ee016402b014900a206000bc00d201ba04c009c80b701e203ac026005b017a02a803e016600f0020405980f5010604c809980b402bc02d80570174⟩, ⟨0xdd4edf34d810007082fc16e0a9050024c102079,18,0x9e80cb0108023c030006200c2016c075808101ea020c05b00ae01a8037405e80aa⟩, ⟨0x6df35359a208003f41c20bf05b82a414009304001e40c2030,36,0xb801e80080084001c04f405280ca00d4011c08280fb0296011003b80d201d6013003e0078010203d404180b6015c0168032805b018603300698132019c037405e80aa⟩]
def os : List (Nat × Nat) := [(346,0x6eaf3a010005b8280126030), (347,0x3757b7ed9189282020fd07303900f206a03080f806e030), (348,0x6eaf6fdb23cd104041f00e607002dc140093035018407c030), (349,0x3757b24d91eb1f34410107c03981c00b7050024c0d4030), (350,0x37579d005b8280126030), (351,0x10007c83d81d40e805e82dc152093), (352,0x1ba908003f01ec0bc05b82a414c0a004982040e4061), (353,0xce8040016e0a004982040f0030), (354,0x6ea734410007e03e41ec0ea07402f816e0a9053028012608003080f8070030), (355,0x37539a20ce06601fc0fc07002f01520a004982000f806102c00f806001f), (356,0x19d0080038016e0a004981e007c030), (357,0xce804001c00b7050024c0f0030), (358,0x67402000b7050024c0f0030), (359,0x67402000fd07002f816e0b0050024c0ec030), (360,0x33a010007e838017c0b7050024c07c030), (361,0x19d008003f41c00be05b8280126030), (362,0x37afb7cd4d66884ce0b805802a41480a004982000f206502c00f8060020), (363,0xdd4edf35359a207f03801700b0054829014009303e01e40ca06102c00f806001f), (364,0xce804001fa0e005b8280126030), (365,0x67402000e005f02f016e0b0050024c07c030), (366,0x33a010007002f816e0b0050024c07c030), (367,0x19d0080038017c0b7050024c07c030), (368,0x33a010007002f81780b70580280126030), (369,0xd3667401fc0e005f02dc14009303c818407e01d), (370,0x19d0080038017c0b70580280126030), (371,0xce804001c00be05b8280126030), (372,0x67402000e005b8280126030), (373,0xce802f817a0b7050024c10007902c00f806c030), (374,0x19d008002f816e0a0049818407c030), (375,0x3753ac6cd104402000f1073838417c0bc05b82a414009303f01f0060020), (376,0xdd566882000e105f02dc1520a004982040f2030), (377,0x1baa0f805e02000ee074038416009304001e40ec074), (378,0x37559a2080038417c0bc05b82c01520a004981e407c030), (379,0x1baa0bc04001d00e105f02f416e0b0054824c100079), (380,0x19d008002f816e0b0050024c07c030), (381,0x1ba9cd103f81fa0e105f02dc1520a6050024c10007903b80f806e030), (382,0x19d008003f417c0b7050024c07c030), (383,0x369d9a20bc04001f80be05e02dc1520a004982000f207101f00dc060011), (384,0xce8040017c0b7050024c07c030), (385,0x6df34d99a211207002000be05e02e01520a004982000f206503080f006002d), (386,0x67402000be05b8280126030), (387,0xdd4edf34d810007082fc16e0a9050024c102079), (388,0x6df35359a208003f41c20bf05b82a414009304001e40c2030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 346 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3749b94dc66e13669b30d946c635619d4ce666332b1920c8c63f31c1854c106032e415a4abe53f29a94c0a4051327f93f49f84f927c13949aa4d126513209844be25e9294934495249123490e4181fc0f7077c37a1b78d4068a32517f8bb45be25d12407f834c183 else (if page<2 then 0x51aa8bd416a05500a7f13f69f44eea7193809a84d0a62d2dc95d4a9a5250b485742a210107c7f43f99fc8fdc7ed3f19f88fc27de3ee9f64fac7cf3e41e84f387973cb1e40f0e7843be1dccee47703b71db4e9673939a9cd0e5c72b3909c80e387163839c0cdfe6ec else 0x6eab6e9b22d846a13451a26d12688343da1cd0d685b429a10d0668234059fecfb674b3959c4ce066fb3799b8cdb66cb321966c6a631b165820bbb5d9ad595eeae156f2b555a6ad0567ab39598acb55faaed55caa8552aa8153aa86542a9f54daa6a52d295548ca3f)) else (if page<4 then 0x895c3aa1d30e887343961530a784e419e0cd06182fc17a0b904f826c13209503c81dc0b200afed7f4beb9f2ef8f7a7bd31e96f487a3bd15e84f31793bc91e30f107833be5df0ef37773bb1d8eeba75cbab9d3ee8073b39a1cb2e58728b8e5c50e2170b380dbd2ddf else (if page<5 then 0x980cbfe5ef2f69784bbe5d12e395bc9da4e526092fc96e4b324f926c90246722f91648964471fe8fb472a3931c88e3c6fe37d1bd8de46ee3691b38d946c63611af8d0c6663311978c7c63631717d8ba45ba2cf1618adc5522a71528a8c54229f14e8a6c51628712d else 0x27033809bfcdee6ef3749b94dc66e13699accd1a68334099eccd266732f996ccae64331a98ccc5a613308))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 55, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4727 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 311) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg311 : ∀ k : Fin 1, 4779 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 4832 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (311+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 312) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg312 : ∀ k : Fin 13, 4832 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 4891 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (312+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 325) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg325 : ∀ k : Fin 10, 4891 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4945 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (325+k.val)-4891) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 335) : 4891 ≤ seedRef (i) ∧ seedRef (i) < 4945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4891) := by
  have h := origin4Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4891 ≤ i) (hi : i < 4945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-4891) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4891+(i-4891)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-4891) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg335 : ∀ k : Fin 11, 4945 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4994 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (335+k.val)-4945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 346) : 4945 ≤ seedRef (i) ∧ seedRef (i) < 4994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4945) := by
  have h := origin5Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4945 ≤ i) (hi : i < 4994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-4945) := by
  simpa only [show 4945+(i-4945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-4945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4994, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs312 : i < 312
  · by_cases hs311 : i < 311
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
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs335 : i < 335
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6]
  by_cases h : i<4994
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4994 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4994) hj
    change Sat f (wantedMask (i-4994))
    rw [q]
    exact outGood f good _ hj
