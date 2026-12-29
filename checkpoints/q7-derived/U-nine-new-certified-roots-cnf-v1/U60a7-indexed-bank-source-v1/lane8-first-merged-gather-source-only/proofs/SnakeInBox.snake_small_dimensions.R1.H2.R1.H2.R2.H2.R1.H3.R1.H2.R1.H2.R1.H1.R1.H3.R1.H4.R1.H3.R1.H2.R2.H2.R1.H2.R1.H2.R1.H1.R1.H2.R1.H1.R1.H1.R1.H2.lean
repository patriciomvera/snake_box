import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x83408802400a0030010006, 0x84408802400a0030010006, 0xcf305840aa05002781100600240100030010006, 0x9401a006, 0xb401a006, 0x11401a006, 0x13401a006, 0x1ac806602b001a006, 0x8440a0030010005401c006, 0x7802000e4071035014009e04d014808001c006, 0x42a04e017007801e006, 0x43204e017007801e006, 0x2a807402a006, 0x1a80a404a006, 0x4900e002000a404a006, 0x2a003480a404a006, 0x4900e006000a404a006, 0x11404a006, 0x2a812408a006, 0x2a813408a006, 0x29006802c0134092006, 0x359014806703300d006702c0140092006, 0x53019806c030815409a006, 0x10e007, 0xe206802c01240880300100038018008, 0x8440a00300100038018008, 0x8540a00300100038018008, 0x8640a00300100038018008, 0x4a40c20500180038018008, 0x8440a002f010007c018008, 0xf004001c40d004f0178080018008, 0x2920e006601840b8058028013c09a0490180080018008, 0x52009, 0x6a682980cc028013c09a047022005401e00c, 0xa603300b8050026812808800c, 0xd63053019806c02e014008800c, 0x13c03e00f, 0x5580ec05802b814803e00f, 0x5801c0080030816003e00f, 0x2f813c08e00f, 0x2f813c09600f, 0x11e00f, 0x2a807302c0154088014, 0x12a015, 0x37adb93d4d03e41c00d806002e016e0a904c80fc07a018, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x361410007c83c81d40e807002e01520a004001a00c2018, 0xd706482e014c0a004c823810e018, 0xcf3035c1920b8053023810e018, 0x33cc25c0cc06501700b404e026410e018, 0xd406601d00d805c02c01520a4050026410e018, 0x8b41aa0c905c026410e018, 0x10007c83a01ca0d505c026410e018, 0x198c07402dc16a0ad054827410e018, 0x1a9a08003e41e40ea06c02e016e0a9051028010e018, 0x67983300d806a82e010e018, 0xcf306601700a004b0250110018, 0xcc03541700a004c8258110018, 0x6a68130018, 0x3a01ca0d806803241700b00548280132018, 0x198c08003e41e40ea07403601ae0b80548280132018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x3534248070030007a01d, 0x5801c0080030816009a01d, 0x30817409a01d, 0x5801c0080030817809a01d, 0x1f80f806701f80d805c01e, 0xcf3028813c01e, 0xd4d050018008001c00bc04001f, 0x17c07e01f, 0x85419c06e030813c09801f, 0x30817c0ae01f, 0x6a682e208f04381a00ce05001c00c0052020, 0x347c2480a003801800b40400104052020, 0x6a682800c004000f0070020, 0x50018008002080f8070020, 0x1a9a108050018008003c81c80d406802c0104070020, 0xb0038010006102c015409a020, 0xb00380100079030815409a020, 0xb0038010006102c015c09e020, 0xb003800fe06102e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x21103901a80c804701c00c0052024, 0x29012803381840b004901c00c0052024, 0x4a00e206701c00dc052024, 0x2e012807802000e206702800e0052024, 0x21107802000e206702800e0052024, 0x1a9a04c821c05a025, 0x14a025, 0x40a06e01f00bc058026, 0x3380bc052027, 0x3380dc052027, 0x1dc0ce027, 0x14e027, 0x6798170028, 0x15005c0100071033814005e029, 0x1bd6d4d02640e2064030816005e029, 0x1a4062029, 0x1bd6dc9ea682800c004000e006e029, 0x5200ce0500278124088029, 0x29007102c0124088029, 0x5200e206102c012408c029, 0x34819c092029, 0x1bd607801a4092029, 0x1bd607c01a4092029, 0x1bd6d8581a4092029, 0x15005c010007f038819c0a0029, 0x3c81a40ce029, 0x1bd607c03c00d2029, 0x1bd6d8583c00d2029, 0x1bd6d8583e00d2029, 0x7482a414e029, 0x11083b01780b005702b414802c, 0x6a6815802c, 0x4ba02c, 0xd0908b01dc0ac054823810e02e, 0x67983e20d0066830415e0ac053023811002e, 0x66417c0af056029811c02e, 0x684815c02e, 0x6a6815c02e, 0x6202f, 0x37ac07103301900b202f, 0x3881bc0ce02f, 0x82031, 0xa800e2031, 0x1bd6078833410e031, 0x6848158031, 0x3c41a2031, 0x1a9a0da03d01820b805902b4148034, 0x6a68168034, 0x6a6816c036, 0x4b221407801e40e206a03401840b0038, 0x1bd610285e01f006803301900b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0b0038, 0xdc9ea682800c005a02000e0038, 0x7003000fa079030814008203d, 0x35340a9053821c08203f, 0x1fc0be03f, 0x4580ff07883a01a00c105c02800e0040, 0x2000e807283041700af05682a410e040, 0x1a9acf306a42000e505c02b4140040, 0x6a68180040, 0x1bd6dc982040c2041, 0x994182041, 0x290058028012408c044, 0x2900710340160092044, 0x29006802c0140092046, 0x53819c06e02f013c094046, 0x33813c092047, 0x1bc0ce047, 0x6a68190048, 0x29006802c015409a049, 0x2a8073030815409a049, 0x1840a2049, 0x1a9acf30380100068030815c0aa049, 0x3081640aa049, 0x3081640ae049, 0x29006803381840ae049, 0xb083c010007103381840b0049, 0x3c81840b2049, 0xd85066017008804381840b2049, 0x35e80d606a01840b2049, 0x52809804b, 0x52809c04b, 0xd6307201ca0c9054821c09c04c, 0x1ac8068832409c04c, 0x37adb93d6303e41e20e806802e015a0a9050021c0e004c, 0x3b01d00cd06483101600a0047023010e04c, 0x1d00e506683241600ad050023810e04c, 0x358c0e807283241600ad050023810e04c, 0x1a9072834019a0ad054828010e04c, 0x3a01ca0d006683241880b0056828010e04c, 0x7301d80dc066832818804c, 0x6b1819804c, 0xd4d05801c0080030816009e04d, 0x6f584b217007c03c0100078038819c0a004d, 0x1840a204d, 0x3081740aa04d, 0x96419a04d, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x7f83c419e0cd064821c0e0051, 0xe6053, 0x1af4d6387201d00e5064821c0ac054, 0x35e80f906c82640ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3c81840b2055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x30817c0b2057, 0x3c81840b2057, 0x3c81dc0ce057, 0x35e9ac706b03500c2059, 0x1b2059, 0x1f40da05d, 0x1be05f, 0x3534060, 0xdeb05c01f00f003881b00d0061, 0x6c281f20d904c82000d0061, 0x1bd6dc983e0102061, 0xd8503e4192061, 0x20503901a80cc064, 0x20d03901a80cc064, 0x10207e03901b40cc064, 0x6f581fc0fc07903a80cc064, 0xdeb6c2c0cc064, 0x162064, 0x1ca065, 0x1bd607c03980f0066, 0xe6067, 0x21003f01f00e406a, 0x37ac06b, 0x2040fa06d, 0x2000f107283401700ad0548298110070, 0xdb36c2c2000f1075034016a0ad0548298132070, 0x37adb0b0648304132070, 0xf804001e20e506802b4152070, 0x7c02000f10728334152070, 0x780380152070, 0x7c02000f107603a01a0070, 0xa801e2071, 0xee073, 0x6d9b616073, 0x1bd6d8583a4152078, 0x1bd607f03f01f0078, 0xde06e4c1f0078, 0x1f2079, 0xdeb6e4c0fc07c, 0x202081, 0x152086, 0x8a41ae0cf0530258110087, 0x1d00d005c02d415e0ad0548280118087, 0x2bc11e087, 0x33c11e087, 0xf8834019a0b0050026412e087, 0x6b826412e087, 0x31c12e087, 0x6a01d00b805782a4148087, 0x3901a807403601920c405c02a4148087, 0x5782a414e087, 0x1f20f106482e0152087, 0x12c02e0152087, 0x12406601b00b8050026412c088, 0xd403a01700b00548298148088, 0xd403e41ca0b805682a414c088, 0x152089, 0x2b413a08d, 0x33413a08d, 0x8741bc0be050027c12c08e, 0x88c1fe0ef050027c12c08e, 0x1a208f, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641ae099, 0x7f82fc16e09f, 0xe004001820be05c02d415a0a0, 0x679b31a0a2, 0x1520a3, 0x13208841e80bc05c02d816a0a4, 0x8b02020fd07403941880a4, 0x7282b41520a5, 0x124039416a0a5, 0x150039416a0a5, 0x7483941920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b41ca0ad, 0x7b82fc16e0b3, 0x4ca0b4, 0x7c83d41ca0b5, 0x7e02000f907b03d01d00b8, 0x3fc1de0bf, 0x26412e09201c00c0, 0x22108083e41ca0c1, 0x8083f41e20c1, 0x37adb6508083e41e40c1, 0x1bd6dc984041f20c1, 0x3900e806c032418c0c4, 0x7283341920c5, 0x7283541920c5, 0x3a41ca0c5, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0xdc903e41c00c9, 0x72819c0cb, 0x3c41a20cd, 0x7e83741aa0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x3dc0fe07803bc1cc0ce, 0x3c41a20cf, 0xcf309701e20d1, 0x3b41d20e5, 0x1d60e5, 0x1e60e5, 0x46010107c83c81e20ea, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x418141, 0x420141, 0x432141, 0x408149, 0x410149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x40a14b, 0x42214b, 0x40814d, 0x41214d, 0x42214d, 0x40a14f, 0x412155, 0x41a155, 0x420155, 0x41a157, 0x418161, 0x420161, 0x42a161, 0x430161, 0x408171, 0x410171, 0x418171, 0x422171, 0x428171, 0x430171, 0x41a179, 0x420179, 0x428179, 0x430179, 0x442195, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421b5, 0x4461c1, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x4581ef, 0x4401f1, 0x4461f1, 0x4581f1, 0x4601f9, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3781af5, 0x36c9b0b, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x35340e1, 0x1bd6d4d03c00f0051, 0x6f581fc0fc07301a4092029, 0x37ac10107c03c4182078, 0x353410007403941700b705802a4080018, 0x1a9a07302e0072018, 0x1bd6d4d03e0102041, 0x1a9a10805e02c008003c81c80d406803381600a0038, 0x6a6833210007282e015a040, 0x1a9a07302e0150018, 0x353412808003a01ca0c105682a40d006701c00b4052024, 0x1b0a0a403301700a6050026411c0870340184092018, 0x35342480a00300158080, 0x1bd7d4d0398170018, 0x1bd6d856a681e00e806803241700a903c81a0070018, 0x6f5b615a9a06883241700a903c81a0070018, 0x1a9a0a482000f206a03401600a0038, 0x6c2b53419806c02e011008704001a0092018, 0x1a9a0730390170018, 0x66302000f107283341920c105c02a4132018, 0xd4d09202000fd07883a01ca0d005c02800e0040, 0xdeb6a681ca0c905c02a4102018, 0xdeb6a681e00e505c02a4102018, 0x37ada9a07283501a00cd05c02a4102018, 0x6f5b617a9a12403e41e20e807283401700a20500264102070]
def ts : List Step := [⟨0xd4d084419805c02c01340920440180090010006,13,0xac0044008c04c80020034054c0a8014c00b0028806b0007⟩, ⟨0xd4d0a8019808103501a40c80550268124052006,20,0x2e054406e80db00aa02840ad0157034a01b8034801000b0063001080a20026029005d00d6⟩, ⟨0x1bd6d4d03e41ca0d005c02a4102018,46,0x7200e600aa0284012015a02aa05480a6014a0140069805d00070148004c05b00cb030a06900d1805803180198020003f0304060c0c201140030039407080a2013e068406b00ee0302040c01b00f7007803d808d81a2⟩, ⟨0x37adb0bd4d03941a20b80548204070018,40,0x2c053406981440068065804a8194012c025c06f80710312019801f8018030c061c0c580e001c203d8051009f0342035808d81330270017c03d00f70078045c08e8139034406080c18184⟩, ⟨0x1bd6d4d03e41ca0b80548204070018,39,0x8005001a60174029005b00bd019606140d4000500f404e00998139010e069c01b00580318008403301820306061001e00180302040c07b80e501c203d8051009f0342035808d81a2⟩, ⟨0x1bd6d4d03941a00cd05c02a4102018,20,0x7605b007e017f034603ac01e003f0304060c0c2010701c0038407b00ee0344060408180f7⟩, ⟨0x1a1208003a01ca0c105c02a4080031,5,0x9400fc021804000f7⟩, ⟨0xdeb03e00c8058026812407003701800a4048006,10,0x31808c00b205940a2814d0292053800a8070⟩, ⟨0x1bd6d4d03941a00b80548204070018,39,0x24c079002e015006b005b01aa034000fc083809f034203b80c08103001e010000c00f700cc06080c601850312036406b008a0320038007081ab012c06480d4811b034403d80c18184⟩, ⟨0xdeb6a681ca0b80548204070018,35,0x2a40d60194016c04740998139035a06ac04501850320003c04b0189032403640d4811b0344027c0d080f601ac06300330182030606100200107003003dc07000e1⟩, ⟨0x6a681e0080038819c0b005002680e006e03001700a4048006,12,0x16009c05b801d0288056802e005e01ac06300108007⟩, ⟨0x6f5b53424807c83c01ca0b805b02a4132080033816009a038,33,0x98001e045408f012202dc022403c80ff001c004402f8060035e01f803400d600cc06080c181840030038408e018d01e80210076018c0302040c07b808a⟩, ⟨0xdeb6a684900f907803941ac0d406703301700b60548264100072034019c09a038,36,0x460048014805c008c01140ad8152028401040b0815e02be009405f800a017803480d8000700b0035803301820306061000c00f701ca061c0c580ec0318063407a008a⟩, ⟨0x6f5b53410007c83c01ca0c905c02a4070018,44,0x2b601500b080cd01a402fc05b00ae036200f801c003600b0010007b8113022806180c3818b027604f00d700ec031801d403300df01e0036806b018a025c04bc01e810f01c0038408e003c007e06080c18184⟩, ⟨0x37ada9a07c83c01ca0c905c02a4070018,31,0xb40450050009e01a80a3805e0022025809481b201be04c408780da00b00358033018203060610020003c003003dc07081ae01d806300c680f4⟩, ⟨0xcc604001f20f207503a01ae0b80548280132018,2,0x1f0110⟩, ⟨0xd7a6b1f5340d606a02000d0049,8,0x146033406501820306061006b018c⟩, ⟨0x4a41e008003881a00ce06102c0140092029,7,0x278061806d02c405340a28144⟩, ⟨0x12807802000e206703081600a004901c00c0052024,4,0x2c2053402e805b⟩, ⟨0x12c86a41ca0d006682b41520a0,3,0x2cc05d80f7⟩, ⟨0x1bd6dc9ea681e00e806002a410006702800e0052018,24,0x8400dc021808a009c013c0cc006a028e0178008809600b00358020001801ee044c08a018203060610076018c⟩, ⟨0x37adb0bd4d03e41e00e505c02a4070018,62,0x90011201100454091818002e805cc08f012202e405bc0b70089013001e407f800e001e017c03001b700fc06d803400aa036800d809401b901be06240c400d6008000f001f8018022604500c3818b01c204ec09e01ae0238063407a008401d806300c0810301ee01bc04f81b300cc06080c18184⟩, ⟨0x2480d403e41ca0e006002e015e0a9,12,0x24a048408e8119020c03fc08081070302040c07b811c⟩, ⟨0x1bd6d4d03e41e00e505c02a4070018,44,0x28401640af806200ce0204034007f037600440b8012602d605a40ce80d8006006e8037809f036602100c680ec01ac06300330040007800fc0c101830308041c00c0181020603dc070813b027806b807a011c⟩, ⟨0xa081c80d406803201600a004901c00c0052024,5,0x9b00b4052c0a38146⟩, ⟨0x1b66d85ea6849010007883a81a00c0054826410007003501a00c805802480e0052024,14,0x4880e800a0066004781bd0106025802c00f7014403580c480f0⟩, ⟨0x35e812907c8364132068033818409202400a0030010006,7,0x3200530013029a00000a20141⟩, ⟨0x1bd6d85ea682000f9072834019a0b805480e0048018,62,0x15007c00fc00700310065029c016402d81bf0058041001d000502d801e407e017f015e03ac04280bb00b00084083801801c002880c480df036a06f803880aa036804f00898114007e035801b011c030e062c04f810201dc060408180f7037806b809d80e101ca062801e004000cc06080c18184⟩, ⟨0x1af4d4d03581a80800340134092006,14,0x26004101920110029005702b4053000a80580318028805500d6⟩, ⟨0x37adb0bd4d04001f20e505c02a4070018,34,0x3c805f015e070009980b6038206d4038818900cc00600c3818b035c03b80c08103013e04080de003601ee06d008e013c0276044c08a003f0304060c0c2003c⟩, ⟨0x1bd6d4d04001f20e505c02a4070018,48,0x8200980068009018c03bc01580dc02b005580ad01590182004c0370069019c032c01801c2015406d001b00580318019801e003f0030044c08a01820306061007281870316038409d813c035c0470051009f020406f007b80d6⟩, ⟨0x1a9a07c8398170018,28,0x33a03600b6818e031204f409f813e0280070c04f81020378035803301820306061001e00f7020e04ec09e01ae033c06640ca8191⟩, ⟨0xd4d03c01d00e606c03541920b803901580a8018,54,0x858137009001ec00f80250014001c08b80fe017802d8080012a018e05dc0b5016b02f805c401c812c006a01600108114003003dc0728187031606b80c8807400cc07100cc80c401d8063006b010c025c04bc01e80e001c2067801e003f0304060c0c20195⟩, ⟨0x1b0bd4d03c01d00e606482e00b2018,45,0x7e0202007c0038031017802d806480ca038a04bc097010c007a033006800d300b00358010803c007e006007b818701c003840d7019e032203b00ca818c00e801980c10183030803c00c500f30312062c0cc81c4⟩, ⟨0xd4d08402c008003c81c80d406803381600a0038,2,0xc98164⟩, ⟨0x1bd6dc9ea684b20f807802000e40710338160070029,18,0x7a80d400e4035c0b001c700ac056c045805803180604072807401880358079818b⟩, ⟨0x6c2f5340f00740398170018,26,0x4f81c60150072007980f001be062406b00660304060c0c2010301ee062c0c500e1035c06780cc8191038803b00ca818c⟩, ⟨0xdeb6c2b5340f007403241700a903c81a0070018,2,0xcd819a⟩, ⟨0x1b0ad4d05801d00e506482e015208002c015c0a0018,15,0x4bc05e803d00a8030802c00d6031800f001f81820306061007000e1⟩, ⟨0x37adb0ad4d03e01e00e807283241700a90338160070018,32,0xf202c802f80b800bc05800ad01cb019c00c808080fa00fc01a001e003f020603dc07000e1035c0310076018c01ac06140e5007400cc06080c18184⟩, ⟨0x6a681e00e80730324170018,52,0x19c00c80678101008c056c03f004102c2007c012800a0170001c05e80b6025e04b8086003d01a6073007180e203940160010803c007e040c00c00f701ca038007081ae033c064403a00660304060c0c201c4033203100760195031803580c281c9⟩, ⟨0x353425907802000f207103501a00b004901c00b8052006,18,0x58028004e006c003005700da02680ad819c011601600c600210108060406200d6⟩, ⟨0x6f5b53425907c03c01cc09904001c40c805802480e0052006,25,0xbf02c20030013814d029c00640360012000806dc0db00a701c4073803400580318008407280740108060406200d6⟩, ⟨0x54008003881a00ce05001c00bc052024,6,0xa1005902be01880338084⟩, ⟨0xd0908b03320f007403981ca0d705c02a412c02e,15,0x49009b807d00f6045c07c00ff020203e803f00f7020e05ac0b8817c⟩, ⟨0x35340f00740398170018,49,0x9100c20414007805f00c005740e8008200c4019c0e880fd019c05c407100a5005c00bc05401cf013e07340e48040007800fc08380180302040c07b80e001c206b80cf019100e801980c10183030807100cc80c401d806540c600d6⟩, ⟨0x1a9a0780398170018,77,0x1110214035404500f20090027002e0134009602ac00900b5017601ac0cb8154029e05080a5804d02c205740af80c0013a02fc09900bd02f605e807c016802d605a407e802f019c032c07880e2014a029005401cf013e04e8096811a00ee0748062008400e803b002c00d60318019801e003f0304060c0c20107022800600c0810301ee03840d7019e033206540c881c4⟩, ⟨0x6a6825208003c81c80d406803381600a0038,6,0xc9816602b6050c0a28144⟩, ⟨0x1a9a06002000f207203501a00ce05802800e0052024,22,0x2380920094024002b8050009e056c0a4016502cc0234032006200c601640ea005801ac06300418096⟩, ⟨0x353421006002000f207203501a00b0038,5,0x51028e016006b0096⟩, ⟨0x37adb0bd4d03e01d00c905482000e006402c00e0052018,39,0x1080218037009e0660047814802cc0234045006400c601640a181d60106004404b00f301d203c006f80760312016006b018c008000f000c00f7022604500c101830308062c0c500e5⟩, ⟨0x10682000f206a03301900b0038,3,0x23806e0163⟩, ⟨0x1bd6d856a684900f807883981ca0d906482a414009904001c00cc038,40,0x24e0660076817e01bc02c409a8176018a03ec05b00ad017a014c02a00c202b205180ec00e20304060c0c2005801ac063007b80e5027604f007000e1023604c00698185019c0438065810d⟩, ⟨0x6a68490140060020007002f,7,0x1040218049009e016006b018c⟩, ⟨0x37ada9a07c03c41ca0c905c02a40f005001c00bc048018,43,0x340208001003c005000380b6033e063c0ed00580042010000c011302280614065810d02b205680a4015c018403580eb80d3007a04c0070003c007e046c0770181020603dc0d700e100cc06080c18184⟩, ⟨0xd4d09202800e806803001700af0548280100038,16,0x84042002180f9009c013c0cc009600b003580c600660304060c0c200f7⟩, ⟨0x37ada9a07c03c41ca0c905c02a40f005001c00c0048018,52,0x158000c01180140174002005b00e7033e063c0ee010100fc076c0a4015302a005700ad00c200b003580108040020e00600898114030c061c0c581850196075c06980ee0302040c07b81ae00cc043401e813001c0038408d803f0304060c0c2003c⟩, ⟨0xdeb6a681f00f107283241700a9034819c070018,51,0x46008b0033026c042408e817e02da059c07900b0016805e00bb017902ea031407d8135025602b405e80b6017c02e40ee807300d2004006b0040003006140eb80d3007a04c0070003c007e046c0770181020603dc0d700e100cc06080c18184⟩, ⟨0x1bd6d4d03e01e20e506482e015207802800e0048018,12,0x31e025004b007e010c020c0ed81dd0306061007b811b⟩, ⟨0xdeb6a681f00f107283241700a903c0140070018,31,0x1e0080817d023c039c075011f0112063c03c800e0022017c03001df031801980c101830308010001e01070030038007080ee0302040c07b8130⟩, ⟨0xdeb6a681f00f107283241700a90338140070018,28,0x11a03440f0016302b2030806b00ce03ae034c0770181020603dc0d70066021c00f409800e001c2046c01f81820306061001e01de⟩]
def os : List (Nat × Nat) := [(421,0xd4d084419805c02c01340920440180090010006), (422,0xd4d0a8019808103501a40c80550268124052006), (423,0x1bd6d4d03e41ca0d005c02a4102018), (424,0x37adb0bd4d03941a20b80548204070018), (425,0x1bd6d4d03e41ca0b80548204070018), (426,0x1bd6d4d03941a00cd05c02a4102018), (427,0x1a1208003a01ca0c105c02a4080031), (428,0xdeb03e00c8058026812407003701800a4048006), (429,0x1bd6d4d03941a00b80548204070018), (430,0xdeb6a681ca0b80548204070018), (431,0x6a681e0080038819c0b005002680e006e03001700a4048006), (432,0x6f5b53424807c83c01ca0b805b02a4132080033816009a038), (433,0xdeb6a684900f907803941ac0d406703301700b60548264100072034019c09a038), (434,0x6f5b53410007c83c01ca0c905c02a4070018), (435,0x37ada9a07c83c01ca0c905c02a4070018), (436,0xcc604001f20f207503a01ae0b80548280132018), (437,0xd7a6b1f5340d606a02000d0049), (438,0x4a41e008003881a00ce06102c0140092029), (439,0x12807802000e206703081600a004901c00c0052024), (440,0x12c86a41ca0d006682b41520a0), (441,0x1bd6dc9ea681e00e806002a410006702800e0052018), (442,0x37adb0bd4d03e41e00e505c02a4070018), (443,0x2480d403e41ca0e006002e015e0a9), (444,0x1bd6d4d03e41e00e505c02a4070018), (445,0xa081c80d406803201600a004901c00c0052024), (446,0x1b66d85ea6849010007883a81a00c0054826410007003501a00c805802480e0052024), (447,0x35e812907c8364132068033818409202400a0030010006), (448,0x1bd6d85ea682000f9072834019a0b805480e0048018), (449,0x1af4d4d03581a80800340134092006), (450,0x37adb0bd4d04001f20e505c02a4070018), (451,0x1bd6d4d04001f20e505c02a4070018), (452,0x1a9a07c8398170018), (453,0xd4d03c01d00e606c03541920b803901580a8018), (454,0x1b0bd4d03c01d00e606482e00b2018), (455,0xd4d08402c008003c81c80d406803381600a0038), (456,0x1bd6dc9ea684b20f807802000e40710338160070029), (457,0x6c2f5340f00740398170018), (458,0xdeb6c2b5340f007403241700a903c81a0070018), (459,0x1b0ad4d05801d00e506482e015208002c015c0a0018), (460,0x37adb0ad4d03e01e00e807283241700a90338160070018), (461,0x6a681e00e80730324170018), (462,0x353425907802000f207103501a00b004901c00b8052006), (463,0x6f5b53425907c03c01cc09904001c40c805802480e0052006), (464,0x54008003881a00ce05001c00bc052024), (465,0xd0908b03320f007403981ca0d705c02a412c02e), (466,0x35340f00740398170018), (467,0x1a9a0780398170018), (468,0x6a6825208003c81c80d406803381600a0038), (469,0x1a9a06002000f207203501a00ce05802800e0052024), (470,0x353421006002000f207203501a00b0038), (471,0x37adb0bd4d03e01d00c905482000e006402c00e0052018), (472,0x10682000f206a03301900b0038), (473,0x1bd6d856a684900f807883981ca0d906482a414009904001c00cc038), (474,0x6a68490140060020007002f), (475,0x37ada9a07c03c41ca0c905c02a40f005001c00bc048018), (476,0xd4d09202800e806803001700af0548280100038), (477,0x37ada9a07c03c41ca0c905c02a40f005001c00c0048018), (478,0xdeb6a681f00f107283241700a9034819c070018), (479,0x1bd6d4d03e01e20e506482e015207802800e0048018), (480,0xdeb6a681f00f107283241700a903c0140070018), (481,0xdeb6a681f00f107283241700a90338140070018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 421 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1e40f0477e3be1d60e907343951c98e3c71637d1bd0dcc6e03531a18d086582d214f891047223310c085c42c1d00e406002e013d09d049823811708b045422010c07003701b60d006702b41500a605182840d405e02e81580a8053028013c09c04d00c8024010007 else (if page<2 then 0x44d226510687a4361f84fba7d73cd1e34f1878a3b61d70e9e74d3a61d14e6272e3949bc0da86c93641a40cc465f3211900c6662830e975cbac5d42e71730b845b72c6962cb145832c09600ad05652b19510a7852228e9464a0c50227e13c09dc4ed27493449883cb else 0x6563291946ca2630310d880c3e61d30e185ec015ff2fe57f0bf65f6af41798bc55e1ae6172eb955c72e31714b865c22df96dab6c5b42d2567ab3859aac4d606b015642aa14f2a4951c281d40a9f34e026d13669a94d425c526e92f469a34919a8cc46222b915689e)) else (if page<5 then (if page<4 then 0x87342da1610ae850c2760f706281fc07a0190017febfe9fd0fd37e53f11f1af4b7a4bd05e60f2f7923bc1dd4ed67593a7dd28e7c73839b1ca8e4a72438f1c52e0470037e1aead6b6b23571a7ad3969c34dda6ad26690b47da30d0d685b4059e4ce46673309980cad else 0xab8d5c2aaf538a9ad4ca9f54eea76d3a69cb4e2a7053629974c2a5fd2fa945497a4ad21e90d483a3fd1ee8df469a26d0728114029ee4f227893b49d9cea66a53519a3ccfa66931898acb725a52a194e4a6a5331e08e246fe3471a18b8454a29514788043fa1db0e9) else (if page<6 then 0xb7ddbe6df16f5b5e5aded6b6b4b59dacad636a0b4459becdd66db3659aecc3660b2fd97acbb65cb2a5936c9964bb2558f2c7763ab1cd8e2c6f626b12d892c4760fb055826c115feafd57e2bef5f4af957c2bdf5eeaf6d7b2bd75ddaedd76ab4f5a6ad2d692b47572 else 0x1994cc9e64732198ecc6e62f2ed974cb3e5632ab946c8663a31a18c9c5be1fb0b3839c13603efe3743b96dcb2e55729b93dc92e47720b8fdc7ae3170c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5934 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5934 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5934 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5934 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5934 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 12, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 396) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg396 : ∀ k : Fin 1, 5934 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 5983 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (396+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 397) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg397 : ∀ k : Fin 1, 6088 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6147 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (397+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 398) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg398 : ∀ k : Fin 2, 6147 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 6198 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (398+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 400) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg400 : ∀ k : Fin 2, 6198 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 6255 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (400+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 402) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg402 : ∀ k : Fin 1, 6255 ≤ seedRef (402+k.val) ∧ seedRef (402+k.val) < 6326 ∧ seedMask (402+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (402+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 402 ≤ i) (hi : i < 403) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg402 ⟨i-402,by omega⟩
  rw [show 402+(i-402)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg403 : ∀ k : Fin 4, 6326 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 6386 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (403+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 407) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg407 : ∀ k : Fin 1, 6386 ≤ seedRef (407+k.val) ∧ seedRef (407+k.val) < 6445 ∧ seedMask (407+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (407+k.val)-6386) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 407 ≤ i) (hi : i < 408) : 6386 ≤ seedRef (i) ∧ seedRef (i) < 6445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-6386) := by
  have h := origin9Pg407 ⟨i-407,by omega⟩
  rw [show 407+(i-407)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6386 ≤ i) (hi : i < 6445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-6386) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6386+(i-6386)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-6386) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg408 : ∀ k : Fin 3, 6445 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6494 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (408+k.val)-6445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 411) : 6445 ≤ seedRef (i) ∧ seedRef (i) < 6494 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6445) := by
  have h := origin10Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6445 ≤ i) (hi : i < 6494) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6445) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6445+(i-6445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg411 : ∀ k : Fin 10, 6494 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 6549 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (411+k.val)-6494) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 421) : 6494 ≤ seedRef (i) ∧ seedRef (i) < 6549 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-6494) := by
  have h := origin11Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6494 ≤ i) (hi : i < 6549) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-6494) := by
  simpa only [show 6494+(i-6494)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-6494) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6549, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs402 : i < 402
  · by_cases hs397 : i < 397
    · by_cases hs396 : i < 396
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
    · by_cases hs398 : i < 398
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs400 : i < 400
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
  · by_cases hs407 : i < 407
    · by_cases hs403 : i < 403
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs408 : i < 408
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs411 : i < 411
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12]
  by_cases h : i<6549
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6549 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6549) hj
    change Sat f (wantedMask (i-6549))
    rw [q]
    exact outGood f good _ hj
