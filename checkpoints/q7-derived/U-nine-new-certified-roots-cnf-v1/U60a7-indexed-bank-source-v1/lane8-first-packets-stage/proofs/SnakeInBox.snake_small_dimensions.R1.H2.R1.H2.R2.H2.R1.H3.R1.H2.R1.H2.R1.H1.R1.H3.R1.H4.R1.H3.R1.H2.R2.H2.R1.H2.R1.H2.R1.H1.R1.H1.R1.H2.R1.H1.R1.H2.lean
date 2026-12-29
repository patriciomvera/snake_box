import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x83408802400a0030010006, 0x85408802400a0030010006, 0x6f5c08802400a0030010006, 0xdeb81540920350120030010006, 0x84408802d0148050010006, 0x6f5f53407e03e01a80d204101f80f006e035014809c018006, 0xb401a006, 0x1a807402a006, 0x2a807402a006, 0x2a80d402a006, 0xa804001a008203801680a403a006, 0x24c06601b00b804e006, 0x26812408a006, 0x2a812408a006, 0x2a813408a006, 0x53019806c030815409a006, 0x10e007, 0x4a40c20500180038018008, 0xdeb813c09a030010007c018008, 0xdeb81c409e030010007c018008, 0xdebec2854026412c09201a2030010007c018008, 0x6f5c0c204f0178080018008, 0x20c070033010006c030816009a0440180080018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0xd4d04a015008701c0098048008, 0x52009, 0x4b00d603c01800b404800c, 0xd0904b815c06e01f00c004c00e, 0xfc03e00f, 0xcf3050018008002080e005a00f, 0xa200f, 0x11e00f, 0x6f5c0b8035016808003a014, 0x13405a01e40ca03c01c00d405a014, 0x2a807302c0154088014, 0x6c282000f9070030417008702000d4030015, 0x12a015, 0x9603800f907883241820ad04c821c05a018, 0xd4d06601b00b8050021c06c018, 0x1b0a11682e01400880438164092018, 0xcf3035c1920b8053023810e018, 0x8b41b00b804c825010e018, 0x3920d806802e01600ad050026410e018, 0x4440e806c03401920b8050026410e018, 0xcc035c1920b8050026410e018, 0x22d07c83a01a00c905c026410e018, 0x8b41aa0c905c026410e018, 0x8b41b00d505c026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0x67983300d805c02d410e018, 0x33cc0f907403941b00d506082e010e018, 0x67983300d806a82e010e018, 0x3601a00b805802801320940470230110018, 0xcf306601700a004b0250110018, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0x6a68130018, 0x3e41e60e806a82e0132018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x30817409a01d, 0x5801c006102b815409e01d, 0xd4d050018008001c00bc04001f, 0xa804001a008203e01c00a4048020, 0x5402000d004101a80b4052020, 0x1bd705682a00d005001c00b4052020, 0x50018004101f00f0070020, 0xd856a6b3cc14808c03e41b20990340140070020, 0xb00380100079030815c09e020, 0x6a680c2021, 0x1b0b09403e01e00e605400e0052024, 0x33cc12805401a0070024, 0x1a9a04c821c05a025, 0x1b80bc052027, 0x35340c105f819c052027, 0x14e027, 0x6798170028, 0xcf3096028008002080dc05a029, 0x4a015006502480e005a029, 0x6a681800a804c821c10007203400e005a029, 0x2580b803c01000710328140060029, 0x960062029, 0x1bd609483e00e20660320104070029, 0x12404a01500a30308144070029, 0xbc02000f207603a01a0082029, 0x1bd60a403981c80580280124088029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0x3c81a4092029, 0x37ac0f007501a4092029, 0x1b0b07801a4092029, 0x1bd607c01a4092029, 0x1bd6d8581a4092029, 0x37ac25810805c01e00e603281840a0029, 0x15005c010007f038819c0a0029, 0x3881a40ca029, 0x3c81a40ca029, 0x372407903901a80d2029, 0x3c81c40d2029, 0x1bd607c01c40d2029, 0x1bd6d8581c40d2029, 0x28c0d2029, 0x1ac707c03c00d2029, 0x1bd607c03c00d2029, 0x1bd6d8583c00d2029, 0x1bd6d8583e00d2029, 0x4ba02c, 0xcf3096028008002080e005e02d, 0x2080f406a02d, 0x6a682800c003e818407002d, 0x67982500a8051019c07002d, 0x1fa0f107403401820b805682800e002d, 0x114834017a0ad050023811002d, 0x4c825812401840a202e, 0xa804c8258124033819802e, 0xa804c825812403c41a202e, 0x2580b803c010007d03881a00a0030, 0x9741f00f107403501a00b805a828013a099047021c0e0034, 0x1a9a09404001e20d906803041700a804c821c0e0034, 0xda03d01780b805a8290128034, 0x6a68168034, 0x4ca034, 0x19406a02f412a035, 0x6a6816c036, 0x5e0100079032816008a038, 0x5e010007903a01a00b0038, 0x679849012805402880ce038, 0x17a03d, 0x17e03f, 0x2480e004001c00c105c0274132040, 0x1a9a11087e038010007c83a81d00d805c0280132040, 0x46022108003e41e40ea07403601820b805a8288140040, 0xe004001f20c105a82b4140040, 0x6a6838010005e02e0140040, 0x36ce1c907c83c81d00d806082e0140040, 0x33cc2300e004001e40ea06082e015a040, 0x1b67cf307002000f206082e015a040, 0x35359e611807002000f207502e015a040, 0x6a68180040, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0xf807802040c2041, 0x1bd607802040c2041, 0xd7a82040c2041, 0x1bd6dc982040c2041, 0x1bd607002040e2041, 0x37ac0f807002040fc041, 0x1b0b07c0380102041, 0x960182041, 0x358c10007883a01920ad04381c00aa045, 0x18a045, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x192049, 0x1ac8068832409c04c, 0x3b01d00cd06483101600a0047023010e04c, 0x358c0e807283241600ad050023810e04c, 0x3a01ca0d006683241880b0056828010e04c, 0x6b1819804c, 0x1840a204d, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x1b0b07802000d6050, 0x1c40c2051, 0x1ac806703300c2051, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3081640ae055, 0x3c81840b2055, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x3c81840b2057, 0xd505401e40c2059, 0x1b2059, 0x3534060, 0x4081e40e2061, 0x6f581e00e607202040e2061, 0x36160e607202040e2061, 0x4081f40f2061, 0x4081fc0f2061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0x21403901a80cc064, 0x1b66d8581a80cc064, 0x1e00e607201c00cc064, 0x1fc0fc07801c00cc064, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0x1b0b07303900cc064, 0x1bd607303900cc064, 0x162064, 0x6cd81c8064, 0xce065, 0x1d40da065, 0xe6065, 0x1b0b07c03980f0065, 0x1ca065, 0x1b0b07803980e0066, 0x1bd607803980e0066, 0x1bd607c03980f0066, 0x6bd41cc066, 0xe6067, 0x4081c40da069, 0x7882040e2069, 0xa84102069, 0x1d2069, 0x20903f01f00e406a, 0x20c03f01f00e406a, 0x37ac06b, 0x1de06f, 0x67984ba1c108003c41d00d0060822010e070, 0xf803fc1e20ec0740340160070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x3e010007883ac1d0070, 0xdeb6cdc1e0070, 0x542070, 0xa801e2071, 0xea073, 0xee073, 0x1bd608083c4182073, 0x1b6708083c8182078, 0x1bd607c03981c8078, 0x1f2079, 0x202081, 0x6a68144086, 0x6a681ca086, 0xf8834019a0c10470230110087, 0x8a41d80d005e02c015a0a40500230110087, 0x264112087, 0x25c11e087, 0x33c11e087, 0x4f826412e087, 0x146087, 0x96045010006082f8170087, 0x7201d00d806b8340192087, 0x8a41a00b00500238118088, 0x67984520d00608238118088, 0x8a41e20cd056828011c088, 0x7201d00d80680324188088, 0x7201d00e506c0334192088, 0x2b413a08d, 0x33415a08d, 0x97417a08d, 0x1a208f, 0x19406a02d0138095, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x679813c09c, 0x5e82d415a09d, 0x4580f207503981c80a2, 0x1ca0a3, 0x124039416a0a5, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7883bc19e0af, 0x1820b1, 0x4ca0b4, 0x7c83d41ca0b5, 0x8083e41e20c1, 0x8083fc1e20c1, 0x1bd6dc984041e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7283341920c5, 0x7283541920c5, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0xdc903e41c00c9, 0x3c41a20cd, 0x3c41a20cf, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x1d60e5, 0x1e60e5, 0x11803f81f80e5, 0xa842020e9, 0x5420f0, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0x42a119, 0x428127, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x37ae12d, 0x40a12f, 0x412135, 0x418141, 0x420141, 0x37ae141, 0x42a149, 0x37ae14d, 0x420155, 0x42a161, 0x37ae161, 0x430171, 0x37ae171, 0x430179, 0x442195, 0x450195, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421b5, 0x4501b5, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x4581f1, 0x4601f1, 0x4581f9, 0x9704b0248, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3725b0b, 0x35340e1, 0x37afac6d4d03e01cc0d606a03241600ad050022010e08103881a405200c, 0x1f00f007301e00e0066, 0x1bd7d4d01600ae0550268090010006, 0xdebea684462210e404041cc0d8064830415008704001e00e206903200c0052018, 0x12e84001e20e806c03241700a004c821c0e0018, 0x11483e41e20e807283501900b5056828011c088, 0x37afa9a07883981920b8056821c100071034809003000c, 0xdebea684b00f107403981b00c905c021c0e0018, 0x37afa9a12c03c41d00e606482e010e08003c01c0060018, 0x1bd6d4d03c00f0051, 0x12c08a42000f907883a01ca0d406402d415a070, 0x6f581fc0fc07301a4092029, 0x37ac10107c03c4182078, 0x1a9a07302e0072018, 0x6a682800c003f810407002d, 0xdebea684b02480400104070029, 0x37ac0e607201e40d2029, 0x6a681cc0e405c02a0082018, 0x1bd7d4d0a804900f006a02a01020410180090010006, 0xdebebd353425808003e41e20e807303941700b705302380e0018]
def ts : List Step := [⟨0x37afac8d4d03a01ca0ad050023c018008,16,0x14a046004f00af013e029c00b80f3020005540ab0049017403b806500d0⟩, ⟨0x37afa9a08003c41d80e8068028011c070,5,0x15101c0030005d015a⟩, ⟨0x6f5f5340c0034810407803801b80d406002d014809c048006,10,0x2801b008c0124003013300e402e80b48138⟩, ⟨0x37afa9a06001a408203801b80d406002d014809c048006,2,0x388171⟩, ⟨0xdebea681f20e605c02a0082018,43,0x5c803f007802e00134040016e021c05b40188055013403b0048004f003203600b78158012a05a805d00d9009604c80b4004c0074001800800ee00de05b00858153021400f401e001a00a005500aa8156⟩, ⟨0x6f5f5340e605c02a0082018,52,0xfc001c01f00780004004800a800c0152029804f011f023c04700b80157021c0264049817302de056006c00d9012a0240076004b02d404c802480ba02b4006801e016800aa01400aa015502ac042c026003a000c0040077016c00de054c085003d⟩, ⟨0x3981600aa04401680a4028006,4,0x276008c002001a⟩, ⟨0x1a9a12c09202000f907883941a80c805c01c00aa015,19,0x1f00a4810602ca0424089003f00fa0020004802502a805540ab010b02a600400770121⟩, ⟨0x1bd6d4d09601f20e505c0204082018,34,0x6d8175000005d8050000d01620278018811d02b204840488092012c025c04a00ec0174056800d005002a805540ab004c0074001800800ee00de054c01e80dc⟩, ⟨0xdeb6a681f20f007502a00d2029,5,0x9e0182017803680ba⟩, ⟨0x1bd6d4d03e41e00ea054020008203801680a404800c,16,0x3c04dc008812f009605e00b2015402aa055805d001a00aa026808500eb⟩, ⟨0x6f582000f907883a01920b805402801320870348184052018,7,0x57c03481040182054c085003d⟩, ⟨0x37ada9a08003e41e20e505c02a00d2018,32,0x18405d4000817601400034058805c00b6018404f017a006202e800d0050007805500aa815601a0013001d0006002003b80378153021400f406e0121⟩, ⟨0xd4d03e41cc0b805401a4082018,27,0x2780b3011d0250049c094817b02b405e40bb8174000c004002600ee007404880b6006f02a6042801e816800a005500aa8156⟩, ⟨0x6a681f20e605c02a0082018,35,0x4403b001d008404dc01f012f00fc0028021804b008805f00bb8049017400680b4005500a005500aa81560134013001d0006002003b80b6006f02a6042801e8174⟩, ⟨0x1bd6d4d03e0102041,4,0x130024805d015a⟩, ⟨0x1bd6d4d03e01e00e6054026410e06402080e005a029,13,0xd200ac0354025805300d805500aa815601340428026017e⟩, ⟨0x1a80cc06402c015408802d0148090028006,5,0xc202ea000400d0006⟩, ⟨0x353425d0cc03e01e20e806a03401700870380154030015,15,0x1e8079003f00fa00dc0040009004a00f00aa015502ac0040078803a⟩, ⟨0x1b0ad4d04001f00f107603a01920b8054028810e0700350190070018,30,0x398130030000040c0809b028c02c40a80102017203800af801a00a000f00aa015502ac042c026003a000c00400378153021400f40ab811c⟩, ⟨0x3a01ca0d506803241700ad050026410e018,7,0x3ec01581190204032806800f1⟩, ⟨0x1a9a12e83e01e20e807283501a00b80380154030015,23,0x3c007e81060212051401f807d03020020004803d007805500aa81560194034000800f101dc00e8087010b⟩, ⟨0x358c0e807283401920ad050021c0aa045,7,0x298052800e013803280680010⟩, ⟨0x6f5b5340f807883941700a80348104070018,39,0x2c041801900a201c00958130026c00040000185030802c40c1811c013c055c030006e00d0036400d0050007805500aa815602160420026003a000c0040077006f02a6042801e817e⟩, ⟨0x35340e605c02a0082018,29,0x14000b0034c09880e701cc03540258053030c05fc0bf017d02e8013007700d002d80268028015402aa055801d016800de054c085003d⟩, ⟨0x6c2c1e00e607202040cc061,2,0x5e80d1⟩, ⟨0x4a01e00e607202a00d206602480e005a029,3,0x310029005c⟩, ⟨0xdebea681f20f0073039015006903300e005a029,13,0x54015c062006400d1018202780c480ba00aa0428099013f⟩, ⟨0x9601f20f107403241820b8050026410e018,9,0x14b00580098082011c00de042c0a9803d⟩, ⟨0x8003e41e20e807303901aa0b804c821c0e0018,6,0x71010702a000ec01900f5⟩, ⟨0x1bd7d4d03e41cc0e405c02a010e018,47,0x5001f00de00100224001007d00fc003400180b103180320072005200b802780c5811303140364025800601060130078801001ea012405d001a007400f00b4005500a005500aa815600de042c0a9810a007a023c0c38132⟩, ⟨0x6f5f534248054028c070029,10,0x22805700d4012405d006f0216054c0850132⟩, ⟨0x3e01cc0e403881a40cc029,3,0x3180320067⟩, ⟨0x3e01e00e607201a40cc029,4,0xca0570062018f⟩, ⟨0x1bd7d856a682000f107403641920c105c02b415009904381c004800c,15,0x8004809b00f60068028015402aa055809900100238055c0588102⟩, ⟨0x1bd7d4d03981c80c905c02a00c8018,58,0x101810138051405180fa01e602a402400ec032203f808680a602ba02c405b0157018c032002480ba02b4006801e010b0220023c0c3813d01e20018008011c0172040c0810162031e06400c6808301b2012c02600ed031c01400378153021400f40b4015402aa0558099003a⟩, ⟨0xdebea681cc0e406482e0150018,33,0xec0322058c06780650324058802a810b011e061c003001001b2063c0c8018d00960130076806f02a6042801d0083031c00f4099016800a005500aa8156⟩, ⟨0x6f5f5340e607202e0150018,22,0x63005200ba02780c9818d0106012c02600ed031c01400378153021400f401d016802a805540ab0132⟩, ⟨0x6f5f53410007c83c81d40e806803241700ad047021c080018,12,0x1180534060002e0174056801d003c02a805540ab008f⟩, ⟨0x6a682000f907503a01b00b804a021c080018,12,0x10e05480a68143005400e001e015402aa0558078803a⟩, ⟨0x37afac6d4d0a804b00e807283381980c9058023810e0710180060028008,21,0x40004201f801f00770026005405400a4009202e801e015402aa05580858006002001bc0a9803d⟩, ⟨0xdebebd35342a012c03e41ca0d606482e010e08103881a4080018,43,0xf802080130144003c05a80b0032e00940cb011b0234065406b00ec009202e80ad0055022004e809e8122024605bc0ac0006002001bc0858153007a00f000d00500068041001d008f02a805540ab00d9⟩, ⟨0x1bd7d4d03e41e00e606482e0150018,60,0xee013408880270110051808d80fc029c05340a501950116023407480c3015a066005700d10052041006080ba011e061c078804f00320340091012302de056006a008301b2012c026003a0264001800800ed031c05a003781940216054c085003d00780068028015402aa05580758126⟩, ⟨0x6f5f615a9a08003e41d00e505c02b410e049020009003000c,24,0x290052803e0025011204240860112000401f40068003016200c400d0050007a00e801e015402aa05580478010⟩, ⟨0xdebea681f20f007302e0150018,32,0x18a045c08b019a00b8017c04f01990216023c0c38083000c004006c804b009803b40c7005000de054c085003d007405a00aa015502ac04c80680194⟩, ⟨0x6f5f5340f907302e0150018,48,0x2980580044811100f00134040017002dc039002e009e0062062c089810e0336023c0c380f1009e00640b7815801a8020c06c804b009800e80990006002003b40c7016800de06500858153021400f401e001a00a005500aa8156⟩, ⟨0x6a682000f207503541920b8056821c080018,10,0x470147029a00d4017810202a805540ab003a⟩, ⟨0x6f5f615ac6d4d03e01cc0d606a03241600ad050022010e071034814005200c,10,0x5580b102b605500aa81560174056809e80b6⟩, ⟨0x1bd7d4d03c01cc0c905c02a00e2018,54,0xa7815e01d805100a28143033a00d4081019e00ce015407880d00244048c014804f0032012805380a400d606700b7815801a8020c00300100328042c00d00d9009601300378153021400e8099003c0220023c0c380ed031c05a001e805002a805540ab00ba⟩, ⟨0xdebea681e00e606482e0150018,51,0x67405880ec02ba006005b815c033e029c05b00a4009401ac05d015a00aa044004781870244048c0ce002902de056006a008301b2012c00300100328042c01e004f00320130076818e00de054c085003d007404c800d005002a805540ab0168⟩, ⟨0x1bd7d4d03c41cc0c905c02b410e071034809003000c,2,0xb080d7⟩, ⟨0x6f5f5340e606482e0150018,40,0x248037c03a01a102a2030008e010e034002e80ad0110011e061c0b7815801a8020c06c804b009800e80990006002003b40c7016800de06500858153021400f401e001a00a005500aa8156⟩, ⟨0x1bd7d856a6854025812403c41a20490180090010006,18,0x3807e007c01e00010012002a003005480a6023e047802480ba000c01bc0a98157⟩, ⟨0x37afa9a07302e0150018,47,0x450092017000e803000d1810e02b80390063805c00ba02780d1019c02de056006800d40328036402580060098004004180ed031c04c805d015a003400e801e016800aa01400aa015502ac01bc0858153021400f40478187⟩, ⟨0x6f5b5340e607202a00d2029,9,0xc900b4016c04f00c101d405ac09000ba⟩, ⟨0x1bd6d4d03e41ca0c105c02a00d2018,8,0x2f6044c0bc005002a805540ab0122⟩, ⟨0x6a681cc0b8054021c0d2018,29,0x6602ce03a008a8182013c0438030006e00d801a00d300d0034a0364028015402aa05580b4010b02a6042801e808f030e03700d200f5⟩, ⟨0xdeb09604202090b803c01cc0e403401840a0029,12,0x1b4018c03c80bc01aa038c06480cb00c4049802a80dc⟩, ⟨0x1a9a07c83981c80b8054021c088018,43,0x22403e814d004800a0000805902b4006801e010b01e2001800801390260044c0d4009f013c0304090013e026204bc096804b02d001300378153007a00e80d381a4021401400aa015502ac02e80478187⟩, ⟨0xd4d03e41cc0e405c02a010e018,47,0x51401a80fa01620298006800c035206a00100011008e027c04f00c1009202e800d003c00aa014008580f1000c0040096812f025404e4098013e0262012c0d3816802a805540ab004c00de054c085003d0074055c09001a4⟩, ⟨0x6f584b021010485c01e00e607201a00c2029,6,0x6580cc01c6034805701a8⟩, ⟨0x67983820d806803041700ad04c823810e018,12,0x20200cc07e802a0060051807c8141029a05300a500f1⟩, ⟨0xd856a6839016007403601a00c9044021c100079,9,0x48016c027407b8049017405680ab80a1⟩, ⟨0x1b0ad4d09742520f106482e010e0790388100060018,43,0xe403f80f4028a050801b007d020a01d407f810c010c022809281ad035800800158011015802ec05700e50174056800d0050007a00f00aa015502ac042c088008f01e200e8003001000de04f0098011c⟩, ⟨0x41208103c81c80d4061,3,0x36805f00bf⟩, ⟨0x6a684901c009a04001700ad05002640f206502000e005a006,13,0x7004401f401f810c01080218045015402aa05580ad008f⟩, ⟨0x1b0ad4d08242f010006482e015a08703c81a80d006502000e005a018,21,0x82016802c805b00b1005a00bc0a3014d036006bc06700ba007a00e801e015402aa05580080135⟩, ⟨0x3615a9a12e84a42000d006482e010e0800280100060018,36,0x7201fc07a0145028400d803e810500ea03fc0860086011406b001000ac002202e80ad001a00a000f401e015402aa05580858110011e03c401d0006002001bc09e0130⟩, ⟨0x1a9a08003981c80c905c02a010e018,59,0x7008780dd009c021407080f601de03e007980fe021a02a405300aa014e007c0d901af01aa03240d8803c0216044004780dc01e204d0096014002ae04700d701ab017404f8098812f025a03a80d501200348012c0d38168009801bc01d018702a600f402a810a00a005500aa8156⟩, ⟨0x6b1b5340f106c03541700a8047021c1000790340194070018,33,0x16014c033407d00810104051405c0035009202e80ad001a00780154028010b01e20018008012e028004c4025815402aa0558026006f02a6042801e803a⟩, ⟨0xbc02000f206803281840aa038,3,0x20805a00b3⟩]
def os : List (Nat × Nat) := [(367,0x37afac8d4d03a01ca0ad050023c018008), (368,0x37afa9a08003c41d80e8068028011c070), (369,0x6f5f5340c0034810407803801b80d406002d014809c048006), (370,0x37afa9a06001a408203801b80d406002d014809c048006), (371,0xdebea681f20e605c02a0082018), (372,0x6f5f5340e605c02a0082018), (373,0x3981600aa04401680a4028006), (374,0x1a9a12c09202000f907883941a80c805c01c00aa015), (375,0x1bd6d4d09601f20e505c0204082018), (376,0xdeb6a681f20f007502a00d2029), (377,0x1bd6d4d03e41e00ea054020008203801680a404800c), (378,0x6f582000f907883a01920b805402801320870348184052018), (379,0x37ada9a08003e41e20e505c02a00d2018), (380,0xd4d03e41cc0b805401a4082018), (381,0x6a681f20e605c02a0082018), (382,0x1bd6d4d03e0102041), (383,0x1bd6d4d03e01e00e6054026410e06402080e005a029), (384,0x1a80cc06402c015408802d0148090028006), (385,0x353425d0cc03e01e20e806a03401700870380154030015), (386,0x1b0ad4d04001f00f107603a01920b8054028810e0700350190070018), (387,0x3a01ca0d506803241700ad050026410e018), (388,0x1a9a12e83e01e20e807283501a00b80380154030015), (389,0x358c0e807283401920ad050021c0aa045), (390,0x6f5b5340f807883941700a80348104070018), (391,0x35340e605c02a0082018), (392,0x6c2c1e00e607202040cc061), (393,0x4a01e00e607202a00d206602480e005a029), (394,0xdebea681f20f0073039015006903300e005a029), (395,0x9601f20f107403241820b8050026410e018), (396,0x8003e41e20e807303901aa0b804c821c0e0018), (397,0x1bd7d4d03e41cc0e405c02a010e018), (398,0x6f5f534248054028c070029), (399,0x3e01cc0e403881a40cc029), (400,0x3e01e00e607201a40cc029), (401,0x1bd7d856a682000f107403641920c105c02b415009904381c004800c), (402,0x1bd7d4d03981c80c905c02a00c8018), (403,0xdebea681cc0e406482e0150018), (404,0x6f5f5340e607202e0150018), (405,0x6f5f53410007c83c81d40e806803241700ad047021c080018), (406,0x6a682000f907503a01b00b804a021c080018), (407,0x37afac6d4d0a804b00e807283381980c9058023810e0710180060028008), (408,0xdebebd35342a012c03e41ca0d606482e010e08103881a4080018), (409,0x1bd7d4d03e41e00e606482e0150018), (410,0x6f5f615a9a08003e41d00e505c02b410e049020009003000c), (411,0xdebea681f20f007302e0150018), (412,0x6f5f5340f907302e0150018), (413,0x6a682000f207503541920b8056821c080018), (414,0x6f5f615ac6d4d03e01cc0d606a03241600ad050022010e071034814005200c), (415,0x1bd7d4d03c01cc0c905c02a00e2018), (416,0xdebea681e00e606482e0150018), (417,0x1bd7d4d03c41cc0c905c02b410e071034809003000c), (418,0x6f5f5340e606482e0150018), (419,0x1bd7d856a6854025812403c41a20490180090010006), (420,0x37afa9a07302e0150018), (421,0x6f5b5340e607202a00d2029), (422,0x1bd6d4d03e41ca0c105c02a00d2018), (423,0x6a681cc0b8054021c0d2018), (424,0xdeb09604202090b803c01cc0e403401840a0029), (425,0x1a9a07c83981c80b8054021c088018), (426,0xd4d03e41cc0e405c02a010e018), (427,0x6f584b021010485c01e00e607201a00c2029), (428,0x67983820d806803041700ad04c823810e018), (429,0xd856a6839016007403601a00c9044021c100079), (430,0x1b0ad4d09742520f106482e010e0790388100060018), (431,0x41208103c81c80d4061), (432,0x6a684901c009a04001700ad05002640f206502000e005a006), (433,0x1b0ad4d08242f010006482e015a08703c81a80d006502000e005a018), (434,0x3615a9a12e84a42000d006482e010e0800280100060018), (435,0x1a9a08003981c80c905c02a010e018), (436,0x6b1b5340f106c03541700a8047021c1000790340194070018), (437,0xbc02000f206803281840aa038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26893107963c81e28ef87583a51d20e747343991cb8e4471e38d1c58e287103871c00de06e63421940c705a42ac14f8a584da244121089c4281fc0d905c02c61440a104f027212e09504a423810c070034019c0cc05b024c0e206a034813809002a00e8030014008 else (if page<2 then 0x4af24e126e90a47a23cd18089d44e219508c843402a010fe87e73f09e34f1878a3c49e10ef47783ba1dccece7663ae1d5ce9e74d3a59d28e927483a29d0ce587253821bf0db46d03559a8cd426903311934c7e61d2fe1768b6e5842b71574a7253329614189e44ee else 0x70c385dc1ce0d703b7e1ac8d5769cb4dda6ad2e6933489a42d1f675b3919aecc26603291946ca262030e1802bf95fb2f41784b865bf2da16a4b335962bfd5d4ae356a2b2158eac45612af5578ab75542a79538a9b545aa1d4eaa6852d295d4169fd4dea6c9326971)) else (if page<4 then 0x8d946c23431688b044fe25f12c88dc4321cb0ac850c2620df050827c11a07b01e800bfc9fd8fcd7e53f25f88fa57d0be69f2af8d7b33c41df8eea76abb51da2ecf764bb01d64ea074fba75d38e94748ba3dd18e83740b9f1cd2e6872fb975cb2e58729b931c6ee33 else (if page<5 then 0xb1ed8f2c4f625b0557f6bdf5deaedd76ab7b5b4ad9d6a2b4f5a6ad2d692b475a2ad0564eae5571ab855baaad53da9c54d6a6752fa7753829974c2a5fd2fa92f495a42d212905480a3f50728113fc9f74f727b53c89e24e026a3325985cad654b29c94d4a6642f1e0 else 0x61bb0d986bc34e18b0c1859c13603f00b7f1bc85e26f0977abbadd6ae93747ba35d0ee55724b91dc82e3f71eb88dc2edf96fbb59da8ed456a1b505a7ed15688b30d982cbf65eb2ed95aca964d))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg346 : ∀ k : Fin 5, 5934 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 5983 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (346+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 351) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg351 : ∀ k : Fin 5, 5983 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 6036 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (351+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 356) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg356 : ∀ k : Fin 1, 6088 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 6147 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (356+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 357) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg357 : ∀ k : Fin 3, 6147 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6198 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (357+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 360) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg360 : ∀ k : Fin 7, 6198 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6255 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (360+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 367) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6255, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs356 : i < 356
  · by_cases hs346 : i < 346
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs351 : i < 351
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
  · by_cases hs357 : i < 357
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs360 : i < 360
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
theorem osLen : os.length = 71 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 7, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<71) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<71) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7]
  by_cases h : i<6255
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6255 < 71 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6255) hj
    change Sat f (wantedMask (i-6255))
    rw [q]
    exact outGood f good _ hj
