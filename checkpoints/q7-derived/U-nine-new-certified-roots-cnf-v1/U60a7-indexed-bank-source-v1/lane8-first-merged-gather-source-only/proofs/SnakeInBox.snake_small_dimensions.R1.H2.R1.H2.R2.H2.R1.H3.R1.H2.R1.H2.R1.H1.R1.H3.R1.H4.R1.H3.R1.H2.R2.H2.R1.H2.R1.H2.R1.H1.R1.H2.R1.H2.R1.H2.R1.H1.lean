import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1bd6070033819806102c014009a04901800a404001d00a0030010006, 0x82408802400a0030010006, 0x84408802400a0030010006, 0xcf308440a004f02200c004802000c8030010006, 0x2600b004401c00d404802000c8030010006, 0x6b1b3cc21505682340920350120030010006, 0x3a01540a40490120064018006, 0x12c03600f006a03001680a8018006, 0xb401a006, 0x11401a006, 0x41804e017007801e006, 0x1a806402a006, 0x2a806402a006, 0x2a80d402a006, 0x11402a006, 0x22c05601b007802e006, 0x13005c02c010407002d0100074032006, 0x2520440120078032006, 0x6a6816809804381cc0b00380148080032006, 0x19e608c02600b003f01c0080032006, 0x35359e605a02a00e606801c00a4032006, 0xa804001a008203801680a403a006, 0xd4d046013005801c00dc040006, 0x1680a404a006, 0x1a80a404a006, 0x6902480a404a006, 0x3280a404a006, 0x2a003480a404a006, 0x4900e006000a404a006, 0x96025003801680a404c006, 0x1b0ad4d04601b20c904c01e4070006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x28c06602b013808e006, 0x29006802c0134092006, 0x11c01e007, 0x11c02e007, 0x11c04e007, 0x10e007, 0x8440a00300100038018008, 0x4a40c20500180038018008, 0x38010006102c014006002000f805c018008, 0x353422210a83a01b00d006482801100870120060018008, 0x19e6cc604601f20d906480e0028008, 0x20c036014009e041016809003a008, 0x52009, 0x8240fa06101a807402800c, 0xd0904b015806c01800a804800c, 0x8540bc03e010007c02c00e, 0x7c02e00f, 0x26c07301c00dc03e00f, 0x5801c0080030816003e00f, 0x9500ac04e00f, 0x35c0af055029807e00f, 0x2f813c08e00f, 0x11e00f, 0x4600b0038010006402c014, 0x46013006102480e0032014, 0x4c806402e015, 0x12a015, 0x46013005801c0080032016, 0x8c03e41820b902c0080032016, 0x4d80ec03e01c00dc04c016, 0x6a68130018, 0x6798142018, 0x492018, 0x33cc0c0054021c0fa041016808003a019, 0x13405a01d007003501680a403a019, 0xb0038010006102a814003a019, 0x37ac0a302b8124040019, 0xd4d04a015008701b80bc048019, 0x19e608c026010e079030815c052019, 0x9402a00f20710338184052019, 0x21007001f40f20680308124070019, 0x2300980308154070019, 0xbc02000f2068033815c070019, 0xd8567982300f906c8260070019, 0x308164092019, 0x5801c00800308170092019, 0x3081640aa019, 0x3081640ae019, 0x5801c007903881840b8019, 0x9602c007903881840bc019, 0x920132019, 0x6a6803c01c, 0x679813801c, 0x17407a01d, 0x30817409a01d, 0x2bc07e02f815809c01e, 0x17c07e01f, 0xdeb6e4c2e016007001c40d006102c013405a020, 0x50018004101f00f0070020, 0x50018008002080f8070020, 0xd4d04601680980438160070020, 0xb005201c008003781a00c2058028013c092020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x2500a801c00a404c024, 0x1a9a07c82e413207301780b4052024, 0x35340c005402000e406801c00b4052024, 0x67981800a804001c80d406802080e006a024, 0x33cc12805401a0070024, 0x1b80bc052027, 0x1a40ce027, 0x14e027, 0x6798150028, 0xcf3096028008002080dc05a029, 0x4a015006502480e005a029, 0x1a9a08c82a00e406a03400e005a029, 0xdb304a015006a03400e005a029, 0x6a682680b4039810405a029, 0x1a9a12c05001f20b9040010405a029, 0x1bd6d4d02640e2064030816005e029, 0x960062029, 0x10682a00e206102c0124070029, 0x6a684ba0b404001cc082029, 0x1bd60a403981c80580280124088029, 0x34819c092029, 0x3881a4092029, 0x1bd607c01a4092029, 0x1bd6d8581a4092029, 0x1bd607c01c40d2029, 0x1bd6d8581c40d2029, 0x1bd607c03c00d2029, 0x1bd6d8583e00d2029, 0x4a805c02b, 0x11888841d80d005802b41480a0046022010e02c, 0x14602c, 0x6a6815802c, 0x6a684620e6072030416a02c, 0x4ba02c, 0x2080f406a02d, 0x6a682800c003e818407002d, 0x67982500a8051019c07002d, 0x6a682800c005a020007002d, 0x8c42000d006082f815a0a0047022008002d, 0x3881b40ca02d, 0x5e82b415602d, 0x97015a02d, 0xa804c8258124033009c02e, 0x4c825812401840a202e, 0x684815c02e, 0xa804c825812403c41a202e, 0xb802000e206e03601a00a0030, 0x2000fd07c83b01d00e507003601a00b805a82c015a0a4050026410e034, 0xda03d01780b805a8290128034, 0x2480da03941aa0bc05c02d4128034, 0x6a68168034, 0x4ca034, 0x3c81d40ca035, 0x99016a035, 0x6a6816c036, 0x3c81dc0ce037, 0x6a682800c00388184078038, 0x5e0100079032816008a038, 0x6c2b3cc11807c83640a8038, 0x2f007903981a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x19e609403e41720a805102640ce038, 0x679849012805402880ce038, 0xdc9ea682800c005a02000e0038, 0x17a03d, 0x1fc0ee03f, 0x10007c83d01d00d506082f0132040, 0x9241fa0f907883601820b805a8288140040, 0x2000f907403601aa0c105a82b4140040, 0xe004001f20c105a82b4140040, 0x37adb0bcf307002000c105c02b4140040, 0x1fe0f906082dc146040, 0x6a68180040, 0x4081f40c2041, 0x1bd6dc982040c2041, 0x1bd607002040e2041, 0x960182041, 0x29006702c0140092044, 0x29006802c0140092044, 0x28806402a0130090045, 0x358c10007883a01920ad04381c00aa045, 0x18a045, 0x29006802c0140092046, 0x33813c092047, 0x6a68190048, 0x1840a2049, 0x192049, 0x36140d806482c015a0a004381580a804c, 0x2d807c03801b40c804c, 0x358c0e807283241600ad050023810e04c, 0x6b1819804c, 0xd4d05801c0080030816009e04d, 0x1840a204d, 0xa804c8258124033015c04e, 0x6c2819c04e, 0x1b0acf305801b20c904c82000c2050, 0x1c40c2051, 0x9904b0248047821c0c2051, 0xe6053, 0xd7a04001f20f207503a01ca0d806803241700a2044021c0ac054, 0x1af406b03500ac054, 0x2e807c03c01d40c8054, 0x6c281a8054, 0x3e81e40ea055, 0x2ec07e03c01dc0cc056, 0x6c281ac056, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x36159e6047821c0c205f, 0x1fc0de05f, 0x1fc0ee05f, 0x3534060, 0x6c281f20d904c82000d0061, 0x1bd607c02040e2061, 0x1bd6dc982040e2061, 0x1b0a07c8324150061, 0xd8503e4192061, 0x20503901a80cc064, 0x1b9203901a80cc064, 0x1b6604301a80cc064, 0x1bd607303900cc064, 0xdeb6c2c0cc064, 0x162064, 0x3e81e40ea065, 0x1ca065, 0x1bd607c03980f0066, 0x3f81e40ee067, 0x679810c067, 0x1d2069, 0x20c03f01f00e406a, 0x37ac06b, 0x7882040e206d, 0x4ba22308003c41d00d00500238110070, 0x37adb0b0648304132070, 0xdeb6e4c4b00f107403941a00c105e02e0140070, 0x2000f407883b01d00e50680310148070, 0xd8589904b02480f804001f20f20788324160070, 0x2000f907a03c41d80e806c0340170070, 0x1bd6dc987c01f20f107603a01a0070, 0x7c02000f107603a01a0070, 0x542070, 0xa801e2071, 0xea073, 0x6d9b616073, 0x1bd607c03981c8078, 0x1bd6dc9828c0f8079, 0x1f2079, 0xdeb6e4c0fc07c, 0xdeb6e4c1fc07e, 0x202081, 0x6a68144086, 0x6a681ca086, 0x3724086, 0x264112087, 0x324112087, 0x970112087, 0xf883401600ad04f026411c087, 0x3c81e20ea074036019a0c9056826411c087, 0x2bc11e087, 0x4620ff077827c132087, 0x146087, 0x5421c908003c41ca0d0064830415a087, 0x7201d00d80680324188087, 0x36cdb0b0e403c41d40e806c0354192087, 0x8c41a00b00500238118088, 0x150837019a0c4056828011c088, 0x8a41e20cd056828011c088, 0x2b413a08d, 0x6c835418a095, 0x492098, 0x6a68142099, 0x5c82dc16a099, 0x6082e416a099, 0x7c82e416a099, 0x6082e416e099, 0xfc04001f20e80728354170099, 0x7c8304172099, 0x25c1240380172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x679813c09c, 0x6082f415a09d, 0x6082fc15e09f, 0x6a681820a1, 0x3f81f80f207503981c80a2, 0x22107f83981c80a2, 0x679b31a0a2, 0x1ca0a3, 0x13208841e80bc05c02d816a0a4, 0x4001f20ec07403941b00d506682e016a0a4, 0x7282d415a0a5, 0x150039416a0a5, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x11083b01d00e506a831016a0ad, 0x11483e41d80e8072831016a0ad, 0x7883b41ca0ad, 0xf804001e20ee07603a01a00b0, 0x1e20b1, 0x4ca0b4, 0x7c82e416e0b5, 0x7c83041720b5, 0x7c83d41ca0b5, 0x7e02000f907a03a01b00b8, 0x3f00f907983c41b00b8, 0x12e03e41820b9, 0x8083e41e20c1, 0x9703900e806c03401920c4, 0x72835419a0c5, 0x3d41ca0c5, 0x3c41a20c9, 0xdc903e41c00c9, 0x3c41a20cd, 0x3c41a20cf, 0xcf309701e20d1, 0x7c83d41ca0d5, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x1d60e5, 0x1e60e5, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0x40a117, 0x408119, 0x41a119, 0x420119, 0x42a119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x40a12b, 0x42212b, 0x41212d, 0x42212d, 0x412135, 0x420135, 0x428135, 0x40a137, 0x408141, 0x418141, 0x420141, 0x428141, 0x412145, 0x40a147, 0x42a149, 0x41815f, 0x418161, 0x42a161, 0x42216d, 0x418171, 0x430171, 0x412175, 0x40a177, 0x430179, 0x43a1af, 0x4421b5, 0x4401c1, 0x4501c1, 0x4621c1, 0x4441c9, 0x45a1c9, 0x4601cf, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844ba249, 0x4ca249, 0xa804b8258, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x3781af5, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x35340e1, 0x6f581fc0fc06482a00f0061, 0x6f581fc0fc07301a4092029, 0x37ac10107c03c4182078, 0x6a682800c003f810407002d, 0x1bd6d4d03e0102041, 0x1a80cc06402c015408802d0148090028006, 0x6f5b5340e607202a00d2029, 0x6f584b021010485c01e00e607201a00c2029, 0x41208103c81c80d4061, 0x1a9a10805e02c008003c81c80d406803381600a0038, 0x1b0a05401e40c2059, 0x6f5b3cc0f106082e015a0a3043010005a00d, 0x1a9a07302e0150018, 0x6f5b5341ce07583981c80d0066021c10006802c0124060029, 0x353421006002000f207203501a00b0038, 0x10682000f206a03301900b0038, 0x7201f20e806b8340192087, 0x99044210007c83b01d00e506603201700b50568280132087, 0x36140e806c03241600ad050021c0c2051, 0x6f5f5340e6, 0x353410007c83981ca0b805b82b41480a204c8100068019, 0xd4d0398150039, 0x1a9a07c83c01cc0a8, 0x35340f907302a00d0018, 0x6a681cc0e406002a00b0049, 0x1a9a07883981c80a8043812405a019, 0x6f581cc0e405402040e206102c0124070029]
def ts : List Step := [⟨0x353425d07c83981c80a8,41,0x194007c00a40128024004202dc03b01610298037407280fc02a206880378129010801880c300e800e600b80cf019f017402c40d0804e0340063c03581800302060805c80d90282067006a8128⟩, ⟨0x6a681f20e607202d4150087,52,0x32c048009a810c024205ec0b9016e02da020c05400aa00e6047c0588137026c068409f80d6021e05f0083010101a401840b1807400c4068c079017f034804a00cf004e0174062004101a20340063c03581800302060805c80d90282067006a819f⟩, ⟨0x35340f90730390150087,46,0x8580bf016c008c03b016102a2019c00c0095034a020806901010344009c0cf8183023e068403080d100c0058c03a00ba034603c80bf81a402500678031004e0340063c03581800302060805c80d90282067006a8188⟩, ⟨0x1a9a07c83981c80a8,61,0x3f013201680560025004c016406680fa004402dc069805f02c205a40b0015a012205440a6808a00da011804080dd01ca03f007f01a600c205980b18162034601d0079017f034802c40d0804e034002e805c80d9031e050403100d503100618074019c00e604a00358180030206080cf00f8⟩, ⟨0x6f5b5340f906482e41500a204c81a40c8038,18,0xae815001480288057807c01be04f006d00d5031001ac0c001810304044c0568116⟩, ⟨0x37adac6d4d09201f20f107603a01720a8050026410e08103801980c8049,36,0x21405e000280f102080564048008f00e0019006e00af01f603540740128005c04bc07f81290260025408980ad003804580358180030206080040084022e062001380f2⟩, ⟨0x1a9a07c8398150018,38,0x6d815b00ea01c40d4818300f001e803b80b9035004b4056812901080458089811703400654020804000840620074019c025001ac0c0018103040678071012301fa05080d3819f⟩, ⟨0xdeb6e4f5342580a0010407002d,5,0xf9010c063005880d5⟩, ⟨0x37ada9a07c83c41ca0c905401a4070019,51,0x3240848051019e017802580aa01d6047c05681ab033205bc0b8817802ee05740a600f002a0054409680630252021000d817f01e401a40a3807c01be04ec09e00da00c403540c401860308061c094006b030006040c100e20286050801380fd⟩, ⟨0x353410007c83b01d00e506a83201700b50568290132019,9,0x19a024a05e40bf011b022a015008800fd⟩, ⟨0x3615a9a12c04001f20f107283541a00b805a829813007002c01400820380180090032008,42,0x1b005c0184022c052815e000600a004b00940298052c002016b02d804380268139016c05cc0ba00ef01da03c40c001810304018806a81420010021001380fd025a04a40bf80b10280049c079010f⟩, ⟨0x6c2b53410007c83d01e20e806883001700b505202600a804902080e006002400c8030010006,27,0x24c0b600a502f2017001e0134002600e804e815d02960010001801f018602fc09f013d030006040c100620174013806a8183⟩, ⟨0xd856a682000f907883941900b805a82a00e005402080e0048019,33,0x15000c6052c035004d035c03bc0d781ad00e600b80358180030206080a100ba009c02e406a80080108009c07e812d025205fc05881280280032c09380f2⟩, ⟨0xd856a682000f907883941900b505401f00e607002080e0048019,42,0x5e8058005a004000500550066011c0ad002802ca05400a501490296005804c8131022606c00310073005c01ac0c001810304038805d004e01aa001806380f401720020042017f01e404a001380fd⟩, ⟨0x6f5b5340f907883941500810348104070019,45,0x7017a00d400e801f005005940aa015002ac00080ac0085001601c004a81b101b802b805780fb00c403a0039802e01c402e806a807700f40064004008402fe03c803c00b9035801ac0c00181030404a001380fd⟩, ⟨0x1a80cc06402c015409202d0148090032006,3,0x638010000c⟩, ⟨0xdeb04041f20f107301a4092029,3,0x6280a30145⟩, ⟨0xd856a682000f907883941900b505402000e005402080e0048019,22,0xa5001602b802640388131022606c0031006b030006040c1002701fa013805c80d5010805fc0790128⟩, ⟨0x6f5b53410007c83c41ca0a80348104070019,28,0x1b6056c03a8088036a06c8058807a036602100bf80f200f004a002700d5003201dc05c81ac004e03f4071006b030006040c100e8⟩, ⟨0x15004001f20ec07403941aa0c105a82b414005802000e004802000c8030010006,14,0x498004021c02d8095816c02da029c0548127015404a80990140⟩, ⟨0x6f5b58da9a08003e41e80f107603a01aa0b805402640e00580248100028006,26,0xbf00ac04f809e811d01de029c08d8062031001cc017006b030006040c100ba01aa04a4004008402fe03c809400ad⟩, ⟨0x6a6816809804381a80cc06402c00e0052019,7,0x36c0a4801200bc018806a8027⟩, ⟨0x1a9a07c8398150069,45,0x1b8022c06e40058095036e047c05681b60368050006581b3025a0020094808402fe03c80c1804e00f0006403d0077017206b003100d501d00670094002e00d606000c08182033c03880a1019f004e03f40d381aa⟩, ⟨0x1a9a06002a010007203400e005a006,6,0x32801700d606000c08182⟩, ⟨0x1bd6d4d03e41e20e506482d415002c,38,0x8e0105021a04b80400176031205ec0bd0179012404d004c0113024c04cc0c001810304035407c012f0284040007e813b028e04f00c4012d010405f8088011a021e05f00420128⟩, ⟨0x37ada9a07c83c41ca0c905401a0082038,21,0x66003002540de01bb015e02c4074012800d606000c08182004e03f409e018801ea036806a8186⟩, ⟨0x37adb93d4d04a40e2068032016009002d012006401e006,17,0xb4008a004402a803400b601880c4015f029c05900a8816702a4031406c00d5⟩, ⟨0xd7a04001f20e807283401920b804381840b2019,8,0x190014402800cf028605100918100⟩, ⟨0x1bd6dc9ea682520a803881a00c805802400b4032006,13,0x29037c031406a8073025000b8004001700d606000c08182⟩, ⟨0x1bd6d4d04a41f20f1072830416a0a8034012005a019,22,0x94812a02fe03b007901c0037e04c806a8184030e04a00710142004e03f409d8147027802e40c4011f⟩, ⟨0x37ada9a0e484a41f20f10728304150071034012005a019,18,0x9b0129037e041c0e000f301aa06100c380e20284009c07e813b028e04f005c8188⟩, ⟨0x6f5b5340f9078839415006802400e005a019,44,0x21e03b807581c202ea05c008400b6000200b00058095026007040a7006e002e002003780e8025000b8035812f028805080910123030006040c1002701fa04ec07a80da01aa06180a3813c031002b40de80b9⟩, ⟨0x37ada9a07c83c41ca0a80340120070019,31,0x4d00bd813a02de04e008d00ab020e043c09b017f02f8020804201c3023e02b40de8147027604f006d00b9030006040c100d5031004a007e8142⟩, ⟨0x6f5b5340f9078839415006802080e005a019,44,0x362005007380b001f606140218015031806ac05881880176005c0a7815d02a001540190039001c02cc0b0804e0298054403100290010009c07e8073025001bc0c300e8005c01ac0c00181030402e80e200d5⟩, ⟨0x6f5b534249106058025812a07882a013207103201600a0047016807801e006,21,0x6101d200dc018008c001401fc0be807201e6018806a818800e604a0004001700d606000c08182⟩, ⟨0x4001f20ec07403941880c105a82b4140040,3,0x5b8055012c⟩, ⟨0x37ada9a07c83c41ca0a803400e005a019,57,0xca005e011004a81c7025a04a40bf80f2038c04dc05681c500aa00c802a0110007200e80070020016c02cc05b816402c205300b4015702aa054c014814f02a205380a6800800de01880c300e800e604a0017006b030006040c100f801c4050801380fd017401380e200d5⟩, ⟨0x37ada9a12c05802800710248104070019,14,0x2a805a00ae018402e804f013602c00588062031002e802700d5⟩, ⟨0x6a684c810007c83981ca0b50568264080019,12,0x24805b40ce8126015404a804c01330246044008b00ad⟩, ⟨0xd4d03e41cc0a8,56,0x64002801480b8001202dc01c80b202c2053006d8151029a019c00c000b002802540e50137015a07240b1815c00e401d0079017e021e05fc0be00820108072002700ba038806e80d5002701fa03880d3819f00c40354074019c00e604a0017006b030006040c1019e⟩, ⟨0x1a9a0730390150018,37,0xde0134025c04c80950228044805081970140064404f016a02a005480a7006f0108045c0ca8040008406200c300e8033c063c0358180030206080c980f6039605040ce00d5⟩, ⟨0x6a684b020c0b001e40ee07503901c40d4019,7,0x39c06a00d000a6014806a8188⟩, ⟨0x1bd6d4d02180f2075,11,0x38407b80dd01ca03f007f0180030206080c300e8⟩, ⟨0x6c2b53421010605e02c00c905802b413208704001e40d40680338160070019,15,0x2f0066011901ce033806080e40098064806a80a00142047c0cb809e⟩, ⟨0x6a681cc0e406482a013202d,54,0x1880a601a800ec01a00e700020044070809c01bc073c0310188005c04bc0c8016702a004a40bf80f2039a02840b20151029e07300940008002e009c0e700a0032202780a70193028203540b5015200de06180c780e8033c03d80e5819c00d606000c08182⟩, ⟨0x35340e6072032415002d,57,0xc1017800a80078048003c005801e804b03a0002001381ce025205fc07901cd023e02840cb80a0032204bc04f019002d4059c0b2014c0290053c0a8015202a205380a6806f00c406200c300e800e604a0017019e031e01ac0c001810304064c07b01cb0282067006a81cc⟩, ⟨0x3534128073039015002c,22,0x6f001a0092019c06a819e031e01ac0c00181030403d80e5819c039803c80bf80840250009c07e0081⟩, ⟨0x1a9a073039015002c,29,0x1cd0142028004f016a02c8053c0a9015103a4035c079017f010803a0094019e031e01ac0c001810304064c07b01cb0282067006a81cc⟩, ⟨0xd4d03981c80a8,34,0xe7009f0344039c04f0190009405a80b380b9029e05400a9014e03a201bc0e981cc032603d80c7814101aa06200c300e8033804a00358180030206080cf01cb⟩, ⟨0x6f5b5340f807883b01d00d005c82c015a0a004c822010e08103800b4052027,15,0x47804481020208023c0340099022805e005680f1031a03ec0c08182⟩, ⟨0x35342580a0030017209904000e005a029,8,0x13204440360088015a06000c08182⟩, ⟨0x6a682500e605401a40b0018,58,0x4680c0020602f80620104011c023c03400990260045008901d602c605700cc01d501c6021c00e80d5031003a00cf01430288048c07000e2004e03980c1807e0276040005c807901fa0210096812902fe03c803d812800fa01ac0e5819c03a801080200041030006040c10195⟩, ⟨0x37adb0ad4d04a41f00f107603a01920b9056821c1020700120060018008,24,0x2003405a80cb02300254015811202ea02b4078818d01f6009c0c1813b020001000208180030206080a70151⟩, ⟨0xd6309904b024807403941920ad050021c0c2051,5,0xbe018c030407000e2⟩, ⟨0x35340e605401a40b0018,53,0x5800aa02f801a003800c000a40ec8130022407580ec015d02c805400a881d700c403540c40073005c067807000e201cc060c03f00b900f2006c0040084004e03f4096812902fe03c803d812800fa01ac0e5819c03a801080200041030006040c10195⟩, ⟨0x1a9a07302a00d2018,52,0x31603a801c01d602ba00ac01481d802a0054405180e30336064c06781da032a0104020004201aa01cc017019e0246038007100e600fc04ec08000b900f2006c0040084004e03f4096812902fe03c803d812800fa01ac0c001810304072c0ce01d4⟩]
def os : List (Nat × Nat) := [(420,0x353425d07c83981c80a8), (421,0x6a681f20e607202d4150087), (422,0x35340f90730390150087), (423,0x1a9a07c83981c80a8), (424,0x6f5b5340f906482e41500a204c81a40c8038), (425,0x37adac6d4d09201f20f107603a01720a8050026410e08103801980c8049), (426,0x1a9a07c8398150018), (427,0xdeb6e4f5342580a0010407002d), (428,0x37ada9a07c83c41ca0c905401a4070019), (429,0x353410007c83b01d00e506a83201700b50568290132019), (430,0x3615a9a12c04001f20f107283541a00b805a829813007002c01400820380180090032008), (431,0x6c2b53410007c83d01e20e806883001700b505202600a804902080e006002400c8030010006), (432,0xd856a682000f907883941900b805a82a00e005402080e0048019), (433,0xd856a682000f907883941900b505401f00e607002080e0048019), (434,0x6f5b5340f907883941500810348104070019), (435,0x1a80cc06402c015409202d0148090032006), (436,0xdeb04041f20f107301a4092029), (437,0xd856a682000f907883941900b505402000e005402080e0048019), (438,0x6f5b53410007c83c41ca0a80348104070019), (439,0x15004001f20ec07403941aa0c105a82b414005802000e004802000c8030010006), (440,0x6f5b58da9a08003e41e80f107603a01aa0b805402640e00580248100028006), (441,0x6a6816809804381a80cc06402c00e0052019), (442,0x1a9a07c8398150069), (443,0x1a9a06002a010007203400e005a006), (444,0x1bd6d4d03e41e20e506482d415002c), (445,0x37ada9a07c83c41ca0c905401a0082038), (446,0x37adb93d4d04a40e2068032016009002d012006401e006), (447,0xd7a04001f20e807283401920b804381840b2019), (448,0x1bd6dc9ea682520a803881a00c805802400b4032006), (449,0x1bd6d4d04a41f20f1072830416a0a8034012005a019), (450,0x37ada9a0e484a41f20f10728304150071034012005a019), (451,0x6f5b5340f9078839415006802400e005a019), (452,0x37ada9a07c83c41ca0a80340120070019), (453,0x6f5b5340f9078839415006802080e005a019), (454,0x6f5b534249106058025812a07882a013207103201600a0047016807801e006), (455,0x4001f20ec07403941880c105a82b4140040), (456,0x37ada9a07c83c41ca0a803400e005a019), (457,0x37ada9a12c05802800710248104070019), (458,0x6a684c810007c83981ca0b50568264080019), (459,0xd4d03e41cc0a8), (460,0x1a9a0730390150018), (461,0x6a684b020c0b001e40ee07503901c40d4019), (462,0x1bd6d4d02180f2075), (463,0x6c2b53421010605e02c00c905802b413208704001e40d40680338160070019), (464,0x6a681cc0e406482a013202d), (465,0x35340e6072032415002d), (466,0x3534128073039015002c), (467,0x1a9a073039015002c), (468,0xd4d03981c80a8), (469,0x6f5b5340f807883b01d00d005c82c015a0a004c822010e08103800b4052027), (470,0x35342580a0030017209904000e005a029), (471,0x6a682500e605401a40b0018), (472,0x37adb0ad4d04a41f00f107603a01920b9056821c1020700120060018008), (473,0xd6309904b024807403941920ad050021c0c2051), (474,0x35340e605401a40b0018), (475,0x1a9a07302a00d2018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 420 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1700b585a82d2153899448e24411988c443a21810988343e21af0ca85c02b014e090047c23811508603fc1e80ea06d836019e0ce06603181600a805302941480a1050027012608803f01f00f007703a81c80e2067033016c09e04e025011803c011008002400e003 else (if page<2 then 0x3d29e34f1477a3bc1d3ce9a7483a29cb0e4c6fe36d1b24d666b23551aa4d466a13461988cba63f2fe17dcb945c92e296dcb1a58b2bd15c0aca55d2a71464a004ee27393449884b624e126891648923f91f08bc45b22b915086c43120a8fe87b03d01e68f2c7903be else 0x61c2fe57cebd75e12df96d0b3d59aaccd658b1a5872c355fead45642af1550a9453ba9d54e8a6952fa8253fa9c04dea6f13669b24d8a6bd3409934c426052e29654a8a4e126e91748523f517e89d44ca1950c8853427a0f102680c402a010fe87e13f01f74faa7bf)) else (if page<5 then (if page<4 then 0x837c13208d03d80f405a0190017ff3fc9fa6fc97e23e95f1af8c7b6bd81e76f337983c75ddceea76abb45d6aeb374fba51d20e7c73839a5c9ee4e72438f1c6ee147083811bf0d736b935c5adcd6c6b234dda64d30690b475a30d07680b3999c8cc2651b27d880c3a else 0xa7d53ba9c14cba615292939488a3f5146895447a0e504a8154089fecfda7b93ce9e64f227893809a94d3a66d334992cc5661d306978cb3e56d2a594fca725352999494a4251f28a943ca1a50926f931489634313f89ec4ba23f10f884439617d09d848c2260e7072) else (if page<6 then 0xb8b5c56e29711b865c2ae116fcb7ddbeadf36f8b7bdb1ad696b2b51da86d3f688b3e5936c8963fb1e58e6c61625b11d882bdf5e5af05772bb75daaec570eb815bfaded6c2b5d5abad4d69eb4d5a5ad2568eb45593ac95646b1f589ab955c6ae1538a9ad4cea5f506 else 0xd91ec8b643b1ed8eec635e5aebd48693f4939c8ce365b71a18cec5c62df15f8abc52e2030fd860c13603efa3743b96dcb2e55727b91dc82e3f71e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 8, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 392) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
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
theorem origin1Pg392 : ∀ k : Fin 1, 5934 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 5983 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (392+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 393) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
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
theorem origin4Pg393 : ∀ k : Fin 1, 6088 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 6147 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (393+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 394) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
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
theorem origin5Pg394 : ∀ k : Fin 2, 6147 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6198 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (394+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 396) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg396 : ∀ k : Fin 1, 6198 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 6255 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (396+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 397) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg397 : ∀ k : Fin 5, 6255 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6326 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (397+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 402) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg402 : ∀ k : Fin 4, 6326 ≤ seedRef (402+k.val) ∧ seedRef (402+k.val) < 6386 ∧ seedMask (402+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (402+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 402 ≤ i) (hi : i < 406) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg402 ⟨i-402,by omega⟩
  rw [show 402+(i-402)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg406 : ∀ k : Fin 1, 6494 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6549 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (406+k.val)-6494) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 407) : 6494 ≤ seedRef (i) ∧ seedRef (i) < 6549 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-6494) := by
  have h := origin11Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6494 ≤ i) (hi : i < 6549) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-6494) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 6494+(i-6494)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-6494) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg407 : ∀ k : Fin 2, 6549 ≤ seedRef (407+k.val) ∧ seedRef (407+k.val) < 6610 ∧ seedMask (407+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (407+k.val)-6549) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 407 ≤ i) (hi : i < 409) : 6549 ≤ seedRef (i) ∧ seedRef (i) < 6610 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6549) := by
  have h := origin12Pg407 ⟨i-407,by omega⟩
  rw [show 407+(i-407)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6549 ≤ i) (hi : i < 6610) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6549) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6549+(i-6549)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6549) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg409 : ∀ k : Fin 2, 6725 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 6792 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (409+k.val)-6725) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 411) : 6725 ≤ seedRef (i) ∧ seedRef (i) < 6792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-6725) := by
  have h := origin15Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6725 ≤ i) (hi : i < 6792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-6725) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 6725+(i-6725)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-6725) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg411 : ∀ k : Fin 1, 6792 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 6852 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (411+k.val)-6792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 412) : 6792 ≤ seedRef (i) ∧ seedRef (i) < 6852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (i)-6792) := by
  have h := origin16Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6792 ≤ i) (hi : i < 6852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16) (i-6792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 6792+(i-6792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt16 (i-6792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg412 : ∀ k : Fin 1, 6852 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 6898 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh17) (seedRef (412+k.val)-6852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 413) : 6852 ≤ seedRef (i) ∧ seedRef (i) < 6898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh17) (seedRef (i)-6852) := by
  have h := origin17Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 6852 ≤ i) (hi : i < 6898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh17) (i-6852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited18 i (by omega)]
  simpa only [show 6852+(i-6852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt17 (i-6852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg413 : ∀ k : Fin 7, 6898 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 6948 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh18) (seedRef (413+k.val)-6898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 420) : 6898 ≤ seedRef (i) ∧ seedRef (i) < 6948 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh18) (seedRef (i)-6898) := by
  have h := origin18Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 6898 ≤ i) (hi : i < 6948) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh18) (i-6898) := by
  simpa only [show 6898+(i-6898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt18 (i-6898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6948, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State18) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs402 : i < 402
  · by_cases hs394 : i < 394
    · by_cases hs392 : i < 392
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs393 : i < 393
        · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin1Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin4Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs396 : i < 396
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs397 : i < 397
        · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin6Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs409 : i < 409
    · by_cases hs406 : i < 406
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs407 : i < 407
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs412 : i < 412
      · by_cases hs411 : i < 411
        · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin15Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
      · by_cases hs413 : i < 413
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin18Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh19) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh19]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State19]
  by_cases h : i<6948
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6948 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6948) hj
    change Sat f (wantedMask (i-6948))
    rw [q]
    exact outGood f good _ hj
