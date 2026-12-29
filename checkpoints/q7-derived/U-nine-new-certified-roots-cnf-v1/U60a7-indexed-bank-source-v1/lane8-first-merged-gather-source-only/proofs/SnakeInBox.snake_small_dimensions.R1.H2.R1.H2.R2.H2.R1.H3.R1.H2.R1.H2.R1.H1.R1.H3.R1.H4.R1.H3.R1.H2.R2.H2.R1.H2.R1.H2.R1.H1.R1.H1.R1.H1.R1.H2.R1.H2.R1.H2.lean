import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xe2058024811005202400a0030010006, 0x82408802400a0030010006, 0x83408802400a0030010006, 0x86408802400a0030010006, 0xcf305840aa05002781100600240100030010006, 0xd005802801340920300100038010006, 0x21902e814009c0300170074010006, 0x7802b8100071034014009e02f0130080010006, 0x7401a006, 0xb401a006, 0x6c281f20e006b0264100068030814001a006, 0x1a9a06601c80d4050027813409202d0148080028006, 0x2a807402a006, 0x1a9a06602000d006102c014009e04d02480c0040006, 0x2a812408a006, 0x32812408a006, 0x2a813408a006, 0x359014806703300d006702c0140092006, 0x53019806c030815409a006, 0x10e007, 0xe206802c01240880300100038018008, 0x8440a00300100038018008, 0x8640a00300100038018008, 0x37ac0f003e01c40d006602800c005e02d010007c018008, 0x20c070033010006c030816009a0440180080018008, 0x2920e006601840b8058028013c09a0490180080018008, 0x1ac6108823c10e0710180080018008, 0x52009, 0x38010006102e01600a003c010007402800c, 0x7803300fa07103401940a004d02200b404800c, 0x13c03e00f, 0x5801c0080030816003e00f, 0x11e00f, 0xdc984a40fc05c016808003a014, 0x2a807302c0154088014, 0x17403a015, 0x12a015, 0xd1f06601b008804380e4052018, 0x366db0a08003e41d00b8043812408a018, 0x22311086601700b504c823c10e018, 0xcc02e016e0a004c825010e018, 0x3920d806802e01600ad050026410e018, 0x11883601700b5050026410e018, 0x22d07403601a00c905c026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0x15009901ca0d505e02e016a0a004c8258110018, 0xcc03541700a004c8258110018, 0x3e41ec0f407403601700a004c8258110018, 0x67984b80f407003701aa0c405a8258110018, 0x6a68130018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x2080f405a01d, 0xb0038010006102c01540a001d, 0x3081740aa01d, 0xcf3028813c01e, 0x30817c09e01f, 0xb0038010006102c015c09e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xd8505801e20d1030815c0aa020, 0x6a680c2021, 0x4a015006801800a404c024, 0x9402a00de06702480c0052024, 0x2500a803400dc052024, 0xdeb6a681500860308104052024, 0x3280b4052025, 0x5480e4052025, 0x1a9a04c821c05a025, 0x3380bc052027, 0x5480e4052027, 0x6798170028, 0xdeb04041820b8051810005a029, 0x1bd6d4d02640e2064030816005e029, 0xe4062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x5481a4072029, 0x1b920a401c80d40580280124088029, 0x29007102c0124088029, 0x5200e206102c012408c029, 0x290067030815c092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0x1bd607c01a4092029, 0x1bd6d8581a4092029, 0x28c0d2029, 0x6a6815802c, 0x4ba02c, 0x4b20f005602000fa071033814008202d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x34241ae07582a410e02e, 0x684815c02e, 0xa804c8258124033819802e, 0x96415e02f, 0x2580b803c010007103401940a0030, 0x9741f00f107403501a00b805a828013a099047021c0e0034, 0x4ba22911186d01e80d005c02d41600a004a0238110034, 0xd4d06d01820b8056828c128034, 0xda03d01780b805a8290128034, 0x2480da03941aa0bc05c02d4128034, 0x1b405c02d41640ad0520274132034, 0x6d01f20d505a828c132034, 0x11083f81f20b805a82b4146034, 0x1a9a0da03d01820b805902b4148034, 0x6a68168034, 0x4ca034, 0x36159e607c83dc0ac036, 0x6a6816c036, 0x25c1240380072037, 0xd1f06a01d00b00548290082039, 0x6a68180040, 0x26412e09201c0040, 0x37ac0f804081e00c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1bd607802040c2041, 0x1bd6dc982040c2041, 0x1bd607002040e2041, 0x3e41e6041, 0x29006702c0140092044, 0x18a045, 0x18e047, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1840a2049, 0x1a9acf30380100068030815c0aa049, 0x290068030815c0aa049, 0x3081640aa049, 0x1b660a403a810c06a03401840ae049, 0xb083c010007103381840b0049, 0x1b0a07c83801b209904001a00c2049, 0x192049, 0x1d00e506683241600ad050023810e04c, 0x358c0e807283241600ad050023810e04c, 0x6b1819804c, 0x1840a204d, 0xa8419a04d, 0x4600f0073034019e0cc06302b811c04e, 0x6c2819c04e, 0x96419e04f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x1c40c2051, 0x9904b0248047821c0c2051, 0x35e80f906c82640ac054, 0x1b0a06c82640ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd6307301a00ca06201840ba055, 0x1aa055, 0x6c281ac056, 0x36140f906b02640c2059, 0x1b2059, 0x1ba05d, 0x3534060, 0x6c281f20d904c82000d0061, 0x6f581e00e607202040e2061, 0x1bd607c02040e2061, 0x1bd6dc982040e2061, 0xd8567982c00f906c8264100061, 0x1bd60780218102061, 0x1b0a07c8324150061, 0xd8503e4192061, 0x21403901a80cc064, 0x1b9203901a80cc064, 0x1b6604301a80cc064, 0x1bd607303900cc064, 0x37ac0fe07e03980cc064, 0x1bd6d9b83980cc064, 0xdeb03ac0cc064, 0xce065, 0x1ca065, 0x1b66d9b83940d4066, 0x1bd607c03980f0066, 0xe6067, 0x679810c067, 0x1d2069, 0x37ac06b, 0xdeb03c010c070, 0xcf3097445222108003c41d00d0060822010e070, 0x780380152070, 0x7c02000f1077033415a070, 0x12c07c02000f10740334160070, 0x1bd6dc987c01e20ec0740340182070, 0x7c02000f107603a01a0070, 0x3e010007883ac1a0070, 0x542070, 0x162071, 0x7883a41a2071, 0x8083c41a2071, 0xa801e2071, 0x6f5b726073, 0x1bc007e03e00f8078, 0x1bd6d8583a4152078, 0x1bd607c03981c8078, 0x1bd607f03f01f0078, 0xde06e4c1f0078, 0x6f584420e607202880fc07c, 0x1fe07f, 0x202081, 0x6a68144086, 0x152086, 0x6a681ca086, 0x3724086, 0x8a41ae0cf0530258110087, 0x264112087, 0xe806302dc1600a9052026411c087, 0x27c11e087, 0x2bc11e087, 0x33c11e087, 0x5b826412e087, 0x8741f00e605f02e016e0a6050027c132087, 0x8a419e0cd05682a4140087, 0x146087, 0x5b82a414e087, 0x5b82bc14e087, 0x31c14e087, 0x12c02e0152087, 0x7201d00d80680324188087, 0x6b833c18e087, 0x7201d00d806b8340192087, 0x8a41e20cd056828011c088, 0xcc03e41aa0b5050026412c088, 0xd403a01700b00548298148088, 0x152089, 0xd603b01820b505682a815208c, 0x1a208d, 0x8741bc0be050027c12c08e, 0x8841e80d806b0354188094, 0x7501e80dc06c0354188094, 0x11083d01c80d806b0354190094, 0x7501e80dc06c03541a4094, 0x5a8274132095, 0x6a82d4132095, 0xdb03041700b7059029813e096, 0x70417c0b805b82d014c096, 0x7581ec0d806b834818c096, 0x6c8354192099, 0x7c8364192099, 0x7c83641ae099, 0x679813c09c, 0x3b80fc070037419809c, 0x5e82d415a09d, 0x5f82dc15e09f, 0x7f82fc16e09f, 0x7f837c19e09f, 0x7f837c1ae09f, 0x4420f207503981c80a2, 0x4600f207503981c80a2, 0x8841f20f207883a81d20a2, 0x14a0a3, 0x1520a3, 0xcf3096036a10006082e015a0a3, 0x1660a3, 0x6d9b6160a3, 0x1a407202d01580a5, 0x124039416a0a5, 0x3a41ca0a5, 0x6a01d00b805a82b41520a6, 0x7a01e00e907303901900a8, 0x4b20a8, 0x7483941920a9, 0x7c83a41ca0a9, 0x1d60ab, 0x4ba0ac, 0x7e82f416a0ad, 0x11083b01d00e506a831016a0ad, 0x11483e41d80e8072831016a0ad, 0x4520f907603a01ca0d4066032016a0ad, 0x11083b01d00e506a832416a0ad, 0x7883b41ca0ad, 0xa804c825812403381980ae, 0x6082fc16e0af, 0x1e20b1, 0x6c81680b3, 0x6c816c0b3, 0x4ca0b4, 0x7a83941aa0b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x3f00f907983a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x8a02000fd07a03b01b80bc, 0x3f41ba0bd, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x1c407203501900c5, 0x72835419a0c5, 0x3a41ca0c5, 0x38c0e606b03381900c7, 0x3c41a20c9, 0xdc903e41c00c9, 0x7883a41ca0c9, 0x7c83c41d20c9, 0x1d60cb, 0x3c41a20cd, 0x3c41a20cf, 0x5401f007883ac1d00d0, 0x7481a80d3, 0x7481ac0d3, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x11803f81f80e5, 0x36cdb0b07c83c41d40e9, 0x8083e41e20e9, 0x46010107c83c81e20ea, 0x22c07f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x6f5b6160eb, 0x6f5b7260eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0xdeb6c2c1fc0fc, 0x41a129, 0x432129, 0x410149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x42214d, 0x430155, 0x418161, 0x420161, 0x42a161, 0x418171, 0x428171, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421a5, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4521af, 0x4421b3, 0x4421b5, 0x4581b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4421cd, 0x4421d3, 0x4421d5, 0x4601d5, 0x43a1d7, 0x4421dd, 0x4521e9, 0x4521f1, 0x4601f1, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3781af5, 0x366db0b, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x35340e1, 0xd4d07002000b80568100072018, 0x12e84001e20e806c03241700a004c821c0e0018, 0x11483e41e20e807283501900b5056828011c088, 0x35342210db03e41e20b7056826410c040, 0x353425d08003c41d00d005c02b41100870380100072018, 0x6f5f5340e605c01e0072018, 0x1b0ad4d04001f20e805c02d410e080034012406c018, 0x1bd6d4d03c00f0051, 0x3615a9a11683e41700a804381e00d00500248100072018, 0x1b0a11682e016e0a004c821c0e2049014809003000c, 0x1b0a0cc02e016e0a004c821c0e2049014809003000c, 0x1a9a07803981700a804381e0072018, 0x1a3e08003e41e40ea07403601700b7044021c072018]
def ts : List Step := [⟨0x37adb0bd4d097445010007c83d01d80e805c02dc16a08702c0140082018,28,0x1420498088801c006e052401b012101e00090092802802f4056c0200189006400cc0bf818003020440004801300ba01ec0c300a2⟩, ⟨0x1bd6d85ea684b00f907883981700870280104072018,46,0xa00be00fe008008a0113031805e00cb805a010403d805001960058047c08b013e029004e40a201860080028800d8033009a061c08800d500640024009805d02fa00d008c806f009e01c8028004a02fe06000c0807d⟩, ⟨0x12c08a42000f907883a01ca0d406402d415a070,5,0xbe022805e008c8116⟩, ⟨0x37adb92d8568f84b010007c83c81e20e606402e016e0b504c821c0e006902480e4048018,32,0x2a4000c01100240050056c0cc809b014000b00cb0026015c02c405800ac00ae015805c001b009400cc0bf81800172044006a8009002601740be8034⟩, ⟨0xdeb096033210007c83c41cc0c805c02d413208703f01f00e0018,10,0xcc802c027403340ad8159022005f401a00dd⟩, ⟨0x37adb0ad4d09601f20f107303201700870408104072018,41,0x14c010a0004007009e0048026c07b802801cc00940cd819a00f001e403d807c019e02880c4801b006603540238009002601740be803400de013c06d007200a001280bf8180030200c803e8082⟩, ⟨0x11087e02000f907203601aa0c805c02dc16a099,5,0x12001dc0490078811e⟩, ⟨0x3615a9a08003e41e40f106402e016a08704001c40a0036018009003000c,47,0x244002000e01c603d001e8071013c02700430084026e04ac04d819d026605d40b9017102de04e8062010102b005640bd8089032006500c98058008002880c4801b009400cc0bf81800302037400980da00e400c80c10082⟩, ⟨0xdeb6c2b53425808003e41e20e606402e010e0700348104072018,29,0x155014e02ac0cb00c70162066802b80560170028805c80d5008e01740be8034006401bc027807200a001280bf8180030201f4041019c⟩, ⟨0x37ada9a12c04001f20f107303201700870280104072018,49,0xd012202180468135013602f4060819d028605f00bc8159020000a8012813a011206400cf819e008002880c48033009a044006e80d5008e00c8004801300ba05f401a006f009e01c8028004a02fe06000c0807d030402080ce0198⟩, ⟨0x8841f20e807203601aa0c805c02dc16a0a004c8258110018,5,0x12001dc00c0078811e⟩, ⟨0x1b0ad4d04041f20f207883201700b705a821c100071028009003000c,38,0xaa014e007a014c04e000e010c04ac04d81a102e205bc099813c02b2050404481940326031402c004001440624025003302fe06000c0801301aa03680190182010404fc0a30147⟩, ⟨0x6f581fc0fc07301a4092029,3,0x2bc02b8056⟩, ⟨0xdeb6a681f20f107302e01500870280104072018,52,0x1a0218048808d013604d409a01a1026c04f40a0017902b200a80128089034603080d10147028c04fc0d0019c010402a40c10198008002880c48033009a03540238009002601740be810c006801bc02780da00e40140025017f03000604019007d⟩, ⟨0x6f5b5340f907883981700a80438104072018,19,0x5200c5813001ec04c80410095010606900510189006400cc0bf8180030205f40860034⟩, ⟨0x1ac6d4d09744220f107283241400870388154060008,15,0x48047806001180068063004001440440004801300ba04640988151⟩, ⟨0x6c2b5340ec07403941b00d006482e016a0b0056821c10005001c809003000c,27,0x10049809b00fe027808a808101c403900ac8029004a01000510189003600cc026804a02fe06000c0801301aa00c80c1008a⟩, ⟨0x3615a9a12e83e01e20e506482e010e08002800e4068018,36,0x18000801b001000cc02300100015034c05500a9809b012803d40d38131025e0100051001b00660134025017f0300060402380320012004c02e811900de04580880182⟩, ⟨0x37ada9a11088743680f807603a01ca0d806a82e016e0ad04381e0068018,28,0x27003f807780eb01ae03f007c80f8019603e8088806a025803c408e8112031200d0019817f0300060403780da006405cc0b90176⟩, ⟨0x6a6810007103401540920300148090018006,14,0xf8154006a0538006001400a600000070086008002880c4801b⟩, ⟨0x1bd6d4d09741f00ec07403941700b704382000f007102480d0060018,38,0xa6801800c0014c04680a0025801fc0d48112008002880c4801b022001bc0c10168032605640ac01940066026c0d500590012011c02e8032002601280bf8180030206180660188⟩, ⟨0xdeb6a684ba0f807883941700b704382000f007102480d0060018,37,0xd700ce03e006200fa035601a4078811d013606a80ad015b02d006500c9803301aa011c01900090026017408c8116022004200378034030c03300c40059009405fc0c00181⟩, ⟨0x6f5b3cc2a0132088443a0f807483941b00d505c02dc16a0ad04c821c0f0018,16,0x1d6035c07f00fc01f0032c07d011101d800b8078803301aa036809d812d⟩, ⟨0x1b92d4d02000e406a02a81400920300148090018006,15,0xd400f800c02a8000c00b014e02a001480070086008002880c4801b⟩, ⟨0x353425807c03c41cc0b805b821c10007802800e4068018,48,0x22e037c07e80db01ca03ac06b80fc01f0032c07d011102b0056c017002f013606b806101ac010406a0019804d009405fc0c001810172044006a80470012004c02e817d006801c003780da0064032805b00b5030c03300c4018f⟩, ⟨0x1a9a07302e015008703c0104072018,32,0x262022c041008d012c020c04701af0304061806600ca00ee0694039007000a0013c051004a006605fc0c001810310063c088017d021800d008c8195⟩, ⟨0x37adb0bd4d09603820f907883981820b80438204072018,40,0x1e6036808c00df00e4045c027013500de047006100be0180066408b00a6027c04e40a201860144061c088017d00680464094017802d800b407b002502b805b406a804a02fe06000c08032⟩, ⟨0x6c2b5340f907882e015008703c0100072018,42,0x20091007e04d405d8058017000380c9009e0136010000d804d008e0024009805d02d605b001680f70106020807b002502b805b40c5012800ea04400be810c00680354025017f0300060401900a2⟩, ⟨0x1bd6d4d08a41f20f106c835015008704001c40d006703200c0052018,35,0x17c021008d02ae052c072814f02a0036002a8062012e026802601aa014400cc0bf8180030206100c4011001aa011c004801300ba05f408600340140020807b0032⟩, ⟨0x1a9a07c83981700a804381e0072018,61,0x41029601200a800630022047009a80be033202fc06101b3022c02cc05a01b100b404f809c8144030c06140d90083010403d80500025005a05700bc016d02d8062809400a2009a01280bf81800302061c05c8183030806200c7811000260354023805d02fa043001a00320232065403a81b0⟩, ⟨0xd4d09742000f107283241700870380100072018,6,0xc70131025e044006a8032⟩, ⟨0xdeb6c2b53425808003c41d00b804381c00d00670248100072018,44,0x4600d400c800b003c00140088091011a04d405f018e0080062400d804d0172060c0c201880012004c02e8119016c06080bc016c014000940ae016d031404400be803401aa00c8025017f0300060404180a2⟩, ⟨0x35341b40d903d01820b805b02b4148039,8,0xdc013808d8072009405fc0c00181⟩, ⟨0x37adb0ad4d09601f00f107282e010e0810338100072018,44,0x298000403f000e01360090017802801b406dc084813b036c01640418082036a0280012815c02ce05980b6816b0314029406780a200360128019817f0300060408800d5008e00c8004801300ba05f401a0075⟩, ⟨0x1b0ad4d09741e20e506c832410e08003880c0030008,13,0x1a602a8026c04a00f5006400cc0bf81800302060804a80a2⟩, ⟨0x37ac10107c03c4182078,3,0x32c094812a⟩, ⟨0x1b0ad4d09742000f107283241700870400100072018,15,0xac0dc81b5026204bc00d8032009a01280bf8180030205b40c50110⟩, ⟨0xd4d03981700a804381e0072018,49,0x43029601c80a800da00aa00bc04c009b035c01640418082004a06ec0ae016d031406e80dc0186016c033006500b5036801d40d801950012011c06a8013014400c8019804d009405fc0c00181031002e40c7805d022005f40860034⟩, ⟨0x37ada9a0fc07a02000f907803981700a804c8218060024,31,0x1c402180870294053409181560146019408580ba0150043006900ad016e02e40a280d300b601280bf81800302020c04100a9020c03400c380a2⟩, ⟨0x6a681cc0b805401e0072018,55,0xe401080ce013200d8012006d00d801ac034006f00860138039018d037a05f00b4817702dc05a80b6016b0314041002580750088011402d81050204033005680b701a0034c0de011000ba05f40860040014400d0019004d009405fc0c001810310061c05c818f⟩, ⟨0x3617a9a07c83c01cc0b803c0104072018,61,0x3d000c0540044009200a800d8041004c025c020007800f701ec028006b0028004a009c0ae017002c2058c0af816001ce042005980b4027203240c28040003600d00190033009a061c05c80e801c2004c0c880c30178062403d00a2031e01bc02780de00e40140025017f0300060406881be⟩, ⟨0xd856a684b222911083e41e40f0073039016a0a9053026412c080034014004c008,27,0x3b8078811e0136021004f00d40122001c032006101fe05fc0c00181008003a0081801301a202f00c480a3010402a80510165⟩, ⟨0x1a9a07c83c01cc0b803c0104072018,37,0x74021004380e0016202b6056401280a3037e01f400d803401d0038402880490322030c05e018900f402880c7806f009e036801900de00e40140025017f0300060406881be⟩, ⟨0x6a683520f807302e016e0b503c01c4072018,26,0x6d80fb00c403e002600f0014000a0012815c02c6057c051004a006400cc0bf8180030203a006f00d1037c02c805a818f⟩, ⟨0x3615a9a11483c014c096044021c100071034019c0aa05002480c0052024,18,0x1d8091006a00f806a0008011002780d50086010805fc0c00181008002880c48013⟩, ⟨0x1bd6d4d09641f00f007483941b00b8053022010e07803881a00ce04902080e4048018,38,0x64005e00b8049c07681ad005c03c404d81c302e805600ad815900540094019804d02fc064403d00a200e001bc02780da00e40140025017f0300060401901860198062009d812d⟩, ⟨0x6c2b5342640b003941b20d505c02d415a0a904b02000ce05002480c005c018,26,0x30150006c00f002a80fa013000b804e801b009400c8019817f03000604074001302fc0384068803d014001000510189⟩, ⟨0xd856a681e00b805b82d414c08804382000e206803381600aa05002480c0048018,16,0x1e000a001b015b0070070c0c4804a006605fc0c0018101b400c804400a2⟩, ⟨0xd4d03c01cc0b803c0104072018,53,0x110038a00c404d81c6014200f4044004c01400710041012d0276043407381c2030c042005900cc019402d40e080de01b401c8037807000a0013c03d0040014400d0019004d031003a007080d100a20118025017f030006040c8818f018602f00df0189⟩, ⟨0x1bd6d4d08a44421b607c83c81e00e807303901700b705481a00a00400180098048018,54,0xb801d011a00e802e800f0164037007900760098041c08d011c0014027c07381c001a8037806d0034006400cc07400c300ea060804100aa02bc05980b10091000e019007080a4003601280bf801300c203fc08181650300060406880bc031201000510139⟩, ⟨0x35340f907803a01cc0e405c01e0072018,60,0x12003a807000dc01d204280378110009c01cc03901c801b20244003806400c2043c0a100ff0244010000d80340066013408180e100920118009819100ea071c0b2015902c405940ad816902b005f00ae8025014604e405200bc0312063c051003200a203a006881be009405fc0c00181⟩]
def os : List (Nat × Nat) := [(407,0x37adb0bd4d097445010007c83d01d80e805c02dc16a08702c0140082018), (408,0x1bd6d85ea684b00f907883981700870280104072018), (409,0x12c08a42000f907883a01ca0d406402d415a070), (410,0x37adb92d8568f84b010007c83c81e20e606402e016e0b504c821c0e006902480e4048018), (411,0xdeb096033210007c83c41cc0c805c02d413208703f01f00e0018), (412,0x37adb0ad4d09601f20f107303201700870408104072018), (413,0x11087e02000f907203601aa0c805c02dc16a099), (414,0x3615a9a08003e41e40f106402e016a08704001c40a0036018009003000c), (415,0xdeb6c2b53425808003e41e20e606402e010e0700348104072018), (416,0x37ada9a12c04001f20f107303201700870280104072018), (417,0x8841f20e807203601aa0c805c02dc16a0a004c8258110018), (418,0x1b0ad4d04041f20f207883201700b705a821c100071028009003000c), (419,0x6f581fc0fc07301a4092029), (420,0xdeb6a681f20f107302e01500870280104072018), (421,0x6f5b5340f907883981700a80438104072018), (422,0x1ac6d4d09744220f107283241400870388154060008), (423,0x6c2b5340ec07403941b00d006482e016a0b0056821c10005001c809003000c), (424,0x3615a9a12e83e01e20e506482e010e08002800e4068018), (425,0x37ada9a11088743680f807603a01ca0d806a82e016e0ad04381e0068018), (426,0x6a6810007103401540920300148090018006), (427,0x1bd6d4d09741f00ec07403941700b704382000f007102480d0060018), (428,0xdeb6a684ba0f807883941700b704382000f007102480d0060018), (429,0x6f5b3cc2a0132088443a0f807483941b00d505c02dc16a0ad04c821c0f0018), (430,0x1b92d4d02000e406a02a81400920300148090018006), (431,0x353425807c03c41cc0b805b821c10007802800e4068018), (432,0x1a9a07302e015008703c0104072018), (433,0x37adb0bd4d09603820f907883981820b80438204072018), (434,0x6c2b5340f907882e015008703c0100072018), (435,0x1bd6d4d08a41f20f106c835015008704001c40d006703200c0052018), (436,0x1a9a07c83981700a804381e0072018), (437,0xd4d09742000f107283241700870380100072018), (438,0xdeb6c2b53425808003c41d00b804381c00d00670248100072018), (439,0x35341b40d903d01820b805b02b4148039), (440,0x37adb0ad4d09601f00f107282e010e0810338100072018), (441,0x1b0ad4d09741e20e506c832410e08003880c0030008), (442,0x37ac10107c03c4182078), (443,0x1b0ad4d09742000f107283241700870400100072018), (444,0xd4d03981700a804381e0072018), (445,0x37ada9a0fc07a02000f907803981700a804c8218060024), (446,0x6a681cc0b805401e0072018), (447,0x3617a9a07c83c01cc0b803c0104072018), (448,0xd856a684b222911083e41e40f0073039016a0a9053026412c080034014004c008), (449,0x1a9a07c83c01cc0b803c0104072018), (450,0x6a683520f807302e016e0b503c01c4072018), (451,0x3615a9a11483c014c096044021c100071034019c0aa05002480c0052024), (452,0x1bd6d4d09641f00f007483941b00b8053022010e07803881a00ce04902080e4048018), (453,0x6c2b5342640b003941b20d505c02d415a0a904b02000ce05002480c005c018), (454,0xd856a681e00b805b82d414c08804382000e206803381600aa05002480c0048018), (455,0xd4d03c01cc0b803c0104072018), (456,0x1bd6d4d08a44421b607c83c81e00e807303901700b705481a00a00400180098048018), (457,0x35340f907803a01cc0e405c01e0072018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 407 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2c81634b1658328f94089e84f326d93449883cb1e40ef87623ad1d60eac72238f1c48e107003771ba8ce86262d215e8a7c4de24410c085837c18a0b804fc27a13c092845c22a11008603801b80d0067833813606a031814409c04c01980c4046019005802000e004 else (if page<2 then 0x599ac35604ad45642b1157aabc55d2aa55509d64bca5c52d493849ba4bd256925490a45d21490447f23cd17a8b544e22650ec82b4132054fc27dd3c21d3ce9a7483a29d0ce707313971cace346f13711b74da66c93579a40c8c64030e9850c1c5dd2ea9744b885b7 else 0x7b9bd8dea4f4b788bc31dd4ed175abac9d3ee9774a3a0dcdae6b73539a5c9ee4e72638f1c6ee2170f3851c20e0d70237e1adcd646ad34dda62d2b690b47da3cd0e686b3999c8cc266032f1946c8e6313101870bf95fc2f0974ab8e5c6ae1970ab845bf2da16a4b4b)) else (if page<5 then (if page<4 then 0x9844b6a5b12d29674ad65572a5950ca7253323c91848aa427210904480e3fd1fd8dfc6ee32d1708a5451a27f11b88a443e2010f4878c3ba1cb0e085d42be14309d84cc2320df062826411a07f03d80f4062004ffd7fd3fc9fd0fde7eabf11f7afba7dcbe95f28f8d else 0xaa8d52ea7b535a9a54cea5f4fda7dd3d69dd4e0a6dd34a9994cba61529e94549ca4952028ff47ea2fd17289b44ba24d11285b428a0e5066831408a00d0027fb3e99f1cf727a53d19e74f327933c49e04ed27533809bd4d666ab3519a6ccae63f31b98c4c5a62730c) else (if page<6 then 0xb8f5c62e2370cb85dc2adf96fab75db62d9f6ceb65db1ed796aab52da8ed456a1b4fda7ad1b68bb445a0acff677b3759b6cd966bb35598acc3660b2fd97acbb65cb1dd8e6c4b624b11d832bf55f0af7d7babdb5ecad3d692b01572ab8d5c2acd564aafd57aab9557 else 0x600b0037febfddfdefe37d9be85f16f3f77abbadd16e8772db965caae51727b925c8ee4171f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 9, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 393) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg393 : ∀ k : Fin 2, 5934 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 5983 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (393+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 395) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg395 : ∀ k : Fin 2, 5983 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 6036 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (395+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 397) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg397 : ∀ k : Fin 2, 6036 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6088 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (397+k.val)-6036) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 399) : 6036 ≤ seedRef (i) ∧ seedRef (i) < 6088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6036) := by
  have h := origin3Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6036 ≤ i) (hi : i < 6088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6036) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6036+(i-6036)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6036) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg399 : ∀ k : Fin 8, 6088 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 6147 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (399+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 407) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6147, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs395 : i < 395
  · by_cases hs393 : i < 393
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
  · by_cases hs397 : i < 397
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs399 : i < 399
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
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5]
  by_cases h : i<6147
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6147 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6147) hj
    change Sat f (wantedMask (i-6147))
    rw [q]
    exact outGood f good _ hj
