import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x85408802400a0030010006, 0x6f5c08802400a0030010006, 0x10481540920350120030010006, 0xdeb81540920350120030010006, 0xdeb815409a0350120030010006, 0x7401a006, 0x9401a006, 0xb401a006, 0x11401a006, 0x13401a006, 0x1a807402a006, 0x2a807402a006, 0x2a003480a404a006, 0x11404a006, 0x4b015806c01e00b4052006, 0x6bd40c20550280124052006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x28c06602b013808e006, 0x53019806c030815409a006, 0xbc01e007, 0x358c1ae078828c01e007, 0x10e007, 0x4a40c20500180038018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0c005682000a004101c00b4040008, 0x52009, 0x53019806b028013408800c, 0xb403c00d, 0x13405a00d, 0x11a00d, 0x13c03e00f, 0x11e00f, 0x4d016807301c00d4048014, 0x12a015, 0x22805e82e0140099047822010e018, 0x19e60cc02e016a0a004c823c10e018, 0x8b41b00b804c825010e018, 0x3920d806802e01600ad050026410e018, 0x35ea10007c83a01b00b5050026410e018, 0x22d07403601a00c905c026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0x1a9a08003e41e40ea06c02e016e0a9051028010e018, 0x67983300d805c02d410e018, 0x12c03601a00cd05c02c014009904b0238110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x6a68130018, 0x198c08003e41e40ea07403601ae0b80548280132018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x679813801f, 0x347c2480a003801800b40400104052020, 0x50018008002080f8070020, 0xd856a6b3cc14808c03e41b20990340140070020, 0xb0038010006102c015409a020, 0xb003800fe06102e01600a0020, 0xb0038010006102e01600a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x4a00ce04701c00c0052024, 0x29012803381840b004901c00c0052024, 0x4001e40e406a034019c0c204901c00c0052024, 0x33cc12805401a0070024, 0x3280b4052025, 0x1a9a04c821c05a025, 0x3380dc052027, 0x6798170028, 0xc405a029, 0xdeb04041820b8051810005a029, 0xdeb6c2c2e00f0040018405a029, 0x960062029, 0x6f5f5340c0040010406a029, 0x290067030815c092029, 0x6c2c1cc0e4030815c092029, 0x348194092029, 0x34819c092029, 0x15005c010007f038819c0a0029, 0x28c0d2029, 0x342422907883a01ca0b8054823010e02c, 0x6b01d80bc056829011802c, 0x6b01d80bc05682a811802c, 0x6a6815802c, 0x4ba02c, 0x2080f406a02d, 0x6a682800c003e818407002d, 0x97015a02d, 0x684815c02e, 0x1bd603881980c802f, 0x2580b803c010007d03881a00a0030, 0x82031, 0x788344152031, 0x6848158031, 0xda03d01780b805a8290128034, 0x1b405c02d41640ad0548274132034, 0x6d01f20d505a828c132034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0x1bd610285e01f006803301900b0038, 0x2f007903981a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0xdc9ea682800c005a02000e0038, 0x353425911485001d00c005c02d4100038, 0x1b0bcf302a0146038, 0x35340a9053821c08203f, 0x1fa0f107403401820b805682800e0040, 0x2480e004001c00c105c0274132040, 0x92045810007c83c81d40e006082bc132040, 0xe004001820b505682a4140040, 0x37adb0bcf307002000c105c02b4140040, 0x6a6838010005e02e0140040, 0x10007883341820bc05c02b4146040, 0xcf307002000ff06082e015a040, 0x35359e611807002000f207502e015a040, 0x6a68180040, 0x3e01cc0e404081e00c2041, 0x4081e40c2041, 0x1b9307582040c2041, 0xd7a82040c2041, 0x974182041, 0x290058028012408c044, 0x290068030812408c044, 0x29006102b813c092044, 0x29006802c0140092044, 0x358c10007883a01920ad04381c00aa045, 0x2900680308160092046, 0x18e047, 0x6a68190048, 0x2a8073030815409a049, 0xa4028810006803281600a0049, 0x1840a2049, 0x3081640aa049, 0xdb3052014606a03401840aa049, 0x1b660a403a810c06a03401840ae049, 0xd85066017008804381840b2049, 0x35e80d606a01840b2049, 0xdeb6c2c4b017007c03c00d0049, 0x36140d806482c015a0a004381580a804c, 0x1ac608003c41d00d006402e015a0a9050021c0e004c, 0xdeb033010c04c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x97019a04d, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0x1c40c2051, 0x1ac806703300c2051, 0x1a2051, 0x35e80f906c82640ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x6c281a8054, 0x3c81840b2055, 0x3e81e40ea055, 0x6c281ac056, 0x3c81dc0ce057, 0x4301e40c2059, 0xd505401e40c2059, 0x1b2059, 0x1f40ea05d, 0x3534060, 0x1bd607c02040e2061, 0x1bd6dc982040e2061, 0xd8567982c00f906c8264100061, 0x1bd607c03c0102061, 0x1bd6dc983e0102061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0x20503901a80cc064, 0x21103901a80cc064, 0x1b6604301a80cc064, 0x1b0b07303900cc064, 0x1bd607303900cc064, 0xdeb6c2c0cc064, 0x3725b6507903981c8064, 0x6cd81c8064, 0x3e81e40ea065, 0x1ca065, 0x1bd607803980e0066, 0x1bd607c03980f0066, 0x6bd41cc066, 0xdb26cdc1cc066, 0xe6067, 0x3f81e40ee067, 0x10601f80f8067, 0x679810c067, 0x1d2069, 0x21003f01f00e406a, 0x37ac06b, 0x2040fa06d, 0x1da06d, 0x67984ba1c108003c41d00d0060822010e070, 0x2000f107283401700ad0548298110070, 0x37adb0b0648304132070, 0x11804001f80f907903c41d00d005c02c0144070, 0x23008003f81f80f207883a0160070, 0x1ad07c83c81e20ec07503a01a0070, 0x7c02000f107603a01a0070, 0x3e010007883ac1d0070, 0xdeb6c2c1e0070, 0x6e481e0070, 0xa801e2071, 0x1bd608083c4182073, 0x6d9b616073, 0x1bd607c01f80f8078, 0x1b9308083c4182078, 0x1bd607c03981c8078, 0xde06e4c1f0078, 0x1bd6dc9828c0f8079, 0x1f2079, 0x1b0b07303900fc07c, 0x202081, 0x6a68144086, 0x152086, 0x6a681ca086, 0xdb36b1f534086, 0x3724086, 0x264112087, 0xe806302dc1600a9052026411c087, 0x88c1e20cd056826411c087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x6b826412e087, 0x37ae0f005c02a4132087, 0x146087, 0x12e84001d00e506082dc152087, 0x1f20f106482e0152087, 0x12c02e0152087, 0x12406601b00b8050026412c088, 0xe403541a00cd0648318132088, 0x7201d00d00648318188088, 0x152089, 0x25908003c41d80e5068028011c08c, 0x11e08d, 0x4460dc05a82b413a099, 0x6c8354192099, 0x6c835c192099, 0x679813c09c, 0x5e82d415a09d, 0x6082f415a09d, 0x2a011603c81e20e807303901a00a2, 0x4440f207503981c80a2, 0x4600f207503981c80a2, 0x679b31a0a2, 0x1520a3, 0xd4d07002000c105c02bc15a0a3, 0xcf3096036a10006082e015a0a3, 0x5a82b41520a5, 0x7282b41520a5, 0x4b20a8, 0xf907983c41700a9, 0x19e612e03c41a20a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x1d60ab, 0x4ba0ac, 0x3880f1076836418a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x2a011804001fc0fc07903c41d00b0, 0x1820b1, 0x1e20b1, 0x6c816c0b3, 0x4ca0b4, 0x9741da0bd, 0x26412e09201c00c0, 0x8083e41e20c1, 0x1bd6d8584041e20c1, 0x37adb6508083e41e40c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1bd6dc984041f20c1, 0x3c41a20c9, 0xdc903e41c00c9, 0x7883a41ca0c9, 0x36cdb0b07c83a81d20c9, 0x3b80fc07003741a80cc, 0x3c41a20cd, 0x3c41a20cf, 0x3f41ea0dd, 0x6bd41cc0e4, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x1e60e5, 0x22807f03f01e40ea, 0x22c07f03f01e40ea, 0x1da0eb, 0x1fa0eb, 0x1fe0eb, 0x6f5b7260eb, 0x5420f0, 0x8083f41f20f1, 0x8083fc1f20f1, 0x42a119, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x37ae12d, 0x412135, 0x37ae141, 0x40a147, 0x42a149, 0x37ae149, 0x37ae14d, 0x37ae155, 0x42a161, 0x37ae161, 0x430171, 0x430179, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421ab, 0x4421ad, 0x4621ad, 0x4521af, 0x4501b3, 0x4501b5, 0x4621b5, 0x4461c1, 0x4501c1, 0x4581c1, 0x45a1c5, 0x45a1c9, 0x4461dd, 0x4401f1, 0x4461f1, 0x4521f1, 0x9704b0248, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3781af5, 0x36c9b0b, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x35340e1, 0x1bd7d4d01600ae0550268090010006, 0x12e84001e20e806c03241700a004c821c0e0018, 0x11483e41e20e807283501900b5056828011c088, 0x1bd6d4d03c00f0051, 0x6a6810007103401540920300148090018006, 0x37ac10107c03c4182078, 0x67983320f207883a01cc0e405c02d41520a6, 0x1c108003c81e20e80730390144070, 0x1a9a07302e0072018, 0x6a682800c003f810407002d, 0x37afac8d4d03a01ca0ad050023c018008, 0x37afa9a08003c41d80e8068028011c070, 0x353425d0cc03e01e20e806a03401700870380154030015, 0x3a01ca0d506803241700ad050026410e018, 0x1a9a12e83e01e20e807283501a00b80380154030015, 0x358c0e807283401920ad050021c0aa045, 0x35340e605c02a0082018, 0x9601f20f107403241820b8050026410e018, 0x8003e41e20e807303901aa0b804c821c0e0018, 0x6a682000f907503a01b00b804a021c080018, 0x37afa9a07302e0150018, 0x6a681cc0b8054021c0d2018, 0xd4d03e41cc0e405c02a010e018, 0x6f584b021010485c01e00e607201a00c2029, 0x67983820d806803041700ad04c823810e018, 0x1b0ad4d09742520f106482e010e0790388100060018, 0x41208103c81c80d4061, 0x3615a9a12e84a42000d006482e010e0800280100060018, 0x1a9a08003981c80c905c02a010e018, 0x6b1b5340f106c03541700a8047021c1000790340194070018, 0xbc02000f206803281840aa038]
def ts : List Step := [⟨0x6c2b591a9a07883241700b0054021c1000790340194070018,34,0x79009b003203a407500220050061c07c00a1031002a800e00340098012008600e3001000600a4013b0088057c0b00161008c01600ae8106006a00c80b1011d⟩, ⟨0x1a9a10805e02c008003c81c80d406803381600a0038,9,0xc5018202a401f006b00d400fc0550169⟩, ⟨0x1b0a05401e40c2059,3,0x28405100a7⟩, ⟨0xd4d03981c80c905c02a010e018,53,0x9001f2028c05200c201280294060818a00d601a805b018901a803740c300340218044403c817a018c058c0b201680270051409d01480302051c09d8139026e01100b9004600b0057401a803202fe0418024015f02c005840c580d8030004980bf00aa⟩, ⟨0x6a681cc0e405c02a010e018,35,0x2d802180880112061004300690318062c06c0180024c02a80260048018c05f80768137028204e80a4013b008805fc0b9015f02c00584023005802ba041801a8032⟩, ⟨0x6f5b53417007c83a81920c105c02a010e018,20,0x9602b0068817b0240047805880aa02d20120019003402be05800b0805802ba041801a8167⟩, ⟨0xdeb6c2f53412907c03241700ad04381a00c804001c00c005a018,36,0x30401d00540022023004740c500190096026806c80af01aa032c05b81660154007002400320068057c0b0016100f205a00b380c60010006009c81450274051c0a4013b⟩, ⟨0xdeb6c2840a17807c039815006803301900c2038,3,0x62c03400bd⟩, ⟨0x37ada9a12c05c01f00f003c01a00ce029,11,0x35802f005201a405b406c804c02d004c405700aa⟩, ⟨0x37adb0ad4d03e01e00c905c02c0150087034019c070018,39,0xbc07c80eb01d4029004c0093014a026404a009c00d606280c58191015c02a80240034018c038c09c81450274051c0a4013b0088057c0b00161008c01600ae8106006a00c80b100c0⟩, ⟨0x6a681cc0c905c02a010e018,49,0x16f030a060c055809a02f000040bc80a102ee047c08e8192032005880c7818e0154007001a004c00900430088807902f405f80040018026c04e80a38148027601100bf817202be05800b0804600b005740830035006402ec094018d⟩, ⟨0x6f5b616170078018405a029,4,0x15803440258166⟩, ⟨0xdeb6c2f5342090b805201f20e506402e015a08e043810005a018,36,0x1d600c404f009d000601940b60127032800b00a5815602aa01d00270119016e0594055001c009000d00af816002c201e40b2016801c601180190008003002ec0950086⟩, ⟨0x353410007c83c01cc0b8054021c0cc018,55,0x8c0328024005c009c0a5807200b8017405e00b202d201e40630136027c02ec094012a0076065401100190098002000c001c009006340a3813b026e05f80bd010c007e04d00448086032602a80a0813a008805c80af816002c2011802c015d020c00d4019017f⟩, ⟨0x1a9a08003e41e00e605c02a010e018,49,0x7802a805300a480f101d6029002701960068038c094012a0076065401100190098002000c001c009006340a3813b026e05f80bd010c007e04d00448086032602a80a0813a008805c80af816002c2011802c015d020c00d4019017f⟩, ⟨0xd4d03e41e00e605c02a010e018,46,0x50802c02dc04b0069011b0234047006e819700f204a00950195004400640448086009802a80040018003801200c9818d028e04ec0a0813a026e01100bf817202be05800b08046006405f80bd010c00b005740830035⟩, ⟨0x6a681f20e605c02a010e018,47,0x90024014205f40158117024e066001d8195007e043003c817a02fc04dc09a01410274051c09d8128031a008800c8089010c064c02600aa0010006000e0048008805fc0b9015f02c00584023005802ba041801a8032⟩, ⟨0xdeb6a681f00f007302a00d006402480e0052024,18,0xc880430180064004780ae0154013008300c6026c051c0a4013b0088057c0b00161⟩, ⟨0x6f5b6160f803401900c204901c00c0052024,9,0x4301b202bc06a80b702cc05a00b380c6⟩, ⟨0x6a6833210007282e015a040,9,0x7802a805300a4815f02c00584094012a⟩, ⟨0xd8506602900b8050026412c0870340184092018,8,0x2402840410030011a00600718089⟩, ⟨0x35340e605c02a010e018,43,0x10c0b780dd0338067407580a4009c03000c8019b033406640430193017606340a40141027604e809b004402fe01180550032006805c8026004802be05800b0805802180574083003500f205e8063017e⟩, ⟨0x35342150a301a00cc06502b012406a0240078030010006,9,0x360042002c00a00010100004c0550141⟩, ⟨0x1ac6d4d04a42000f106082e015a0a303301940ac04901a80c004800c,19,0x554081015000b8005c00b019f00320070029804802be05800b0813a028004d804480aa⟩, ⟨0x6f5b3cc0f106082e015a0a3043010005a00d,8,0xec03f00490038003e00780250048⟩, ⟨0x1b66d856a6825210007c83c41d40c105c02b415009904301a804800c,23,0x19003280a10340022c0460086016202a802600e10168030c029804802060378083015f02c005840a0813a⟩, ⟨0x1a9a07302e0150018,43,0x2e803500da014c02bc06c01a2034206040a40147027204ec09b8044008a01280370053026002d007000c301bc03880cf00c602ce05f803c817a021801600ae8106015401200af816002c200d40190172⟩, ⟨0x36160e607201a4092029,3,0x2d40280051⟩, ⟨0x331810007c83c41cc0e405c02a41400990308164092018,20,0x19a0530097012f01e200cc075808e02f800d407a011201a6057807800df0212041c09280a8⟩, ⟨0x1bd7dc9ea681f20e607202e00b2018,28,0x29400b8036806c01ae03740d280a8015400d00b901000202057c0b00161027e034c0af00f001b6042404300ef01d8037c0d18032⟩, ⟨0xdebec2f5340f90730390170018,51,0x44003b8117016001c00c1007900c2018002f8041013a02d400d000e0024004c0048084010406980d2004f02cc00fc0b4801c009000d00af816002c205c800c013c02840448069815e01e004240838089010c03bc07600df034600c80550125⟩, ⟨0xdebea681f20e607203501800b805681a405a018,52,0x2420490031015301ee03940ac810401f600dc07f80fe00ca0030012007c0008000800d001b001000fc0b4801c02e4040404480aa001a057807800b8017e02e402880500090057c0b00161020e004805081a7010c03bc07600320030037c0d18079⟩, ⟨0x6f5f53410007c83981c80c005c02b40d2018,31,0x140050066012204580840058035005a400e0035006803bc0b1000d0090057c0b00161003002840be010901a603b00af00f001be068c01901a7⟩, ⟨0x37afa9a08003e41cc0e406002e00d2018,29,0x400cc002008b0057021806a40b4801c006a0218077800d0090057c0b00161003002840be010901a603b00af00f001be068c01901a7⟩, ⟨0x1bd7d4d07002000c105682a414005502480b4048008,8,0xca01cc002007e0010016c00c00df⟩, ⟨0x1bd7d636a6838010007c83c41820b805682a414006603201600aa024,36,0x18a02cc01e80c7003a021c04a80150078002804b0091021001600d5803f02d20070024015f02c005840a18144028c034c0af00f0021202240550012010c03bc00c00df⟩, ⟨0x1bd7d4d04001f20e607202e00d2018,46,0x9680ff02ea02c000d00080210015c08601ac035402840b8817c007e05a400e00340202034c0848089015405880d3800d0030057807801a6017002fc05c805100a00218077804802be05800b0810701d8037c01901a3⟩, ⟨0xdebea681f20e607202e00d2018,34,0xa5002e00da01b005680d701ba06b405c00bf0172014002880aa0090057c0b0016102e404fc0a300d302bc03c006d8109020e021807780ec01be068c01901a7⟩, ⟨0x6f5f61598c08003e41cc0e405c02a41400990340184092018,14,0x90082014206940be00180284034c0af00f0021203b006f8089⟩, ⟨0x6f5f5340f90730390170018,36,0x2e000b80378039007401e408b80dd035e00ec0d701a7007e05a40240035006805c8080010102be05800b08135027e050808481070112021807780ec01be068c01900aa⟩, ⟨0x6bd331814808003e41e40ea074035019c0cc05c02a41400990308150092018,10,0x19809e013a020400880970126027c00c00df⟩, ⟨0xdebebd353410007c83941700ad054809003000c,49,0x11300c605480a880e4006e05b0042800c00ca01fc0010004011400480d88123024405d40ba001c009000d007a0018020004040af816002c2050808900d302bc03c00838089010c03bc055012802c600ac0848105021e03b006f8032⟩, ⟨0xdebebd353410007c83941800b805682a4048018,24,0x4c045007a814a022c042002a0058001000800d9010f02d200d401a015f02c005840780018021203b006f8032⟩, ⟨0x6f5f5e9a9a08003e41ca0c005c02a4048018,35,0x320007817500b200680330008022c042002b810c036601e401f81690038012001a803402be05800b08018027a034c0af00f00212022404300ef01d8037c01900aa⟩, ⟨0x6f5f5e9a9a08003e41ca0b805682a4048018,26,0x2a80ce01f8042001b8058000c002001001b2021e04140af816002c20060069815e01e0042408380ec01be00c809401b4⟩, ⟨0x37afaf4d4d04001f20e505c02a4048018,33,0xcc025202c00ba801a0010042002b810c036a00fc0b4801c009000d00af816002c2040400c011201a605780780109020e022404300ef01d8037c01900aa⟩, ⟨0xd4d096449014008083e41e40f107503a0170038,15,0x1b401c812b00f204cc099011701ba00fc05501690090057c0b00161⟩, ⟨0x6f5f5340f907302e00d2018,25,0xbe036c0144006804802be05800b0801802bc021807781b7025006c0083810901d800c809f80f001be068c0b90035⟩, ⟨0x1bd7d7a6a682000f907282e0152018,24,0x2ea043c084017400ae01600038046036c058c00e00480068057c0b001610030034c0af00f0021203b006f8032⟩, ⟨0x37afaf5d4d04001f20e8060021c0ce04901c00a4048018,19,0xa40540039008401f402f8079007e02a80b48035006400d00af816002c204f009f8142⟩, ⟨0x353412808003a01ca0c105682a40d006701c00b4052024,7,0x11c033804001dc012402d80df⟩, ⟨0x6f5f53410007883a01ca0c105c02b41520a0034019c070024,17,0xe702ea032808400580376043c024015f02c0058407a013c01a6057807800df⟩, ⟨0x6f5f5340f907282e015206803380e0048018,31,0xb403380a8008e01080200061037806e805500480068057c0b00161020204f00a1008601de06e40db8128020e04240760032027e03c006f8035⟩, ⟨0x37afa9a07c8398170018,41,0x175021e04200ba005700b0001c02301bd014002f800801b9037000ac0db8128036002240430107021203bc055001c009000d401a015f02c005840b90018027e034c076003202bc03c006f81a3⟩, ⟨0xdebea682000e607203241800b805681a405a018,43,0x570067814a021c05d8049800202d4020c05200a102c403e007c80a801b805ac0b9805a0010016c055001c006805c809f80d3037c0310006804802be05800b0801802bc03c008e80ec01be068c0190079⟩, ⟨0x6f5f53410007303901920c005c02b40d2018,16,0xf401ec0268066022c01600df8079015405a4024015f02c0058401a81be⟩, ⟨0x6f5f53425d12404001e20e806803041700a004c822010e070,12,0x1cc05d407d011500e201d4064807e02be05800b08169⟩, ⟨0x6f5f5341c80e204001e40f107503a01cc0e406c832415a0a2050022010e070,11,0x3cc08680e9019e02c00ad80ff01fc02a80b4811d⟩, ⟨0xdebea682000f207403981c80c905c02b4058018,32,0xac009407b014f02b805d406680d0025c042c096812f038400a80ab815801fa00d00af816002c203d0080811201a60578078011d01d8037c0d18032⟩, ⟨0x37afa9a08003c41d80e806802e015a08804381c0058018,16,0xac0428012814e029a05700ad00e801ec033c0ba80320068057c0b00161⟩]
def os : List (Nat × Nat) := [(393,0x6c2b591a9a07883241700b0054021c1000790340194070018), (394,0x1a9a10805e02c008003c81c80d406803381600a0038), (395,0x1b0a05401e40c2059), (396,0xd4d03981c80c905c02a010e018), (397,0x6a681cc0e405c02a010e018), (398,0x6f5b53417007c83a81920c105c02a010e018), (399,0xdeb6c2f53412907c03241700ad04381a00c804001c00c005a018), (400,0xdeb6c2840a17807c039815006803301900c2038), (401,0x37ada9a12c05c01f00f003c01a00ce029), (402,0x37adb0ad4d03e01e00c905c02c0150087034019c070018), (403,0x6a681cc0c905c02a010e018), (404,0x6f5b616170078018405a029), (405,0xdeb6c2f5342090b805201f20e506402e015a08e043810005a018), (406,0x353410007c83c01cc0b8054021c0cc018), (407,0x1a9a08003e41e00e605c02a010e018), (408,0xd4d03e41e00e605c02a010e018), (409,0x6a681f20e605c02a010e018), (410,0xdeb6a681f00f007302a00d006402480e0052024), (411,0x6f5b6160f803401900c204901c00c0052024), (412,0x6a6833210007282e015a040), (413,0xd8506602900b8050026412c0870340184092018), (414,0x35340e605c02a010e018), (415,0x35342150a301a00cc06502b012406a0240078030010006), (416,0x1ac6d4d04a42000f106082e015a0a303301940ac04901a80c004800c), (417,0x6f5b3cc0f106082e015a0a3043010005a00d), (418,0x1b66d856a6825210007c83c41d40c105c02b415009904301a804800c), (419,0x1a9a07302e0150018), (420,0x36160e607201a4092029), (421,0x331810007c83c41cc0e405c02a41400990308164092018), (422,0x1bd7dc9ea681f20e607202e00b2018), (423,0xdebec2f5340f90730390170018), (424,0xdebea681f20e607203501800b805681a405a018), (425,0x6f5f53410007c83981c80c005c02b40d2018), (426,0x37afa9a08003e41cc0e406002e00d2018), (427,0x1bd7d4d07002000c105682a414005502480b4048008), (428,0x1bd7d636a6838010007c83c41820b805682a414006603201600aa024), (429,0x1bd7d4d04001f20e607202e00d2018), (430,0xdebea681f20e607202e00d2018), (431,0x6f5f61598c08003e41cc0e405c02a41400990340184092018), (432,0x6f5f5340f90730390170018), (433,0x6bd331814808003e41e40ea074035019c0cc05c02a41400990308150092018), (434,0xdebebd353410007c83941700ad054809003000c), (435,0xdebebd353410007c83941800b805682a4048018), (436,0x6f5f5e9a9a08003e41ca0c005c02a4048018), (437,0x6f5f5e9a9a08003e41ca0b805682a4048018), (438,0x37afaf4d4d04001f20e505c02a4048018), (439,0xd4d096449014008083e41e40f107503a0170038), (440,0x6f5f5340f907302e00d2018), (441,0x1bd7d7a6a682000f907282e0152018), (442,0x37afaf5d4d04001f20e8060021c0ce04901c00a4048018), (443,0x353412808003a01ca0c105682a40d006701c00b4052024), (444,0x6f5f53410007883a01ca0c105c02b41520a0034019c070024), (445,0x6f5f5340f907282e015206803380e0048018), (446,0x37afa9a07c8398170018), (447,0xdebea682000e607203241800b805681a405a018), (448,0x6f5f53410007303901920c005c02b40d2018), (449,0x6f5f53425d12404001e20e806803041700a004c822010e070), (450,0x6f5f5341c80e204001e40f107503a01cc0e406c832415a0a2050022010e070), (451,0xdebea682000f207403981c80c905c02b4058018), (452,0x37afa9a08003c41d80e806802e015a08804381c0058018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 393 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2db962cb145802b71594a8852926893107963c81e08ef875c3ac1cf0e5c72a3911c78e2470a3801bc0dd06c62d2146091042c1ea0f1876839a1700ae050823810c07603a41c00d806783381980c105c82b414c06a034814009e04e026813003e01d00e0030014007 else (if page<2 then 0x581ac0158eac155daae5550a9e54eaa3d50ea7753729754aea36502a7153869c04d9a6c935e9a94b8a4e126e925491a4291a48d0462230115a899429a010fe87e13ee9f3cf987c13c21d70e8a74339c9ce0dd26da35f9abcd2c6903211874c1c5fc2e79738b9a5c2 else 0x750ba81d3ee9d74a3a41d02e7e73839a5cd0e4f725b921c6ee33714b895c3ce1470837e1ad8d646abb549a7ad376983499a42d2068fb461a1acfd675b391948ca36513185886c4061c2fcd7d8bd75d82e6172eb8d5c42e196fcb775b6ada1696b375962c39614b07)) else (if page<5 then (if page<4 then 0x9864c2660b2b695aca96535299932466a3131708aec52228f10087f43f21cb0c4858428613f09d84dc26612508c837c13209704681fc0f603d005800bff9ffaff27f5bf71fa6fcd7e23e91f40f9a7c6be25ed4f397983c91e20ef37783ba9daced175abad1d66eb2 else 0xaef56f6b675a8ad3d69ab4b5a4ad1d68ab2b593ab8d5c2add566ab15586abd55caadd4e2a6d535a99d4bea5d51aa7753829b94d1a66532e985486a42d212907481a3f51be8c3408a00cff67f93fa9ee4f6a7af3c49e04efa7713b09ccce0268f34698dcc6a631315) else (if page<6 then 0xc53e29312d88cc45e21f10b884c41e2070e186fc30616708d843c13605afe377abbadd26e8772db965caae53727b925c8ee4171fb8f5c62e236fab7cdbe2db36b4b545a8ad436a0b465a2ad0967fb3dd9dece3661b30597ecbd64db1e589ec4b60dafed7c6bdf5e5 else 0x18b5c5a62cf1658afc5762b31578aa))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 41, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 361) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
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
theorem origin1Pg361 : ∀ k : Fin 2, 5934 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 5983 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (361+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 363) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg363 : ∀ k : Fin 2, 5983 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 6036 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (363+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 365) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg365 : ∀ k : Fin 1, 6088 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 6147 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (365+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 366) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg366 : ∀ k : Fin 2, 6147 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 6198 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (366+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 368) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg368 : ∀ k : Fin 4, 6198 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 6255 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (368+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 372) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg372 : ∀ k : Fin 21, 6255 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 6326 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (372+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 393) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6326, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs365 : i < 365
  · by_cases hs361 : i < 361
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs363 : i < 363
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
  · by_cases hs368 : i < 368
    · by_cases hs366 : i < 366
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
    · by_cases hs372 : i < 372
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8]
  by_cases h : i<6326
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6326 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6326) hj
    change Sat f (wantedMask (i-6326))
    rw [q]
    exact outGood f good _ hj
