import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x81008802400a0030010005, 0x6f5c0ca04d0120050010005, 0x6f5c4900650248084028005, 0x2a806402a005, 0x11402a005, 0xdeb83a01b00cd05481c4030005, 0x12806402a00f203b01680a4032005, 0xd4d69002680b401d80a4032005, 0x5200ca06102480a4032005, 0x37ae06502680d4032005, 0x5200f20680268124032005, 0x5200e206802a8124032005, 0x5200f20710328124032005, 0x1680a404a005, 0x1a80a404a005, 0x16806601d80a404a005, 0x3280a404a005, 0x11404a005, 0x25806c01d80b4052005, 0x96025806903280ec052005, 0x37afa9a12c04001f20f607403601700b704380ec052005, 0x342812c05600ec052005, 0x25807103280ec05a005, 0x33760a803280ec070005, 0x1bd712403300e20650308134076005, 0x26812408a005, 0x35e80d4066032008a005, 0x5200d0065028012408c005, 0x5c02980f006601c40d006502b013408e005, 0x2900790388154092005, 0x2900710328160092005, 0xd850330098005, 0x24c06601b00b804e006, 0x1fc0f807303041780b805b829814009f044021c080006, 0x34018c0b0053028012c08e046022010e006, 0x10e831814c096047022010e006, 0x114831814c096047022010e006, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0x1b0a0a403841b209903c8140052008, 0x5200d00500248118088008, 0x5200e206802c0124088008, 0x290110048014009, 0x42009, 0x7600b, 0x6f5f374055028013c088030012008003200c, 0x4200d, 0xd8503c81d40e806c03241600a0047022010e00d, 0x11a00d, 0x980430104042012, 0x76013, 0x4d016807901d80d4048014, 0x4c80e4032015, 0x6601c20b804c82200b2015, 0x12a015, 0x4d807c03801b80c804c016, 0x3b815c06e017, 0xd2004d02000f907403841b00b805a026411006501d80e0048018, 0x19ba0cc03601aa0b80500220076018, 0xcf40260076018, 0x1b0a11682e01400880438164092018, 0x1b00c605c029814009904b023810e018, 0xcc606601b00a004b025010e018, 0xd806302e014c0a004f826410e018, 0x54012807283601a00c905c02c01520a4050026410e018, 0x11883601700b5050026410e018, 0x45a0e806c03401920b8050026410e018, 0x6a68130018, 0x492018, 0x4c80e4042019, 0x104042019, 0x1c80dc052019, 0x3c80e4052019, 0x12e05e01000790328154070019, 0x2800790388104076019, 0x1400400104076019, 0x2c815c092019, 0xb0038010006102f015c0a0019, 0x2a00bc02000f207103681940b0019, 0x3c81840b2019, 0x1b407a03641780b805a8290132019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0xa2021, 0x142021, 0x1e40ea073039014407203501980c8022, 0x40a07203501980c8022, 0x41207203501980c8022, 0x76023, 0x4b00e204d01e00b4054024, 0x9a02d00e803c01c00d4064024, 0x5480a404e025, 0x3280b4052025, 0x3480e4052025, 0x5481a4052025, 0x14a025, 0x4d80ec03e01c00dc064026, 0x9640d2027, 0x14e027, 0xdb302a010c028, 0xd4d02a010e028, 0x5c02a410e028, 0xe405c02a410e028, 0x4b2028, 0x1c4062029, 0xf905c82a4076029, 0x2900790308124088029, 0x3881a4092029, 0x5c015207903881b00c2029, 0x3881a40ca029, 0x36cc0a303881a80d2029, 0x3c81c40d2029, 0x960152029, 0x7602b, 0x1ac07582d41600ad052010007602c, 0x2d807c036819009802c, 0x16c03a81b409802c, 0x11083b01780b005702b414802c, 0xd0a679c16202c, 0x4ba02c, 0x97015a02d, 0xd0a679c15c02e, 0x2a1097013c07602f, 0x3881bc09e02f, 0xd63685025c08f04381c4076030, 0xb803c0100071034019409a030, 0x76033, 0x2e807c03a81900a8034, 0x6a683680f305e02e0148034, 0xd20684c168034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x9904b81400600104076038, 0x33760f806001c4076038, 0x50018008002080f8078038, 0x6a682800c00388184078038, 0x5e010007903a01a00b0038, 0x9240b2039, 0x172039, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0xdc9e6e81f80ec07083401820b8056826411c088043818008203b, 0x2800c103c818408203b, 0x2800c0040018408203b, 0xfc04001f20f407083540c003b, 0x35340f803c01980c803b, 0x1a9a04301980c803b, 0x1a9acdd81980c803b, 0x1b92d4d01980c803b, 0x33760f806082e40ca03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0xcf4030414203b, 0x690337413406082e415203b, 0x19ba07c82e415203b, 0x1b93080838418203b, 0x7c836419203b, 0x8083e419203b, 0x6e4c1d603b, 0x6e4c1e603b, 0x33cc03b, 0x361603b, 0x36ce03b, 0x26412e09200c0040, 0x37261c006082f01700a003f01f00f0040, 0x1b930e003c41820bc05c02800f0040, 0xe004001820b505682a4140040, 0xe004001f20c105a82b4140040, 0x7001fe0c105e02e0140040, 0x6a68180040, 0x4081e40e2041, 0x1b9307582040e2041, 0x1b9307c02040e2041, 0x960182041, 0x3e41e6041, 0x18a045, 0x2c815c092047, 0x18e047, 0x6a68190048, 0xd8505201c20d904c81a00a0049, 0x1c40a2049, 0x3c81840b2049, 0x36141e00a404001fa0e106c034014009903c81a00c0049, 0x3841b00d506683241600a0046022010e04c, 0x3b01b80d006683101600a0047023011004c, 0x1c40a204d, 0x6a68452148064029813e08804381e40d004d, 0x96419a04d, 0x358c23007803981a00cc06302b811c04e, 0x6b1819c04e, 0x5c01e008003881b00d0050, 0x1ac806703300e2051, 0x6c281a8054, 0x2ec07e03c01dc0cc056, 0x6c281ac056, 0xd85072019a0c904381e40c2059, 0x1b2059, 0x1be05f, 0x7303901c007e03e01c80d4060, 0x25c12402e4132060, 0x4c825c05c82d4152060, 0x6cd81c0060, 0xa802e007903881b80d0061, 0x4081e40e2061, 0x1b9307c02040e2061, 0x1bd7cf407241c00d0051028011c061, 0xdebe6e84620e0068028011c061, 0x1b9203901a80cc064, 0x1b6605181a80cc064, 0x6cd81c8064, 0x6b182900e7063821c0d0065, 0x1d40da065, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1b6407503980d4066, 0x4081c40da069, 0x7881c40da069, 0x4081c40de069, 0xa84102069, 0x1d2069, 0x1da06d, 0xa801e2071, 0xdc96d941e4072, 0x1ea075, 0xf807581f80f8078, 0x1bc007e03e00f8078, 0x1f2079, 0x372610107883040fc07c, 0x6bd40fc07c, 0x6f041fc07e, 0x202081, 0x6a68144086, 0xd8502e0152086, 0x6a681ce086, 0x23007883a01ce0e40660324110087, 0x264112087, 0x2a4112087, 0x324112087, 0x970112087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x31c12e087, 0x1c1070833416a0b00568280132087, 0x7b03c41d00e706782dc132087, 0x146087, 0x5782a414e087, 0x5b82bc14e087, 0x7382dc14e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0x37ae1a907802e0152087, 0x67832418e087, 0x73832418e087, 0x73833c18e087, 0x8881d00e706c0340192087, 0x6a6b376087, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x114834019a0ad054828011c088, 0x114838419a0ad054828011c088, 0x11483c419a0b0056828011c088, 0x12406601b00b8050026412c088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x22207403601a00c9063028812408a, 0x353408b, 0x2b413a08d, 0x24807282b414a08d, 0x33415a08d, 0x9644520f007303381820b805a82bc15a0a6050027c12c08e, 0x8b41bc0be050027c12c08e, 0x3534093, 0x492098, 0x6a01d00b505682a414c099, 0x7c82e4152099, 0x6082e416a099, 0x7c8304172099, 0x708364192099, 0x7c83641aa099, 0x6082fc15e09f, 0x7f837c1ae09f, 0x7f83841be09f, 0xe004001820be05c02d415a0a0, 0x92438010006082f01700a0, 0x4420f207503981c80a2, 0x4580f207503981c80a2, 0x22107e83981c80a2, 0x6a6b3760a2, 0x1ce0a3, 0x13206d01e80bc05c02d41640a4, 0x5a82b41520a5, 0x7282b41520a5, 0x10e83e41e20e7067831816e0a6, 0x4b20a8, 0x2c415a0a9, 0x7c83041720a9, 0x7483941920a9, 0x7c83a41920a9, 0x7c83a41ca0a9, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x7883b41ca0ad, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x6c816c0b3, 0x7c83041720b5, 0x7c83d41aa0b5, 0x7e83d41ca0b5, 0x7c83dc1ce0b7, 0x7e02000f907a03a01b00b8, 0x8083e41c20c1, 0x7283541920c5, 0x3a41ca0c5, 0x7083641aa0c9, 0x3d80fc07803b41c80cc, 0x7083741aa0cd, 0x7e83741aa0cd, 0x3fc1de0df, 0x8002020fe07e03e01e00e0, 0x1ce0e5, 0x3b41d20e5, 0x7c83c41d20e5, 0x11083f81f80e5, 0x7c83c41d20e7, 0x5420f0, 0x1fa0f3, 0x1fe0f3, 0x410127, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x40816d, 0x37ae171, 0x408175, 0x410177, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4421ad, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4441c9, 0x4521c9, 0x4601e1, 0x4601ed, 0x4521f1, 0x4501f9, 0x4581f9, 0x4601f9, 0x450201, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x9944ba259, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x14006000ec052019, 0x12e05701b8076026, 0xfc03e41e20e506c02e016a03b, 0xd403e41ca0b805b82b4152087, 0xce03b, 0x4d016807903280ec052024, 0xd806802e016a0b0056829014009d04c821c058018, 0x37ac03b, 0x10007c839c19a0b50320180076018, 0x1f00e706001c40c803b, 0x2020e706001c40c803b, 0x738304076028, 0xe706803041680ad04701e00c803b, 0x78039c0e203b, 0xe706002d00e203b, 0xe706001c4076038, 0x1ce0c004081c407602d]
def ts : List Step := [⟨0x7382e0076028,13,0x7000ac016402d0187031006240a9813401f806280c580b3⟩, ⟨0x7383000e203b,30,0x10819500c602700cb0197001e067400c0081030401240c6819e012c06700cd80bb012e01ec0ae81610328000007e018a031602cc078019a⟩, ⟨0xe705c01c407602d,68,0x90002004f00fe020004e008a811102e405d406780990108023c011006c024000a4014002102b603d8075806300c2028400a000f0030029c05400a3014a025c03d819102b8029009981340002050c0550187017e00bc0310031006e005c000015d00f40614078019a010c01c80cc019f02bc06500c4018901f806280c580b3⟩, ⟨0x1ce07103200ec072024,65,0x320038034801a80d1019e04a807e8118022a041c00b017702ea05200ab80b601ec0278050818c01ee02a005381910148054c0998134028602a80c380bf030a0218039015e020201340250124027e00240af8017000003f00c4015d0328023c0260049030402040d0009601e006680cc019f031206280c580b3⟩, ⟨0xe703880ec072024,47,0x48001080240006039000a81a102c402900008185028602a80c3802f00c400c401b801700000574043007202bc06500c401010072042c081808f009801240cc019f031203f00c5018b016604900c1008103400258078019a⟩, ⟨0x7381c4076039,42,0x570016018805200ab80f6005c02780508067002600480d1008f0098013404a8049030402040d00096014e02a00c4819102c4065000000fc0314062c059818501e006680178198033e01880188037⟩, ⟨0x22907382a012c08e04401a00a004401d80e0060029,20,0x18800b408800c3004c01b0015815c02c40650000800001f806280c580b3005e01880188037⟩, ⟨0x7381c4076025,57,0xc401fa01d407701a40204032c02b8021023c046008a817702ea04900a00182020203d804080a10022004c0078012014e016402d00a8032202900a981330268050c0550187002e00000ae807a030a03c00cd008600e406600cf815e032806200c480fc0314062c05981a3⟩, ⟨0x39c0e203b,46,0x890174015c02dc0a2813f0188028404f019900ea01dc03c80ee005406940d1808600f401c800b802f017e0660055019f030a03c00cd000001f800dc0188062030e06200c4818a031602cc0c8815c02ba05780ca00a4⟩, ⟨0x6c2b3182040e083a01ca0d806803241400870120030010005,21,0x43000a00ec069000202960304082811b023805b80bc817402ec05d408e81230314062c0840100⟩, ⟨0x6c2b31822210203a01ca0d806803241400870120030010005,18,0x21800500760348001014b0182041408d811c02d805e008e81230314062c0840100⟩, ⟨0x9701f20e506803241820ad046821c076018,19,0x11409c8128023e06040c10040009205700ca00ae028602a80c38188031206280c580b3⟩, ⟨0x60821c0e206901d80a4048005,67,0x638076006b0256014005f812e0172051400481a90102018c01080570240047808a01a8034e00d00550143012e01ec0c3815f02c202900178031006e005c0ae808602bc06500c4018900e40160089805a00b203b803000af020002b80620075013c01e402f80b1016002840c5018b0166069808400a500c401dc0c880a3⟩, ⟨0x4381c40d203b01c00a4048005,66,0x228139023e03640c08114010002040d4001400bc00cc07680ea0080012402e0092031a024c05d81aa00be02b808000b10160031003000a1013c01d403b807901dc028c0528097013002c80c3819102b8058405201a6005e01880188037002e0574084008602bc06500c4018900e40160089818a031602cc02d0059⟩, ⟨0xf907803401920c005682a414c08701d80e0052024,32,0x1e401900a4808b02fc04940870047027a02b80398088030c02c80af8040031a061c0c4018901f2024802f005c017606280c580b302c2065004c0097⟩, ⟨0x7c03980f003b,13,0xf401f005640ad00f101d2029807980a70150028c0528191⟩, ⟨0x7903a81c80b8050022010e07102480ec030005,13,0x200082017c09880a3014a0188059819102c406500d30108⟩, ⟨0xd403e41ca0b805682a414c088,4,0x23404f809b813a⟩, ⟨0x60021c0e203b01c00a4048005,68,0x2080350012816a0184030c01d001d0040001007080bd035c03600d780c4021c06b00600073035a017802e80bc0080012402e0092031a024c05d80a70150028c05280970130061c0c8816102c402900d30001002e0574043015e031006240c5018b016601b0013807201fe03c00c2807a005406ac0178062006200dc0ae0194⟩, ⟨0x5c029814008e04381c40d006502480ec030005,18,0x8200d40084030806180d6003a00800630162032801000c38188031206280c580b3⟩, ⟨0x1a807c82e015a0a9053028011c08703881a00ca03b01c0090030005,28,0x1b0006801f0021024a001c057813d015c03100d880a70150028c052815f032806980d780ff009201000c38188031206280c580b3⟩, ⟨0x7303900c803b,10,0x7400b001c6028405180b40314062c0598191⟩, ⟨0x7c821c0e203b01c00a4048005,63,0x78010811702fa02740a5014600a20360069001d0040002800680c6018804f408d0136001206c80d981af014e02a005180a502c4058c0b301a6010c0578036002700e403fc09d001702ba02a80c38188021c02ac0d80189022606280c580b302be03c00c2807a005406ac0178062006200dc0ae0194⟩, ⟨0x3820e607082f01700b505682a41440a004702200ca04001d80b0032005,17,0x8a001604c0010807c022e05c40b7817502e606280c580b3032804e809b00e6⟩, ⟨0xe106082a410e07903881a00ca03b01c00a4032005,44,0x192053409000d20042013804380f9017006d40b30169034c0420043015e00e403fc09d00f0030a01e805501870156044c0278161027e00240af801703100624040801802ba03100070162032806280c580b3⟩, ⟨0x6082a410e07903881a00ca03b01c00a4032005,17,0x5300a801d806e80d8036c039805380a8014602940b30169032806980c2807a⟩, ⟨0x7c03041520a604381c40d003b01c00a4032005,52,0x2a402e805c014f02a006000ba80ca022c048001080d20018007c062014c02a804f00d981b7023404d809f8009009e05840b100a4010c057803900ff0274005c0ae80aa030e062008700ab0312044c0c5018b0166057c078018500f406500d681a6⟩, ⟨0x8703881900c203b01c00a4048005,61,0x1840104023401c007e0112006c0030094018e01d003b00de014e05980b480a102ca059c03000a30322029400f80c40278046809b813a002e06200ae810e01e0061403d006c004e01c805581b00312044c0af80ff005406ac0178062006200dc0ae01b30314062c0598162032806b40da01a6⟩, ⟨0x4381c40c803b01c00a4048005,64,0x198015c010811e022e04540b6803f018a036c0dc80d2003e0318062013c023404dc07381b300b2016805180b403220588052008602bc03fc09d001702ba02a808700ab0226057c078018500f406b40d30040037006d00d8006c004e01c8015002f00c400c401b815c032806ac0c38188031206280c580b3⟩, ⟨0x9641c80e1064830416a0ad054829811c08703880ec058018,40,0xfe05380908117026405b40b58119021e0408022005702f6064c023012900b2016805201a6021003fc09d00f0030a02a8055811302be06500248040030e06200c4818a031602cc09f8136⟩, ⟨0x21c0e203b01c00a4048005,57,0xd501280084072808700ec037406f80d8037603100d88192003003980dd01b8035a06d005580aa036003c00c2807a00d800a801381ab010c044c08400a70150028c052818702b805780af816602d202900d3002f00c400c401b8017031006240c5018b016605740ca0072⟩, ⟨0x10c07101d80e0052005,11,0x244051007301f6006404f80a90314062c0598191⟩, ⟨0x19ba13209701720b505481c4076038,11,0x24c06d00ab012e06240c5018b0166057c0b08194⟩, ⟨0x26412e0300076038,7,0x24005d818a031602cc0b08194⟩, ⟨0x6e4c1f00e506082e016a0b005682a414808804381c40d006002080ec070029,48,0x19002680bd00c401de011802280d000580174020005b009e02f80d68097013005700b0816202cc02900d3002f00c400c401b8113010c05780ca00720154061c0c401890314062c05980f0030a01e805680db01ce02d00518191⟩, ⟨0x6a02ec0f907282e015a0a904380ec070026,19,0xf4069806a007802380c800f5015002600440186016406240c5018b016606440b00194⟩, ⟨0x37260f807283041700b505802b41520a4044021c0e206802080ec070029,6,0x4d81c002c206500d681a6⟩, ⟨0xc105c02d415a0a9052021c0f207103401900c204402000ec058029,53,0xad01c002e00670173010a01fc041810c021a046809e00cd018801f4077807400ec0370053816202cc0290089808602bc01c805081b3034c0200059016500c0028c0c880a500c4040404080aa030e06200c4818a031602cc09f810e01e0061403d0194⟩, ⟨0x15207101d80e0052005,67,0x2140c70083019c0424086010602ee06e00978124009202b405a80db038607080d681c1021c06f8078018500ca01a003d00a4022602180af007200d2004c0508080016405a003080a500c4039c0d98012034c02d005181010154061c09f81bf01180040040800f002206f00de8191002e06200c4818a031602cc0ae8194⟩, ⟨0x13208843f00fe07883981ca0c105e02d415e0a404f826411008702000ec032006,18,0x8500230288063c09a8055028e05580550187031006240c5018b0166049c0b80171⟩, ⟨0x7101d80e0052005,81,0x5201bc055406a00db028404b00968151038a035c091012b0204032c02b8021023c05fc08c011502f801fc0bb817602ea05cc097812701ec0504092004902b0060405f81830272071009f80aa037e0404073808c010002040d980a100200044007801200d206f00430113037a01c800b80a700b2016805400a3016802c80c38188031206280c580b3032205740af0164032802900d30001⟩, ⟨0x60821c076028,10,0x55806f00dc044c0c4818a031602cc0af8194⟩, ⟨0x304076028,12,0x14404ec07d806d013e02a40e380b40314062c0598191⟩, ⟨0x3880ec070005,36,0xde02b002b009f0140038800c0081030201240d6804b0178017004900bb039001c40e3005900b4028c04b80980168061c0c401890314062c059819102ba05840ca01a6⟩, ⟨0x1b0a07c82a4132086,2,0x9300fb⟩, ⟨0x6001c4076038,32,0xcc00a80408078030201b409c81ca009200d8025803000b8024405d80370146025c04c00b402b805840ca00fa0152027c00001c9032206280c580b3⟩]
def os : List (Nat × Nat) := [(414,0x7382e0076028), (415,0x7383000e203b), (416,0xe705c01c407602d), (417,0x1ce07103200ec072024), (418,0xe703880ec072024), (419,0x7381c4076039), (420,0x22907382a012c08e04401a00a004401d80e0060029), (421,0x7381c4076025), (422,0x39c0e203b), (423,0x6c2b3182040e083a01ca0d806803241400870120030010005), (424,0x6c2b31822210203a01ca0d806803241400870120030010005), (425,0x9701f20e506803241820ad046821c076018), (426,0x60821c0e206901d80a4048005), (427,0x4381c40d203b01c00a4048005), (428,0xf907803401920c005682a414c08701d80e0052024), (429,0x7c03980f003b), (430,0x7903a81c80b8050022010e07102480ec030005), (431,0xd403e41ca0b805682a414c088), (432,0x60021c0e203b01c00a4048005), (433,0x5c029814008e04381c40d006502480ec030005), (434,0x1a807c82e015a0a9053028011c08703881a00ca03b01c0090030005), (435,0x7303900c803b), (436,0x7c821c0e203b01c00a4048005), (437,0x3820e607082f01700b505682a41440a004702200ca04001d80b0032005), (438,0xe106082a410e07903881a00ca03b01c00a4032005), (439,0x6082a410e07903881a00ca03b01c00a4032005), (440,0x7c03041520a604381c40d003b01c00a4032005), (441,0x8703881900c203b01c00a4048005), (442,0x4381c40c803b01c00a4048005), (443,0x9641c80e1064830416a0ad054829811c08703880ec058018), (444,0x21c0e203b01c00a4048005), (445,0x10c07101d80e0052005), (446,0x19ba13209701720b505481c4076038), (447,0x26412e0300076038), (448,0x6e4c1f00e506082e016a0b005682a414808804381c40d006002080ec070029), (449,0x6a02ec0f907282e015a0a904380ec070026), (450,0x37260f807283041700b505802b41520a4044021c0e206802080ec070029), (451,0xc105c02d415a0a9052021c0f207103401900c204402000ec058029), (452,0x15207101d80e0052005), (453,0x13208843f00fe07883981ca0c105e02d415e0a404f826411008702000ec032006), (454,0x7101d80e0052005), (455,0x60821c076028), (456,0x304076028), (457,0x3880ec070005), (458,0x1b0a07c82a4132086), (459,0x6001c4076038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 414 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x22790e48443fa1f98fc07a43ae1c48e1464031f1840b4456427f13a092c47e233113087843a21810a854c2a41510a4850c24e122090045c22c11408584101fc0f607483a01cc0d806102ec1740b805b82941460a004e826012c092046822c10807801b8098048021 else (if page<2 then 0x46aa2dd16a8ae450a2590f487743721b10a284241a1fc0f967a43d19e88f3e77e3be9d3ce8472d3959c94e4470c3831bbcdc26e036f9aecd6064f327186cbbc5b42d916b0b5258f2c59608aec5662b2953ca3651528113ec9a64c7247123090e48424091e88b8450 else 0x64531998c6c5b61b3069820c0c5f5afa17c4ba05cf2e75730b955c82e3d716b875c32e056f6b7a5bcaddd6e4b715b6ad9d6c4b615b02d7d6b8b535a92d4569cb4a5a4aba15baaba5512a7d538a9a53ea9e94dca4251f28f13dc9d94dda6e534699b4c7a5251c48e0)) else (if page<5 then (if page<4 then 0x90fc8764311fd8f6c7923731b18d3c68633b17e8bcc5d22c115c84e41e20ed068833c19a07b03c81dc0e205d0258113fc9fe2fdc7edbf05f70fb37d3be39eb6f297883c01de4ed57683afdd20e5b713b845bbcdce6ddb5b5ac2d1468433ed9f0cf266cb31d97ec8d else 0xad3564ab1f58babcd592ac353ba90547ea174fba72d38a9c14dda58d2b29574aaa4ed18a8bd454a26511687f4279cccd7e6af3489a0cce263b314973cb465972c59604afe5672b29554a8653329794aca1a5092839414a024f727593049664a924e926c92e445221) else (if page<6 then 0xca2e513287931c93e46f1bf8dec67e33b19b8ccc65e32b1658acc50621f10d885c42620f0e1864c2ee173095843c08e012fe37d8be8df12f7b7b0bd2ddfaefb775ba35d0ee7773ab9cdc82e3b6d0b67db1ad61688b3c596ac49609afc57d2bdf5dcaead742b6b5a8 else 0x3757baadd4eea3747b9ddcb6e2770fb7cd93ec4b579a9bd46e8a33db96dcb665ab2d1967cb2e5932a9953ca96537299949))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 13, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6522 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 397) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg397 : ∀ k : Fin 1, 6609 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6669 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (397+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 398) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg398 : ∀ k : Fin 1, 6669 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 6722 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (398+k.val)-6669) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 399) : 6669 ≤ seedRef (i) ∧ seedRef (i) < 6722 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-6669) := by
  have h := origin4Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6669 ≤ i) (hi : i < 6722) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-6669) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6669+(i-6669)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-6669) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg399 : ∀ k : Fin 2, 6777 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 6826 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (399+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 401) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6826 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-6777) := by
  have h := origin6Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6826) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-6777) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg401 : ∀ k : Fin 1, 6826 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6867 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (401+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 402) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg402 : ∀ k : Fin 2, 6912 ≤ seedRef (402+k.val) ∧ seedRef (402+k.val) < 6952 ∧ seedMask (402+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (402+k.val)-6912) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 402 ≤ i) (hi : i < 404) : 6912 ≤ seedRef (i) ∧ seedRef (i) < 6952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-6912) := by
  have h := origin9Pg402 ⟨i-402,by omega⟩
  rw [show 402+(i-402)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6912 ≤ i) (hi : i < 6952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-6912) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6912+(i-6912)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-6912) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg404 : ∀ k : Fin 10, 7035 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 7084 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (404+k.val)-7035) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 414) : 7035 ≤ seedRef (i) ∧ seedRef (i) < 7084 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7035) := by
  have h := origin12Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7035 ≤ i) (hi : i < 7084) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-7035) := by
  simpa only [show 7035+(i-7035)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt12 (i-7035) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7084, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs399 : i < 399
  · by_cases hs397 : i < 397
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs398 : i < 398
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
  · by_cases hs402 : i < 402
    · by_cases hs401 : i < 401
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
    · by_cases hs404 : i < 404
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State13]
  by_cases h : i<7084
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7084 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7084) hj
    change Sat f (wantedMask (i-7084))
    rw [q]
    exact outGood f good _ hj
