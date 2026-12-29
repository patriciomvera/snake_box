import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xdeb815409202400c8030010006, 0x1bd7d8503501a20450120050010006, 0x37af9e6150096019c0cc05402600d00500180064010006, 0x1bd715009904b0248038812408a030010007c010006, 0xb401a006, 0x11401a006, 0xe806402a006, 0xd85679829010007c83c01d20d806a83041700b705a82a014006802480d8032006, 0x1a9a06602000d006102c014009e04d02480c0040006, 0x1680a404a006, 0x1a80a404a006, 0x4900e006000a404a006, 0x11404a006, 0xf807303041780b805b829814009f044021c080006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x29006802c0134092006, 0x53019806c030815409a006, 0x37ae0ad05401a00a004701680a4040007, 0x10e007, 0xdeb81c40c202d0100038018008, 0xdeb8a804c82581240140098030010007c018008, 0xdeb813c09a030010007c018008, 0x6f5c1c008003081600a0030010007c018008, 0x67982f20c004001400820380168080018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0x1bd7d630330190030016808001c008, 0x19e608c027c12e08702c008003a008, 0x52009, 0x4b015803c01680a804800c, 0x12e096025808101e00b404800c, 0x11a00d, 0x2f813c08e00f, 0x5200d0058028013409200f, 0x11e00f, 0x460130058010006402c014, 0x6f5c0aa04d01e008003a014, 0x12a015, 0x12e017, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x33cc25c0cc06501700b404e026410e018, 0x8b41b00d505c026410e018, 0x6a68130018, 0x3a01ca0d806803241700b00548280132018, 0x6798142018, 0x492018, 0x1c80d4052019, 0x1c80dc052019, 0xd4d03e415a0a303800e4052019, 0x3c80e4052019, 0x5200ca0610268124052019, 0xcf30104072019, 0x25c0700164072019, 0x308164092019, 0x5801c00800308170092019, 0x6a6803c01c, 0x2b807c02e815009801c, 0x679813801c, 0x12e09202580e003600b404801d, 0xcf3028813c01e, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x4001e40e406a034019c0c204901c00c0052024, 0xdeb6e482000f107303401700ad05482200f207003401980c805801c00c0052024, 0x5681b405a025, 0x1a9a04c821c05a025, 0x14a025, 0x3380bc052027, 0x35340c105f819c052027, 0x1bc0ce027, 0x14e027, 0x6798170028, 0x1b6715005c0100071033814005a029, 0x2580b803c01000710328140060029, 0x960062029, 0x29007102c0124088029, 0x14809402a00d006702c0140092029, 0x37adb93d4d03e01c00c00548184092029, 0x6f5b727b0a15003e01e20e00548184092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0x1b0b07801a4092029, 0x1bd607c01a4092029, 0xb803c0100071036019c0a0029, 0x35ea2580b803c00c2029, 0x3881a40ce029, 0x12805382940d0029, 0x28c0d2029, 0x4a805c02b, 0x11083b01780b005702b414802c, 0x6a6815802c, 0x4ba02c, 0x5681b407a02d, 0x5c01e008003881a009a02d, 0x6e4c2e00f807802000f0071034019c0a002d, 0xd8583c01d608003881a00a002d, 0x56829411a02d, 0x7682b411a02d, 0x68481a00be05802b014c0a0047023011002e, 0x70417c0af056029811c02e, 0x684815c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0x82031, 0x1bd6078833410e031, 0x3c41a2031, 0x8c04441b40ca04001fa0f707a03a01ca0d906082e016e0b50500260080034, 0x6a681fa0f905c028c080034, 0x353425d11088743e010007883a01a00bc05c02880e0034, 0xda03d01780b805a8290128034, 0x2a00da03941aa0bc05c02d4128034, 0x4420f805e02e016a0b0056828c130034, 0x6d03280f406a02e016a0b20568290130034, 0x6a6b3cc25808003041700b7056828c132034, 0x11083f81f20b805a82b4146034, 0x6d01e80bc05c02d4146034, 0x6a683680f305e02e0148034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0x2f008003c81cc0b0038, 0x9240b2039, 0x17a03d, 0x33cc1c008003041700b705a8280132040, 0x46022108003e41e40ea07403601820b805a8288140040, 0xe004001f20c105a82b4140040, 0x36ce0f907903a01b00c105b82d4140040, 0x7001820be05e02e0140040, 0x6a6838010005e02e0140040, 0x1fe0f906082dc146040, 0x35359e611807002000f207502e015a040, 0x6a68180040, 0x974182041, 0x29006802c0140092044, 0x18a045, 0x29006802c0140092046, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3081640ae049, 0x29006803381840ae049, 0x3c81840b2049, 0xd6307201ca0c9054821c09c04c, 0x8c01dc0ec06f037019e0cd063031009c04c, 0x2d807c03801b40c804c, 0x3b01d00cd06483101600a0047023010e04c, 0x358c0e807283241600ad050023810e04c, 0x3a01ca0d006683241880b0056828010e04c, 0x8b41d80dc066831011804c, 0x6b1819804c, 0x1840a204d, 0x6c2819c04e, 0x1840a204f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0xf004001c40d6050, 0x1c40c2051, 0x7f83c419e0cd064821c0e0051, 0x1a2051, 0x1b0a06c82640ac054, 0x6c281a8054, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x36159e6047821c0c205f, 0x1be05f, 0x3534060, 0xd6383e01e40f007002040c8061, 0x6c2c4b00fe07e03c00d0061, 0x4081f40e2061, 0x4081fc0e2061, 0x36160e607202040e2061, 0x1b9307c02040e2061, 0x37260fe07e02040e2061, 0x35340f80780218102061, 0x36160fe07e03c0102061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0xd8503e4192061, 0x1b9203901a80cc064, 0x1e00e607201c00cc064, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0xeb03f01f00cc064, 0x1b0b07303900cc064, 0x162064, 0x37240f207503981c8064, 0xd9c6c2c1c8064, 0x1ca065, 0x1b66d9b83940d4066, 0x1b0b07803980e0066, 0x1bd607c03980f0066, 0xe6067, 0x7882040e2069, 0xa84102069, 0x1d2069, 0xdb36ce41d406a, 0x37ac06b, 0x7882040e206d, 0x1da06d, 0x1de06f, 0x1f00f007303900f0070, 0x1b3707c03c00f0070, 0x67984ba1c108003c41d00d0060822010e070, 0x2000f107283401700ad0548298110070, 0x4421f00db04001f80f106803041700b7053028812c070, 0xf804001e20e506802b4152070, 0x7c02000f10728334152070, 0x36ca10107c83c8182070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x3e010007883ac1a0070, 0x1b0b07803981c8070, 0x542070, 0x1b0b07c0380102071, 0xa801e2071, 0xfa073, 0x1bd608083c4182073, 0x1bc007e03e00f8078, 0x3cc10c078, 0x1b6708083c8182078, 0x1b0b07c03981c8078, 0x1bd607f03f01f0078, 0xde06e4c1f0078, 0xdc983ac0fc07c, 0x6f041fc07e, 0x202081, 0x6a68144086, 0x152086, 0x6a681ca086, 0x3724086, 0x324112087, 0x8a41a00b0050025c118087, 0x8841d80bc056829011e087, 0x2bc11e087, 0x33c11e087, 0x6b826412e087, 0x8741f00e605f02e016e0a6050027c132087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82bc14e087, 0x31c14e087, 0x12c02e0152087, 0x8a41a00b00500238118088, 0x8a41e20cd056828011c088, 0xd403a01700b00548298148088, 0x152089, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x5a8274132095, 0x6a82d413a095, 0x6c835418a095, 0x6e83641aa095, 0xdb03fc1f20be05c02dc14c096, 0x36c0f305c02dc14c096, 0xeb07481ec0f206f035c18c096, 0x7b82dc166097, 0x492098, 0x7c8364192099, 0x679813c09c, 0x7002000c105f02f01700a0, 0x6a681820a1, 0x4440f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x1ca0a3, 0x8841e80ec07403941880a4, 0x8a41e80ec07403941880a4, 0x8b02020fd07403941880a4, 0x11083e41d80e8072835419a0a4, 0x7282b41520a5, 0x7282d415a0a5, 0x124039416a0a5, 0x150039416a0a5, 0x3b41ca0a5, 0x36c0f305f02e016e0a6, 0x3c01580a8, 0x7a01e00e907303901900a8, 0x7a01f00f007483981900a8, 0x4b20a8, 0x7883a41ca0a9, 0x4ba0ac, 0x6082f416a0ad, 0x8881fa0e8072831016a0ad, 0x11083b01d00e506a832416a0ad, 0x76839419a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x1820b1, 0x4ca0b4, 0x7a83941aa0b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7f83e41ee0b7, 0x7e02000f907b03a01aa0b8, 0x7e02000f907b03d01d00b8, 0x8842000fd07a03b01b80bc, 0x26412e09201c00c0, 0x1bd6d8584041e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7283341920c5, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7c83c41d20c9, 0x34419e0cd, 0x3c41a20cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x3c41a20cf, 0xcf309701e20d1, 0x3fc1de0df, 0x3b41d20e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x1e60e5, 0x11803f81f80e5, 0x22c07f03f01e40ea, 0x23007f03f01e40ea, 0x22107e03dc1e40ef, 0x5420f0, 0x1ea0f3, 0x1ee0f3, 0x37ae119, 0x41a129, 0x432129, 0x37ae129, 0x43212b, 0x41812d, 0x43212d, 0x37ae12d, 0x418141, 0x422149, 0x430149, 0x37ae149, 0x37ae14d, 0x41815d, 0x418161, 0x420161, 0x37ae161, 0x41816d, 0x37ae171, 0x442195, 0x438199, 0x440199, 0x462199, 0x4581a9, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4421d3, 0x43a1d7, 0x4521e9, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x37adbc1, 0x35340e1, 0x1f00f007301e00e0066, 0xdebea684440a804c821c0e205802480c005a029, 0x1bd7d4d030417e0b70510140018008, 0x12c08a42000f907883a01ca0d406402d415a070, 0x37ac10107c03c4182078, 0x1c108003c81e20e80730390144070, 0x1a9a07302e0072018, 0x37afac8d4d03a01ca0ad050023c018008, 0x6f5b6160f803401900c204901c00c0052024, 0x1a9a07302e0150018, 0x36160e607201a4092029, 0x1bd7d4d0398170018, 0x1a9a0a482000f206a03401600a0038, 0x1a9a0730390170018, 0x1a1208003a01ca0c105c02a4080031, 0xdeb6a681ca0b80548204070018, 0x12c86a41ca0d006682b41520a0, 0xa081c80d406803201600a004901c00c0052024, 0x1a9a07c8398170018, 0x1a9a0780398170018, 0x37adb0bd4d03e01d00c905482000e006402c00e0052018, 0x10682000f206a03301900b0038, 0x1bd6d856a684900f807883981ca0d906482a414009904001c00cc038, 0x6a68490140060020007002f, 0xd4d09202800e806803001700af0548280100038, 0xdeb6a681f00f107283241700a90338140070018]
def ts : List Step := [⟨0x1a9a0730324170018,56,0x23804600160144020404940be816b02d0053c04d009c02ee05d80bc0175014c03d00a18139012e028004f00a1013e069c0d20187034402ac017813c015e013c018802e006006100c281860296053406100c5033a06640ca01a001c0060c07e00ed024806840cd8197⟩, ⟨0x6f5b617a9a07c03c41ca0b80548200092038,25,0x19c00e00658006808e026c066804b005501d0062c0c6801501da063006700c50248024c057805b009e06100c28186⟩, ⟨0x1a9a12403a01a00c005c02a414008003901a80d006402c0124070024,12,0xda06980d2819f00e002300278184030a061804980af⟩, ⟨0x361414808003c41ca0b805482640d00670308160092018,17,0x2d02fe02a005480d80020027804a808e00240054070018301f803b40498187⟩, ⟨0x6a6825812a08003c41ca0d006082e01520a0047019c04e024,24,0x40020c0110063022001b0035806100da0354026004b009c013c0c20185030c040006100c501c0060c07e00ed⟩, ⟨0x6f5b5340f807883941a00b805481e00ce05802480e0048018,34,0xce0070008806b0056804202c805640ad815702bc057c0d581920354010c0c68031005c00c007680ce018a049004980af00b6013c0c20185030c06a40ce80c9⟩, ⟨0x1b0ad4d03c41a20800340160092006,10,0x480a0013c05140a100720086024c0578187⟩, ⟨0x1bd6d4d03e01e20e505c02a40f006702c0124070018,34,0x3100f902f8049806a80d7025401f80c9006300160030024804a035a06b80c68031005c040000a80c2018a03800c180fc01da016c0278184030a06180d4819d⟩, ⟨0x1a9a12406a01d00c005c02c01520a404001a0070024,16,0x2ac057402201a5009c01b807f80f8009e06100c2818601da0400038008c⟩, ⟨0xd4d09203500e807283001700a904001a0070024,12,0x26a04b4092811d023406c00c6818301f803b406100c5⟩, ⟨0x6f584421f00eb06a02000f807883941ae0d005c02a412c078,20,0x21603ec0a380ff01ce054408f014c01b60368080014d01840314070018301f803b40920179⟩, ⟨0x1bd6d4d08c04421f00eb07003500f807883941ae0c105c02a412c078,11,0x22c0468125028c06c80c90184030a06180a5814d⟩, ⟨0x1a9a07302e00f0018,41,0x1b1001806cc0bd00f502fe05cc0b6016b02d205a8055002a005602500d780c8015e0634018802e0060040000a80ed0248016c0278184030a06180d48092035006840d0019d033606640cb8194⟩, ⟨0xd4d09201d00e506803341800b8054828010007903501a0092038,24,0xc600680cf0081036206a80460043003e013c0c20185030c03f00628006001a02380cd0093012c02bc00a80ed⟩, ⟨0x1a9a07302e00cc018,58,0x1f003c00c6049404c8041008e05980b1816202b4038807081a30178010c08000c501c001580c180fc031a0040006808e00e206d404f00120334024c0c381ae012c02bc0d4801501da06d002d804f034002480d40124034206740cd80ce0332065c0ca0030030806140c30031⟩, ⟨0xd4d0398170018,32,0x8c03240db0071001a02780470012033402580da01870352016c0498092035006840d0019d033603380cc801501da065c0ca00af009e06100c28186⟩, ⟨0x36160f00730390102061,2,0x6e80b4⟩, ⟨0x1e00e607201a4092029,4,0x17a016402b8058⟩, ⟨0x6f5f5342220fc07a03680f907803981c80bc05c02a0102034,39,0x44803e0154018004bc09900b2016602a405e801000220050047009000a806e401c80930242024805d8043009e06100c28186036e05600b0007e024001900c10152024603ac0dc00af⟩, ⟨0x1bd7d4d03c01cc0e405c02a0102039,33,0xe301d4044c08a00b2016603dc06900b7037402bc01a817102da05c00bd8172030005d004480eb02220498090008c006e01f801901b7009e06100c28186⟩, ⟨0x2220fc03e41e00e506483101700b705a82a0102061,9,0xb80262049c099813f017404800758130⟩, ⟨0x37afb0bd4d03e41e00e605c02a0102039,74,0x560040026804ac057014e0208042401f802900080098086818f009c031c022805400b406340ac015502c00594029007f02dc05bc01c801c0086064004980920378023c000002800ec04c008e816d02e000280c0017402e202240758111024c048003f0032015e023001b8080006606dc08a8005002a03b80dd806403040548091801f009e06100c28186⟩, ⟨0x1bd7d4d03e41e00e605c02a0102039,55,0x42000400cc013a040c08c8129013c02a40c381bd001e000404901bc011e00000140076026002bc00f8160010000cc0b9817102da05c00c00174011203ac08881260240023001b811d00fc00c80db800a009e06100c28186000a005407701bb00c806080a90123⟩, ⟨0x36160f80780380102078,3,0x34c06f8189⟩, ⟨0x36142210a603a01ca0c905a82b411a06c030813405a006,5,0xa90250004c0350103⟩, ⟨0x1bd7d856a684420e8072832416a0ad046813405a019,17,0x270152001c0328128007a07000350101030806140c30043015e058400a80ee⟩, ⟨0x37afb0ad646b1b5342a012c08a444221d07c03a01cc0e506482e015a039,42,0x7b010d01f400fc037806d0030006c050013b027403f40e08190013e026c0ca8043015e007c0290080006601fc03f0032009e04b0088808c006e06dc0c20185030c0454002801500c8060807800ee⟩, ⟨0x1bd7d4d03c01cc0c905c02a0102039,62,0x100fd020c04040878000001c00a002700f200ec01140a4014a01980708078001f02b0014804000330258062002e816702e405bc0b68170011203ac08881260240023001b811d00fc00c80050005002a03b8032018202a4048c05800c5015e05340dd81bf037c00d40278184030a06180db818d⟩, ⟨0xdebea681e00e605c02a0102039,51,0x4a404f0117001e023c0000028025c01dc0548001024402480e181bf016006f8002800a002a0474077014d018a06ec0bd816d02e405c004480eb015e063400f803502220498090008c006e01f801901b7009e06100c2818600c806080a90123⟩, ⟨0x1b0b12c05c01e00e607202000c2029,14,0x3400cd00a0017806200c100a2029005280dd00a401900c10152⟩, ⟨0x6f5f5340f907803981c80a80500200052019,46,0x5c81410130028006800d10046009405100a3013c005805e80ae001e0044003008f00280244056005400840238048003a037200e404980920176061c0e28043015e063400f815802c005940b3812000c806080a90123⟩, ⟨0x6f5f66fa9a07c83c01ca0c905c02dc15a08e04001e00e206902000d006000c,44,0x208043001f80ae026601e400c8042030005b40b4013d021c02ac0ba016f02e0021c0728088018c064002f00a4014a010c057818d003e013c0c20185030c059408881260118053408a811d02a404c003f013f⟩, ⟨0x353410007c83941920bc05c02dc080034,21,0x14e00e604c40870133010a06000b6816802e205d00b80089022202300a5814d022a04c003f013f⟩, ⟨0x6f5f617a9a12c03e41e00e506482e016e0ad04001e0080034,31,0x2c40e38138026e03640e40195027e007c0290111024c023003f018800ba02bc0b3804f030806140c3014d000a00540770064030405480c4818a⟩, ⟨0xdebea681780b8051021c10004901c80c003200c,28,0x20800780b7803f007602b80440019008400700c800390126010c057818d003e05540b280800066013c088808c006e06100c28186⟩, ⟨0xdebea681f20f007302e0150039,31,0x72405d00920394001400a80ee022a07180578052006a02000198111024c0480046003700fc00c80db804f030806140c300640304054809181c4⟩, ⟨0x37ae0f807803981c80a804001e00c2029,18,0x22804d0090028c02e005e017c014405280d202b0059c029012000c806080a90123⟩, ⟨0x361617007c03c0100078032018405a029,7,0x19c052805e01a602fc0c58189⟩, ⟨0x37afb0ad646a6854025807c03a01cc0e506482e015a039,32,0x38405bc0b901700110064004f809b032a02bc00f8080006604b00888126011800dc03f0032036e013c0c20185030c0454002801501dc01900c10187⟩, ⟨0x1bd7d4d09904b00f004001c40d0039018007c018008,12,0x104005c00c8066014a010c057818d02ce01900c10152⟩, ⟨0x6f5f5340f007302e0150039,68,0x6041409d813a014e01d807e816d02e405c0079808800da0130025818e039e040401f810f001c0138022814a019807380e680f001240728002800a002a04740770115018a07300e581c400c80620093018200ba04800a900af003e05600b38052024600d4040003300fe01f8019004f025804440460037036e06100c28186⟩, ⟨0xd85ea684ba22110e87c02000f107303901780b805101c00d2034,9,0x13c012401d40cc00cc009e06100c28186⟩, ⟨0x33cc25d0e084001f20f1064830410e070,4,0x1a803c00a0013c⟩, ⟨0x37afb0bd4d03e41cc0e405c02a0102039,38,0x60801100a8023801c8093012407480e8801502fc03b00b7817202e000d00430126024a060806f00b4015e05600b0012300fc00c80278111011800dc0db8184030a06180e800eb⟩, ⟨0x38210007c83c41cc0e405c01a4092029,9,0x13302a8054c0c9805900c003300c00174⟩, ⟨0x37afa9a11086d81cc0e405c02a010e08103881a0092039,35,0x13808f80c3008a03000c800b6001a004400301130228005407b801f00a4048c0460037010000cc0470054009e06100c281860126056001c81b702c002cc05900af⟩, ⟨0x4420f906082e016e0b5056828c080034,2,0x3d808a⟩, ⟨0x37afa9a07c83981c80b805682a0102039,48,0x1ac03c402701030284011404f000d0024075400a811301d8075804701d402dc05f80b7817202e002180ac016000a4048c040003300fc00c8027812c0222023001b8184030a06180e800eb030e024c01c80920176074c05781b7⟩, ⟨0x1bd7d4d03e41cc0e405c02a0102039,41,0x150011401d007480e401d803bc0c7817102e802c8059808401bc04340c1018100c604940eb8039012402ec0e980af00a4048c01a8080006601f8019004f0222023001b81b7030806140c300eb⟩, ⟨0xd4d096044221d0f803c41a00bc05c02040d2034,11,0x60803a80cb01940180066004f030806140c300eb⟩, ⟨0x11083e01cc0e404081e00e2061,9,0xe301d4044c08a00f701de02d405900b3⟩, ⟨0xd4d08a44441b60da04a01d40e607203401700ad04381a007202d,21,0x10a01e2017c034807d022403dc040003302580444093008c006e01f801901b7009e06100c28186⟩, ⟨0xd4d09602500f807883981c80d005c02b4102039,35,0x1e003d00ec03b601900c100dc01bc07680ec816e02fc05b40b8816f02e405c00448126015e00d4040003300fc00c8027812c0222023001b81b7030806140c300eb⟩, ⟨0x1a9a12e09601f00e607202e0102039,22,0xb801da010803780868182030202bc01a8080006601f8019004f0222023001b81b7030806140c300eb⟩, ⟨0xdebea681cc0e405c02a0102039,32,0xb002f801200360072007404f0092028404f005381dc024a01900ee818701cc076002180af003e05600b00052024600d40278184030a06180db81d0⟩, ⟨0x1a9a12c05202000f907883941700b70568100068019,31,0x644029810700ec00e4047808502da024808b017402e405c00e4011b010c049809500af009e06100c28186022202300a5814d022a0524098007e⟩, ⟨0x37afa9a07c83c41ca0b80540204072019,36,0x124063c0e401710106021001080de021a0014005003803040604031812503be06340ae016000a4048c040003300fc00c80278111011800dc0c20185030c03ac00a80ee⟩, ⟨0x353422911085301f00f1072832416a0b0056828011c081,19,0x4c04d80a9030e033c06f80fe01b404a0078013e027802bc0c680eb002a03b8095017e⟩]
def os : List (Nat × Nat) := [(424,0x1a9a0730324170018), (425,0x6f5b617a9a07c03c41ca0b80548200092038), (426,0x1a9a12403a01a00c005c02a414008003901a80d006402c0124070024), (427,0x361414808003c41ca0b805482640d00670308160092018), (428,0x6a6825812a08003c41ca0d006082e01520a0047019c04e024), (429,0x6f5b5340f807883941a00b805481e00ce05802480e0048018), (430,0x1b0ad4d03c41a20800340160092006), (431,0x1bd6d4d03e01e20e505c02a40f006702c0124070018), (432,0x1a9a12406a01d00c005c02c01520a404001a0070024), (433,0xd4d09203500e807283001700a904001a0070024), (434,0x6f584421f00eb06a02000f807883941ae0d005c02a412c078), (435,0x1bd6d4d08c04421f00eb07003500f807883941ae0c105c02a412c078), (436,0x1a9a07302e00f0018), (437,0xd4d09201d00e506803341800b8054828010007903501a0092038), (438,0x1a9a07302e00cc018), (439,0xd4d0398170018), (440,0x36160f00730390102061), (441,0x1e00e607201a4092029), (442,0x6f5f5342220fc07a03680f907803981c80bc05c02a0102034), (443,0x1bd7d4d03c01cc0e405c02a0102039), (444,0x2220fc03e41e00e506483101700b705a82a0102061), (445,0x37afb0bd4d03e41e00e605c02a0102039), (446,0x1bd7d4d03e41e00e605c02a0102039), (447,0x36160f80780380102078), (448,0x36142210a603a01ca0c905a82b411a06c030813405a006), (449,0x1bd7d856a684420e8072832416a0ad046813405a019), (450,0x37afb0ad646b1b5342a012c08a444221d07c03a01cc0e506482e015a039), (451,0x1bd7d4d03c01cc0c905c02a0102039), (452,0xdebea681e00e605c02a0102039), (453,0x1b0b12c05c01e00e607202000c2029), (454,0x6f5f5340f907803981c80a80500200052019), (455,0x6f5f66fa9a07c83c01ca0c905c02dc15a08e04001e00e206902000d006000c), (456,0x353410007c83941920bc05c02dc080034), (457,0x6f5f617a9a12c03e41e00e506482e016e0ad04001e0080034), (458,0xdebea681780b8051021c10004901c80c003200c), (459,0xdebea681f20f007302e0150039), (460,0x37ae0f807803981c80a804001e00c2029), (461,0x361617007c03c0100078032018405a029), (462,0x37afb0ad646a6854025807c03a01cc0e506482e015a039), (463,0x1bd7d4d09904b00f004001c40d0039018007c018008), (464,0x6f5f5340f007302e0150039), (465,0xd85ea684ba22110e87c02000f107303901780b805101c00d2034), (466,0x33cc25d0e084001f20f1064830410e070), (467,0x37afb0bd4d03e41cc0e405c02a0102039), (468,0x38210007c83c41cc0e405c01a4092029), (469,0x37afa9a11086d81cc0e405c02a010e08103881a0092039), (470,0x4420f906082e016e0b5056828c080034), (471,0x37afa9a07c83981c80b805682a0102039), (472,0x1bd7d4d03e41cc0e405c02a0102039), (473,0xd4d096044221d0f803c41a00bc05c02040d2034), (474,0x11083e01cc0e404081e00e2061), (475,0xd4d08a44441b60da04a01d40e607203401700ad04381a007202d), (476,0xd4d09602500f807883981c80d005c02b4102039), (477,0x1a9a12e09601f00e607202e0102039), (478,0xdebea681cc0e405c02a0102039), (479,0x1a9a12c05202000f907883941700b70568100068019), (480,0x37afa9a07c83c41ca0b80540204072019), (481,0x353422911085301f00f1072832416a0b0056828011c081)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 424 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x281135c9a24cd26211fc8f846723210b085042721090787963c81df8ef871a37a1a18d086142d2138092448823811987a83781ab0b8055c28e14209c84d8256129094043c2180f8070036c19e0ce066032415a0a8050828013608f032813c09c032018009c02800c else (if page<2 then 0x49c24dd26692e495a49123e91e48c24291ea8e9471234d19a8c444e226913288443ca12908e83541820a10247e13ee9f5cf4a7843b89daceca75b3a69d2ce907453a19d08e827363971b68da06bc3481988cbc64d32018a0c3a61c2e8173cb885c22db9634b16589 else 0x72fb975cb0e4e71e38ddc66e267103845c1ee0e704b821c0adfa6fc35d5ae2d6e6b234dda42d0e67eb3c99c8cd66673335948ca362030e1826c015fcafd97cebce5e62e55718b8a5bf2da1696b35599ac39600aa854f2a5150ea8053e29d54d0a594fea775368971)) else (if page<5 then (if page<4 then 0x8a544fe25910087a43c61db0e6872c2ea1610a184ec26a0ef072826411a07f03d80f405e010ffd7fd3fc5fd8fe17ef3f35f96fc47d83e95f30f947c83e35eeaf497a0bcb1e48f107843c11df8ef37773ba9dbaed1767bb25d64e9f74e3a5dd28e8073eb9f1cd0e61 else 0xa66d33298d4c2a5fd2fa92b485a4252068df45aa26d0e285b41ca0cd0628113fc9eecf727b33d29e7cf227893b39c04df26f53789af4d5a6a53519a74d1e68133e99dcce664b30e986cc265e32e0952ca724c524f920c8ce465228912c8724211bf8d8468e343170) else (if page<6 then 0xb7ddbeadf36f8b75db3ed8f6b5b5a5acad636a3b515a86d4169fb4f5a36d1166eb30d976cb9654b1ed8bec4f624b11d86abfb5f1af857babb55b3ad956beb5b5a8ad3d692b2b575aba55baad755daae54f6a71536a9ad4d2a67532a8e53ea9dd4e9a72d3829bd4d2 else 0xce8e7333959c9ce4671f3879b4cd6e6a333d99bcc5e5d32ab8d1c6863230df859c23609b00b7ceba7dd1ee8772db955ca6e51724b91dc82e3f71eb8c5c5ae2370c))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 13, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 397) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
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
theorem origin1Pg397 : ∀ k : Fin 3, 5934 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 5983 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (397+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 400) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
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
theorem origin4Pg400 : ∀ k : Fin 1, 6088 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 6147 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (400+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 401) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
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
theorem origin5Pg401 : ∀ k : Fin 2, 6147 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6198 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (401+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 403) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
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
theorem origin6Pg403 : ∀ k : Fin 2, 6198 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 6255 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (403+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 405) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg405 : ∀ k : Fin 1, 6255 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 6326 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (405+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 406) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg406 : ∀ k : Fin 3, 6326 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6386 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (406+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 409) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg409 : ∀ k : Fin 1, 6445 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 6494 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (409+k.val)-6445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 410) : 6445 ≤ seedRef (i) ∧ seedRef (i) < 6494 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6445) := by
  have h := origin10Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6445 ≤ i) (hi : i < 6494) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6445) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6445+(i-6445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg410 : ∀ k : Fin 2, 6494 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 6549 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (410+k.val)-6494) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 412) : 6494 ≤ seedRef (i) ∧ seedRef (i) < 6549 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-6494) := by
  have h := origin11Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6494 ≤ i) (hi : i < 6549) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-6494) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 6494+(i-6494)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-6494) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg412 : ∀ k : Fin 12, 6549 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 6610 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (412+k.val)-6549) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 424) : 6549 ≤ seedRef (i) ∧ seedRef (i) < 6610 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6549) := by
  have h := origin12Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6549 ≤ i) (hi : i < 6610) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6549) := by
  simpa only [show 6549+(i-6549)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6549) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6610, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs405 : i < 405
  · by_cases hs400 : i < 400
    · by_cases hs397 : i < 397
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
    · by_cases hs401 : i < 401
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs403 : i < 403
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
  · by_cases hs409 : i < 409
    · by_cases hs406 : i < 406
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
    · by_cases hs410 : i < 410
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs412 : i < 412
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13]
  by_cases h : i<6610
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6610 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6610) hj
    change Sat f (wantedMask (i-6610))
    rw [q]
    exact outGood f good _ hj
