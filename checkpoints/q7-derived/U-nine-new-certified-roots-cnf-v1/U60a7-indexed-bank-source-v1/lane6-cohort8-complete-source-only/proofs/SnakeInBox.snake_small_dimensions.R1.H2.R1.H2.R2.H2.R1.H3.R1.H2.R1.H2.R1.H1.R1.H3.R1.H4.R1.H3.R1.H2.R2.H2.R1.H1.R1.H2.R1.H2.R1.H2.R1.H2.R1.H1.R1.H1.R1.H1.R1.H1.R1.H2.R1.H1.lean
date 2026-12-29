import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x6a6800c004, 0x36159e60db03e41700b2053006402e004, 0x6f5c0aa0440120074010005, 0xdebe6e80aa0440120064018005, 0x37ae04d0248090028005, 0xe806402a005, 0x6f5c540258124033819804d02480b803a005, 0x1680a404a005, 0x2a003480a404a005, 0x4a015003801680a404c005, 0x6f5c0a002f0100030010007, 0x5c01e007, 0x7c01e007, 0x9c01e007, 0x13c01e007, 0x2b80dc02e007, 0x8540a00300100038018008, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0xdeb813c09a030010007c018008, 0x8c02600ae0380100064028008, 0x19ba08c02600aa038010006402c008, 0x37af9ba04c02180c204901c00a4032008, 0x6f5f6142580f804001fe0f1074034016007001800b4040008, 0x4a01500380148098048008, 0xcf3097425010007c83c01c20d006682f01700b705a82b41500a305002740e206002080a4048008, 0x37afb0a12c04001fe0f107403801a00b0056828c14007003080f4060008, 0x1bd7cdd097410c0800280104070008, 0x1a4052009, 0x9601b007803001680a804800c, 0x6e4c0d603c01800b404800c, 0xa603300d805c028013408800c, 0xb403a00d, 0xcdd00b403c00d, 0x5680b404a00d, 0x1e20d1051812405200d, 0x5680f405a00d, 0x13405a00d, 0x10007802e016a0ad051820408200d, 0xfc03e00f, 0x13c03e00f, 0x13c05e00f, 0x11e00f, 0xd4d04d016807402080b4052014, 0x1a8074032015, 0x12a015, 0x4d80ec03801b80c804c016, 0x40a07601f00dc04c016, 0x4d80ec04101b80bc052016, 0xdebe6e80a0030016807c032017, 0x2b807c032017, 0x2b80dc032017, 0xfc03e017, 0x12e017, 0x1b00b805a82b414609d04c8220068018, 0x33cc22d06c03541a00b80580230110018, 0x6a68130018, 0x6798142018, 0x492018, 0xd4d050018003e01e00d4040019, 0x2c815c0aa019, 0x3081640aa019, 0xcdd021803c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x50018004101f00e005a01d, 0x2080f405a01d, 0x3e817409a01d, 0x13a01d, 0xcdd663413c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0xa0030008203e01a80b4052020, 0x97428008002080d4052020, 0xd4d050018003701a80bc05a020, 0x6d9f37598d0a0030010007202080e005a020, 0x337598d0a0030010007f02080e005a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0xcdd046013008602c0154070020, 0xd8567982300f906c8354070020, 0xb003800c205702a813c09a020, 0xd4d0104074021, 0x35380c80600120074021, 0x4c0218082021, 0x4b00e204d01e00b4054024, 0x4d016807301e00e006a024, 0x3480a404e025, 0x1a80b4052025, 0x5680f405a025, 0x1b80bc052027, 0x1f80bc056027, 0x4d016807302080d405a029, 0xcf3096028008002080dc05a029, 0x1a4062029, 0x3901c00a30348180092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0xf005181a4092029, 0x1b0b05181a4092029, 0x2c4092029, 0x3881a40ca029, 0x3881a40ce029, 0x36cc0a303881a80d2029, 0x1b0b05181c40d2029, 0x1b0b078028c0d2029, 0x960152029, 0xd602b, 0xcdd096014602c, 0x6b01d80bc05682a814802c, 0x684815802c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0xa0030010006102080e006a02d, 0x2080f406a02d, 0x6a682800c005a020007002d, 0xd85e7981cc0e402080fc07a02d, 0x3e810407a02d, 0x68fb37598d0da02e01640a404c810407a02d, 0x7682b411a02d, 0x4c825812401840a202e, 0x34241ae077028c11c02e, 0x6b817c0af055029811c02e, 0x684835c0be055029811c02e, 0x34241ae07f828c13e02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0xe6033, 0x68f83680bc05c028c128034, 0x1b406a82e016a0b2056829013a034, 0xd4d6900168034, 0x4ca034, 0x36159e607c83dc0ac036, 0x68f816c036, 0xd4d690016c036, 0xd85e7981cc0e402080fc07a037, 0xdc983f81f80c00308104078038, 0xcdd832009003a, 0x1a9cd1f832009003a, 0xd85033809c03a, 0x6a6b37603a, 0x6a6b47e03a, 0x3b, 0x17a03d, 0x35359bacc688741fe0b8051826408203f, 0x35341ae05b028c08203f, 0x17e03f, 0x35340f004302040c2041, 0x1b0b05182040c2041, 0x1b6704081c80e2041, 0x6f5b7260e60720380102041, 0x18a045, 0x6a68190048, 0x1840a2049, 0x6b1819804c, 0x14409e04d, 0x1c40a204d, 0x1c40c2051, 0x4081c40d2051, 0xd7a6b1c1a8054, 0x6c281a8054, 0x6c281ac056, 0x600218100058, 0x1b2059, 0x3c01cc0e407001c00d4060, 0xdb367a01d40e407002180d4060, 0x70028c0d6060, 0x36160ff07c83a01b00b805182800e0060, 0x1fe0f907883a01c20d805c02800e0060, 0x70028c0e6060, 0xdb3038010c060, 0x8b42000ff07083601a00a004e0248114060, 0xcf308b42000fd07083601ae0d00500248114060, 0x22d08003841b80d80680248114060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0x4001f20f607403841b80d806802e0140060, 0xe484001f20f207503a01c20d806802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0xf004001c20de06c0340140060, 0xd858380146060, 0x1b0b07303901c0060, 0xdebe6e84620e0068028011c061, 0x9741c2061, 0x1bd6d9b83980cc064, 0x6cd8146064, 0x1d2069, 0x1b6407503981c806a, 0xda06b, 0x78028c0e006b, 0xdc983f81f806b, 0x37ac06b, 0x1da06d, 0x6d941e40f003f01f00e4070, 0x6d941f80f207801f00e4070, 0x3781b6507903c00e4070, 0xdeb03c010c070, 0x4001e20ec07403401700a90530290110070, 0x4001fa0f907883a01b00d506802e015a070, 0x2000f907a03c41d80e806c0340170070, 0x22c07f83e41e20e806c0340170070, 0x1b6711603e41e40e806c0340170070, 0x26412c09203e00ff07c83c4192070, 0x7c02000ff07883a019e070, 0x1ad07c83c81e20ec07503a01a0070, 0x1bd6dc987c01f20f107603a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x36ca10107c83c81c2070, 0x36ca0fe07e03c81e0070, 0x6d9c1e0070, 0x542070, 0xa801e2071, 0xee073, 0xdb367a010c073, 0x1ea075, 0x1ee077, 0x1b9308083c41c2078, 0x1f2079, 0x1b0b07303900fc07c, 0xdeb6e4c0fc07c, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x45a0ce057027811e086, 0xd4d02e0152086, 0xd8502e0152086, 0x38c0e606b033818e086, 0x1b6708083e41c2086, 0x1a9a11083f81f8086, 0x3724086, 0x146087, 0x8b41a00b00500238118088, 0x7201d00d80680324188088, 0x11103a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x11a089, 0x11e089, 0x324132089, 0x142089, 0x324152089, 0x162089, 0x970192089, 0x14608b, 0x88c1b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x2b413a08d, 0x3901c407403901b00d4068032415a08d, 0x3dc0fe077839813e08f, 0x77833c18e08f, 0x146093, 0x6a82d413a095, 0x6d81f20d705c02dc146096, 0x492098, 0xd4d66e8142099, 0x6798142099, 0xfd07c8364146099, 0x7201f20e80680324188099, 0x7c8364192099, 0x7c83641ae099, 0x7c83841b2099, 0xcdd663413c09c, 0x13e09d, 0x6b01fa0cd05802b414609d, 0x70837419a09d, 0x7083741aa09d, 0x7e83841ba09d, 0xcdd66341c20a1, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x3fc1f20f107603a01b00d005c02dc1600a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x13206d01e80bc05c02d41640a4, 0x6d81ec0be05c02dc1640a6, 0x3c01580a8, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x1620af, 0x7883bc19e0af, 0x7f83c41de0af, 0x4ca0b4, 0xfc03fc1f20e806a83241700b5, 0xfc04001f20e806c03541700b5, 0xfc03f41f20e807083601700b5, 0x7c83d41aa0b5, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x8843f010007c83c81de0ed07503a01b00b8, 0x7e01fe0f907783a01b00b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x9741da0bd, 0x3f41ea0bd, 0x3fc1de0bf, 0x1c407203501980c5, 0x3841a20c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83841b20c9, 0x3c41a20cd, 0x3c41a20cf, 0x3c41c20d1, 0x1f80fa03fc1f20e8072037c1b00d4, 0x7c83841b20d5, 0x3f41da0dd, 0x3f41ea0dd, 0xa803e00f907883b81d00e1, 0x8083e41e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x46010107c83c81e20ea, 0x21d07f03f01e40ea, 0x22107f03f01e40ea, 0x22307f03f01e40ea, 0x22c07f03f01e40ea, 0x3fc1ee0ef, 0x5420f0, 0x1b6708083e41e40f1, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x37ae119, 0x41a129, 0x37ae129, 0x37ae12d, 0x408135, 0x37ae135, 0x37ae137, 0x408141, 0x418141, 0x428141, 0x37ae141, 0x43014d, 0x37ae161, 0x4581ad, 0x43a1af, 0x4401af, 0x4521af, 0x4581af, 0x4381b5, 0x4441b5, 0x4581b5, 0x43a1b7, 0x4401b7, 0x4581b7, 0x4621b7, 0x4421c5, 0x45a1c5, 0x43a1c7, 0x45a1c7, 0x45a1c9, 0x4381e1, 0x4401ef, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4381f5, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x6a681700b7051827c13202e, 0x7c028c0d2029, 0x1fc0fc064028c0d2029, 0x1bd7078834414606902480bc052020, 0x1fc0fc05181c40d2029, 0x45a1c80e203a01c80d806a03401920b0056828011c088, 0x34241ae077033c14602e, 0x5181a4072029, 0x1b6708003e41e20ed07403601920b8054828c110070, 0x1800b805181a4080029, 0x37ae25807883b41800b805181c40d2029, 0x1b67d85e6e81f20e806c03001700a30380104078038, 0x36cfb0b11683e41d00d806002e014607002080f0070020, 0x6d9c4b00f907883b01d00d806483001700a30380104070029, 0x6d9c4b00f106c03241800b805182200d2029, 0x6a684b00f106c03401800b805181c40d2029, 0xf907903c41d80ea07403401780ad0550290118070, 0xd8503e41e20e806c03241700ad05182200e004101e80c005a008, 0x7f83e41e20e807203601980c905e02e016a0b20520274110070]
def ts : List Step := [⟨0x36cda9acf403f01f20f207883a81d00e406c03301920c005e02e016a0b205202741100860380104078038,15,0x4bc09d814801dc02a80c0817402ee023407500c302a20688075813d⟩, ⟨0x6d9b6159e815003f81f80f907903c41d40e807203301920c005802301100860350104078038018007c018008,21,0xff01da051c0890090015403bc0bd8014011a0540075015102b203ac09e80560316027c0c68093⟩, ⟨0x22007f83e41e20e806c0340170070,5,0x13501a806040bd8156⟩, ⟨0x6a684c825811687c01fe0f907883a019209e046022010c070,16,0x1da0394082012c0206035006800cf027a02440938126030a03600ab0093⟩, ⟨0x12c03c41da0d806483001700a304e82200d2029,80,0x2c200c002f004b012c022c0cb00330264037407400a6026e04cc09a818202d005f00bd01a6007004ec07800ee02e805d80bb80cd02ac069000f805c010e04b40d18040021801140898117023a047807580ec0310062808f819700ac061c0c48092024e06840cc8191003a018805f8138025201f0013009f025004980c280d8033e04f40388091031606340a5819e0232046c08d0093⟩, ⟨0xd8507c42000ff07c83a01b00d506482e014609c02080b4052019,32,0x2bc00c001a005e00580258045802d02640374053008701b804dc099812e026c02040c1016802f805e808f81890124042c020811e0122062c0c68093⟩, ⟨0x1b0a12c03fc1e20d806603241700a304e023011007003601a4082029,48,0x240594015002001040110050012c01c2024006a001801a006a001c013b013803b80ba0177019a055807180bf00c4007408c80eb01d8064409e8056030e06240490127024c061406c0026013e01c4020811e0122062c0c68093⟩, ⟨0x9601e20ed06c03241800b805182200d2029,48,0x1fc03b40a38112015405ec0bc808d01d4030c0a881a90216069c03e01280252031408e811e01d603b00c4018a023e065c09381a1024c061406c019f027a01c4048818b031a052c0cf0119023604680cc8191003a018805f8093⟩, ⟨0x1b930f803e41e20ec074034018007002080f0070020,5,0x5002c8039006900d3⟩, ⟨0xe407103580fd07c83c41d80e807203601920b805682a8148070,8,0x1f403f409c80cb0198055409e8127⟩, ⟨0x4b00f106c03241800b805182200d2029,68,0x200004018000a02b601780b08162032c013806e80e8014c02580458137026604d408b015601d406b0078018202ee05d40b4017302f805f40bd017b035603440d501a1024e04980c280d8033e06240388056012402440c5818d0296067803780bf00c4007408c8113022a046808d811d023e03ac0760191032e066409e8093⟩, ⟨0xf106c03241800b805182200d2029,15,0x660065011c0242039c06c8125030c06b405f80ec022604500c8813d⟩, ⟨0x36160fc07c83a01b00d006002e014607002080e005a020,10,0x70007a01c606700ac00ce0242046408d011d⟩, ⟨0x36142210f884001fe0f907683a01b00c005c028c11c04101c00a4040019,32,0xa203840b08160006000c402f0034012c022c053013201ba01f80998137026806080b4017c02f4046c08e811f01d603b00c48092031606340718093⟩, ⟨0x8003fc1e20ed06c03241800b805181c00d2029,51,0x12c0458163024600440b7802a030002080500088026a04e80a9012c0120033c06a00d003600694031001d0228045c08f80f20206049407a80390316009804f818d035e04a402c00f301d804f40cc8197032202fc094012600e803dc0d70093⟩, ⟨0x1b0a0db04d82500f905c02c81500a603b010407003701780b4052019,10,0x1000a006201780c381890124062c0c68093⟩, ⟨0x1b0a0db06d028013609604a02300f706002f01700a805182600d806901780b405200c,28,0xbe007800c803c00b801dc042802e002a02240d90062003a045008b8191032e01600cc80ec0072061c0c480920316063406e8093⟩, ⟨0x4001e20ed06c03241800b805181c00d2029,55,0x2200248083012e04ac03f8082036604dc06a016402c005740ad015c02d806040bd817002d205640a7014f0362045008a811b023a03ac0790103024a03d4062813801b0062c013009f031a06bc094805801e603b009e8199032e064405f8128024c01d007b81ae⟩, ⟨0x1e20ed06c03241800b805181c00d2029,31,0x2ec057814d02ae055006f01b40122062c0c681af017e046c08e80eb01be06440cb813d01e403d002c00f3033203b003a0129024c03dc0d70093⟩, ⟨0xf107683601920c005c028c0d2029,10,0x5e80be033401ac03501b50234049407a81ae⟩, ⟨0x4b00f106c03401800b805181c40d2029,4,0x31606340cf806d⟩, ⟨0x7883601920c005c028c0d2029,63,0x5840180034009c017806e80a600fc02580458137026604d408b015601d406b00c4818202ee05a00b98039012405f00be817a02f6062c0d5818d0128052c0d000d1033a06dc0db0125024c016007a80f701e603d807880f2035c02fc08c8113022a046808d811d023e03ac0760191032e066409e8093⟩, ⟨0xd8504601a80980430160070020,6,0x488053031602940c68093⟩, ⟨0x3e41b20c9060028c082038,15,0x26405d01b902b4026c02c00a7027e042009f00a80232046807580ec⟩, ⟨0x66e82800f0070030014606002080e005a020,10,0x4d004c015202bc05700ab023203b008d011e⟩, ⟨0x1bd706b83241800b805182040e206903000a4032017,40,0x12c0408021017102d400fc05880b700640650051806201f004000c38189012400d805a00e4027802fc08901bb02c801c409280e701d80158048818b031a01b80dc01ba0332065c0c88093⟩, ⟨0xdeb835c1920c005c028c10206903000a4032017,48,0x10e04c003b8183009e02c407100d60190030006d80c201ae06f005a00e4017e046407c01000234046c08e81880314047c0c381890124044809e01bb02c801c409280e701d80158048818b031a01b80dc01ba032206640cb8093⟩, ⟨0x1bd706a03241800b805182600d2029,32,0x8000d4021805200a006f4053003d002c00f80dc80a5003a047802b00710122049407380ec0072062c0c6806e037006e80cc8197032205680b20093⟩, ⟨0x1a9acc689742800f907083541800b805902b414808002080e005a029,18,0x7c816d0202043c07e0122008204c40440043012801e00250050012201580890093⟩, ⟨0x1a9a07083541700ad051810407a02d,18,0x7c816d0202043c04300fc010e010403b80430128044c08b811e023e02440890093⟩, ⟨0x6a6b48198d08003e41e40ea07403841b00d506802e012408a030010407e01c,13,0x13202a2022c05a80b20090043c0200041012202cc0890093⟩, ⟨0xd4d08b01f80f905c028c08203f,8,0x23002580a8817102d6046c08e8097⟩, ⟨0x14006a83241800b805181a40c0029,46,0x6000c301ac065005801c2008a070402701c0016603900df813c022406ec05f811901f0040008981170234046c08e811e023e03ac0920056030a054c03880910316063409280e700dc06e00dd0199032e06440760093⟩, ⟨0xdeb83241800b805182600d2029,30,0x3e808800ea007003b0098038606f80b2001d030a054c0388091024a039c0760187031202480c5818d00dc06e00dd0199032e06440818093⟩, ⟨0x1bd6078028c0d2029,5,0x6c019203100c780ec⟩, ⟨0x37afa9a12e83c010c0710308104070008,5,0x1c014402600488093⟩, ⟨0x1bd7d6304001f20f006803001700a8051828010007102080e0052008,31,0x6804f80410116028402e8043012801e0030801c00a0047808f8124030e0624049015c037607180c2815301d80590038812500ac02440c58093⟩, ⟨0xdebea681b00b8056828c13208802a814008804101e80c005a008,17,0x8003401b8013010e0100020802500ba01dc021811e023e024402b0093⟩, ⟨0x353413408003c01700ad05182040e604101e00e005a00d,5,0x8700b4009c011811f⟩, ⟨0xd4d69002680b4039810405a029,2,0x300087⟩, ⟨0x6f5f5340a802a8110070029012007401e008,5,0x1001c000c00c815c⟩, ⟨0xdb383241800b805181c40d2029,62,0x458190005e002c00600010010016c0e5803f008c00a000981c9009c072004200da0134028c0e3809c020e02d807480bf00c4046c08e811e023e04900af816001e604100e2013c037601c402b0091014a070c0e30185024a039c0a9818b031a03b000e8164038a01b80dc01ba0332065c0c88093⟩, ⟨0x37afa9a0e403601a80d006482f815a0a305002200d205001680a404a020,22,0xb9819502d605a409500800104002c01580010026002001180bf00c4007408c8114022a06240490093⟩, ⟨0x6483001700a303881a40a0029,64,0x21a07080b3812a0164020808700470082027c011002100b200780e68097009c072004e0107016c039000e00bf00c403e0080011b023a0478092015d01e604100e2013c037601c402b0091014a070c0e30185024a039c0a9818b031a03b000e8164038a01b80dc01ba0332065c0c880c100e001b00e60093⟩, ⟨0x3241800b805181c40d2029,31,0x6500a50149038e028c0e7013c0376071800e8056030a054c038812501ce03b00b2010403880714048818b031a01b80dc01ba0332065c0c88093⟩, ⟨0x36cb9bacc685001e40f006002000e407002080e005a020,4,0x18c01e80268050⟩, ⟨0x68fb37410007803841b00d005c028c132070030010407a02d,25,0xb2022005b8063804100f601e802180f80200044c08b811d023c036c06b81880314047c07600c00184046c08c811a⟩, ⟨0x7083401920c005c028c0d2029,50,0xa180b8030005fc0bc009501c4013802781d10386035405e00bf023c024802b018502a601c409280e702c804100e201c50122062c0c6806e0190036c06b81880314047c076011d018003080e781b8037406640cb81910236046408d0093⟩, ⟨0x1920c005c028c0d2029,35,0x74809e00af0130074006000db0184035c0e78164038a01c402b0091024a062c073818d00dc06e00dd011901d8046808d811d023c06200c5011f0322065c0cc8093⟩, ⟨0xd4d03841b00c805c028c0d2029,21,0x17c01a602dc0948192015a05200a10112017802fc0c88067024c061406c0066013a049407300ec⟩, ⟨0xdebe6e82000fd07c83c81e20ea07403801b00d005c02c015a0aa05202800e0061,9,0xfb017603e809c817e01a203300698129⟩, ⟨0x1a9a06c03401800b805182800d2029,49,0x118012c025c0b78168009c05e800d80180324075405f80620226045408d811d03220158034806800ce01c40b2012601c8007004f006303a804640cb80910332061406c0066024a0398076001d017a019405f0064013a074c08d0093⟩, ⟨0x37af9e6cdd028410c06102480e0052008,3,0x5c01d0105⟩, ⟨0x6a681b00c005c028c0d2029,47,0xec0030007000a002401f80000052003c04f80130120064c0a00024028207580eb809e00c60750031001d0232065c04880560332049407300ec00ce061c0c48092031a01a006c0066017a019405f0064013a074c08d0093⟩, ⟨0x1b0a0b003c41c00d1030815c0aa020,7,0x15404f8090028005040c68093⟩, ⟨0x35340c005c028c0d2029,55,0x254027017a003600600ec80a60324018c0848104020c042807200a50372029c02a00a803b004980b3016402b4061405e80d8017c01c40c3806500ce0198034006400d204940c4809d01cc01580490091017e018800e811901d8046808f0191032e06640e98093⟩, ⟨0x1ac7cdd03e41b20c00518104070020,15,0x2900298144021402e404c80a7015003b0090015a0298063408c811a⟩, ⟨0x3841800b805181a40c0029,33,0xcc028c05140c900b2015803e0080011c02220478067014200dc076c02b818c031c0480047006803a606640cb819100da047405f8121031a062c0ed0093⟩, ⟨0xf907903c41d80ea07403401780ad05502900e002c,2,0x3900d1⟩, ⟨0x1c20c005c028c0d2029,50,0xc20172026e04600990192025207740450073011801e404b8052013207700a10113022a046c08e811c00dc05900a601190234061c0c4808f0128066c0ed805703180638090006d02420238034018d031607680e98199032e064405f8093⟩, ⟨0x10007f83e41d00d805f02e016e0a3,5,0x18402e404dc08c0132⟩]
def os : List (Nat × Nat) := [(419,0x36cda9acf403f01f20f207883a81d00e406c03301920c005e02e016a0b205202741100860380104078038), (420,0x6d9b6159e815003f81f80f907903c41d40e807203301920c005802301100860350104078038018007c018008), (421,0x22007f83e41e20e806c0340170070), (422,0x6a684c825811687c01fe0f907883a019209e046022010c070), (423,0x12c03c41da0d806483001700a304e82200d2029), (424,0xd8507c42000ff07c83a01b00d506482e014609c02080b4052019), (425,0x1b0a12c03fc1e20d806603241700a304e023011007003601a4082029), (426,0x9601e20ed06c03241800b805182200d2029), (427,0x1b930f803e41e20ec074034018007002080f0070020), (428,0xe407103580fd07c83c41d80e807203601920b805682a8148070), (429,0x4b00f106c03241800b805182200d2029), (430,0xf106c03241800b805182200d2029), (431,0x36160fc07c83a01b00d006002e014607002080e005a020), (432,0x36142210f884001fe0f907683a01b00c005c028c11c04101c00a4040019), (433,0x8003fc1e20ed06c03241800b805181c00d2029), (434,0x1b0a0db04d82500f905c02c81500a603b010407003701780b4052019), (435,0x1b0a0db06d028013609604a02300f706002f01700a805182600d806901780b405200c), (436,0x4001e20ed06c03241800b805181c00d2029), (437,0x1e20ed06c03241800b805181c00d2029), (438,0xf107683601920c005c028c0d2029), (439,0x4b00f106c03401800b805181c40d2029), (440,0x7883601920c005c028c0d2029), (441,0xd8504601a80980430160070020), (442,0x3e41b20c9060028c082038), (443,0x66e82800f0070030014606002080e005a020), (444,0x1bd706b83241800b805182040e206903000a4032017), (445,0xdeb835c1920c005c028c10206903000a4032017), (446,0x1bd706a03241800b805182600d2029), (447,0x1a9acc689742800f907083541800b805902b414808002080e005a029), (448,0x1a9a07083541700ad051810407a02d), (449,0x6a6b48198d08003e41e40ea07403841b00d506802e012408a030010407e01c), (450,0xd4d08b01f80f905c028c08203f), (451,0x14006a83241800b805181a40c0029), (452,0xdeb83241800b805182600d2029), (453,0x1bd6078028c0d2029), (454,0x37afa9a12e83c010c0710308104070008), (455,0x1bd7d6304001f20f006803001700a8051828010007102080e0052008), (456,0xdebea681b00b8056828c13208802a814008804101e80c005a008), (457,0x353413408003c01700ad05182040e604101e00e005a00d), (458,0xd4d69002680b4039810405a029), (459,0x6f5f5340a802a8110070029012007401e008), (460,0xdb383241800b805181c40d2029), (461,0x37afa9a0e403601a80d006482f815a0a305002200d205001680a404a020), (462,0x6483001700a303881a40a0029), (463,0x3241800b805181c40d2029), (464,0x36cb9bacc685001e40f006002000e407002080e005a020), (465,0x68fb37410007803841b00d005c028c132070030010407a02d), (466,0x7083401920c005c028c0d2029), (467,0x1920c005c028c0d2029), (468,0xd4d03841b00c805c028c0d2029), (469,0xdebe6e82000fd07c83c81e20ea07403801b00d005c02c015a0aa05202800e0061), (470,0x1a9a06c03401800b805182800d2029), (471,0x37af9e6cdd028410c06102480e0052008), (472,0x6a681b00c005c028c0d2029), (473,0x1b0a0b003c41c00d1030815c0aa020), (474,0x35340c005c028c0d2029), (475,0x1ac7cdd03e41b20c00518104070020), (476,0x3841800b805181a40c0029), (477,0xf907903c41d80ea07403401780ad05502900e002c), (478,0x1c20c005c028c0d2029), (479,0x10007f83e41d00d805f02e016e0a3)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 419 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x29113e49f046a227113088641e1e38ebc7383961ca0e487063811bf0dd869e3361850bc85bc2dc1500a7053629814b8a4451a27e134098442a1ca0e406c83561a00c986082e814e0a28510286112084041420810007b023010808103b01900ba04d01c804801600a else (if page<2 then 0x469a34917689f433a1990ca860429214108a84141ea0c50608013fb1f9cfb47d73e91f38f747b43d99ec0f5a7ac3d41d6ce7c73c36e1b24d4c69734a1a0ccf661b306182cbc45d82ea1734b985c92e41714b5e5ae2d5169cb4258d2c495e0ad655f2a39518a6a528 else 0x7bbbc6de1ceed76dba75d12e8373939c5cdee6d7363941c9ce4d72138ddc64e3171738a9c46dfe6f2b749b78dba6c035d5978cb26582ff97eabc25bd2d7d6a8b53565ab11586ab65512a7d53ca6652ea9713f29e64ee276d3a49a24d0a6312c693747aa3cd1d08d7)) else (if page<5 then (if page<4 then 0x93fc9da48b236917489643d21790348063ff1fc8fdc7ce3e51eb8f4479a365174880c3fe1f30f3875c3aa19f0b8858c2c214f0a184e423a0eb07283241860b503881b40be053023810c08203b014807400a0030007f03ef5f68fa77d2be91f32f917c73e0df02f7d else 0xada56c6b5d5adabed532a85541a93548ea43520a8cd4329e74eba7553a69c94caa63530296f4b1a5152868c1459a1b501e7ff3fe9fecfee7f53f99fc4fde7ed3f19f84fbe7d13e29f0cf3a79938a9c44e1a6f33749b44d8e6c535d9abccf266b334993cb8658b28b) else (if page<6 then 0xc19e0cb063830c1760b7051815befdf66fab7d3be85eeef757b7bdb5ed2f657b0bd45e9ef4b7a4bd15d0ae1f6f0b775bb2dd56d7b685b2ad796afb55da72d11679b3c59deced675b3a59cacc7661b30597ecbd636b1a58bec5d628b12586ac335fcafb57aabb95cd else 0x63ab1d38e7c7363971c98e2c70e3771b38d8c6362ff1578a8c51e28b12788bc3b61af0d5869c3461970c9863c31614f0a3844c21e10b08183f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 16, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 400) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg400 : ∀ k : Fin 6, 6264 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 6320 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (400+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 406) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg406 : ∀ k : Fin 13, 6320 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6379 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (406+k.val)-6320) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 419) : 6320 ≤ seedRef (i) ∧ seedRef (i) < 6379 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6320) := by
  have h := origin2Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6320 ≤ i) (hi : i < 6379) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6320) := by
  simpa only [show 6320+(i-6320)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6320) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6379, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs400 : i < 400
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs406 : i < 406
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
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<6379
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6379 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6379) hj
    change Sat f (wantedMask (i-6379))
    rw [q]
    exact outGood f good _ hj
