import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x1a80a404a006, 0x6f5c08c02600b0038010007, 0x7c01e007, 0x1b806402e007, 0x3380a404e007, 0x33812408e007, 0x32009, 0x6f5c0b803c010007402800c, 0x1e00d, 0xa703380dc05e028013c08c00e, 0x13c03e00f, 0x6200f, 0x35c0af055029807e00f, 0x46013008601c008002c014, 0x1a8074032015, 0x4c8164032015, 0x46013005501c0080032016, 0x12e017, 0x218042019, 0x2080e4052019, 0x4b806002c80e4052019, 0xa0030010c08003f810406a019, 0xbc02000f2068033815c070019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x35e9ac706b03500b2019, 0x4c8254112019, 0x920132019, 0x21803c01c, 0x2080f406a01d, 0x663413c01e, 0x2080fc06e01f, 0x3f810407e01f, 0xa0030010007d02080d4052020, 0xa003000fe07902080e006e020, 0x50018004101f00f0070020, 0x50018008002080f0070020, 0xd4e68fc2800c004000f8070020, 0xd8583a41800a90430104070020, 0x35e811806b035013008602c0124070020, 0xd6383841b20d4064028813008603c0150070020, 0x25c124050018008003e8180082020, 0x2500a803400e0052024, 0x9402a00ce03801a80c0052026, 0x4a015006801c00c0052026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0x19e8054028810c028, 0xd403c41ca0b805682a4110028, 0x4b2028, 0x15005c0100071033814005e029, 0x960062029, 0x4b8128054019c06e029, 0x6f5f5900ce066028810c0680338124082029, 0xdeb89941800980430200082029, 0x34819c092029, 0xb803c0100071036019c0a0029, 0x3881a40ce029, 0x960152029, 0x6b01d80bc056829011802c, 0x6b01d80bc05682a814802c, 0x72836019a0c905e02b415202c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0xd0a679c15c02e, 0xb802000e206e03601a00a0030, 0x82031, 0x66304420e505e02e016a0b0056825010c034, 0x4b825807402f016a0ad054828810c034, 0xd20684c168034, 0x4ca034, 0x3e810407a035, 0xd20684c16c036, 0x3f81f808602080fc07a037, 0x3f810407e037, 0x1b9312e09242800f8038810407c038, 0x970492140040010407c038, 0x1a4012c050016c0b404001fc082038, 0xd4e68fc1f20d005c028813008603f0154092038, 0x23009804301e40ae038, 0x1bd707803601aa0b8038019c0c0038, 0x1bd707803601aa0c8038019c0c0038, 0x9240b2039, 0x1f40da03d, 0x17a03d, 0x6f5c10007f03b01b80bc03e, 0x2040fe03f, 0x17e03f, 0x26412e09200c0040, 0xd4e68fc38010005e02e0140040, 0x7002000c105f02e0140040, 0xd4e68fc180040, 0xdeb68fc180040, 0x15005c00fe071034019c0a0041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x37261f807403601ae0b505482040e2041, 0x6e4f6720fe07302040e2041, 0x1b9307582040e2041, 0x1b9307c02040e2041, 0x1bd6dc982040e2041, 0x1b0b07802040f2041, 0x4b80f904302040fa041, 0x1bd605c826010c041, 0x6082f4172041, 0x808304172041, 0x960182041, 0x18e047, 0x3617a3f07482a40e0048, 0x347e0c806002040e2048, 0x1a9c064028810c048, 0xdeb032010c048, 0x1c40a2049, 0x29007103381600ae049, 0x1af4d4d85201fa0e106e81a00b0049, 0x3617af4d4d84641fc0e106e81a00b0049, 0x3881a40ce049, 0x5c01e008003881b80ce049, 0x192049, 0x4420dc06c03541a00cd062028810c04c, 0x1d80e806c033819a0c9062023011004c, 0x1ac8d1f83e019804c, 0xd646a6c19804c, 0x14409e04d, 0x1c40a204d, 0x5c01e008003e81c40d004d, 0x3e81c40da04d, 0x35e9a9b070837c0ac04e, 0x7381bc0d0067831811604e, 0x10e83781a00cf066031811c04e, 0xe703b81bc0d0067831811c04e, 0xd646a6c19c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x96419e04f, 0x5c01e008003881b80d0050, 0x7081840b2051, 0x1c40c2051, 0xa84102051, 0x1ac8d4d8338198051, 0xd7a6b1c1a8054, 0xdeb035810c056, 0xd7a6b1c1ac056, 0x510218100058, 0x7082040c2059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x22807083781ae0cd063026412c060, 0x25c05c826412e060, 0x10007403841ae0cf06482a4140060, 0x1fe0f907403841b00d005f82e0140060, 0x2000f907403941c20d506682e0140060, 0xfd07c83a01c20d506802e0140060, 0xff07c83a01c20d706802e0140060, 0x4001f20f407403841b80d806802e0140060, 0xe484001f20f207503a01c20d806802e0140060, 0x10007e83a01ca0e106a8324140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x4c825c05c82d4152060, 0x2a012e03e4172060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x1bd6dc983e0102061, 0x9601c2061, 0xd9c6c2c1c8064, 0xce065, 0x12e01e40d2067, 0xd6067, 0x347e0f807801e00e0067, 0x1ac707803900e0067, 0xe6067, 0x3f81e40ee067, 0x1ce067, 0x1a40d0984a01820b905b828810c068, 0xa84102069, 0x1d2069, 0x7f03f01e40ea03f01f00e406a, 0x1de06f, 0x6d941f80f207801f00e4070, 0x4001f20f107283841a00c905c02b4152070, 0xf804001e20e506802b4152070, 0x36ca1010790384182070, 0xd8583cc1e0070, 0x542070, 0x36160e607202040f2071, 0x6e4f47e0b90548264102071, 0x37260fe07e03e0102071, 0x1bd6dc983e0102071, 0xa801e2071, 0xde06d9c1e4072, 0x1b9307c01f80f8078, 0x1b0b12e07201b00d00648310152078, 0x1b0b0748324152078, 0x1b0b07c03981c8078, 0xde06e4c1f0078, 0x1f2079, 0x1b0b07303900fc07c, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x2310510248114086, 0x23107083601a00b805802a4132086, 0x116828813e086, 0x6082e0152086, 0x1bd607c82e4152086, 0x1bd607c82e416a086, 0x38c0e606b033818e086, 0x3ac1a8086, 0x3e41e6086, 0x3724086, 0x1d00e5066832418c0b0056828011c088, 0x9603500e805c02a4148088, 0x2000f907403601aa0b505682a414c088, 0xd403e41ca0b805682a414c088, 0x7c83941b00cd06482d415a088, 0x8003e41ca0d50680324170088, 0x1f80e404001f20e50708324170088, 0x7201d00d80680324188088, 0x7201ca0d8068032418c088, 0x2a4132089, 0x324132089, 0x142089, 0x970192089, 0x1a2089, 0x14208d, 0x33415a08d, 0x33c15e08f, 0x12e093, 0x1a6093, 0x6d81ec0be05c02dc14c096, 0x36c0f305c02dc14c096, 0x7581bc0d806b834818c096, 0x8a01bc0d806b835018c096, 0x6b82dc132097, 0x6f835c18e097, 0x492098, 0x384142099, 0x5c82d4152099, 0x5c82dc152099, 0x7201d00d50668324152099, 0x7e02000f90728354152099, 0x3f41e20e106082e015a099, 0x5c82dc16a099, 0x7e02000f9074035416a099, 0x6082e416e099, 0x7c82e416e099, 0xfc04001f20e80728354170099, 0x7201f20e80680324188099, 0x708364192099, 0x7c83841b2099, 0x3b80fc06e835019809c, 0x38414209d, 0x3841820a1, 0x43a0f207503981c80a2, 0x4580f207503981c80a2, 0x4600f207503981c80a2, 0x3c41c20a3, 0x39418a0a5, 0x7782bc1560a7, 0x4b20a8, 0x7e83941b00d5068032415a0a9, 0x25c07483041720a9, 0x3900f106c032418c0a9, 0x7201d00e106b833c1920a9, 0x3900e507083541920a9, 0x1d60ab, 0x1fa0f107083041700ad, 0x76839419a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x3dc0fe077839819c0ae, 0x7c02000f107583a01a00b0, 0xf804001e20ee07603a01a00b0, 0x4ca0b4, 0x1b670fc03e41e40e8070836016e0b5, 0x4580f907a03c81d40e807083601700b5, 0x7c83d41ca0b5, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x4921c008003041780b8, 0x7f83e41dc0e8070835c17c0b8, 0xfc03f41f20e807283841b00b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x12e03e41820b9, 0x13289701820b9, 0x8842000fd07a03b01b80bc, 0x3f41ba0bd, 0x6a83341920c5, 0x7283341920c5, 0x7283541920c5, 0x6b833c1920c7, 0x77837c19e0c7, 0x7b837c1ae0c7, 0x3841a20c9, 0x7883a41ca0c9, 0x7c83c41d20c9, 0x7083741aa0cd, 0x3841a20cf, 0x70837c1ae0cf, 0x7f83841be0cf, 0x3c41c20d1, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x4041e20e1, 0x8083fc1f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x1d60e5, 0x7e83e41ea0e5, 0x22107f03e41ea0e5, 0x11083f81f80e5, 0x11803f81f80e5, 0x22107f03f01e40ea, 0x1fe0eb, 0x6f5b6160eb, 0x36ce0eb, 0x5420f0, 0x1fe0f3, 0x6f5b7260f3, 0xdeb6e4c1fc0fc, 0x42a119, 0x37ae119, 0x422129, 0x37ae129, 0x420141, 0x428141, 0x37ae141, 0x37ae149, 0x37ae14f, 0x37ae171, 0x37ae179, 0x4581a9, 0x4621a9, 0x4581ad, 0x4581af, 0x4581b7, 0x4501c1, 0x4581c1, 0x4621c1, 0x4601c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x43a1cf, 0x43a1d7, 0x4461e1, 0x4601e1, 0x4581ef, 0x4401f1, 0x4521f1, 0x4581f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa844b8248, 0xa804b8258, 0x542259, 0x542265, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36c9b0b, 0x37adbc1, 0x1a41, 0x1a15, 0x19e9, 0xd7a6b1c1f00e607203500b2019, 0x1bd70780304152099, 0xd8589242020fe07e03840e2029, 0x6c2c1f20e905c02a4132086, 0x9401c40ce03801b80d4052006, 0x1b0b07801a4092029, 0x1bd7dc989201f00f005a01e40e2067030016409e03801a8080032008, 0x3841b00d706a834019e0cd06482200c004c, 0x679810c067, 0x6082a4132086, 0x68fc4b80f807903a01b00d506482c015a0a905101e00e0067, 0x14809402a00d006702c0140092029, 0x4b810007c83601920c105802b4144086, 0x29012805401a00ce05002480e0060029, 0xdb3679c1c80be05e02a00d006701c00c0058029, 0xe0043019c058019, 0x12e04a01f20b905102180ce060, 0x6f5f3ce0b5054829c13007803881a00ce03801a80b0040019, 0x1af5043019c058019, 0x6082d4152086, 0x6f5c1e2086038019c058019, 0x3c4132086038019c058019, 0x37adaf4d6389701f00f1072838415a09804301c0082019, 0x37adaf4d1f88842000f907883b01ca0d806802e01520a204c02180e0038]
def ts : List Step := [⟨0x3c410c0700338104058019,57,0x60026800a8040014f02be035803100d902b401cc021005a005c027403d802f028c051004f80c3034e034c0d300e000e8004c0730012031006280d101150078063009081780188052c0d20189030e06180c28184017801240cc01180302031c02581480286067c0d2818e⟩, ⟨0x1e2086038019c058019,24,0x13a0078059006401a404cc07080e000d006a008001a50318069008c0181018e03980c281840330012c08a819f⟩, ⟨0x37adaf407c03c41c20a004301c40ce019,36,0x15a05d40a3817002b203b80558138027a01f004e009a0034007400d809f003e027406900cb01cc04540a1814801660608066018c029606240c38186030a06100cc00bc⟩, ⟨0x6f5b727a3f12e03e41e20ec07403841b00b005682800c0040,14,0x97812502fe05e40b6016a00cc02940ac811f026401a00a18148⟩, ⟨0xdeb6bd358e10007f83e41d00e5070834017009904301800b2019,14,0x9c010c00f80060010009b015002a8080815403120560073010e⟩, ⟨0x37adaf412e04001fe0f907403841a00c0051026410c0800338180082019,24,0x2bc00a00ae00510074068007100e10358035406c80e60024052c0c48187030c06140c20198017802740c6818f⟩, ⟨0x37ac25c12c03e41720a204c821810007f0338180082038,7,0x57802c815c02140680071018d⟩, ⟨0x37ac0f1043019c058019,46,0x3e00f1002e036c04d017e014e04b80d700d702b206b402f009d00e201dc0d5810e029806a8090814b01cc02f00c48187030c06140c2004a009206600d10115028605200598182020204000c000cc0352012c0cf818e⟩, ⟨0x10007c83a01ca0e106802f01700b505802b414409904300d003c019,13,0x4f004200940be00db01be04c00940129029a0404072810e⟩, ⟨0x3e41e20e804302000fe06702080e0058019,46,0xbd8112024e05540cf01b0008800e8028005400a2009c02b00150178061002500490330050c0a400e5021c04000d000b302ba04540cf804e00c601600c0004b00c000ac03b8182019806a40090160035e063c0c6818e⟩, ⟨0x36cc10007c83c41d00e406802c013208603f019c08203d,17,0x10802fa01440bc80530248039006a014a017806240c38186030a06100cc018d⟩, ⟨0x1af4d0987e02000fe07c83a01ca0e105c026410c05902080fc07a019,12,0xa804ac02a8020026204b80858187030c0614087018d⟩, ⟨0x3f81f20f1074021810006702c8104058019,49,0x1700f6026807880a701b605480bf017c036605340d900cd01b006c4015805800ee02e80c38186030a06100250198002406200c501a202860520080816001ca043808001a0016606080ae81af022a067c02f0180019806a4025818e⟩, ⟨0x6a704b014809404001f20d80608288132086038819c07002c,14,0xce807d008800f803d803a03380664025804a009206600c7818e⟩, ⟨0xfe07c83c41d00860338164058019,52,0xf403c400b80db013405f8053812e018002d0037806b00dc01b00da0067036a017807300b5016e02e805e0189030e06180c28184009406600c4018a0344050c0a4010102c203940870100030006800598182019806a40ae81af022a067c025818e⟩, ⟨0x6bd04b014808003f81f20e807083401700b0051026410c071034019c0b0041,31,0x3c403d00db00fe05f8054812e029c030005a006f00d601b8036007701cc02d405b80ba017806240c38186030a06100cc00b302020394087009d⟩, ⟨0x7f03e41e20e8043019c058019,37,0x19b00f600e80ce019900ce06dc04c00be013a06d80c28184009401240cc0188031406880a1814802c204380800180034002cc0c100cc035205740d78115033e012c0c7818e⟩, ⟨0x1a9c12e05202500f907883a4144086038819c0c0019,22,0xa019b033a01f401f007b007404f80c980bf0312061c0c30185030806600c10100030003300d0018f⟩, ⟨0x3e41e20860338164058019,41,0x11301d8036c079807b0040006005e004a029003940870153013802a00dc0101020006000d001b902c205740d780b3030403300d48115031006280258143033e06880c38186030a06100cc018e⟩, ⟨0x1f20f1043019c058019,43,0x3b4089817e01b603cc03d807e0374027005500a802a606e00dc81a0021c039405e0187030c06140c2004a033006200c501a2022a050c0a400b3030404040800180019806a4025819f02ba05840d7818e⟩, ⟨0x1e20860338160058019,46,0x33012a02d6032806d811f01e60434084807b00a8066c01f803a0332019c04c00be00e002740730185030801280248198031006280d10115028605200808100030003300d4804b033e05740b081af037606340c7818e⟩, ⟨0x22c0e407181fe0e6070837c1b00d00648288110086,7,0x3bc07181130284051c0a98157⟩, ⟨0x7883941920b8043019c058019,73,0x5401f400fc01d011700c6048c0740047027603fc02b813a022c0080033812501dc04d40a2810601de04f40a8812101cc061c0c30185030801240c4018a034405740b001af037601780b2816702d205dc0bd00ac037a02b40bb0148016606080b9016d01b8036c0250198020204000c000cc035203cc025809f0378050c08a819f017806340c7818e⟩, ⟨0xdebea704921c00db04001c80df06b833818e0b805002180f2071034019c0b804f02680e0040014,38,0x7d00540072018c014803400c2019409600bb00c00350003808b0046013400500080016002409d80ff00f005800b10163014203200c48187030c06140c2019801780244049818d⟩, ⟨0x3c41920b8043019c058019,84,0x23c003008a004c0012018407d80d4006a00dc01c0039011603f8019804d00a800f801f803a023606fc049809102820218046009c027e005806400b6032003440df00a0014202b0056817602e405ac0b4816801b8036c05e0189030e06180c281840094066000901880314068808a8143029002cc0c10101033e05740b1016302c806bc0dd809f00bc003c0de0100030003300d480f3009606380c6818f⟩, ⟨0x4b012805c82dc14409904301a00ce038,13,0x4000000c801f0051006200e80838103030806600c6818f⟩, ⟨0x9702500a805102180ce037,3,0xfc01d018f⟩, ⟨0x6a704c825c0a004a01720a204c82180e206703000e006e020,16,0x4600900130051005800ac03380ae019206640e100e6030a06100cc018d⟩, ⟨0x6a704c825c12c05002500b9051026410c0710338180070020,10,0x22003a0382040c02a01c3030806600c7818d⟩, ⟨0x960290128054028810c0680338140092038,4,0x33a00f801d018f⟩, ⟨0xf1043019c058019,47,0x59406d803b01e001140e280d100fa0068040807b0380071002f009f037806ec0b0816002ba06bc0808100016606000c18182019806a40a18115017806240c38186030a0610025804a00920660009019f031006280d1018e⟩, ⟨0x37afb9307c03c018007e03c01c40ce05002080e0052020,7,0x17c021802b019c01c00b00163⟩, ⟨0x37afac807c83c01ca0e106c035c1aa0b805802a413208604001c40d00670300124070020,24,0x2a2029c06f012d028003040318090010400b0049016002c604040168067031006240c38186030a06100cc0191⟩, ⟨0x37afac807c83c01ca0e106c035c1aa0b805802a414409904301c40ce06002480e0052020,21,0x14001b601000bf00a6020a03680e40195020203c00168067031006240c38186030a06100cc0191⟩, ⟨0x1bd712e03e41e00c004301f40e20670280104070020,9,0x5f008600ac039803c030205580b00163⟩, ⟨0x6f5c1b00d706a828813208603c01c40ce06002480e0058019,32,0x392035005781ca038e01a4033819101cc02f00250012033e06200c501a20230058c0ca803c0302055802581c60312061c0c301850308066003e818e⟩, ⟨0xdeb83e41b00d706a826010c07803881a00ce06002800e0058019,44,0x2a002a005380f201e805f007480da00da068406a0041024c01480e50069005a02c003380e0015e039805e0189030e06180c2818400920660009019f031006280d1003c023006040ab01c60096058c080018e⟩, ⟨0x6f5f727a9cd1f83e01e00c003c01c40d006702800e0052020,5,0x1c700d2019c0ab0163⟩, ⟨0xdeb83201440860338164058019,50,0x70023001a00080008003000a00d80ca005400a202f407001a3039a07300e5807d00ba005004d009c0032005c00c0195003401ec0730189030e06180c281840330001800901880314068801e0118030205580e3004b02ba056c04f818d⟩, ⟨0x37ae24807c036019208603c01c40ce06002800e0058019,35,0x2180450048019c01d4038006900c8049807001a3039a034407300bc0312061c0c30185030801240cc0012031006280d1011802c6011001e018102ac0718025818e⟩, ⟨0x1bd706c032413008603c01c40ce06002800e0058019,42,0xbf8166026003a806d012903420350020812600a4072803480b000ce038005781cf01a002f00c48187030c06140c20049033000480c4018a034404600b180f3008800f00c08156038c012c080018e⟩, ⟨0x6f5f539a3f12e030013008603c81c40c0029,5,0x4100d402c00338100⟩, ⟨0xdeb8324130086038819c0c005902800e0058019,38,0x520076012001900cb0051024c046807001a30222074404e005b01a607400730187030c06140c20198000c00480cf81880314068801e0118030205580e3004b02b6027c080018d⟩, ⟨0x35e99e70b803c01c20c905481c40ce06102c8140052019,28,0x2e6023c0b700f70272047002600c10118024001e809501240270068009e003800780c48187030c06140c2018a02ac04f0022018e⟩, ⟨0x1bd707c836019209904301c40ce06002800e0058019,39,0x6480a4812e01da05fc0b900d401bc072805780bc009404f00cf80f3004400b40c48187030c00480348067032204600c28184033006200c501a202c6011001e018102ac0718025818e⟩, ⟨0x37ae0c904301c40ce05902800e0058019,56,0x1ce02380b700d401ee04e408e005f00980230048009c005600f40218092002c01c00e681d400d200b40338101032207480e980e6017806240c38186030a06100250049033000480c4018a034404600b0016302c8027c09e019f01e6011001e018102ac0718025818e⟩, ⟨0xd7a6b1c1c20cf06683241100790300164098019,7,0x65c04e009a003a006c04f813c⟩, ⟨0x4b80e807083601ae0cf06683241600a9051026410c060,11,0x28c06e00a202e205c809c811c028204f00798101⟩, ⟨0x1bd7d7a68fc4b80f0070833c1920b0051026410c06002c8130070019,22,0xb78084020804fc09b002003ae00b403381910312061c0090188023006040ab009f0278021c0c3018a⟩, ⟨0xd8589701c20d806a83341920a905102180f004c,6,0xb78084019e04fc09b013c⟩, ⟨0x1bd705102180e206702c80e0058019,40,0x1fa05c400881390238050400800200134076406801d803ac024004380910112025c0ea8189030e06180c2818400940660009019f0314068808c018102ac07180ad809f01e60738025818e⟩, ⟨0x25907403841b00d70678324144086,15,0x3f007c80f801ba02340ba017302e405b809c811c0282025008c013c⟩, ⟨0x3591a9b07403941b00ce06482b4110051,7,0x214090013701ec022004c8090⟩, ⟨0x1bd705102180ce05902880e0058019,34,0x57805c03340074010009c03b6077004b004a0092067c0c501a2013e03cc06300b900f207680c48187030c06140c20198023006040ab01c60096020c0e7018e⟩, ⟨0x6f5f5e9a3f12e03c01ac0c905802b41440700338164070019,17,0xaf00b8066800e801c0040027004f80c600f206240c38186023006040ab0083⟩, ⟨0x36ca1e007903841bc0d806803040e0060,3,0x2b408880c5⟩, ⟨0xdebea7342625c07803841b00d706a832415a0700338180070020,34,0x810051020000a0018007200ce077c05c014702ea02bc0a800c202e005bc02e0119023a02e80c5803c023006040ab0160027803180c480b9030e06180c2818d⟩, ⟨0xf0077035810007c83941c20de06c03501920c005682900c002c,16,0x8c04d4091010f01d6049805801000220040407a80ad016204f0079804b⟩]
def os : List (Nat × Nat) := [(424,0x3c410c0700338104058019), (425,0x1e2086038019c058019), (426,0x37adaf407c03c41c20a004301c40ce019), (427,0x6f5b727a3f12e03e41e20ec07403841b00b005682800c0040), (428,0xdeb6bd358e10007f83e41d00e5070834017009904301800b2019), (429,0x37adaf412e04001fe0f907403841a00c0051026410c0800338180082019), (430,0x37ac25c12c03e41720a204c821810007f0338180082038), (431,0x37ac0f1043019c058019), (432,0x10007c83a01ca0e106802f01700b505802b414409904300d003c019), (433,0x3e41e20e804302000fe06702080e0058019), (434,0x36cc10007c83c41d00e406802c013208603f019c08203d), (435,0x1af4d0987e02000fe07c83a01ca0e105c026410c05902080fc07a019), (436,0x3f81f20f1074021810006702c8104058019), (437,0x6a704b014809404001f20d80608288132086038819c07002c), (438,0xfe07c83c41d00860338164058019), (439,0x6bd04b014808003f81f20e807083401700b0051026410c071034019c0b0041), (440,0x7f03e41e20e8043019c058019), (441,0x1a9c12e05202500f907883a4144086038819c0c0019), (442,0x3e41e20860338164058019), (443,0x1f20f1043019c058019), (444,0x1e20860338160058019), (445,0x22c0e407181fe0e6070837c1b00d00648288110086), (446,0x7883941920b8043019c058019), (447,0xdebea704921c00db04001c80df06b833818e0b805002180f2071034019c0b804f02680e0040014), (448,0x3c41920b8043019c058019), (449,0x4b012805c82dc14409904301a00ce038), (450,0x9702500a805102180ce037), (451,0x6a704c825c0a004a01720a204c82180e206703000e006e020), (452,0x6a704c825c12c05002500b9051026410c0710338180070020), (453,0x960290128054028810c0680338140092038), (454,0xf1043019c058019), (455,0x37afb9307c03c018007e03c01c40ce05002080e0052020), (456,0x37afac807c83c01ca0e106c035c1aa0b805802a413208604001c40d00670300124070020), (457,0x37afac807c83c01ca0e106c035c1aa0b805802a414409904301c40ce06002480e0052020), (458,0x1bd712e03e41e00c004301f40e20670280104070020), (459,0x6f5c1b00d706a828813208603c01c40ce06002480e0058019), (460,0xdeb83e41b00d706a826010c07803881a00ce06002800e0058019), (461,0x6f5f727a9cd1f83e01e00c003c01c40d006702800e0052020), (462,0xdeb83201440860338164058019), (463,0x37ae24807c036019208603c01c40ce06002800e0058019), (464,0x1bd706c032413008603c01c40ce06002800e0058019), (465,0x6f5f539a3f12e030013008603c81c40c0029), (466,0xdeb8324130086038819c0c005902800e0058019), (467,0x35e99e70b803c01c20c905481c40ce06102c8140052019), (468,0x1bd707c836019209904301c40ce06002800e0058019), (469,0x37ae0c904301c40ce05902800e0058019), (470,0xd7a6b1c1c20cf06683241100790300164098019), (471,0x4b80e807083601ae0cf06683241600a9051026410c060), (472,0x1bd7d7a68fc4b80f0070833c1920b0051026410c06002c8130070019), (473,0xd8589701c20d806a83341920a905102180f004c), (474,0x1bd705102180e206702c80e0058019), (475,0x25907403841b00d70678324144086), (476,0x3591a9b07403941b00ce06482b4110051), (477,0x1bd705102180ce05902880e0058019), (478,0x6f5f5e9a3f12e03c01ac0c905802b41440700338164070019), (479,0x36ca1e007903841bc0d806803040e0060), (480,0xdebea7342625c07803841b00d706a832415a0700338180070020), (481,0xf0077035810007c83941c20de06c03501920c005682900c002c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 424 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x31d9898c345f22ec1714b4e5a52d11620b0a5832b915c4a564d826413149864bf25d92d896649523891b48b24281fe8fe87d83e41ee8f6c7ac3d51e90f087803bf1df0e8871636b1b50d404ec23910d08403801a50d106302f813a080038410c07703401780ac031 else (if page<2 then 0x58fac45604ade56dab595aaac0530296d4b0a5252028f946ca34518a8c145aa2b51528a54169fe4fea7893c099c4bd25e52da9654b024ed22691248223dd1de8e747323591a88c644ca22110a83e41ea0110007d13891c40e1a7093811becd966a934b1a08ce0669 else 0x7603af9d4aea174fba79d38e9874a3a4dcd4e677123849ba2dc96e3b709b6adb36d5b691b42da06cfb671b36d966c3b619a84d3b6983485a22cfd67db395980cb864db2598f8c6b62cb1618a0c4a61fb0f1866c095f8afb57b6bd05e62f2971eb7c5a72ce566eb20)) else (if page<5 then (if page<4 then 0x940c9ce4cd26392e496a4192018fa46fe36b1828c0c5e22ef1768b3458a2b915a8aac54a2a114c89f417a0b705782ac14209d04b820c0ee05d022810c07e03101780b403a01b0068013ff5fdefe47f1bf61f82fbc7d3be91f3ef9b7cb3e35eccf2c7953bcdde0ec2 else 0xaa6d4eea6b52ca8e5462a1d4f8a7ad3d297b4b7a55d2aa9454a0a4ed25e917488a4152028e7466a31d18289744aa1c50ca86342da14d04e7fd3fa9fc4fb67b53d69e1ce9a6db3559aa4d4266d2f3975cb7e5b12d2966cb2a5932c79614b0257d2bd95ccae2547294) else (if page<6 then 0xbdedef2f777b9bdc5eaef557a8bd2de56f2577abb45d6eeb3758babdd5aeab749ba45d1ee6b723b8edc4ae236eab6b5a46cfd66bb34d9a2c57628b0c585ac095feafcd7c2bd15e7af2d772b7f5beaded6f2b715b6ad956c2b575a6ac2d60eaf7579ab3d576ab7559 else 0xdebef5b7abbd3de3eeef76fbaedcaee076f9b75db76d6769bb4ad3a69574259b8c4461a30c5843c1be0db06b7ecbf3df86fc17dfbef5f6afb17d6be6df32f957c5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 13, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 397) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg397 : ∀ k : Fin 4, 6172 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6226 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (397+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 401) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg401 : ∀ k : Fin 3, 6226 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6310 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (401+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 404) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg404 : ∀ k : Fin 1, 6560 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 6619 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (404+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 405) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg405 : ∀ k : Fin 1, 6673 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 6732 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (405+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 406) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg406 : ∀ k : Fin 2, 6732 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6789 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (406+k.val)-6732) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 408) : 6732 ≤ seedRef (i) ∧ seedRef (i) < 6789 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6732) := by
  have h := origin11Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6732 ≤ i) (hi : i < 6789) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6732) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6732+(i-6732)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6732) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg408 : ∀ k : Fin 4, 6961 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 7025 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (408+k.val)-6961) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 412) : 6961 ≤ seedRef (i) ∧ seedRef (i) < 7025 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-6961) := by
  have h := origin15Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6961 ≤ i) (hi : i < 7025) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-6961) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 6961+(i-6961)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-6961) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg412 : ∀ k : Fin 4, 7025 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 7077 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (412+k.val)-7025) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 416) : 7025 ≤ seedRef (i) ∧ seedRef (i) < 7077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-7025) := by
  have h := origin16Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7025 ≤ i) (hi : i < 7077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-7025) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7025+(i-7025)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-7025) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg416 : ∀ k : Fin 8, 7077 ≤ seedRef (416+k.val) ∧ seedRef (416+k.val) < 7128 ∧ seedMask (416+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (416+k.val)-7077) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 416 ≤ i) (hi : i < 424) : 7077 ≤ seedRef (i) ∧ seedRef (i) < 7128 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-7077) := by
  have h := origin17Pg416 ⟨i-416,by omega⟩
  rw [show 416+(i-416)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7077 ≤ i) (hi : i < 7128) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (i-7077) := by
  simpa only [show 7077+(i-7077)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt17 (i-7077) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7128, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs405 : i < 405
  · by_cases hs401 : i < 401
    · by_cases hs397 : i < 397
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
    · by_cases hs404 : i < 404
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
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
    · by_cases hs406 : i < 406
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
    · by_cases hs412 : i < 412
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs416 : i < 416
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18]
  by_cases h : i<7128
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7128 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7128) hj
    change Sat f (wantedMask (i-7128))
    rw [q]
    exact outGood f good _ hj
