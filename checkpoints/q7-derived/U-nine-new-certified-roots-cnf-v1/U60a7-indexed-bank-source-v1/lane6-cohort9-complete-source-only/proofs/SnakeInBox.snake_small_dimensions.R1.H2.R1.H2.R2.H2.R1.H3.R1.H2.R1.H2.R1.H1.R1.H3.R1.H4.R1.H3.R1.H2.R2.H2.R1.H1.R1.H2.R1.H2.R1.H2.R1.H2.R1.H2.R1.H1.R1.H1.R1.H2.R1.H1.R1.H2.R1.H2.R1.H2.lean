import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22c05601b007802e006, 0x24c06601b00b804e006, 0x3380a404e007, 0xdeb813c09a030010007c018008, 0x1bd7d630330190030016808001c008, 0x679823009803c8154070008, 0x6a68130009, 0x4b015803c01680a804800c, 0x12c05e82d413a06c01800b404800c, 0x13405a00d, 0x4b815c06e01f00bc05400e, 0x11602b00d802e00f, 0xbc03e00f, 0xfc03e00f, 0x2a8074032015, 0xf403a015, 0x12a015, 0x2b80dc032017, 0x3b80dc04e017, 0x3b80fc06e017, 0x12e017, 0x1a9a0cc036014009604a022010e018, 0xcc02e014009904b0250110018, 0x22d06f036017c0b804f826412c018, 0x6798130018, 0x492018, 0x2080e4052019, 0x1bd605180e4052019, 0x68f82500b405401a005a019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x679803c01c, 0x679813801c, 0x9602b00fa06501800b404801d, 0x2080f405a01d, 0x2080f406a01d, 0x28008002080f806a01d, 0x4900c0030010407a01d, 0x3e810407a01d, 0x13a01d, 0xcf3028813c01e, 0x50018008002080dc05201f, 0x34241ac060821805801f, 0x2080fc05e01f, 0x2080fc06e01f, 0x3f810407e01f, 0x679813801f, 0x13e01f, 0x50010004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0x6a682800a904c8218100020, 0x3280b4052025, 0x1c80d4052025, 0x5480e4052025, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x5480e4052027, 0x14e027, 0x19e8054028810c028, 0x6798150028, 0x4b2028, 0xc405a029, 0x960062029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x4b80c00300104072029, 0x3c8104072029, 0x5481a4072029, 0x3c81c40d2029, 0x28c0d2029, 0x5c82a4112029, 0x7482a414a029, 0x4a805802b, 0x3780fc05e02b, 0x7882c405c02c, 0x6b01d80bc05682a811802c, 0x6a683580ec05e02a814802c, 0xd0a679c15802c, 0x684815802c, 0x6a6815802c, 0x4ba02c, 0x2080f406a02d, 0x3e810407a02d, 0x1a1207583401600a9050023010e02e, 0x34241ae07582a410e02e, 0x6b81dc0be05782a811c02e, 0x6a681700b7051827c13202e, 0xd0a679c15c02e, 0x684815c02e, 0x6a6815c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x96415e02f, 0x82031, 0xdb302d010c034, 0x68f83680bc05c028c128034, 0x6d01e60b805a82b4128034, 0xd1f06d01700ad0518274132034, 0x1b405c02d41640ad0520274132034, 0xd20684c168034, 0x68f8168034, 0x4ca034, 0x3e810407a035, 0x3c81d40ca035, 0xd20684c16c036, 0x68f816c036, 0x3f810407e037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x16e037, 0x5e0100079032816008a038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2080fc07a039, 0x172039, 0x17a03d, 0x35341ae05b028c08203f, 0x1fc0ee03f, 0x17e03f, 0x12407002000c105b82740c0040, 0x26412e09200c0040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1fe0f906082dc146040, 0x4081fc0c2041, 0x7083040c2041, 0x4081f40f2041, 0x4081fc0f2041, 0x960182041, 0x974182041, 0x29006802c012408c044, 0x18e047, 0x1a9c064028810c048, 0x1b66d4e032010c048, 0x6a68190048, 0x4c825c06001e40b2049, 0x7301d80e1066832813a04c, 0x6b1819804c, 0x6b1839c0eb06f034010e04e, 0x6c281a8054, 0x3c81d40ca055, 0x6c281ac056, 0x3f81e40ee057, 0x35340f806002180c2058, 0x600218100058, 0x1b2059, 0x12e06a01f20f1054828c110060, 0xf004001c20de06a8340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x25c12402e416e060, 0x1e00e404001d00e106a8334192060, 0x8083841b2061, 0x9601c2061, 0x9741c2061, 0x1fc0fc07c01e00cc064, 0x1d40da065, 0x3e81e40ea065, 0x1ca065, 0xdc983f81f806b, 0x37ac06b, 0x1fc0ee06f, 0x3e00f107583a01a0070, 0x542070, 0xa801e2071, 0xdc983f81f8073, 0xdeb03f81f8073, 0x1ea075, 0x1ee077, 0x1bc007e03e00f8078, 0x1b9308083c41c2078, 0x1bd607c03981c8078, 0x1b9307f03f01f0078, 0x1bd607f03f00fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x32c0d604f026012e086, 0x1b0a07c82a4132086, 0x6a6b3d00fe07e0278138086, 0x6798144086, 0x6a68144086, 0x38c0e606b032018e086, 0x3724086, 0x264112087, 0x2a4112087, 0x27c11e087, 0x5b826412e087, 0x5b827c12e087, 0x6b82dc12e087, 0x88c1c20cf05f02dc13e087, 0x146087, 0x5b82a414e087, 0x5b82bc14e087, 0x19806b83541700b5050026412c088, 0x25c0d403a01700b505682a414c088, 0x7201d00d8068032418c088, 0x324132089, 0x88c1b80bc050027412808c, 0x11483b01780b005702b414808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0xde05f02e016e0a3050027c12c08e, 0x8a01bc0be050027c12c08e, 0x33c13e08f, 0x5a8274132095, 0x5c82d4132095, 0x37413a095, 0x6d817c0b805b82c814c096, 0x6d81ec0be05c02dc14c096, 0x36c0f305c02dc14c096, 0x5b827c132097, 0x6b82dc132097, 0x7b835c16e097, 0x492098, 0x6d81fe0b805b828c13e099, 0xdb02f81700b7059029813e099, 0x384142099, 0x5c82d4152099, 0x6082e4152099, 0x5c82dc16a099, 0x708364192099, 0x7c83841b2099, 0x679813c09c, 0x13e09d, 0x5e82d415a09d, 0x6082f416a09d, 0x37417a09d, 0x70837419a09d, 0x37c0fe06002fc15c09e, 0x6082fc16e09f, 0x7f82fc16e09f, 0x37c17e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x6a681c20a1, 0x3f81f80f207503981c80a2, 0x14a0a3, 0x14e0a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0xd4d096038010006082f81700a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x6a01e20c905c02a414c0a4, 0x9903680f305e02e016a0a4, 0x5a82b41520a5, 0x6d81ec0be05c02dc1640a6, 0x36c0f305f02e016e0a6, 0x5b82bc1520a7, 0x4b20a8, 0x3c41620a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c82e416e0a9, 0x25c07483041720a9, 0x7c83041720a9, 0x7883a41920a9, 0x6a815c0ab, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x7f82fc16e0af, 0x7f830417e0b7, 0x12e03e41820b9, 0x13289701820b9, 0x3fc1be0bf, 0x8083c41c20c1, 0x7281980cb, 0x1d60cb, 0x70837c1ae0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x3ec0fe07c03dc1cc0d6, 0x8083841be0d9, 0x8083841be0dd, 0x3fc1ee0df, 0x23008083c41ce0e1, 0x1b6708083c81e20e1, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0xd7a84041e20e1, 0x1b66d8583a81cc0e4, 0x11083f81f80e5, 0x11803f81f80e5, 0x1d60e7, 0x11083f81f80e7, 0x8083c41da0e9, 0x22807f03f01e40ea, 0x22c07f03f01e40ea, 0x23007f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x3fc1ee0ef, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x41a117, 0x41a119, 0x37ae119, 0x41a127, 0x41a129, 0x37ae129, 0x42212b, 0x42212d, 0x37ae12d, 0x42212f, 0x418141, 0x420141, 0x37ae141, 0x41a149, 0x37ae149, 0x41a179, 0x37ae179, 0x43a197, 0x438199, 0x440199, 0x444199, 0x450199, 0x4521a9, 0x4521ab, 0x4421ad, 0x4521ad, 0x4581ad, 0x4521af, 0x4581af, 0x4621af, 0x4381b5, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4401bf, 0x4381c1, 0x4401c1, 0x4581c1, 0x4621c1, 0x4521c5, 0x4521c7, 0x4521c9, 0x4521cb, 0x4421cd, 0x4521cf, 0x45a1e1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x4501f7, 0x9704b0248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x7f03f01e40ea03f01f00e406a, 0x663413801c, 0x663413c01e, 0x21103901a80cc064, 0x20d03901a80cc064, 0x6c2819c04e, 0x67983300d805c02d410e018, 0x6a68180040, 0x21803c01c, 0x26010c018, 0x663413c09c, 0x218082021, 0x218042019, 0xb403c00d, 0x3535a3f, 0x679b31a0a2, 0x66341c20a1, 0x6a6803c01c, 0x52009, 0x34241ae05181fc08203f, 0x353411806082e4152058, 0x6c2839c0ee06f032818c04e, 0x3539a41, 0x96014602c, 0x6a68180021, 0x2e01520a3, 0x114037817c0a004e025811c087, 0x12c02e0152087, 0x3c41ce0e105c02d41600ad0548298110070, 0x1bd607f03f01f0078, 0x1010788384130059, 0x35380fe07e030010c040, 0x10107883840b2039, 0x6a684520d005802b414009e044021c08203f, 0x1a9a11485001800ac0438200070029, 0x372407903901a80d2029, 0x342422908083c417c0b805a82a410e02e, 0x6a68168034, 0x6a6816c036, 0x36cd9e803501980c8007, 0x2500a803400e0052024, 0x2500a803400dc052024, 0x29006802c015409a049, 0x37ae04f02480bc04000c, 0x2500a801c00a404c024, 0x43a0e106b82f813e087, 0x3534140060020007c03c, 0x4b8128054019c06e029, 0x460130058010006402c014, 0x4a015006801c00c0052026, 0x4a00d003801800a404c024, 0x46013005801c0080032016, 0x4600b0038010006402c014, 0x46013005801c0080032014, 0x6a682800c004001f407001d, 0x6a682800c004000dc06a029, 0x8a41e20cd056828011c088, 0x67983300e106a82e010e018, 0x6f5c0aa04d01e008003a014, 0xdeb81a00b004d02480bc05a020, 0xcc6850018008003f810407002d, 0xd1f06601b008804380e4052018, 0x19e608c027c12e08702c008003a008, 0x67983c01c80e307102000e807083381980c9063828c110060, 0x6f5f61426412c09204520f1056828011008702780bc040008, 0x10e007, 0x7401a006, 0xb401a006, 0x5401a006, 0x26812408a006, 0x3280a404a006, 0x1680a404a006, 0x2a812408a006, 0x6f5c08802400a0030010006, 0x8a418c0a604b0238110087, 0x4460dc05a82b413a099, 0x23009804301e40ae038, 0x6601c20d705c026410e018, 0xcf307802000e106b83541a0060, 0xf606c02f816e0a9050026410e018, 0x3534140060028c13208003e80e0068020, 0x101078838410e059, 0x6f5f5399e606002d813008002c00e0040006, 0x1b0b08083c41c2087, 0x101078838410e028, 0xd4e68fb3180fe07e03e01800b905b82000b004101c00a4040006, 0x4041e20e1054021c070036, 0x14108083c41c20b7044021c0ce038, 0x33214808083c41c20d806b82b81520a604b021c0ca044, 0x22107a03901c20d706a82f01700b5054829814009d04b025010e034]
def ts : List Step := [⟨0x5042020f1070821c070036,90,0x7700da02c805800ec0008009c00c0018800a03860040000000b036806c8065018503ae0488062809300c4029c04a007b0002024405981a40362024805100a300da01d00e280a40304075805680ae00ea01d80d1019c015804e805301440282050809f013b029404fc09e0148028e05180a280f400c603040cd01d403a606380bb8179018e065c0c3018d03a007000be017e025804ac094811d025402d806401d5034a05ec0be81d2⟩, ⟨0x358c0fe07e03c41d60d0054828013a08703f01c008203d017008001c008,17,0x40166044402c00a800aa05c406880d202b0016402d0179031a05ec031810a⟩, ⟨0x11403f81f80ea05f02e016e0a6,3,0x41c0998161⟩, ⟨0xd6305001fc0fc07883401800b805b82a414008704000e005201f,25,0x1a10340076c0ed000d005a00bc018003102ee05e40c681910214030406400aa02ec066801a007c006c065c0c3017b⟩, ⟨0x22807f03e01cc0e105f02e016e0a6050027c138087,8,0x24603c806d019902e6058406100c4⟩, ⟨0x2020f1070821c070036,58,0x2901120264018806581a302a805480a881dd033604140d2005400ac00940120029005406400ee007900f800d001b01d9015405d8064019a018204280ea81d4024202d80950129025605f00bf012c038007400c300f4032e04740c7017702f2063406381d3034a05ec0be81d2⟩, ⟨0xd6308a42900f105c02d415a0a9053028011c088034016008c006,9,0x1c4011002300478103036e04140bd8151⟩, ⟨0x22908083c41c20a904380fc06c02f,58,0x5701ce0078027802780a1008e001c01180550228077c04481c903a003d00318078034801100a18149033803000618018003400f401d00490190069403e0077015e02d4030812b025401200ef01d3025207040c801c0018400a80168186023a05dc0bc818d02f605f40e900c7⟩, ⟨0x8083c41c20a904380fc06c02f,26,0x9801dd03b60780014802a032000b409501290256031c0c3011d01e805dc0bc818d00f0077806401a502f605f40e9007c⟩, ⟨0x4041e20e1054821c07e036,32,0x24604c006d01cc03b605cc0b081500346078403e012a025204ac03c01a40088030c00c001a03bc061808e81d302ee05e40c680c8034a05ec0be81d2⟩, ⟨0x1a3e0cc04041c20c005a828012c08702080f4072029,13,0x22004e035804f0016037801e000c80c0003000680bb8179⟩, ⟨0x2020f107082a410e036,64,0x11c0088047802403740148046004d022202a002d0113023e04d807a80db02be05c00ab0131025c05b40a9814d02a005380f18079035a07880550176019006680248121016c031c0e800f4032e01e00d20044028e06700240129025404ac0618018003407780c3011d03a605dc0bc818d034a05ec0be81d2⟩, ⟨0x1bd7d6307382020fe07e03841a00c0056825810e06001e80e405200c,34,0x48000301ea023c03300ed024a03580e50131025c05680110021029e053801381e3018e03d00cb8063032201e00d200440032006000d018602ee05e40c6817b⟩, ⟨0x8a4332101078838410e036,58,0x2f00c9037e03680c20123018c06b00b9015f0262053c0a6814e032e064403c006b008801f00d001ad03ca05b80e100560380027c06181a5016c051c0ce0048025204a80958115022805d008481e40032030000c001a03bc061808e81d302ee05e40c680f402f605f40e90121⟩, ⟨0x452101078838410e036,51,0x6e40080091002c06e00f3008f036e008806100e9034006b40f2816e024202d807a019700f0051c0ce0048025204a809580c0018600600bb8179031a069404f81c200ac070008a811402e804240f20019003407780c3017b02fa074808e81d3⟩, ⟨0x101078838410e036,42,0xe401c70118004004880e6002c06e00de015003ce07180e1005602e804240f200c30180006000c819c0034012003c01de034a04a8094812b0380061808e80f402ee05e40c6817b02fa07480c881d3⟩, ⟨0xdebec284501010708300170096043816006e029,31,0x6cc00881850126049007900d40184003c0150190034801f001581b6006800d80a3813d016c031c07a019702ee05e40c68046030c05ec0be8150⟩, ⟨0x83410007903901a80d005801c00dc0600290100064028006,10,0xe28183036201c400900760366052809f813c⟩, ⟨0x1bd6d4d05001fc0fc060020006e029,9,0x1b501660640038002b006c065c0230186⟩, ⟨0x37ada9a07f03f01f00c0040016006e029,17,0xa30166060c039007100ea01d80a5014503d606880ce00ac027402980230186⟩, ⟨0x6f5f6142280808384180099043816006e029,37,0x1b30022005404980d7024803c80f4819902a003d0060007c006c06900db0029001e00d002301bd032004f40cb8191018400a80158147016c06180bb8179031a05ec0be80c7⟩, ⟨0x25c12c05e023008003c816007e03801b80a4040014,8,0xec004c02501b3015200640ba8174⟩, ⟨0x8083c41c2087,47,0x38c0d1810903dc07b402b00af004806d400780b503200690030007000f800ac0db0034006c07440a58147027a07b0023007303d0074c0bb8179032e06180c6817b02fa07480e801c0016c04a808e8129025605f00bf012c⟩, ⟨0x3f81f808602080fc07a037,7,0xa005a0187016a00b803800bf⟩, ⟨0x3534140060026410c08003e80e0068020,2,0xe780bd⟩, ⟨0x1b0b08083c41c20a3,3,0x4a008100fe⟩, ⟨0x1ae0d603ac17c0bc05782b405c02c,6,0x68005b00a2044c09b8136⟩, ⟨0x8083c41c207d,68,0x35600fc01d8108007c041008380f503e605880ae815702aa04bc09380b701700394034806e019a014c02e8177011402f00f9017d02f607c4028008d005a01ac02b018700d80160014012102f005e80ca80b0012e0500071019d00f801e40f80034006c051c09d00bf033e025805b018a033c04740be017e025807bc095812a⟩, ⟨0x8083c41c20a2,67,0x6ac01f803b021000f8082010701ea07cc0b1015d02ae05540978127016e02e0072806900dc0334029805d02ee022805e012102f005e80ca8097028003880ce807c00f207c00280061011a015801200b000d600940c3802f016a02d00fa00360068051c09d00bf033e025805b018a033c07bc095012b02f805f8096011d⟩, ⟨0x4041e20e1,33,0xe3033001900848128032c03f80fa80250048061c01780b5016807d001a0036028e06280cf819d0274067804b00bf03de05f00bf012b023a04b009500b6⟩, ⟨0xfe07e02a4146099,27,0x5fc0428084006e02c80cb819e017403900be017e020202940558147027402fc063817b02fa04b409c80fe01f603f007e8198⟩, ⟨0x7f03f01e20a304081fc08202c,16,0x13002c80410085017e031c0a8813301fc03f402b004c008206600848196⟩, ⟨0x3f81f80f105181fc08202c,34,0x12806a030e042c0160032006c07e00c9015402ac04cc0a3813a017e01e00cc018b003007dc084819602ee05e40c6817b02fa04b409c80fe01f603f007e80c7⟩, ⟨0x3727a9a12e09201fc0fc05c82a4080019,9,0x2000fc02c80c9811b0234061809e813a⟩, ⟨0x1fc0fc060828c0fa02c,36,0x4c02100350187016401e8085802c023404340aa01560266051c09d01fa003005dc0bc818d01be07dc0cc0109032c01580bd817d025a04e407f00fb01f803f405f80c7⟩, ⟨0xfe07e03c414602c,39,0x25401000b20138043803d003503f605fc0fc81fa0316006006f81f700f00660084819600ac029405581560266051c09d00bf018e05dc0bc818d02f605f4096813901fc03ec07e00fd⟩, ⟨0x7f03f01800a905181f408202d,29,0xb2021c021003d0034006a01600ab0133028e04e805f80780330062c00c01f702ee05e40c6817b02fa04b409c80fe01f603f007e80c7⟩, ⟨0x3f81f80c0054828c08202d,32,0x21801900590057010a00cc0dd817f03fa03fc05280ab028e04e805f80780330062c00c01f702ee05e40c6817b02fa04b409c80fe01f603f007e80c7⟩, ⟨0x3f81f80f107082a4146041,54,0xdf00cc013a048002600910126022c04d0041003c007c00e8097016402180c9811a021e020c04381fe024207d80c780ff02f805f8080816b02d405a4099816f026804f409d00bf018e07f00cc001803ee05dc0bc818d02f605f4096813901fc03ec07e00fd⟩, ⟨0x1fc0fc07883841520a3,36,0x39a024c04881cb000a02c8050011003f406180ff80060030037c03c01f7033004840fb016f026804f409d00bf018e05dc0bc818d02f605f4096813901fc03ec07e00fd⟩, ⟨0x1b66cf404a015006a03400e005a029,8,0x34c000801c01c60360069c0218109⟩, ⟨0x36cc12806082fc17a0a805181a805a025,29,0x6f035c03bc08a0189022c03ac0d300640070071801c80c701fe0804025804002ee05e40c6817b02fa04b407d80fc01fa05e00bd0100⟩, ⟨0x10007f03f01500a3050018008002d,37,0x19003801f407580bb01de06940d4020200fe02000c30168026a01e0100804b008005dc0bc818d02f605f409680fb01f803f40a0013a014a02fc063813901fc05e00bd0100⟩, ⟨0xfe07e03c41c20a3,55,0x384078818900ce026808a00e7008e06200d280b2010c006802200460090080c03c02010096027c0200109040007f00bb8179031a05ec0be814002de058c0af012d0274029409a0135027204840fb00fb01ee03e007e00fd01fc02fc063818f01fe05e00bd0100⟩, ⟨0xdb303fc1c20be05c02dc14609f03c00b4040018,29,0x1aa011602c40c200e601ce035400b80d302c4063002e00dc01c003cc018818f01fe05f00bf010102f605f409680fb01f803f40c400c7⟩, ⟨0xdb309601fe0f107082f81700b7056828c0f00340180080030008,54,0x5f00e6032802680018009016204e009300dd023c023c07c810601b203b40b7815f02dc05b00b500ce02b605740ac815c01a203a803400d601d00604102812103ec03d807b80f8031e03fc04f819602ee05e40c6817b02fa04b407d80fc01fa01900c400c7⟩, ⟨0x36cc25807f83c41c20b80518104072029,53,0x401620398073809a022e05bc067815d02b8003006880ea00d0017c0740181023003c008e0206022a04500c40064034a011c00d0044008c0120043018a024207d806380f601f0063c07f809f032201080cb017702f206340bd817d025a03ec07e00fd⟩, ⟨0x6d9836819607c03841ba0d906b02e014609e04b8154072029,28,0x29202c40d480450116023c03280e601da03b006c00b901d0031c0be017e0202012c0bb8179031a05ec0be812d01f603f007e8097⟩, ⟨0x36cc25807f83c41c20b805b828c072029,49,0x13d035e003800d818b0030060007000e90410025c048809a0132026c06f01260028041806c816f02be05300ad016702ca059807d0081023204840fb00c701ee03e00c780ff013e05dc0bc818d030c081c0bd817d025a03ec07e00fd⟩]
def os : List (Nat × Nat) := [(473,0x5042020f1070821c070036), (474,0x358c0fe07e03c41d60d0054828013a08703f01c008203d017008001c008), (475,0x11403f81f80ea05f02e016e0a6), (476,0xd6305001fc0fc07883401800b805b82a414008704000e005201f), (477,0x22807f03e01cc0e105f02e016e0a6050027c138087), (478,0x2020f1070821c070036), (479,0xd6308a42900f105c02d415a0a9053028011c088034016008c006), (480,0x22908083c41c20a904380fc06c02f), (481,0x8083c41c20a904380fc06c02f), (482,0x4041e20e1054821c07e036), (483,0x1a3e0cc04041c20c005a828012c08702080f4072029), (484,0x2020f107082a410e036), (485,0x1bd7d6307382020fe07e03841a00c0056825810e06001e80e405200c), (486,0x8a4332101078838410e036), (487,0x452101078838410e036), (488,0x101078838410e036), (489,0xdebec284501010708300170096043816006e029), (490,0x83410007903901a80d005801c00dc0600290100064028006), (491,0x1bd6d4d05001fc0fc060020006e029), (492,0x37ada9a07f03f01f00c0040016006e029), (493,0x6f5f6142280808384180099043816006e029), (494,0x25c12c05e023008003c816007e03801b80a4040014), (495,0x8083c41c2087), (496,0x3f81f808602080fc07a037), (497,0x3534140060026410c08003e80e0068020), (498,0x1b0b08083c41c20a3), (499,0x1ae0d603ac17c0bc05782b405c02c), (500,0x8083c41c207d), (501,0x8083c41c20a2), (502,0x4041e20e1), (503,0xfe07e02a4146099), (504,0x7f03f01e20a304081fc08202c), (505,0x3f81f80f105181fc08202c), (506,0x3727a9a12e09201fc0fc05c82a4080019), (507,0x1fc0fc060828c0fa02c), (508,0xfe07e03c414602c), (509,0x7f03f01800a905181f408202d), (510,0x3f81f80c0054828c08202d), (511,0x3f81f80f107082a4146041), (512,0x1fc0fc07883841520a3), (513,0x1b66cf404a015006a03400e005a029), (514,0x36cc12806082fc17a0a805181a805a025), (515,0x10007f03f01500a3050018008002d), (516,0xfe07e03c41c20a3), (517,0xdb303fc1c20be05c02dc14609f03c00b4040018), (518,0xdb309601fe0f107082f81700b7056828c0f00340180080030008), (519,0x36cc25807f83c41c20b80518104072029), (520,0x6d9836819607c03841ba0d906b02e014609e04b8154072029), (521,0x36cc25807f83c41c20b805b828c072029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 473 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1a0c668193464518c861e186c617168056b15a8567159856214e453814a8527148c520147851114144ee13b44e813984e113704d013104a01268498122844610d44320fa43dd0f6c3bd0e2c34c0d0033d0ccc3120bd82e909f427c09e8264090021008141cf060c11a04040cf024408a else 0x2a40a54292ca3728d4a2f28809af263c9832608970258095e2570956252494724a8920244090e24308f223c48e223448c8225888521c086b21948642188857214c83c20c87d21ef47ac1ea47a81e9879e1e547761db87681d747591d5c74d1c0c6f91be06e41b706db1b586b11ab86a9) else (if page<3 then 0x41ed06d417505c4155054413103840dd03540b10244085013403100a3fe0ff13fb8fe53f90fd73ed8f9c3c58f083c14eae3aa0ea539f8e663994e603844e0a37f4dfb37d8dc435dcd5e3564d54352cd4234d4c7e30a4c0d2e30b6c2da0b672d4cb0a2c18b052b98ae52b44ac62a6ca91 else 0x4de93794ddd3764dd53714dbd36d4d853604d5534c4c9d3254c8531c4c6d30c4c153024bfd2fc4bd12e94b912dd4b212c34b012b34ab52ab4a9d2924a0927e49a9268498d24848f523b47e11dd47551b946dd1af46a119f45f116c454d14543f10f843c10ec43390cb43210b64261096)) else (if page<6 then (if page<5 then 0x58c162a588561d585d60d57f95f757ad5ea57a55e8579d5da574d5cc57215c756e55b056bd5ae56b55ac56a15a25675596562557e55c1564552954653714cf52c54b0521d44450cd426508d422507941c50353f84fdd3f24fc53eb4fa93e64f7d3c54edd3b54e693874e0537e4df537c else 0x60c17ef5fb97ed5fb17e95fa17e75f997d75f557cf5f017bd5edd7b55e797755db57695d8d75d5d5d7535d4974f5d397495d0173f5cf973c5ced73a5ce57385cdd7365cd572e5cb572c5c9d7265c917205c6970a5c257085c1d7015bd16f05a2168459d567259c5645590563e58e1634) else (if page<7 then 0x79b5e6c7635d5774b1d0f7371cd47301cb47285c937249c91723dc8e7231c8171d1c6c71a5c677171c5a7151c4970a5c286fe1bc56e9dba46e85b896e21b666d0db326cb9ae965f595464e593764c991b64558cf624188f61f587861d986a6195861613d84d611584460f183b60dd836 else 0x1fbf7ef9fbd7ef1fb27eb1f9e7e01f6e7c59ef57b7decd7ac9eb07a89e927a1de847a0de8179dde7679d1e73))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 63, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 383) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg383 : ∀ k : Fin 25, 6176 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 6576 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (383+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 408) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg408 : ∀ k : Fin 1, 6832 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6893 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (408+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 409) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6893 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6832) := by
  have h := origin7Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6893) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg409 : ∀ k : Fin 3, 6893 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 6993 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (409+k.val)-6893) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 412) : 6893 ≤ seedRef (i) ∧ seedRef (i) < 6993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6893) := by
  have h := origin8Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6893 ≤ i) (hi : i < 6993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6893) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6893+(i-6893)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6893) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg412 : ∀ k : Fin 3, 6993 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 7070 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (412+k.val)-6993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 415) : 6993 ≤ seedRef (i) ∧ seedRef (i) < 7070 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6993) := by
  have h := origin9Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6993 ≤ i) (hi : i < 7070) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6993) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6993+(i-6993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg415 : ∀ k : Fin 4, 7070 ≤ seedRef (415+k.val) ∧ seedRef (415+k.val) < 7128 ∧ seedMask (415+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (415+k.val)-7070) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 415 ≤ i) (hi : i < 419) : 7070 ≤ seedRef (i) ∧ seedRef (i) < 7128 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-7070) := by
  have h := origin10Pg415 ⟨i-415,by omega⟩
  rw [show 415+(i-415)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7070 ≤ i) (hi : i < 7128) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-7070) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7070+(i-7070)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-7070) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg419 : ∀ k : Fin 1, 7128 ≤ seedRef (419+k.val) ∧ seedRef (419+k.val) < 7188 ∧ seedMask (419+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (419+k.val)-7128) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 419 ≤ i) (hi : i < 420) : 7128 ≤ seedRef (i) ∧ seedRef (i) < 7188 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-7128) := by
  have h := origin11Pg419 ⟨i-419,by omega⟩
  rw [show 419+(i-419)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7128 ≤ i) (hi : i < 7188) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-7128) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 7128+(i-7128)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-7128) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg420 : ∀ k : Fin 26, 7188 ≤ seedRef (420+k.val) ∧ seedRef (420+k.val) < 7588 ∧ seedMask (420+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (420+k.val)-7188) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 420 ≤ i) (hi : i < 446) : 7188 ≤ seedRef (i) ∧ seedRef (i) < 7588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-7188) := by
  have h := origin12Pg420 ⟨i-420,by omega⟩
  rw [show 420+(i-420)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7188 ≤ i) (hi : i < 7588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-7188) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7188+(i-7188)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-7188) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg446 : ∀ k : Fin 18, 7588 ≤ seedRef (446+k.val) ∧ seedRef (446+k.val) < 7988 ∧ seedMask (446+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (446+k.val)-7588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 446 ≤ i) (hi : i < 464) : 7588 ≤ seedRef (i) ∧ seedRef (i) < 7988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-7588) := by
  have h := origin13Pg446 ⟨i-446,by omega⟩
  rw [show 446+(i-446)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7588 ≤ i) (hi : i < 7988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-7588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7588+(i-7588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-7588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg464 : ∀ k : Fin 2, 7988 ≤ seedRef (464+k.val) ∧ seedRef (464+k.val) < 8077 ∧ seedMask (464+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (464+k.val)-7988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 464 ≤ i) (hi : i < 466) : 7988 ≤ seedRef (i) ∧ seedRef (i) < 8077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-7988) := by
  have h := origin14Pg464 ⟨i-464,by omega⟩
  rw [show 464+(i-464)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7988 ≤ i) (hi : i < 8077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-7988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7988+(i-7988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-7988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg466 : ∀ k : Fin 7, 8077 ≤ seedRef (466+k.val) ∧ seedRef (466+k.val) < 8128 ∧ seedMask (466+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (466+k.val)-8077) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 466 ≤ i) (hi : i < 473) : 8077 ≤ seedRef (i) ∧ seedRef (i) < 8128 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-8077) := by
  have h := origin15Pg466 ⟨i-466,by omega⟩
  rw [show 466+(i-466)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 8077 ≤ i) (hi : i < 8128) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-8077) := by
  simpa only [show 8077+(i-8077)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-8077) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8128, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs415 : i < 415
  · by_cases hs408 : i < 408
    · by_cases hs383 : i < 383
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
    · by_cases hs409 : i < 409
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs412 : i < 412
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs446 : i < 446
    · by_cases hs419 : i < 419
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs420 : i < 420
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
    · by_cases hs464 : i < 464
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs466 : i < 466
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin15Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16]
  by_cases h : i<8128
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8128 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8128) hj
    change Sat f (wantedMask (i-8128))
    rw [q]
    exact outGood f good _ hj
