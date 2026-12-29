import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0xdeb83a01b00cd05481c4030005, 0x2a812408a005, 0x41804e017007801e006, 0x9c01e007, 0x9c02e007, 0x2b812408e007, 0x33812408e007, 0x6f5c0a00300100038018008, 0x1bd7cdd66340c204f0180038018008, 0x1600a403800d006102e01600a004f024808001e008, 0x9401a00700300148098048008, 0x4c81a80d204a01d00e405c02c01580a904401a007003501800b4052008, 0x1b67d2004a01860c105f82f413e06801c00b4052008, 0x5200d00580280124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d005802a8134092008, 0x148070030c0d006002c0134092008, 0x5200d006102b813c092008, 0x70030c0d006002c013c092008, 0xd4d05200e206802b8154092008, 0x66e8032009, 0x66e8052009, 0x1bd7cdd030c0c2009, 0x33d19ba054028810c009, 0x29006803281600ae05002480a402400a, 0x361400b, 0xcdd00b403c00d, 0x52018606802c013c09200d, 0x6f5c0bc03e010007c02c00e, 0x4b815c06e01f00bc04c00e, 0x13c03e00f, 0x13c05e00f, 0x3614013, 0x1b670e004001860c105c0100074018, 0xcdd09703300e006c02e014009d0440218080018, 0x4421ce0cc03541a00cf06182e01400990440138098018, 0xcdd026010c018, 0x7c83541860b50548280132018, 0x492018, 0xcdd0218042019, 0x1c80d4052019, 0x1c80dc052019, 0x19ba0a0030010c08003f810406a019, 0x124070023010006183041700a902c0100074019, 0x19ba12e04601c00980430160080019, 0xcdd04001f20f6074035c1aa0c30608264080019, 0x5200d006702b8140092019, 0x2c8154092019, 0x2c815c092019, 0x3c81840b2019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0x28008002080f806a01d, 0x1ac60e603f41e20ca06201840ba01d, 0x13a01d, 0x3f810407e01f, 0x13e01f, 0x6d9f37598d0a0030010007202080e005a020, 0x50010004101f00f0070020, 0x50018008002080f0070020, 0x3535a130a003001740b404001f4070020, 0x6d9c1e00e006002000fe06802c8140082020, 0x1a9a0a002e81720a904c8218100020, 0x1a9acdd0184074021, 0xcdd0218082021, 0x41a07203501980c8022, 0x186023, 0x3280d4052025, 0x14a025, 0x69033ce0ff06082fc052027, 0x1bc0ce027, 0x19e8054028810c028, 0x6a01d00b80548298110028, 0x2000fd07c83a01b00b505682a4110028, 0x4b2028, 0x1b670b803c01cc0e407002000e4068030014005a029, 0x15005c0100071033814005e029, 0xdebe6e81e207102c0124070029, 0x4b80c00300104072029, 0x4b80c304c0180072029, 0x21d0e0030c1700a904e82641020680300100074029, 0x1e00c30348124074029, 0x5c01e0080038819409a029, 0xb802a410007d03881940a0029, 0x15005c010007f038819c0a0029, 0x1c00c303881a40c0029, 0x7482e4152029, 0x960152029, 0x12403b01b00d006682f01700b005682901440a004c822010c02c, 0x1a14cf386b01d80bc058029011802c, 0x6b01e20cd05e02b414802c, 0xd0a679c15802c, 0x1bd708003f41f20e806c03541860b805000e806a02d, 0x30c15006002480e807002d, 0xd0a679c15c02e, 0x3881bc09e02f, 0x92415e02f, 0xdebe6e813008602c0140070030, 0x361598d0b8034419a08003881a00ce030, 0x82031, 0x2040e2031, 0x30c168034, 0xd20684c168034, 0x12e0104072035, 0x3e810407a035, 0xd20684c16c036, 0xd4d690016c036, 0x4a01860a803801a0074038, 0x19ba12e05002000f9074030c1800ad054826410007d0300124082038, 0x9240b2039, 0x172039, 0xd4d66eb31a1c908003c81d40b805a826408003a, 0xd4d07002000bc05c028008003a, 0x6d9c4b81c0080030c1820b805682a408003a, 0xd8507381dc0de065031809c03a, 0xd4d04601820ba05c82a40b003a, 0x6181c00c003a, 0xdb3830c0e003a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x1f40da03d, 0x1fc0de03f, 0x17e03f, 0x1ac608003341940c606082e015a0a904f826409c040, 0xd4d030010c040, 0x10007c83d01d00d506082f0132040, 0x36ce0f907903a01b00c105b82d4140040, 0x7e83e41d00d806082d4140040, 0x7f83e41d00d806082dc140040, 0x7002000c105f02e0140040, 0x6d9c39210007c83c81d00d806082e0140040, 0x4b80e006082e4152040, 0x26412e09201c0040, 0x6d9c1e007f034014009e041, 0x36ce24807903040e407103701a00a0041, 0x4081c40c2041, 0xf006182040c2041, 0x1b9307c02040c2041, 0x36ce0f204081c80e2041, 0x924182041, 0x960182041, 0x328154092045, 0x1bc0ce047, 0x6a68190048, 0x1840a2049, 0x1c40a2049, 0x12c04001e20e806182b40e004c, 0x3e01cc07e83c41d00cd06503100e004c, 0x3b01a00cd06503101600a0047023011004c, 0xe603701a00cd065031011804c, 0x3981c407603901a00cd065032011804c, 0x8841b80d0066830c13c04c, 0x3c419a0c906182b415204c, 0x3980ec068030c15a04c, 0x358c1cc078830c15a04c, 0x33742490e484001a00cf061830417004c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x1840a204d, 0x1c40a204d, 0x5c01e008003e81c40d004d, 0x7f83a01b00c906182bc11004e, 0x7b839c0f0073034019e0ca06302b811c04e, 0x7381ae0d0067830c13e04e, 0x358c1ce078830c15e04e, 0x6b1819c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x5c01e007103701b00d0050, 0x5c01e008003881b00d0050, 0x5201f20d906182640d0050, 0x4081840b2051, 0x1c40c2051, 0x66030c0e2051, 0xa84102051, 0x7f8360186051, 0x1a2051, 0x6c281a8054, 0x19ba0cc03201860b805482700b2055, 0x6c281ac056, 0x510218100058, 0xdebe9002000c306082e4150058, 0x1b2059, 0x1fc0de05f, 0x1b3807203800c8060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x1860b904c82040e2061, 0x37261f8074036017e0bd05c02040e2061, 0x1b9307c02040e2061, 0x37260fe07e02040e2061, 0x1bd6dc982040e2061, 0x1d20c906182a4102061, 0x1bd6dc983e0102061, 0xff06182e015e061, 0xdc9ece41cc066, 0x7882040e2069, 0x1d2069, 0x18606b, 0x1da06d, 0x6d941f00f207801e00e4070, 0x1bd607903c010c070, 0x542070, 0x4081f40f2071, 0x4081fc0f2071, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x6d98186073, 0x1b6708083c8182078, 0x6d9c1f0078, 0x1f2079, 0xfe07d, 0x6f041fc07e, 0x202081, 0x34c0e605b02b814e086, 0xdc967a01d4086, 0x186087, 0x9603500e805c02a4148088, 0x2a4132089, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x33c13e08f, 0x33c15e08f, 0x492098, 0xcdd6634142099, 0x1f808003fc1f20f106b82e0152099, 0xfc04001fa0f9074036016a099, 0x3ac0f906b830c16e099, 0x7c8304172099, 0x7c8364192099, 0xcdd663413c09c, 0x3b80e006e835019809c, 0x7e830417a09d, 0x6e835419a09d, 0x7e837419a09d, 0x6082fc16e09f, 0xe004001820be05c02d415a0a0, 0x7002000c105f02f01700a0, 0x30c1820a1, 0x1860a3, 0x9601e20c906182e01520a4, 0x5a82b41520a5, 0x1a407202d01580a5, 0x4b20a8, 0x25c07c83801720a9, 0x4421f808003f41f20e806c03541860a9, 0x7201d00cd06483181880a9, 0x3d80fc07803b41c80ac, 0x4ba0ac, 0x6082f416a0ad, 0x1b67cdd092438010006183041700ad, 0x7e830417a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0x7f830417e0af, 0x1820b1, 0x4ca0b4, 0x7e83e41ea0b5, 0x19bacc6892438010007e83041700b7, 0x2000fd07c83d01d80e806e03601780b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x4420fe07e03c81d40ba, 0x1860bb, 0x3f41ea0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x18a0c3, 0x18e0c3, 0x3900f907883601920c3, 0x1960c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x7c83c41d20c9, 0x34419e0cd, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x3f41ea0dd, 0x3fc1ee0df, 0x3f41ea0ed, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x45a199, 0x4421a5, 0x4521a7, 0x4521a9, 0x4621a9, 0x4421ad, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c5, 0x4421c5, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cf, 0x43a1d7, 0x4421dd, 0x4381ed, 0x4421ed, 0x4521ef, 0x4461f1, 0x4401f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x4ca249, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3615ac7, 0x8841f20d806a830c16a099, 0x37ae1cc0e004001fa0c305c018408003a, 0xdeb8884380100078830c1700610280100074008, 0x6182e00e003a, 0x6181c00a003a, 0x1d20c305681c00b203a]
def ts : List Step := [⟨0xe906182b40e003a,27,0x48806300ce025a01b806280b802be032807b811c01bc05580ab807a0220037c08d807102ba024c04a015e00ee05600ac811f⟩, ⟨0x8003c41d00c906182b40e004c,6,0x7d8096013802840ac811f⟩, ⟨0xc305681c00b003a,24,0x17201d8040012c011803380b080dc0170037c07b811c00f404400ae80a2012602500af007702b0056408f8160⟩, ⟨0x6182b40e003a,25,0x104013a043c0a28140024202cc05d016202c0045408b011b0238044005a00a10144024c04a015e00ee05600ac811f⟩, ⟨0xcdd03e01d00c305c82a40e407003081640a2020,31,0x980208033025e03340670097021e02cc05780ba01be046008d811c024004400a281400298050407f00930128056008a8116014202880ac811f⟩, ⟨0x30c0e003a,32,0x10e020004680b802c8016407e00fb009a054c080016302bc057406b0078008401dc06780f700f203780ab015700f405600ac811f0220037c08d807b⟩, ⟨0x4b80e806181600a203a,42,0x168023013e04f403b0143010003f8047012c01f6024c05480be017a02fc0a980b1012a028c05500b0016402d008c8115022c046808d811c019601e4088015802b2047c03d816501b802e006f80f7⟩, ⟨0x6d9c4b81c909403a01860b8054826410206802000e8052019,34,0x6005e005401d00348137027a04d003901430280046408d811c023a055408f015700f403700338165020e020006f801700f204400ac0159023e03840a90034⟩, ⟨0x1b67d2004a01860c105f82f413e06801680a4032008,7,0x1b401580f3001a05600ac811f⟩, ⟨0x4b82590e003401900c305c02a41320810300130074019,46,0x4d00ff0292051009f00e301e0014c077016800bc01cc03a00850230047808e815700f4037009680bf01ec020004700be023802f4065811b0234046406f80d202a8005c03c811002b00160026807b02ca02840ac811f⟩, ⟨0x19ba11083c01a00c806182b013c04c,15,0x3fc04d00f201c6026c0770119023004740508159023e04fc0a2814a⟩, ⟨0x4b224911087b839c0c806182b00c00580280130074019,51,0x1100018006006000680318008016e029800e00a701ca00ec0b5005e022c046008d011e008a032c011001b02ae01e803380b801ee02f806901540052004009800bf01be048c0548014012601600b28017009a01e4088015800f602840ac811f⟩, ⟨0x4b8259074030c15206002c0130074019,71,0x2f00640091012402d405600f101dc033004c807f013a03900b5814b028c051409d813a02d2048c0548014001c004004980fe02ce00d00170115022c046008e80de02ac055c03d00dc02cc04b4098013200ec020004700be023802f4065811b0234046405c00f7025802fc06f80d202a8005c03c811002b00160026807b02ca02840ac811f⟩, ⟨0x25c12c83a01860a9030016009803a,61,0x70190000005e0002012202d40128123015200500070010012603f80998146028404f009d813a01c2008c013016c0142045408b00de02ac055c03d00dc02cc04c007b00760100023805f011c017a032c08d811a023202e007b812c017e037c00b8079022005600ac811f00b0013403d8165⟩, ⟨0x1b6704081e40e4071,3,0x34c06800d1⟩, ⟨0x37af9ba12e030c13006002c0140060029,3,0x19002900df⟩, ⟨0x12e09641d00c305481800b003a,41,0x86024203b40b78093002405b402c0017009a045408b007901b8019c0b3013001ec01d8040008e023805600ac811f025802fc08800d802dc02f805c00df01ee059405e807b0196046c08d0119⟩, ⟨0x4520f1074030c1700b6054822009c028,10,0x6e80a80096051809b013501be04680ac811f⟩, ⟨0x10007f83e41e20e806c030c1700a90440138080028,13,0x114021c02140a7013b02e2021007b008001be05600ac811f⟩, ⟨0x92438010007e83e41e20e806c030c1700a90270100074028,17,0x14e021a05c4088810a00e6047403c811001ec020006f815802b2047c07080e7⟩, ⟨0x9701d00c305481800b003a,56,0x1f4038004f0136028a04d009d813a02e6020c0958172002800480498117010c02b807080160192039c014012900b405400a9817001b005b803b00f601000238098012c017c02f405f81190234046c08e00cb00f204400ac0159023e01ec0b280dc0170037c07b8166⟩, ⟨0x38214808003e41e20e806c030c1700a904c81c40d004e0248100050008,21,0x15016a02dc07e80eb021e05c40b9011b023804400ac0159023e038409d013b028e04e40a7813d⟩, ⟨0x1c107883a01860b805482640c20580280124074028,45,0x360070043c010000a01d2002405b801d002605d40a78145027a04e808a81180238047403d80dc00ce01080458131003001e405700c9026003100610165017003dc06f015602ae01e80ac0159023e044006f811b⟩, ⟨0x3800f107403601860b804081840a003a,23,0x534060815c00e6021406e0018018803780ab015700f4046c03c811001ec0200045816501be05600ac811f⟩, ⟨0x9704b00e806182a40b003a,33,0x117012605080bb013b02ee02b806480e7025201680a8015302cc04c006200fc018405d00b280b801ee03780ab015700f405600ac811f0220037c08d807b⟩, ⟨0xdc9ea683920e806c03041700a004081c40c203a,9,0xc100e602140a7013d0284050c06e008b⟩, ⟨0x1c007403601860b80408184074029,39,0x7c010806200ea018402401130224031c061815b028c05140a7014d018201f80398085022c046008f00dc025c031006f015602ae01e8088011b01ec0200045816501be05600ac811f⟩, ⟨0x7e039c14807f83e41ee0e806c030c1700680308124074008,9,0x13016e01d409381250218045808c011f⟩, ⟨0x1d00d806182e01520680308160074029,46,0x880a0016a049809400fd021e05ec087010d029e05180a2813d027604e80bd0093024205e408a81160230047006e00c20260006006200de02ac055c03d011b00f2044007b0080011602e007b816501be05600ac811f⟩, ⟨0xcdd09702300e004c02180b0040,2,0x170026⟩, ⟨0x3a01860b805482640d006102c0140074029,18,0x57017c018404c006200b801ee059406f015602ae01e80ac0159023e044006f811b⟩, ⟨0x4b80e806182a40b003a,37,0x179024203b4049805402fc05f4069004d02a805e007b008001f804b004580c2018805d008a811600f203780ab015700f405600ac811f0220046c03d81650170037c07b8166⟩, ⟨0x3c41d00c304c81840b005001d00a4032008,42,0x418068021e00a80bd8050021c024c0a78146022e04f409d813a02f205dc05700800260030004580c20188047006f015602ae01e808d80dc019202e006f80f702ca03a003c811002b0056408f811d⟩, ⟨0x25c074030c0b003a,54,0x41006800d800a801580500126045c04300ae01720360040016e011c04c005f00bd017e060007400c901ce00a0094815002a6012800c80fb02fe059806e00b80232037c07b811a0236047008e80cb02aa047803c815602ae01e80ac0159023e044003d8165⟩, ⟨0x25c07c83a01860a804c818008003a,47,0x4340a78124027a04ac0810125005e017805b80b500c000c801880700050054007d811e02ae01e80498121010c035c06c811c01d802f403d80cb0236046808c80e800f2044008e808001be045408b00ba030205600ac811f⟩, ⟨0xf9074030c13206002c8100074019,44,0xbc040c02f808100d20490041812b024a00bc05b80b5006400c40aa811e02ae01e805f80930242021806b80d9023803b005e807b0196046c08d011901d001e4088011d0100037c08a8116017405600ac811f⟩, ⟨0x12e03e41d00c304c818008003a,39,0x2d805a802402b404cc084013c027402200118028030603840c10121010c03b006b808001be045408b011c0174060405e807b0196046c08d011901b203a003c811002b0056408f811d⟩, ⟨0x1c107603a01860bc05c02c01520a402c815407402c,22,0x7100b6024201700998142027004f009d813a022a045803c80ba00bc04780ab807a02b0056408f8110⟩, ⟨0x36ce2480b803c01b00c305e02e01600ad054829014009903901c40d00650280104058029,17,0xa90246022402d80d30142015802a80df01ee056408f80e1019802b4047011c⟩, ⟨0xa802000e806183041700b504c81a00c005902a814008203a,49,0x10601b6018402b804f019002f00c300f4030a040407c80de02ac02e806a80e800f20474083808f01f60178027004d012004780ab807a02b0056408f80cc015a0348047011c017a032c08d811a023202f80b28132017e01ec08800df⟩, ⟨0x2a008003a01860c105e02e014809903401800b20550280104074038,51,0x34c0358057007a032003f00bc01ea06180c280de02ac02e809780e8023a010c03c8107011e03ec02f004e009a02400ab80cc015a0348047011c017a032c08d811a023202f80b28132017e01ec06f8069030e055408f007a02b0056408f8110⟩, ⟨0x1e00e806c030c15206f030014008203a01a80a404e018,40,0x3c00d40020005006e000005d807d0002034c050805600aa02f0064004901bc05580ab807a025e04c805f804300f204400ac0159023e037c047011c017a032c08d811a023202f803d8165⟩, ⟨0x25c08003a01860c105c02640d006002a814008203a,60,0x126029400780610124013c055812b0190040c05e0188008c011c005818900d401a40c3815501bc055805d0181025a04c003300340114005c03c80e101f60178027004d012004c805f80df01a40544047808e023802f4065811b0234046405f007b02ca04780ab807a02b0056408f8110⟩, ⟨0x9701f20e8061830417009903401800a003a,72,0x130039003280a10148039806980610152015c02780ab019002f0023000b031201a80348027016a0628066005e015a0384027001701a403ec026808a02a200d0048008f01ae041c08a811802aa047806f015602ae01e805d0181025a04c805f80df01b203a003c811002b0056408f811d00cc02380c2011c017a032c08d811a023202f803d8165⟩, ⟨0x1b6712e05c02800e006002a410007203881a00c00590280104052020,9,0x7c01a602b402000d2007c0550028805a⟩, ⟨0x337425c12c05002000f9074030c1800b805682a413208003e8180082038,15,0x3e007c8093007e01bc0880155023c05600ac811f0086037c0948153⟩, ⟨0x9701f20e806182e015209903401800a003a,45,0x68009800b006a00d3031a017801e012a00e000a0094815002a601340c600e1023c04740ab807a017406040978132017e010c03c811002b0056408f80df011c061008e00bd0196046c08d0119017c01ec0b2818b⟩, ⟨0xf907883a01b00c306002f01700a404c81fc0c004101f80e8058019,40,0xba03bc0ad01480270042c0a68039021203a8082803600d0035001d002c01b401e409780bf01be023805f0165025402f403d80cb0236046808c811c00bc04780ab807a02b0056408f8110⟩]
def os : List (Nat × Nat) := [(352,0xe906182b40e003a), (353,0x8003c41d00c906182b40e004c), (354,0xc305681c00b003a), (355,0x6182b40e003a), (356,0xcdd03e01d00c305c82a40e407003081640a2020), (357,0x30c0e003a), (358,0x4b80e806181600a203a), (359,0x6d9c4b81c909403a01860b8054826410206802000e8052019), (360,0x1b67d2004a01860c105f82f413e06801680a4032008), (361,0x4b82590e003401900c305c02a41320810300130074019), (362,0x19ba11083c01a00c806182b013c04c), (363,0x4b224911087b839c0c806182b00c00580280130074019), (364,0x4b8259074030c15206002c0130074019), (365,0x25c12c83a01860a9030016009803a), (366,0x1b6704081e40e4071), (367,0x37af9ba12e030c13006002c0140060029), (368,0x12e09641d00c305481800b003a), (369,0x4520f1074030c1700b6054822009c028), (370,0x10007f83e41e20e806c030c1700a90440138080028), (371,0x92438010007e83e41e20e806c030c1700a90270100074028), (372,0x9701d00c305481800b003a), (373,0x38214808003e41e20e806c030c1700a904c81c40d004e0248100050008), (374,0x1c107883a01860b805482640c20580280124074028), (375,0x3800f107403601860b804081840a003a), (376,0x9704b00e806182a40b003a), (377,0xdc9ea683920e806c03041700a004081c40c203a), (378,0x1c007403601860b80408184074029), (379,0x7e039c14807f83e41ee0e806c030c1700680308124074008), (380,0x1d00d806182e01520680308160074029), (381,0xcdd09702300e004c02180b0040), (382,0x3a01860b805482640d006102c0140074029), (383,0x4b80e806182a40b003a), (384,0x3c41d00c304c81840b005001d00a4032008), (385,0x25c074030c0b003a), (386,0x25c07c83a01860a804c818008003a), (387,0xf9074030c13206002c8100074019), (388,0x12e03e41d00c304c818008003a), (389,0x1c107603a01860bc05c02c01520a402c815407402c), (390,0x36ce2480b803c01b00c305e02e01600ad054829014009903901c40d00650280104058029), (391,0xa802000e806183041700b504c81a00c005902a814008203a), (392,0x2a008003a01860c105e02e014809903401800b20550280104074038), (393,0x1e00e806c030c15206f030014008203a01a80a404e018), (394,0x25c08003a01860c105c02640d006002a814008203a), (395,0x9701f20e8061830417009903401800a003a), (396,0x1b6712e05c02800e006002a410007203881a00c00590280104052020), (397,0x337425c12c05002000f9074030c1800b805682a413208003e8180082038), (398,0x9701f20e806182e015209903401800a003a), (399,0xf907883a01b00c306002f01700a404c81fc0c004101f80e8058019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 352 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3d11e48f1a7793b49d60e5e7283839b5cda66d13591a74d3869a3481a38cfe65631898b4c3c5ec2f11608ad655d2a911fc8a843e20b902c7f23e61ca0df86d43641ab0d3466832f1970ca464c31c18d8c545e42ee16c0a784f827812b095446a2280ef8694188010 else (if page<2 then 0x705b815c04dea6adb565ab0d46691b489a3acfe67e33d99dace165032418e2c6e61db0e184cc255d1ae7572eb855bfadbd6b4aab550aa31506a7353128d1462a014fe27e93e89bc4dda6d13589a34bf25c92b2931497244119c8be44921e90808283f21f68f9a7a8 else 0x8e347063631a88cc460e2d31658a9450e26f115889c4322130f3876435a1990ca852c276131090843c1e60e7030810407e02900b8023fd9feaff47f73f65faafc17dc3ed5e8ef4679ebc89de0ed4769baa9d46e9f74bba31d08e81737398dcc4e5c72d3965c90e2d)) else (if page<4 then 0xc1ee06b033813bfc5efaf6b79fbc7dd52e79736b93dc4ee2370eb7c5bcadcf6d8b6adb4ad896b3b4fd7c6bd35bead956c2ae5546a7fd20e8e943da1bd0c684341da094fb67cb3e29f0cf8278f3c69e2ccd2649319985cbca5d32c4930c9664a7247922c91248323f else (if page<5 then 0xdc76e37719b8bdc56e2370fb5bda9ed47697b43da06c535f7abcd54e9f34d1a55d1a68bf45da2acf867b73b99d3ccd6633265931c9864bb25b92cc95e4ab253920c8f646b2338ffc7f63f71eb8dcc69e2f31758b7c54e26b12787fc3761830a9850c25612708583e else 0xe7873bb9b1cbbe4bf11b867c31e1770b3857c12e08703b817c0ae01f0077ffbeedf4ef877c1bc9ddeeebb74dba5dcf6e73737b9a))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg346 : ∀ k : Fin 1, 7234 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 7282 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (346+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg347 : ∀ k : Fin 1, 7282 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 7327 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (347+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg348 : ∀ k : Fin 1, 7327 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 7367 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (348+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 349) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg349 : ∀ k : Fin 3, 7367 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 7409 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (349+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 352) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7409, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs347 : i < 347
  · by_cases hs346 : i < 346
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
  · by_cases hs348 : i < 348
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs349 : i < 349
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
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<7409
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7409 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7409) hj
    change Sat f (wantedMask (i-7409))
    rw [q]
    exact outGood f good _ hj
