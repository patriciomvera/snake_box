import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x22009002800c004, 0x36cd9e8075028800c004, 0x1bd7cc7013c09a0300100074010004, 0x65023805c014004, 0x32812408a005, 0x5200d0065028012408c005, 0x29006802c0134092005, 0x5200d005802a8140092005, 0x35e9a9b0a6035019806c02e014009a005, 0x11c01e007, 0x1b80bc04e007, 0x11c04e007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0xdeb813c09a030010007c018008, 0x8c02600b002000c8058028008, 0x8c02600b0038010006402c008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0xcdd026010c009, 0x35399ba064028810c009, 0x112009, 0x67a014400b, 0x24809602b00fa07103000b404800c, 0x13405a00d, 0xa200d, 0xd0a679c25c0ae03700a804c00e, 0x4b815c06e01f00bc04c00e, 0x13c05e00f, 0x3374013, 0x1c80d4032015, 0x12e017, 0x1a9c0640260090018, 0x1a9c051026010c018, 0x6798130018, 0x492018, 0xcdd0218042019, 0x3c80e4052019, 0x3c80e406e019, 0x608104072019, 0x25c1240380072019, 0x19ba12e04601300860300160080019, 0x2c8154092019, 0x2c815c092019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x8903c819c0b2019, 0x920132019, 0xcdd021803c01c, 0x2e815409a01d, 0x50010004101f00f0070020, 0x4c0218082021, 0xcdd0218082021, 0x1900ac0430120058022, 0x1900b40430120068022, 0xcf466ec144022, 0x146023, 0x36cc023, 0x3280b4052025, 0x1a14cf384b815c06702780f805e026, 0x3380dc05e027, 0x11883b81d00b805782b41520a604700b805a028, 0x4ba22c08003a01820b80548280110028, 0x54022c08003a01820b80548280110028, 0x6a01700b0054828c110028, 0x6a01d00b80548298148028, 0x4b2028, 0xd85e8ff3d00f0054828c0e2065028010405e029, 0x15005c0100071033814005e029, 0xdebe6e813008602c00d4060029, 0xbc02000f206802c015406a029, 0x6e4f6160fe07e03c01d60e4040014009a029, 0x5c01e0080038819409a029, 0xb802a410007d03881940a0029, 0x15005c010007f038819c0a0029, 0x6e4f6160fc07c039015208003c01c40a0029, 0x548294112029, 0x7482a4112029, 0x7482a414a029, 0x960152029, 0xd602b, 0x3580fd056828c11202c, 0x6b01d80bc056829011802c, 0xd0a679c15802c, 0x4ba02c, 0xa603300ca05c028013408802d, 0xb803c00fe071032814009202d, 0xd8583f81e40f0075820009202d, 0x5c01e008003881a009a02d, 0x3881b409a02d, 0x1b93d9b89642e00f8078039810007803881a00a002d, 0x3881b40ca02d, 0x97015a02d, 0xd0a679c35c0ee055029811c02e, 0xd0a679c15c02e, 0x3f81c40de02f, 0xa8415e02f, 0xdebe6e813008602c0140070030, 0x10007103581a0092030, 0xb803c0100071034019409a030, 0x82031, 0x2040e2031, 0xa800e2031, 0x36cdb0b05a0218074034, 0x4ca034, 0x66e823009804301e40b0035, 0x34800ff06082fc138036, 0xd20684c16c036, 0x68f816c036, 0x1bd7db383c00f207103401600a0038, 0x12e05e010007903281600aa038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0d0038, 0x6081e4082039, 0x3591a3f068813009003a, 0xcdd832009003a, 0x1a9cd1f832009003a, 0x1a4107002180c003a, 0xdb367a01d408603501980c803a, 0xd646a6f3ce0ce05701c40de03a, 0x6a7348203a, 0x17a03d, 0x1fc0de03f, 0x17e03f, 0x1a908003841b00d006082e014009d04902280c0040, 0x2480e004001fa0c105c02800c0040, 0x2000e106e03601a00c105e02e00c0040, 0x4900fd06082f40c0040, 0x26412e09200c0040, 0x2000ec06082f01700ad0518280118040, 0x10007e83341820b8056828c140040, 0xe004001820b505682a4140040, 0x1b670e003c81ba0c105e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x15005c00fe071034019c0a0041, 0x1b9307c02040e2041, 0x6082fc17a041, 0x924182041, 0x960182041, 0x974182041, 0x328134092045, 0x328154092045, 0x18a045, 0x33813c092047, 0x33815c092047, 0x1bc0ce047, 0x18e047, 0x1b66d4e032010c048, 0x1c40a2049, 0x2c815c0aa049, 0x3c81640aa049, 0x3c81640ae049, 0x1b0b07c01c40d2049, 0x192049, 0x4001d80e106e036019a0c405002300c004c, 0xd646a6c2000ec07283841b00d505682800c004c, 0xd646a6c19804c, 0x2480b803c4100079038819c09e04d, 0x5c01e008003e81c40d004d, 0x3e81c40da04d, 0x35e9a9b070837c0ac04e, 0x7381dc0de068033c11604e, 0xd646a6c19c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x361617007f03f01e00e604001c40d004f, 0x3f81c40de04f, 0xf003881ac0d0050, 0x5c01e007103701b00d0050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x36ce0f004001b80d0050, 0x1a2051, 0xd7a6b1c1a8054, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x510218100058, 0x35e9ac706b03500f2059, 0x1b2059, 0x1ba05d, 0x361610106082180f0060, 0xdb3038010c060, 0xdeb038010c060, 0x8b42000ff07083601a00a004e0248114060, 0x22d08003841b80d80680248114060, 0xf003841bc0d50668280132060, 0x1e008003f41c20d50680280132060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x1b6711684001c20d806a8340146060, 0x1b0b08083c4182060, 0x6bd41c0060, 0x1b66d8581a80cc064, 0x1b0b07c01e00cc064, 0xd85828c0cc064, 0x1b0b07303900cc064, 0x36160f803f01f00f0064, 0x1b0b07c03900f0064, 0xd9c6c2c1c8064, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x3727b3707c03980f0066, 0x3f81e40ee067, 0x1ce067, 0x5c01e008003881b80d8068, 0x1b0b05181e40e2069, 0xdb36ce41d406a, 0xde06b, 0x1da06d, 0x684835c0a304701fc0e206f, 0x1de06f, 0x36160e607202040f2071, 0x37260fe07e03e0102071, 0x1bd6dc983e0102071, 0x7883b41d2071, 0xa801e2071, 0x1b6707e03c80f8072, 0x1ee077, 0x1b9307c01f80f8078, 0x1b0b07883a4152078, 0x1b0b07c03981c8078, 0xdb283e01d6078, 0x1b9307f03f01f0078, 0x1bd6db283f81f0078, 0xde06e4c1f0078, 0xd85828c0fc07c, 0x1fa07d, 0x202081, 0x2210510248114086, 0x32c0b604f026012e086, 0x45a0d806802e01600a90510280132086, 0x118828813a086, 0x10e828813e086, 0x6798144086, 0xd4d02e0152086, 0xd8502e0152086, 0x1b6708083e4182086, 0x38c0e6067032018e086, 0x3ac1a8086, 0x3724086, 0x4620d00580280116088, 0x12e08c41a00cd056828011c088, 0x8a41f00f007303901900b805802a4146088, 0x6a01d00b805802a4146088, 0x11a089, 0x11e089, 0x2a4132089, 0x324152089, 0x23104f027012408a, 0x14608b, 0x9703580bc05682a814808c, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x33c15e08f, 0x12e093, 0x146093, 0x1a6093, 0x6d81ec0b805b82c814c096, 0x7581ec0de06c035c18c096, 0xeb07481ec0f206f035c18c096, 0x7583a40ff073835c19e096, 0xeb03fc1ec0e106c035c1a4096, 0x6b82dc13e097, 0x492098, 0x7c8364192099, 0x110828c13c09c, 0x4b81ac06082b414609d, 0x6082f415a09d, 0x6082f416a09d, 0x37417a09d, 0x70837419a09d, 0x7f830417e09f, 0x3841820a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x1ca0a3, 0x1ce0a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x5a82b41520a5, 0x5b82bc1520a7, 0x7382dc1520a7, 0x7883a41ca0a9, 0x7883a41ce0a9, 0x36cdb0b07883a81d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x76839419a0ad, 0x7f830417e0af, 0x7883bc19e0af, 0x23008003f81f80f207883a01a00b0, 0x1820b1, 0x4ca0b4, 0x7f830417e0b7, 0x3f41ba0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x1b6708083c81c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1bd6d8584041c20c1, 0x3a41ce0c7, 0x7a01f00f007483981c80c8, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7f83841be0cf, 0x7e83841ba0d5, 0x7f83841be0d7, 0x7f83dc1ce0d7, 0xdeb6c2c1cc0e4, 0x1ce0e5, 0x3b41d20e5, 0x1d60e5, 0x11803f81f80e5, 0x3dc1d20e7, 0x1d60e7, 0x11803f81f80e7, 0x22c07f03f01e40ea, 0x1fe0eb, 0x5420f0, 0xdb383f81f80f2, 0x6d9b6160f3, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae179, 0x43a197, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4581ad, 0x4581af, 0x4581b7, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c7, 0x4521cf, 0x4421d3, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4581e9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x337598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x37adbc1, 0x6f5f6160e607202d010007d03c81a008203801b80d4052020, 0x9741da0bd, 0xdb386a42000c105c02b4146040, 0xc105c02a410c061, 0xdb3e6eb31a1e008003c81c20d806b8340140060, 0x6c2c14608003c816006e029, 0x6d9c54010006803201820b8054828c13208604001e40b003a, 0x2000e106e03601a00b8058028814009904402180c0018, 0xd858380146060, 0x1b66d8584001a00c105682a41400880430100074034, 0x9202000fd07083601aa0d006082e00c0040, 0x14409804301e40b2049, 0x36cdb0bcf404602000d006082a414009804402180f206002c0100074019, 0x1b0b08003a01820b805682a4146028, 0x1b670e004001fe0e106c03401820b8056828c0c0040, 0xdebeb235379ba0670330144086034019c092041014808804000a, 0xd8583800c0023, 0x1820b805482180e003a, 0x3801900c105c02a410c03a, 0x36160e90700324152060, 0x23106c03401820b80510264110086, 0x1a4007003401920c105c02a410c071, 0x1b67d8585c01f00f007001c40c004d, 0xdb3ec2f4819e70b804a02000f007403801b00d106082e0152088038818009e04d]
def ts : List Step := [⟨0x1c00c105c02a410c03a,57,0x800680008019800f0034017002b8026005402c800a8023021a019009f010e016e066c079019a00d2029c0a78076027804ec09e80b10332065c07e809e032c05e00bd803a02f205e80bf00ef02f805fc0ad815a02aa06500c60079018802ec05d00f102fa03c00c38195⟩, ⟨0x6d9c4b00e106c03401820b8054828c110060,18,0x98808802a0059405e80bc010005780b00043011e0148097011601fe041409a811d⟩, ⟨0x1b67d7a6b1f31a1e008003c81c20d806a03401900a003c81800b203a,5,0x18800ee02d804d80b2⟩, ⟨0x1b0b060828c10007903401600aa041,13,0xd001ce031c059807300e201c803a809002b8051408e011b⟩, ⟨0x7c03a41b00d006403041700a9051822010c03a,42,0x368150022602280408089021a067c0c4818a033c02c806100c002e605bc0b3013a01f003740228177033a05f4078012e030e045808f0120023e04d4090811d0338036406980e20238046c0ca80f1⟩, ⟨0xdb389201c20d8068030417a0b8056828c0c0040,11,0x59c0c900bc02a00444041811601fe041409a811d⟩, ⟨0x3e01d20d806803201820b8054828c10c03a,26,0x9d017201b805980428089034204a00ba008f021a011407e005001f406800c38195022c046c08e0135024203c408e819c⟩, ⟨0x7403601a00c806082e01520a304402180f203a,36,0x25002100c3006b021a067c024818a033c02c80610170008a05dc0b0019d01f205f4078012e030e045808f0120026a048408e819c01b2034c0ca815c028a0470078811b⟩, ⟨0x1b0b15089202000e806082e01520a3,5,0x191025001480ba8177⟩, ⟨0x36162a00d703201520a304c02381000710340104052018,25,0xc7008e011803000d802f602c00bc80990048008808c01190242056c0a2811c023605f80bf812002f405f008f80dd⟩, ⟨0x1b0bd0906b81e00a9051823810007103401940a0029,9,0xe701ae0130058012102b6051408e011b⟩, ⟨0xd85e8f844221d0d603781ae0c806082b41460a004482181000790340120082020,29,0x6f0218061001c810201bc04a4046810f00a80400088005f0076045c08c811d024203ec07d0090008a023c03a007502b8051408e011b⟩, ⟨0xa804580d806803201820b8054828c11208603c816408203a,55,0x35c07380d20032017801e8038034e0294054001b034c05b40b7018802f6031c05a007700f000c4018002e034a058c0b1017d01e0061c08b003b023c04d4090811d03380364069815602b6051408e00f1023605f80bf812001f6043406e8195006c03f0022808f⟩, ⟨0x5400d806803201820b8054828c11208603c816408203a,15,0x6780610170035005f40780187022c04780900135024203c408e819c⟩, ⟨0x2a006c03401900c105c02a414608904301e408203a,44,0x42041c008806f02c8008803c00c201be0264059007300e0067c0c481a9008a00d803a808f02fa03c00c38118023404d4090811d03380364069815402b8051408e00f1023605f80bf8120002e03f006e8195⟩, ⟨0x6d9c4900e106c03541a00c105c028c0c0040,19,0x448087812f02dc02100608128022a04c80c9008a011205400b3818e0184045809a811d⟩, ⟨0x35380c804c01e40b2055,3,0x88017809b⟩, ⟨0x1b67d4d897449017007803841b00d006082e014608003881a00c0040,19,0x54005e0167010c045004480820142068402d812800ae045807f810502fe048009a811d⟩, ⟨0x1f00d806803201820b8054828c10c03a,36,0x9201ac022808402ec06b40d600b2035606a806e81a4021a03f00d181a202fc05700ad80d301b204d40bf814501c40484090011d0238046c078817d01e0061c0ca819c⟩, ⟨0x3727b0bd7a6b1c4580fc07c03c81d40e4070837c1520800388164092029,6,0x5a009c028601380a68099⟩, ⟨0xdb304001f00e907203601a00c806082e0152099044021808203a,47,0x56c072804b013602840590140017e054c0d780c502960344060813a031605c40b98032033003b00c1017d01e004b80c3811603380544047006500ce027404c017e02fe06000788045016a023007a81ae01ba05dc0478195⟩, ⟨0x6d982000f807483901b00d006403041700a9044021808203a,60,0xaa01f4080816100ac00d405080d602dc016403f0066015c02bc06000e002b605600a100e8030602c802700ca01cc00b0014818f004606c00be80f0030e04580ce00ef0132027404c00f100ce00dc01d017a02f801f00bf017f030000f005a808c01ea06b806e8177032a0144022808f⟩, ⟨0x6bd35379ba11607802000f807903a81c20df06e83541a00a2050026410c06803381800b204902080a404400a,14,0x7301830138064c05a01410286053409f80bf01ea05f40bf8037⟩, ⟨0x6bd02000f807903a81b00d006082e01520a204c822010c0670248104074022,39,0x56c0548183014a039804d009b016406c8060818b02e200c80cc00ec02fa03c00970187022c067004e80f1003000e80bd017c00f805f80bf808e008a02d404600f501ba05dc0478195⟩, ⟨0x36cc10007c03a41b00d006403041700a9044021808203a,49,0xa30140032402b004d00ba056c0c180b201cc00b00c780230366051c0668148028c03300d880dd016a01140bb80650118023c03380f5030205f40780187022c067007781ae007805440be007c0132027404c017e02fe06000ca80f1⟩, ⟨0x6d982000f807483901b00d006403041700a904c822010c03a,51,0x24402c00c800ae02880ba80a1004a029406e813f005c02700ad815a027403d005a80e402a405300a680da017004c809880c001820228044817102e6059c0cc00ec01ea03c00970187022c06700d7015101e2026404c017e02fe06000ca81b4⟩, ⟨0x36160f107483901520a204c02180e2049,5,0xb5031e036409300e1⟩, ⟨0x1b0bd7a6b1c2000f807903a41c80e106c03401820b805102601100860300164092040,30,0x8200fe021203d807680ee02d805ac0b8816d02dc03040a180e4031c04e40a500b401640388016802c031e03d40970116021a008c0bf017f⟩, ⟨0x36cc10007c03a41c80d806803201820b8054822010c03a,47,0x400100003031a00100650128002600480c8002b00c805640aa00db016a06dc034814f036c009801181b501ea05f40780187022c06700a88099013a02600ca80f10030005801d017a02f801f001e01ae02fc05fc0c001b4⟩, ⟨0x10007283841b00d006082e01520a204c822010c040,14,0xa4813202620300060808a011205c40b3819801d804b80c38116⟩, ⟨0x1af4d6384001f00e106c03401820b805102601100860300164092040,29,0x10b020c041009a00fe011403d8076816801dc05b00b8816d0182050c072018e016802c8016802c031e03d40970116021a008c0bf017f⟩, ⟨0x1b6608003e01d20d806803201820b8054822010c03a,50,0x5900a0000e017000000ad001c02580940057002600ac0ad815902a8036c05a81ba004606e406680ac028e04940dc01b401ea06040be80f0030e04580ce0099013a02600ca80f10030007c00b003a02f405f003e003c035c05f80bf8180⟩, ⟨0x1b93d85ebd353622c0f004001f00f207803901c20df06e83541a00a905002641000710300164092029,9,0x4a029c02840d7813f017e05f40bf8099⟩, ⟨0xdb304001f00e406c03401820b80548288132088043012408203a,42,0x25815b014203940a001530196026c0d780d4016403d00de00c1031605c4019019801d806080be80f0025c061c08b019c02a205fc0c0008e00ca019c04e80f1008a02d404600f501ba05dc0478195⟩, ⟨0x6d982000f807203601a00c105c02a4144088043012408203a,50,0x8180a701ee018402b00ab014205c40310059015e019806000e002b6050807401830164013806500e60058063c01181bd01ba02d4022817701180240047806701ea05f40780187022c0670077817c00f805f80bf8180013202740ca80f1⟩, ⟨0x35e810007c03c81d00e406c03401820b80548288132088043012408003a,26,0xde0042016a053c07a00da025a0534098813201800304045008902e2059c0cc00ec01ea03c4078012e030e065408b019c⟩, ⟨0xdb304001f00e807203601a00c105c02a41440880430124074008,42,0x800200006063400200ca0250004c0090190005601900ac815401b601a005a80260374008c0df81be01ea05f40780187022c06700a88099013a06540788018007405e80be007c02fc05fc0c0003c⟩, ⟨0x6d982000f807283601a00c105c02a4144088043012408203a,46,0x5000a300ac032406b005d011602b80ad818301640398016018f004606cc06e80cd016a05dc032808c011e019c07a818102fa03c00c38116033803bc01e015102f801f00bf017f0300026404e819501e203300a30148⟩, ⟨0xdb304001f00d806803201820b8054822010c03a,46,0xb8004101820120052818d012a0250063012800260640015815902a8036c03400b50374008c0dc81c1019807000dd80f502fa03c00c381160338026404e8098032a03c400b003a02f405f003e003c035c05f80bf8180⟩, ⟨0x6d981f00d806803201820b8054822010c03a,46,0x2500a1008a02f80bb00a500ae02a802d014c029205c40a680b2033003b00ad814f0138026c0c780b5027004d809b80c3017203a40e100f502fa03c00970187022c06700d701510132027404c017e02fe06000ca80f1⟩, ⟨0xd7a04001f00e406c03401820b805482881120860248104074020,50,0x2a807d02c2015801a80d602dc016403f00ae015e0300070015b02b0050807401830164013806500e60058063c02780dd016a01140bb80290118023c07a817d01e0061c08b019c01de05f003e0099013a065407880fa004603f00bf017f⟩, ⟨0xdb36c2f53610007c03901c20d806803041700a204c02180e206002c812408003a,58,0x5001d00020078002807b014e025c085010800c203ac095806d026001fc04500ed02d003b80ae816c02d605c40b6816e0182050c0a200e402b2055c0c70183016802c806500e201c60398016802c031e03d40c1017d022c03bc04c809d02f405f003e010d004605f80bf8180⟩, ⟨0x6bd353625d0a404001c20d8068030417008c03401940c00580248114080008,12,0x30a027c041013f01640284049001402fa04580bf8093⟩, ⟨0x6d982000f807203601a00c105c02a41440890430124074008,53,0x4402be049c0b300ac0248021c09100c500dc01a80a580d10050009c03600d9019407180940012005601900ac815401b601a005a81c5038803d40780187022c06700bc80ef013202740ca80f101f4009801180fc007405e80be007c02fc05fc0c0003c⟩, ⟨0x1b66d85ea6c2000f807283841b00c1051026010c071030012408203a,40,0x148028006b00c900ac02b8026805d02b6060c05900e60058063c06e807a016a01140bb80650118023c03380f5030205f408b00ef013202740bd017c00f8008c0bf017f030003300a30148⟩, ⟨0x1b0bd7a6b1f48010007c03981c20d806803201820b8051026010c0640300164092040,49,0xa601d400f80798106007e0420085806101d604ac0368130026804cc03f808a01da05a0077015d02d805a80b4817102da05bc0b700c1028603900ab818e030602d005900c601cc00b4016018f01ea0458077817c021a008c0bf017f⟩, ⟨0x6bd353614808003941c20d805682800d006002c0140092005,8,0x254028005080b2000c001c0be817f⟩, ⟨0x6d982000f806c03401900c105c02a410c03a,71,0x1000960063024605c409380dd003801b806080ac00a603540140027014a029c06700cf00120030007000b001a00040e5012800ae004c015806402b2055c0aa00db00d002d40e481c80290051806601c701ea06040be80f0030e04580ce017901de026404e8098032a03c400b003a02f405f003e003c01f6008c07e01c3035c05f80bf8180⟩, ⟨0x36cc0f806c03401900c105c02a410c03a,14,0xc780b5017203a40e580fc038602600bf017f030003c40c381ae⟩]
def os : List (Nat × Nat) := [(412,0x1c00c105c02a410c03a), (413,0x6d9c4b00e106c03401820b8054828c110060), (414,0x1b67d7a6b1f31a1e008003c81c20d806a03401900a003c81800b203a), (415,0x1b0b060828c10007903401600aa041), (416,0x7c03a41b00d006403041700a9051822010c03a), (417,0xdb389201c20d8068030417a0b8056828c0c0040), (418,0x3e01d20d806803201820b8054828c10c03a), (419,0x7403601a00c806082e01520a304402180f203a), (420,0x1b0b15089202000e806082e01520a3), (421,0x36162a00d703201520a304c02381000710340104052018), (422,0x1b0bd0906b81e00a9051823810007103401940a0029), (423,0xd85e8f844221d0d603781ae0c806082b41460a004482181000790340120082020), (424,0xa804580d806803201820b8054828c11208603c816408203a), (425,0x5400d806803201820b8054828c11208603c816408203a), (426,0x2a006c03401900c105c02a414608904301e408203a), (427,0x6d9c4900e106c03541a00c105c028c0c0040), (428,0x35380c804c01e40b2055), (429,0x1b67d4d897449017007803841b00d006082e014608003881a00c0040), (430,0x1f00d806803201820b8054828c10c03a), (431,0x3727b0bd7a6b1c4580fc07c03c81d40e4070837c1520800388164092029), (432,0xdb304001f00e907203601a00c806082e0152099044021808203a), (433,0x6d982000f807483901b00d006403041700a9044021808203a), (434,0x6bd35379ba11607802000f807903a81c20df06e83541a00a2050026410c06803381800b204902080a404400a), (435,0x6bd02000f807903a81b00d006082e01520a204c822010c0670248104074022), (436,0x36cc10007c03a41b00d006403041700a9044021808203a), (437,0x6d982000f807483901b00d006403041700a904c822010c03a), (438,0x36160f107483901520a204c02180e2049), (439,0x1b0bd7a6b1c2000f807903a41c80e106c03401820b805102601100860300164092040), (440,0x36cc10007c03a41c80d806803201820b8054822010c03a), (441,0x10007283841b00d006082e01520a204c822010c040), (442,0x1af4d6384001f00e106c03401820b805102601100860300164092040), (443,0x1b6608003e01d20d806803201820b8054822010c03a), (444,0x1b93d85ebd353622c0f004001f00f207803901c20df06e83541a00a905002641000710300164092029), (445,0xdb304001f00e406c03401820b80548288132088043012408203a), (446,0x6d982000f807203601a00c105c02a4144088043012408203a), (447,0x35e810007c03c81d00e406c03401820b80548288132088043012408003a), (448,0xdb304001f00e807203601a00c105c02a41440880430124074008), (449,0x6d982000f807283601a00c105c02a4144088043012408203a), (450,0xdb304001f00d806803201820b8054822010c03a), (451,0x6d981f00d806803201820b8054822010c03a), (452,0xd7a04001f00e406c03401820b805482881120860248104074020), (453,0xdb36c2f53610007c03901c20d806803041700a204c02180e206002c812408003a), (454,0x6bd353625d0a404001c20d8068030417008c03401940c00580248114080008), (455,0x6d982000f807203601a00c105c02a41440890430124074008), (456,0x1b66d85ea6c2000f807283841b00c1051026010c071030012408203a), (457,0x1b0bd7a6b1f48010007c03981c20d806803201820b8051026010c0640300164092040), (458,0x6bd353614808003941c20d805682800d006002c0140092005), (459,0x6d982000f806c03401900c105c02a410c03a), (460,0x36cc0f806c03401900c105c02a410c03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 412 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3f69f10f407753b59d7ce8c73d38f9c74d8265930e9860bfa5f62fa1798bc65e22eb1728b7c5ad2c295b0a6e52b26912ec91642a1f38f0070c3851b90d906763081718b885c02ac1508a6047822110187583aa1d40e4871835c15e0a6052828a13a00a8048014001 else (if page<2 then 0x64cb259908c045f2af49796bbb5dd2ec1706b785b92dc56ceb665982cb965ab0d57aaa394fca7c53b29a94d2a64531a95947ca274fa27753989c54e126e936e9b34c2a5fd2d29604a1a4dd25e92c494a4052008ff47da3e112888344121f90c085341ca0e106e7fe else 0x82040fe073035813409603cfed7f13f81f92fb47d7be7deeef3f79ebcede72f3778d3c55e24f09781bbadd8ceae755ba51d1ce367193851c10de56f1b785bb4dcc6dcb6ddb52da66d0361db04d6c6b5b5a9accd4568e33e19eccf4673b38d9a6cb365932c595cca9)) else (if page<5 then (if page<4 then 0xa0a50327f93f79f7cfba7953c89df4e8e5fb2f49774bb25cd2e596e4b625af2d19644aea55f2a294aca4651f28e9444a1a4fd271936c9524a524c91ec8ee4691948c7462a2e716f8acc52a29314889944aa253126888441e20d0fb87bc3d61c908c83fc1ce0df06d else 0xbe5deb6f557a6bd2de8af35757bab5d56ea7747ba35d16e77702b715b4ad9f6c5b615ac2d4b6a1b49da46d1f649b22d86ec07602b00d7febfd5fbafd57cebd75e3af156fab3b583ac055f6af7578ab1556aa454ffa7a53ca9df4eea6f524290f484a3ad156887423) else (if page<6 then 0xd3569a34cfa64d31e98b4c3a5ad28e93f495a49d0ee873431a17d0b68534279fdcf967bb3ad9ccce5e72b3939b8cd3668333b994cc9e64b2f596dcace43b2038eec60e2eb15b89ac43e21b0fd877c38e19b0c184dc22610f081839c1b60d7067806c025feafb97ce else 0xef877abbd3dc0edcf6d7b07d39e85f3ef9d9ccbe64f28b8bbc01df56f2377fbafdcd6d9f5f3af4d3b69c34dfa6d))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6775 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6775 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6775 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6775 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6775 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6775 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 4, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6775 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 388) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6775 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6775) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg388 : ∀ k : Fin 2, 6891 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 6946 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (388+k.val)-6891) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 390) : 6891 ≤ seedRef (i) ∧ seedRef (i) < 6946 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6891) := by
  have h := origin3Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6891 ≤ i) (hi : i < 6946) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6891) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6891+(i-6891)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6891) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg390 : ∀ k : Fin 1, 6999 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 7054 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (390+k.val)-6999) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 6999 ≤ seedRef (i) ∧ seedRef (i) < 7054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6999) := by
  have h := origin5Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6999 ≤ i) (hi : i < 7054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6999) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6999+(i-6999)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6999) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg391 : ∀ k : Fin 4, 7054 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 7122 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (391+k.val)-7054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 395) : 7054 ≤ seedRef (i) ∧ seedRef (i) < 7122 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-7054) := by
  have h := origin6Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7054 ≤ i) (hi : i < 7122) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-7054) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 7054+(i-7054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-7054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg395 : ∀ k : Fin 2, 7122 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 7185 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (395+k.val)-7122) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 397) : 7122 ≤ seedRef (i) ∧ seedRef (i) < 7185 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-7122) := by
  have h := origin7Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7122 ≤ i) (hi : i < 7185) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-7122) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 7122+(i-7122)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-7122) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg397 : ∀ k : Fin 1, 7240 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 7298 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (397+k.val)-7240) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 398) : 7240 ≤ seedRef (i) ∧ seedRef (i) < 7298 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-7240) := by
  have h := origin9Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7240 ≤ i) (hi : i < 7298) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-7240) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7240+(i-7240)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-7240) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg398 : ∀ k : Fin 1, 7298 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 7364 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (398+k.val)-7298) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 399) : 7298 ≤ seedRef (i) ∧ seedRef (i) < 7364 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-7298) := by
  have h := origin10Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7298 ≤ i) (hi : i < 7364) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-7298) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 7298+(i-7298)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-7298) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg399 : ∀ k : Fin 4, 7364 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 7432 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (399+k.val)-7364) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 403) : 7364 ≤ seedRef (i) ∧ seedRef (i) < 7432 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-7364) := by
  have h := origin11Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7364 ≤ i) (hi : i < 7432) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-7364) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 7364+(i-7364)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-7364) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg403 : ∀ k : Fin 2, 7432 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 7490 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (403+k.val)-7432) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 405) : 7432 ≤ seedRef (i) ∧ seedRef (i) < 7490 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-7432) := by
  have h := origin12Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7432 ≤ i) (hi : i < 7490) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-7432) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7432+(i-7432)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-7432) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg405 : ∀ k : Fin 1, 7543 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 7600 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (405+k.val)-7543) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 406) : 7543 ≤ seedRef (i) ∧ seedRef (i) < 7600 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-7543) := by
  have h := origin14Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7543 ≤ i) (hi : i < 7600) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (i-7543) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 7543+(i-7543)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt14 (i-7543) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg406 : ∀ k : Fin 6, 7600 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 7665 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (406+k.val)-7600) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 412) : 7600 ≤ seedRef (i) ∧ seedRef (i) < 7665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-7600) := by
  have h := origin15Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7600 ≤ i) (hi : i < 7665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-7600) := by
  simpa only [show 7600+(i-7600)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-7600) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7665, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs397 : i < 397
  · by_cases hs390 : i < 390
    · by_cases hs388 : i < 388
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs391 : i < 391
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs395 : i < 395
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
  · by_cases hs403 : i < 403
    · by_cases hs398 : i < 398
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs399 : i < 399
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
    · by_cases hs405 : i < 405
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs406 : i < 406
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh16]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State16]
  by_cases h : i<7665
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7665 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7665) hj
    change Sat f (wantedMask (i-7665))
    rw [q]
    exact outGood f good _ hj
