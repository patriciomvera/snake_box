import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x3280b404a006, 0x10e007, 0x6f5c0b8035016808003a014, 0x1a8074032015, 0x198d050818403c018, 0xdeb87241c00d806a8340140099044021c0c2018, 0x1c906c03401600a2050022010c018, 0x26010c018, 0x6630130018, 0x384142018, 0x492018, 0x50018008002080dc05e019, 0x3c8104072019, 0x25c1240180072019, 0x9602800790388104078019, 0xdb383e01800800340160082019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x21803c01c, 0x86403c01c, 0x663403c01c, 0x2b807c02e815009801c, 0x663413801c, 0x3e01d, 0x2080f405a01d, 0x5801c0080030816009a01d, 0x69042800c003080e005a01f, 0x3f81840be01f, 0xa0030010007d02080d4052020, 0x690418008003780e005a020, 0x97428008003c810406a020, 0x96028008002080f006e020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xd7a83fc1c00c002c0104070020, 0x50018008002080f8078020, 0x124050018007d030010407a020, 0x6d9c1e00e006002000fe06802c8140082020, 0xb0038010006102f01540a0020, 0xb003800fe079030815c0a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x6d9f53a16007883b41c00ad04001840b0020, 0x1a9d0b003801ac0ce04001840b0020, 0x1bd7d7a83c01c008003881a00b0020, 0x184082021, 0x218082021, 0xa2021, 0xd4e0300130021, 0x4a00d003801800a404c024, 0x6f5c0e806c0340194088024, 0x1a80b4052025, 0x1bc0ce027, 0x5c02a410e028, 0x19e8cc682e010e028, 0x19e8cc682a0144028, 0xd4d02a0146028, 0x4b2028, 0x1a4112e05e010007902b8154070029, 0x3c8104072029, 0x1b6706001e40e206f0368184082029, 0xdebebd44900f00700300082029, 0x3881a40ce029, 0x1af507801c40d2029, 0xd2081c40d2029, 0xd7a81e40d2029, 0x6b1f3d00f807802180d2029, 0x28c0d2029, 0xd0a679c15802c, 0x6a6815802c, 0x4ba02c, 0x1b67cc68500180080039010407002d, 0x69042800c003e818407002d, 0xdeb82000fa074030813407802d, 0x3e810407a02d, 0x5681b407a02d, 0xdeb81f40e806c030815408202d, 0x6a7419807d032818408802d, 0x5c01e008003881b809a02d, 0x68541800b404001e40c202d, 0x3881b40ca02d, 0x3e81c40da02d, 0xdb3ea742e00d106482000fe02d, 0x7682b415602d, 0x6bd42e00ff07803981c002d, 0xa804c8258124033009c02e, 0xd0a679c35c0ee05f02a811c02e, 0x6a6815c02e, 0xd2083c019e071034818409e02f, 0x5c01e007103601a009e02f, 0x3881bc0ce02f, 0x3f81c40de02f, 0x2580b803c010007d03881a00a0030, 0x82031, 0xa800e2031, 0xda03d01780b50590290128034, 0x4ca034, 0x2080f4072035, 0x3c81d40aa035, 0x685416c036, 0x6a6816c036, 0x23009804301e40aa038, 0x5e010007903b01a00b0038, 0x69044900c004302000c0038, 0x5e010007903b01d00d0038, 0x1a4107381e4082039, 0x4b82480700300082039, 0x3c81a40b2039, 0x9240b2039, 0x6002180f2039, 0x172039, 0x6f5c10007d03a01b00b803c, 0x1f40da03d, 0x9740da03d, 0x9940ea03d, 0x1fc0be03f, 0x1fc0de03f, 0x1fc0ee03f, 0xdb3030010c040, 0x6904180040, 0x6a68180040, 0x5c01e007103701a00c2041, 0x1bd605c826010c041, 0x1a40ca045, 0x18a045, 0x6904190048, 0x3482049, 0xa804c825812402b809c04c, 0xe483841ae0d506683100c004c, 0x1a4112e83a01aa0cd04401c40da04c, 0x4420dc06c03541a00cd062028810c04c, 0x3b01d00cd06483101600a0047023010e04c, 0xe106a83341920b0050023010e04c, 0x8841aa0cd062023c10e04c, 0xa804c8258124023c10e04c, 0x22107603841be0dc06b833410e04c, 0x1d80e806c033819a0c9062023011004c, 0xe603f41b80cd064831011204c, 0x8841d80ce066831011204c, 0x7301b80d0066831011604c, 0x3d01e40ec06e03541a00cd062025011804c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066831011804c, 0x7301d80e1066832813a04c, 0x7301d80dc066832818804c, 0x6a7419804c, 0x34821c807403801b00d706a834019a04c, 0x1840a204d, 0x1c40a204d, 0x3e81840ba04d, 0x1a4112c82000e204d, 0xd4e87201d00cd06481580a804e, 0x3b81d00de068033c1920c6062023811004e, 0xd646a6c19c04e, 0x6a7419c04e, 0x6b1819c04e, 0x35ea0f004001c40d004f, 0x1b0b0b803f81f80f007302000d004f, 0x3f81c40de04f, 0x5c01e008003881b80d8050, 0x1af512c03e01e0050, 0x1c40c2051, 0x1b671320920162051, 0x1ac906c83240ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xd2083841b208003c81a00c0055, 0x3c81d40ca055, 0x6b241ac056, 0x5801c008003081780b8058, 0x510218100058, 0x600218100058, 0x1ac70e403c41d00c904381e40c2059, 0x1b2059, 0x1a4107803a01aa0ce04381c40c205d, 0x1ba05d, 0x1fc0de05f, 0x6c2c2020e106082180d2060, 0x25c05c826412e060, 0xf003841bc0dc06c0340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0x25c12402e416e060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0x1b6715005c01e407203881b00d0061, 0x6f5c4620e0068028011c061, 0x69041d2061, 0x69040cc064, 0x6bd40cc064, 0x2c40e0064, 0x6bd41c8064, 0x1d40d2065, 0x1ca065, 0x6bd41cc066, 0x1bc0d2067, 0x5c01e008003881b80d8068, 0xd7a81e40e2069, 0x3617a41d1f83e00e2069, 0xd2089700f2069, 0xd405082180fa06d, 0x1da06d, 0xdeb03c010c070, 0x6d9c162070, 0xd7a8404182070, 0x6d9c3e0100074039419a070, 0x6d9c1e0070, 0x542070, 0xd2083641aa071, 0x1a4107c03c01c0071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x35ea073, 0x1ee077, 0x3cc10c078, 0x3617a41d1f8404182078, 0xd7a8404182078, 0x1b0b07c03981c8078, 0x1b0bd2083e01e4078, 0x1b9307f03f01f0078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1f2079, 0x6bd40fc07c, 0xdeb6e4c0fc07c, 0xfe07d, 0x6bd41fc07e, 0x1fe07f, 0xd7a83e01e0081, 0x202081, 0x2210510248114086, 0x32c0b604f026012e086, 0x21d06f03601ae0d20630278130086, 0x10e828813e086, 0x6798144086, 0x6a68144086, 0x3ac1a8086, 0x3e41e6086, 0x3724086, 0x11183841a00b00470230110087, 0x324112087, 0x116087, 0x1af507083341920c605682a411c087, 0x33c11e087, 0x126087, 0xe806f03601ae0d4068032412c087, 0x6b827c12e087, 0x29c12e087, 0x1108278138087, 0x1188278138087, 0x7841e40ea07403841aa0d006482a4144087, 0x43a0ff07c83b81d00e705f02e016e087, 0x67832418e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x7201d00d806b8340192087, 0x69043900e806c03541a0087, 0x7581ec0de06c035c1a4087, 0x3ac0f306f03601ae087, 0x4620d00580280116088, 0xd403a01700b00548298148088, 0x9603500e80548298148088, 0x7201b00d00648318188088, 0x7201d00d00648318188088, 0x7201ca0e106c032418c088, 0xd7a87201d00d80678334192088, 0x11e089, 0x142089, 0x324152089, 0x970192089, 0x22304f027012408a, 0x231070828412408a, 0x11a08b, 0x11e08b, 0x14608b, 0x15608b, 0x11e08d, 0x14208d, 0x33415a08d, 0x16208d, 0x8a01bc0be050027c12c08e, 0x6b81dc0be05782a814c08e, 0x27c12e08f, 0x33c15e08f, 0x12e093, 0xda03d01780b805a82c8148094, 0x19406a02e4138095, 0x6a82d413a095, 0x8a01bc0d806b835018c096, 0x7581ec0de06c035c18c096, 0x7581ec0de06c035c1a4096, 0xeb03fc1ec0e106c035c1a4096, 0x6b827c132097, 0x6b82dc13e097, 0xd902cc14e097, 0x6e01f00c005c82d8168098, 0x492098, 0x6bd4142099, 0x7201f20e80680324188099, 0x6c8354192099, 0x110828c13c09c, 0xd4d08c413c09c, 0x663413c09c, 0x3780fc06002f415809c, 0x6e835419a09d, 0x70837419a09d, 0x70837c1ae09f, 0x3841820a1, 0x8083841ba0a1, 0x43a0f207503981c80a2, 0x14a0a3, 0x14e0a3, 0x2e01520a3, 0x1560a3, 0x1660a3, 0x1ca0a3, 0x1ce0a3, 0x11083f81f80a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x1c907c83d81d00e706c03181700a6, 0x3c01580a8, 0x4b20a8, 0x7e02000f9072836016a0a9, 0xd7a83a41920a9, 0x3d80fc07803b41c80ac, 0x4ba0ac, 0x11083b01d00e506a831016a0ad, 0x76839419a0ad, 0x35eba3f07883b41cc0ad, 0x4ca0b4, 0x7a83941aa0b5, 0xfc03e41e80e8073835c1aa0b8, 0x4041fe0bf, 0x26412e09201c00c0, 0x8002020fe07e03e01e00c0, 0x1b6708083c81c20c1, 0x8083fc1c20c1, 0x1b6708083c81e20c1, 0x3900e806c032418c0c4, 0x8841e80dc06c03581aa0c4, 0x6a83341920c5, 0x7283541920c5, 0x7581ec0de06c035c1a40c6, 0x6b833c1920c7, 0x73833c1920c7, 0x73835c1920c7, 0x34419a0c9, 0x3841a20c9, 0x3c41a20c9, 0x6c835c1aa0c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x72819c0cb, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x70837c1ae0cf, 0x7481a80d3, 0x3e80fc07c03d41c80d4, 0x7e83e41ea0d5, 0x7f83841be0d7, 0xd2089601c20d9, 0x8083841be0dd, 0x4041fa0dd, 0x4041fe0df, 0x1b6708083c81e20e1, 0x4041e20e1, 0x1b6708083e41e40e1, 0x8083fc1f20e1, 0x6bd41cc0e4, 0x1e60e5, 0x11083f81f80e7, 0x22107f03f01e40ea, 0x1da0eb, 0x35ea0eb, 0x22808083f81e40ed, 0x4041fa0ed, 0x4041fe0ef, 0x5420f0, 0x1b6708083e41e40f1, 0x1ee0f3, 0x1fe0f3, 0x35ea0f3, 0x4041fa0f5, 0x4041fe0f7, 0x6bd41fc0fc, 0xdeb6e4c1fc0fc, 0x37ae119, 0x37ae129, 0x432141, 0x37ae141, 0x43015d, 0x37ae161, 0x430171, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x4621a9, 0x43a1af, 0x4461af, 0x4421b3, 0x4421b5, 0x4621b9, 0x4421bd, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x4601cd, 0x4421d3, 0x43a1d7, 0x4461e1, 0x4421ed, 0x4461f1, 0x4421f5, 0x4501f9, 0x446201, 0x9704b0248, 0xa804b8258, 0x34839e6, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x37adb67, 0x37adbc1, 0x3482100, 0xd2081e40c2055, 0xd2081a00c2055]
def ts : List Step := [⟨0xd2081f40c2055,34,0x6200cb0190028c0270053032a06e4077007901c006d40d981b2014a01200d8803b0084071006b0185030c038c0e181bc037406dc0c481be037a06ec0dc01c2⟩, ⟨0x69040c2055,42,0x2680a3004a02d403a80da038a054002401b1007601080e20028014a00bc06b018500f205e80c300e001c6070c06e0191032606540dc81bc037406dc0da81b3036406240df01bd037606e007701c2⟩, ⟨0x69044ba0f007001f00dc061,32,0x34e030804581140226057c04180950146014006180aa038c029406b017601b6062402a00da01b806f80de81bb037003b80e10048032a06e403f8080⟩, ⟨0x34820f003e01a40c2041,63,0x5580d7015e034606840ae815f00ae01880318163004a01b8038002b013c032803b005d003e02d405100cb038e05d80b900da01b603700c88193037201fc04000ee018600bc06c00aa038c02940bd00ce0312038006681b5036606c80de01ba036e070802401b10076010406b01be037a06ec0dc0185⟩, ⟨0xd2083e41ec0e706f03701b00d706682e00c204c,24,0x25404000d48084029406800d08164012c0520061817a038406240df01bd02ca057c03f8080015407180dd81b8⟩, ⟨0x69044420ff07803341700690308174098036,56,0xca041002c005a0336068004e005501660418083810901f202480438084034c05200c080c301b0055c0bb818400ac06540dc817a019c06d40d981b2037806e80db81c2031201200b2815f00fe020005501c6023e05400d8803b008203580df01bd037606e00c280b4⟩, ⟨0x1a4107801a40c2041,66,0x88007015e04cc08481a1039402b40e480b4009601c40af81650190013c03e80c5019601580c58177004201c005180eb0098012802980ea039001200d880e002f400ec06680ce014a036002080d6030a05200c88195037206f00dd01b7036a06cc0d90189037c06f403f808001dc070806180aa038c06ec0dc002f⟩, ⟨0x1a4115009901d80e506803001600ad054021c0f206102600b4050018,31,0x2380aa81280272014400c01b4003200e400200080264021408f8088012a05200c481bd01dc0708061803b0014058003f8080015407180dd81b8⟩, ⟨0x1a410348184082039,63,0x1409900080210005805380ad003a00a406d0099005600a800d8097039805f0016003701f201ac006006d00de01c006e0193018602a80e3016700fe02000ae01780086035c06980ce036a06cc0d901bc037406dc024015000c4008006780e5030c072c0c481be037a06ec0dc00ee038406440dc802f⟩, ⟨0x348398c078821c0c2059,25,0x5026400200588013016406e40dd01b7018602a80e3016702f003940c30189038406f80de81bb037003e403f8080⟩, ⟨0xd2081a40c2041,37,0x17012e02b801581ce032401d400a801401b40068024801c0094008c01101cd0090033c072818602f005700e580dc0322064c0dc8189037c06f40dd81b801dc07080e3002f⟩, ⟨0x34820f1030810407002d,27,0x1a00e700770028036800d00490038012806e0196039e0088011815c005e06440dc80ee01ca06180c481c2037c06f40dd81b8⟩, ⟨0x69041e206802c0104070020,19,0x1dc0758068004806580bc002302b806440dc80ee01ca06180c481c2037c06f40dd81b8⟩, ⟨0x1a410788184082038,33,0x7701b401a800f007400c400ec0ac01b00014004c0e8804803a003940118022030c05e00ae00dc032206580dc8189037c06f40dd81b801dc070801781cf⟩, ⟨0x1a4107801e40c2041,21,0x3e0076056805200d901ce070803d80c1030a06540dc80dc0312073c05280d6037c06f40dd81b8⟩, ⟨0xd208184082038,31,0x1d807400720046008807001d3018201ec06b018503a403700c88195037206f00dd01b7036a06cc0d90189037c06f40dd81b801dc070801781cf⟩, ⟨0xd2083c00c2041,32,0xbc00ec074003f004e01b8017017a01c0038c05281d301ac06540dc81bc037406dc0da81b3036406240df01bd037606e007701c200be00bc0e781d4⟩, ⟨0xd2083600c2041,45,0x50264002001c01b400a205440d08109037203b8061807002ce00f407c806f02c005f003f808001540718024015302a001b0005000c02b805e003580e5030c07540c481c2037c06f40dd81b803a806d40d981b2⟩, ⟨0x69040c2041,53,0x15100a206840da011000720414004002d026805a005901d602a60540024016000d805f0005003701f201ac01e800c00de03940c3017802b8059c0ea807003a800bc0a40193037206d40d981b2031206f80de807f010003b80e100c3015407180dd81b8⟩, ⟨0x34820c1,12,0x1ce03640ad00e102b803500c481be037a06ec0dc01c2⟩, ⟨0xd20896010e018,61,0x3400000148056007e018e043c08881a2015403e0043010501f200040b3007f010005d0024011f012a054000480a602480204005009800c400800d880e5032206e401880a4030a027805000ce02f406240da81b3036406f00dd01b701ac06f80bc80c003ae01e40ec01bd037603b80e101b8⟩, ⟨0x69044b0018,17,0x6900de076400500ee01ca05e806001d700f207600e10189037c06f40dd81b8⟩, ⟨0x3482258,36,0x19801cc00f800e001807680240031036202900c88195037203b80c280e5019c05e80c481b5036606c806b01790180075c03c81d8038406f80de81bb037006f00dd01b7⟩, ⟨0x3482019,38,0xaf80820154026c05680100024003c07280a0019c05e80c481b5036606c80de01ba036e05380a6007f0100025404d01db01ac05e406001d700f207600df01bd037603b80e101b8⟩, ⟨0x34820d5,42,0xc5015e0318068405c8082020604240b6015f02d205200c08166029c053003f8080012a026806b0179001201a400501dc01dc00f401d81db01ca05e806001d7038406240df01bd037606e003c81d8⟩, ⟨0x1a41,61,0x17002c206a40d400de02de06800d0806a015a0448032003c015602a80ee8062017c054007d810501f801a400501dc012a04540a7003d0134053001d81db013c028006700e501ac05e80bc80c003ae01e40ec00ee038401fc04001be031206d40de81bc036606ec0dd0196036406e00db81b9⟩, ⟨0x1a15,2,0xdb01de⟩, ⟨0x19e9,2,0xda01df⟩, ⟨0xd7a87242020fe07083601ae0d0066821c0c004c,14,0x44816d017606080c601a1034606a80d10189023003e80d200fd⟩, ⟨0xd7a87242020e106c035c1a40d0066821c0c004c,6,0x85018b02ee07840d481a0⟩, ⟨0x6bd43920e106c035c1a40d0066821c0c004c,12,0x20404ec09d00bc0174078808c00fd01f406900d501a2⟩, ⟨0xd7a87242000e106f83601ae0d006683100c004c,13,0x11e0174023c0b6816b031805bc0b981a5034c06840d501a2⟩, ⟨0xd7a87242000e8070835c1a80cd06483100c004c,62,0x1b00cc01da00cc020014d006a00ec0aa00620362003405f0060008c052c0a8018502a403540b700ca02f80228068016402c4036c078813102da002409e0132023c045005f80bc03c806a80d601a2035c068c0c481be01ba063c0ca81c1037e03cc07901e302d405980b801a8034206800a481df⟩, ⟨0x6bd443a1cc0e504041c20de06b834819a0c9062028410c04c,11,0x5880b580f1011e04f4099011e02cc05a80790149⟩, ⟨0x6bd444221d0f004041c20de06b834819a0c906202180c004c,42,0x66005c01a20160048011c02340464065016b01de05900b1012502c204b00c2018b02ae063005d81e6034a06980d4819a02cc05a80ca81c1037e03cc0a480ee019a03940bd018901ac05e40df01df⟩, ⟨0x6bd43920e8070835c1a80cd06483100c004c,21,0x9402d606080b7817702ea079c0f281e3031206800d181a5034c06a80d10170035006840b3016a⟩, ⟨0x1c908083841be0d7068033418804c,17,0x17d029e060c0c1011f0128023c0b5816f02ee05d40d181a5034c06ac0d08179⟩, ⟨0x6b2039210107f03b41c20de06c035c19c060,24,0x14202d80de019502b202740dd018d01ec03d007b810b02fc05180c101a1034606a40d001af034403b80bc8183⟩, ⟨0x6b2039217008083c81dc0ed073038419c0cd064831017c0a204902180d004c,27,0x430063011600b6054009e805802a40324046811c0234027409f00ef01e603d00d201a6034206680d0016602f203440c001df⟩, ⟨0xd7a6b1c1f00e607203500b2019,4,0x20038805481bc⟩, ⟨0x6bd039217008083b41c20d706a033819a0c906201a00c004c,54,0x2d809f01a40644005805900cc01e80dd01ec0244001c091812e025a04dc09d00b80230051c0a10140023605100f581a4033406a80d1017901a206200ab817b03080494096016402c202c0085018b02e006a00d081a90340056c0f501e902cc06f40b500ee⟩, ⟨0xb883e01a80c004302000fc060,17,0xa004c0040011003000de02a003c00e601d207000e08190032a065007b80b0⟩, ⟨0x1c907c03c81e00ed07303841bc0d806b834019a09704301a40c0018,22,0xd8815000760548022013e037404d409b013a025a02e00038009034206800d201aa034406140c001e0⟩, ⟨0x43a0f807903c01da0e6066828810c069,11,0x6c401d8150008805480dd013e01e806140c001e0⟩, ⟨0x1c908083b41d00e106b835019c0cd06483100c004c,39,0x43808a803a037400ec0f60045028004fc0a201f003de07b40f700b002c804280b0812c02b6062c0bd818801d807a80d481a0033206900b801a8034205a80de81e801dc05e40f48166⟩, ⟨0xf807802180d2029,5,0x1ba01e8011002281e0⟩, ⟨0xd7a07242020fc07c03781b00d706a03401600a20500228110086,18,0x72018b002004ac05481250374001807780af01e806a40d001700350068407700f7⟩, ⟨0x1af40e484041f80f807083781b00d706a03401600ac050027011c08a04402180c005c,44,0xf8000803d0047000606e803081ec026000c800380b00270049c05b812e0242056c0ab801802e2050409a8146028e05140a1813f028807cc0d18197033a067c0d681a1033c06900dd81bd01dc05400a58179⟩, ⟨0xd7a07242020fc07083781b00d706a03401600ac050027011c08a04402180c005c,6,0xbf80f602f607d007a81a1⟩, ⟨0xe484041d00e106b835019c0cd06483100c004c,24,0x1fe03f808081f502ec02d008f8120023a047808c80930128024404601f102d606940d301a102d407a00f48166⟩, ⟨0x3920e106f03601ae0d0066825c10e060,10,0x9d00b8022e046007f80fa034806a80d10125⟩, ⟨0x7242020e8070835c1a80cd06483100c004c,27,0x23408c016d017605fc07a81f70316061c0928161025205880fb01e90348068c0d301a9034006a80d10170035006840b3016a⟩, ⟨0x11083f81f80ea060026010c055,7,0x19c037818e01be06340bf80f7⟩, ⟨0x12e07241e80e805e02d41600a9052027813009704a022010c060,13,0x12f024c043405e80f0033806740d08198034006640d20131⟩]
def os : List (Nat × Nat) := [(453,0xd2081f40c2055), (454,0x69040c2055), (455,0x69044ba0f007001f00dc061), (456,0x34820f003e01a40c2041), (457,0xd2083e41ec0e706f03701b00d706682e00c204c), (458,0x69044420ff07803341700690308174098036), (459,0x1a4107801a40c2041), (460,0x1a4115009901d80e506803001600ad054021c0f206102600b4050018), (461,0x1a410348184082039), (462,0x348398c078821c0c2059), (463,0xd2081a40c2041), (464,0x34820f1030810407002d), (465,0x69041e206802c0104070020), (466,0x1a410788184082038), (467,0x1a4107801e40c2041), (468,0xd208184082038), (469,0xd2083c00c2041), (470,0xd2083600c2041), (471,0x69040c2041), (472,0x34820c1), (473,0xd20896010e018), (474,0x69044b0018), (475,0x3482258), (476,0x3482019), (477,0x34820d5), (478,0x1a41), (479,0x1a15), (480,0x19e9), (481,0xd7a87242020fe07083601ae0d0066821c0c004c), (482,0xd7a87242020e106c035c1a40d0066821c0c004c), (483,0x6bd43920e106c035c1a40d0066821c0c004c), (484,0xd7a87242000e106f83601ae0d006683100c004c), (485,0xd7a87242000e8070835c1a80cd06483100c004c), (486,0x6bd443a1cc0e504041c20de06b834819a0c9062028410c04c), (487,0x6bd444221d0f004041c20de06b834819a0c906202180c004c), (488,0x6bd43920e8070835c1a80cd06483100c004c), (489,0x1c908083841be0d7068033418804c), (490,0x6b2039210107f03b41c20de06c035c19c060), (491,0x6b2039217008083c81dc0ed073038419c0cd064831017c0a204902180d004c), (492,0xd7a6b1c1f00e607203500b2019), (493,0x6bd039217008083b41c20d706a033819a0c906201a00c004c), (494,0xb883e01a80c004302000fc060), (495,0x1c907c03c81e00ed07303841bc0d806b834019a09704301a40c0018), (496,0x43a0f807903c01da0e6066828810c069), (497,0x1c908083b41d00e106b835019c0cd06483100c004c), (498,0xf807802180d2029), (499,0xd7a07242020fc07c03781b00d706a03401600a20500228110086), (500,0x1af40e484041f80f807083781b00d706a03401600ac050027011c08a04402180c005c), (501,0xd7a07242020fc07083781b00d706a03401600ac050027011c08a04402180c005c), (502,0xe484041d00e106b835019c0cd06483100c004c), (503,0x3920e106f03601ae0d0066825c10e060), (504,0x7242020e8070835c1a80cd06483100c004c), (505,0x11083f81f80ea060026010c055), (506,0x12e07241e80e805e02d41600a9052027813009704a022010c060)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 453 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x33899b8ca66442f9179cbca5d02e79690aa0547291946ca1c50528193cc9e44f127593a49ca4e326b93509a64c125f12ec9684b125112548fc46621e908882a413207901880a3fd1ed8f587aa3d21db0ec87523a41c18c6062a30c15b0acc55c2791080764120034 else 0x5712a8953ca5250aa8013fe9b04bc25dd2ec9634b0a5812a494b4a1a4ed26c933496246d22a90e481232518e89f449a22109a80c4022004fd87ea3f39f94fa67c03c91e04ef676e3b69da8ecc7583a31d04e7e73d39c9ccce5e7123879c34d7a6bc35d1ad4d646a9) else (if page<3 then 0x6e8b725b8adb56da36cdb64db16c3b551a7ed3b69b34c1a3ed12688b4299fccf6679b3999cace366db2f1936c9264431818bac5b626312d894c2e602afd57c2bdb5ed2f3d79abc45d92e8173eb9e5ceae69730b965caae3d718b875c22e09702b7c5baadc56b6b4f else 0x85e42d21590aa84f42020fd06082f416e0af045822410206b032815407e03d01880ac04201b00c8013ff5ff8ff97fabfbdfdafec7efbf51f98fcb7df3ef5f6afb47cb3e51ee2f697ad3c15dcaee475ebae5d6aea27483a25cf6e6e7333971caae54713b855bcedd9)) else (if page<6 then (if page<5 then 0x9ae4d4268333698fcc025ff2e8971cb8a5c32d69694a9e52928e93dc9e24e126d93649a24cd23a91bc84e4031f48f7c78e3a91c18dfc6d634f1938c9463e31d18c8c3c6062f71788b7c5a62d115f8af452e293126891c48223f116889c432215103873c3661af0bd else 0xaee572ab775b1ad5d6a6b4d5a2ace5666b2d590ac2d5feae956eaadd546aa154daa054c6a5f52ea96d4b2a51511a87d43aa194f8a7a53ae9cf4dea6dd3629a34d0a66523a8df460a19d0b6845418a0bd0127cb3d69e7ceca6f13779bacdd26df36e9b3cd866c135d) else (if page<7 then 0xbf2df92fc37e0befdf7afbb7dcbeddf66fb17d7beb5f56f957c4be05eeef5b7a9bce5e4aef576fbb3dd8eebb75bbacdd62eaf756b9d5ce6e59726b90dc7ee256f7b795baadad6d5b5edac2cd766ab15d862c09602b00d802bf95f9afbd7c6be15efaf6d7aebcd5e1 else 0x181bc0d604efd97eb))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 2, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 6125 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 450) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
    · by_cases hh64 : i<64
      · have h := origin0Pg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := origin0Pg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hh192 : i<192
      · have h := origin0Pg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg450 : ∀ k : Fin 3, 6125 ≤ seedRef (450+k.val) ∧ seedRef (450+k.val) < 6172 ∧ seedMask (450+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (450+k.val)-6125) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 450 ≤ i) (hi : i < 453) : 6125 ≤ seedRef (i) ∧ seedRef (i) < 6172 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6125) := by
  have h := origin1Pg450 ⟨i-450,by omega⟩
  rw [show 450+(i-450)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6125 ≤ i) (hi : i < 6172) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6125) := by
  simpa only [show 6125+(i-6125)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6125) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6172, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs450 : i < 450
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<6172
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6172 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6172) hj
    change Sat f (wantedMask (i-6172))
    rw [q]
    exact outGood f good _ hj
