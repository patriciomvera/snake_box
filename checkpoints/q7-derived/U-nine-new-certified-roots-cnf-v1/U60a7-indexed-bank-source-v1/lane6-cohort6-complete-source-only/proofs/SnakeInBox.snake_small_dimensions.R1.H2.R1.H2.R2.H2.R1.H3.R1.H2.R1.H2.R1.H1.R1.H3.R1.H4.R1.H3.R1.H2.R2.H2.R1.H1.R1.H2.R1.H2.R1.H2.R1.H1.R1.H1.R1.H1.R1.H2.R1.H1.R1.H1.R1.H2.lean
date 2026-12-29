import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xdeb89200ca05501a8030010005, 0x6f5c09e04d0178080010005, 0x1bd7d7a6a6c1a80cc01a8090010005, 0x6f5c5400650248050018005, 0x6f5c0ca0550120064018005, 0x6f5c0880350148064018005, 0x37af9bacc602600880350120078018005, 0xb401a005, 0x13401a005, 0x37ae06502680a4028005, 0x2a806402a005, 0x2a80d402a005, 0xdeb83a01b00cd05481c4030005, 0xdeb89701d00d806681c4030005, 0x6f5c08203b01680a4032005, 0x99026803b01a80a4032005, 0xd4d69002680b401d80a4032005, 0x342a0b401d80a4032005, 0x5200ca06102480a4032005, 0x35e9ac7cc604601f20e106c80e0040005, 0x1a80a404a005, 0x3280a404a005, 0x11404a005, 0x150019404a005, 0x96025006803280a404c005, 0x4b00ca04d01d80b4052005, 0x15c0ac01d80b8052005, 0x96025006803280dc052005, 0x342812c05600ec052005, 0x19e905600ec052005, 0x5200ce04f0268124052005, 0x5200ca0580280124052005, 0x25807103280ec05a005, 0x1bd712403300e20650308134076005, 0xa802580710348194076005, 0x1a1507c82e4076005, 0x32812408a005, 0x35900cc064019408a005, 0x5200d0065028012408c005, 0x5c02980f006601c40d006502b013408e005, 0x29006802c0134092005, 0x5200d005802a8140092005, 0x2900710328160092005, 0x1bd707403341520710308164092005, 0xd7a6a6c2980d406601b00c2005, 0x1b66d85ebd358e14807c83640d406603281840b00490148048014008, 0xd7a6b1f481a130fc04602000f9074039c1b20d505e02e015a0a904c02200b00220100064014008, 0x8c02600b00380100064028008, 0x9401a00700300148098048008, 0x1b0b0a401a00c20580268124076008, 0x5200d00500248118088008, 0x5200c20570278124088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x1a410a401c80e206a02b8124088008, 0x5200d006502c0134092008, 0x290110048014009, 0x198e0248048014009, 0x331c14807501a00c205502480ec02400a, 0x7600b, 0xa200d, 0x76013, 0x69002680b403280ec070014, 0x34800b404c021c076015, 0x12a015, 0x4d815207601d80dc052016, 0x12e017, 0x980438190076018, 0x1a9acdd06601b00b804b0220076018, 0xcf40260076018, 0x1a9c0640260090018, 0x198070835c1700a004c822010e018, 0x1b00c605c029814009904b023810e018, 0x1ce0d806b82e014c0a004c823810e018, 0xd806302dc1520a004c823810e018, 0x1ce0d806b82e01520a004c823810e018, 0x11883601700b5050026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0xcc02e014009904b0250110018, 0xcc03841b00b804c8250110018, 0xcc03601700a004c8258110018, 0x6630130018, 0x6a68130018, 0x492018, 0x104042019, 0x2080e4052019, 0x2800c002080ec052019, 0x96028004101f00f0052019, 0x308164092019, 0xd7a6a6c2900d606701a0092019, 0x19ba050826403c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50010004101f00f0070020, 0x184082021, 0xa2021, 0x19e805102600c2021, 0xcf466ec144022, 0x76023, 0x9a02d00e803c01c00d4064024, 0x4b815c07103380ec05e026, 0x14e027, 0xd4d02a010e028, 0x5c02a410e028, 0x1a1509402a414e08703400d4060029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x331825c04c0180072029, 0x6a6845a140050821c076029, 0x19bb056021c076029, 0x5200ca0580278124088029, 0x348194092029, 0x36cdb0b03501a4092029, 0x960152029, 0x7c83c81e20ea074034019a0bc05682900e002c, 0x6a6815802c, 0x4ba02c, 0xd646a6c2980cc03281840aa02d, 0xd0a679c35c0ee055029811c02e, 0x1a1409702a414e087038819c076030, 0xa800e2031, 0x76033, 0x1a1305b02d006c034, 0x1b407e83541700b505682a4128034, 0xda03f41f20b505682a4128034, 0xda03d01700b505902b4128034, 0xda03d01780b805a82c8148034, 0xd20684c168034, 0x6854168034, 0xd4d6900168034, 0x4ca034, 0x12e0104072035, 0xd20684c16c036, 0x685416c036, 0xd4d690016c036, 0x350136074029010e07603380ec070037, 0x9904b81400600104076038, 0x7a03b, 0x7e03b, 0x19bb079033809c03b, 0x33d20f1077839c09e03b, 0xd8581980c803b, 0xcf4821c0ce03b, 0xd603b, 0x1b930f803e41e20e706802b40e003b, 0x3440e203b, 0xe603b, 0x1b9308083840f003b, 0xfa03b, 0xfe03b, 0xcf4030414203b, 0x38414203b, 0x19ba07c82e415203b, 0x1b0b07c830417203b, 0x1b9308083e418203b, 0xd8583e419203b, 0xdb283841a203b, 0xdb283c01a203b, 0x6e4c1d603b, 0x8083e41e203b, 0x6c2c4c825c12404041f203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a14cf384b81520a7043819c09e03e, 0x1a9c0640300090040, 0x8003fc1e20e807083601a00c105c01c00c0040, 0x26412e09200c0040, 0xe004001f20c105a82b4140040, 0x6904180040, 0x6a68180040, 0x26412e09201c0040, 0x36ca0f004081c80c2041, 0x7083040c2041, 0x1b0b0780380102041, 0x304142041, 0x974182041, 0x18a045, 0x1dc0ce047, 0x18e047, 0x1ac80788344098048, 0x6904190048, 0x6a68190048, 0x1840a2049, 0x1c40a2049, 0x35e80d606a01840b2049, 0x2c4152049, 0xd4d84001e20e807383401980b004381c009c04c, 0x1ac8078834409c04c, 0xd646a6c19804c, 0x6b1819804c, 0x15009904b024807883bc1ce04c, 0xd646a6c19c04e, 0x1a2051, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x1b2059, 0x10007e83e41e20e807083601a00b805682800e0060, 0x1fe0f907883a01c20d805c02800e0060, 0x22d08003841b80d80680248114060, 0x2000f907403841aa0cd05c02d4140060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0x22811087e02000f9074039c1c20d806802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0x26412e0920180060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0x9741c2061, 0x9941c2061, 0xd9c6c2c1c8064, 0x1b0b07301f80f8065, 0x1ce067, 0x1b66d85e7a337606a, 0x1da06d, 0x6d941e40f003f01f00e4070, 0x2000f1074038419a0ad0500238110070, 0xd8588b02000fe07c83c81e20e807083601a00c105c02a4144070, 0xd484001e20e706802b4152070, 0xd8588b01fa0f907883a01ce0d806082e0152070, 0x12c07c02000f10738334160070, 0xf804001ee0f1076039c160070, 0x7c02000f107603a01a0070, 0x542070, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1f2079, 0xd85828c0fc07c, 0x36160f907482a40fc07c, 0x6bd40fc07c, 0x6a68144086, 0x264112087, 0x2a4112087, 0x116087, 0x33c11e087, 0x126087, 0xf8834019a0b0050026412e087, 0x5b826412e087, 0x6a01d00b805782a4148087, 0x2000f907703a01ce0d806b82e014c087, 0x5b82a414e087, 0x7382a414e087, 0x37ae1a907802e0152087, 0x6a6b376087, 0x12e08c41a00cd056828011c088, 0xd403a01700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x1a208f, 0x6c835418a095, 0x492098, 0x6a01d00b505682a414c099, 0xfc04001f20e806a82e016a099, 0xfc04001fa0f9074036016a099, 0x7c83641aa099, 0x7c83841b2099, 0x1a20a1, 0x6a6b3760a2, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x7282d41520a5, 0x10e83e41e20e7067831816e0a6, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x2c415a0a9, 0x3c41620a9, 0x7e02000f9072836016a0a9, 0x7682f415a0ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b41ca0ad, 0x1a20b1, 0x6c816c0b3, 0x4ca0b4, 0xfc04001f20e806c03541700b5, 0xfc03f41f20e807083601700b5, 0x7c83d41ca0b5, 0x7c83dc1ce0b7, 0x7e02000f907b03a01aa0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x26412e09201c00c0, 0x1c406a03301900c5, 0x3c41a20cd, 0x3c41a20cf, 0x7883bc1ce0cf, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7c83841b20d7, 0x7c83dc1ea0d9, 0x3f41da0dd, 0x22107e03c41de0e7, 0x3dc1de0e7, 0xa803e010007883b81d80e8, 0x36cdb0b07c83c41d40e9, 0x3fc1ee0ef, 0x5420f0, 0x6d9b6160f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4621a9, 0x43a1af, 0x4421b3, 0x4421b5, 0x4401c1, 0x4621c1, 0x4421c5, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36c9b0b, 0x3725b0b, 0x1b9312403c41d00e106c03401820b8038018008003b, 0x3727b0bd2081a4076029, 0x1ac6d4d05201e20d10338134052005, 0x1bd703281600920290120050010005, 0x29006802c012408c044, 0x5200e206802a8124032005, 0x1b9312e84001f20f107403841b00b805482800e003b, 0x1b0b07c82a410c03b, 0xd85e7a43500e805c02c015a0a904380ec06c034, 0xd8581840ae04901d80a4010005, 0xd8583e41e20e0068030015203b, 0x1b0b0f803e41e20d005682a40e003b, 0x1b0b0fc83e41e20d006082a408003b, 0x3617ac70fc04001f20e805c01580a803b, 0x1b0b07c83c41a00c105682a408003b, 0xd8583e41e20e006802a408003b, 0xd8583e41e20e006802b015203b, 0x3617ac7d2087e02000f905c02a40c203b, 0x1b0bd2008c44440f907003401700b005682a414003b]
def ts : List Step := [⟨0x6c2c1f20f1070034015203b,23,0x5700b9015b02e6054c0a7014f02a205b00b880b602e003a00ab807500d402740b580d6015005a00518112⟩, ⟨0x1b0b07c83c41a00c105682a40c203b,3,0x5bc05a0174⟩, ⟨0x1b0bd4d03e41e20d005c02a40c203b,47,0x324027804800a601600588175028005400b6001d007605a803a005d02b402f407e015b00bc017c04980a9014c03b804c8098014404e009e013d0154058004f800001e2026c0ba003900ca00f001f00e802ae01d40350168⟩, ⟨0xd8583e41e20d005c02b415206101d80d8068018,26,0x8180f901060220023017202d2054c0a2814f02a205b00ac00a701da026004c80a3022403a00ab807500d405a00ae0176⟩, ⟨0x36160f907883401800b8054818408203b,28,0x2aa01340b9010701080568023001d003c05dc036806e0118016009c013c0154058000000a3013601a80b400d801b205d00ae0176⟩, ⟨0x1b0b07c83c41a00c005c02a40c203b,40,0x29c05480b6016e003a00ec0b5007402b402b00580178012602a4053015d02bc03b80510138027a02a80b0009f01da026004c8000014600e4032803c007c03a00ab807500d405a00ae0176⟩, ⟨0xd8583e41e20d005c02a40c203b,17,0x15a02e400740b68175016805e40ae0176027002a80b00000014605d00350168⟩, ⟨0x372798c07c83c41d00e106803041700700300100076018,4,0x20e05840298055⟩, ⟨0x6e4c3f00f907883a01c20d006082e016a099038018008003b,5,0xa5015a041408380a3⟩, ⟨0x1b0b07c83c41a00c105c02a408003b,43,0xa806500620256033000a016100de04080be001202f605700b100bc02b6056802e801d00e204540b7816d00bc017c0770136027004f40550160013e03b404c0099000005d0074015700ea01a80b4017a⟩, ⟨0x36160f907883641a00c1054826007603801600a4040019,40,0xec03140858117005201d00088077017a056c0ae00ca001600c009580cc012603b809a80a9014404d809d013d0154058004f80ed01300264000016802e800e4032803c007c03a00ab8075⟩, ⟨0x1b0b07c83c41b00d006082e015203b,26,0x73012e029e033c06a00e1014a03380b000ec026a02a40768098013203c807a00a3013605d0074015700ea01a80b4017a⟩, ⟨0x6c2c1f20f106c83401820a902080ec052019,10,0xbf000f00ae01580550160000005a00838174⟩, ⟨0xd8583e41e20d006082e015203b,53,0xfd01e60544061008f02d800e00390073004a036c00f005d008e0110023005300a8060008380cc02fe02dc0be805e00be05740af00ee026a02a409e80aa02c0027c07680980132000007880a30224026c0ba003900ca00f001f00e802ae01d40350168⟩, ⟨0x1b0b07c83c41a00b80548260076018,49,0xc01940590042012b0198042c069815301fc053c0a680fa01c405b000c00db003c05640ae00470088011802a015d02bc03b80550160013e03b404c0099000003c40518112013605d001c8065007800f8074015700ea01a80b4017a⟩, ⟨0xd8583e41e20d005c02a4076018,25,0x155009a047408d80d5014a059c0670107030401540b000ed01300264051809b02e803a00ab807500d405a00bd0181⟩, ⟨0xdc983e41e20e807083601a00b805681c00c003b,5,0xa5019a0338051809b⟩, ⟨0x6c2c1f20f106802e015203b,42,0x7000f30188016c014812c0198061000e807402b402b005880b000b0060c0c0817a01d0055c03a806a012602a40ae815e01dc04e009e013d0154058004f80ed0130026400000f102d0028c04d8174⟩, ⟨0x1b0b07c82e415203b,8,0x2b20374012009c012602a40000168⟩, ⟨0x1b0b06a032018007101d80a4032005,18,0xb300ca00e8057005600b100b0024c054815d02bc03b804c8098027804f40550160⟩, ⟨0x1b0bd0a03c01d00b8054821c0c803b,25,0xfe00f6043004880da015004e407880fb00f8037c04c81350152025804c015f0268044400e806a000004e00550160⟩, ⟨0x6c2f4280f9078036415203b,53,0x60010e018405a80d60164041c02a80470020020c05e002b0198023404700a802b0029c0ae815e01dc04e809e013d013e01e001080df026a02a404b015f0236042c07f00fa01b60620078811101f603b404c0099003a01a80c3000002d004e00550160⟩, ⟨0x361624807803801980b403280ec052005,29,0x6d010a056c03000c400c2008805980b201ac023404700a802bc03b809e0078004204e0055016001be026409a80a9012c02600af811b⟩, ⟨0xd2004d02000f907403841b00b805a026411006501d80e0048018,13,0x1550282048802880e90082019801f8083011a01f40ac00a7⟩, ⟨0x37afa41078033019007103280ec010005,20,0x50009c01b80bf018802f00ad8093012c04f409f013f004604d009c002602bc03b804c8098⟩, ⟨0x6c2f4280f907802a4076018,63,0x5540a08123008a031008f80f600440220057006c010e062c041818c03140290023000d00aa0560053815e01dc04e804f8039007800f8032015901d8019400c013400f0008406f8135015202580af811b021603f807d00db031003c408880fb01da026004c801d00d406180000168027002a80b00189⟩, ⟨0x3617a1407c834015203b,59,0x29406900d1012e026c06580ca01ae00d40128166002602fc0ae00bc02b6020c008018d0312046c08580fe01f4008c06d8188022200740770158014e04e009d013d01d6027c076800001e200e40350065007800f809a00df013204d405480960130057c07d818502d006180550160⟩, ⟨0x36160f906802a40ca03b,44,0x194034004b809b02cc004806b800e0058033003c002b031800840770138027a02a807580ed000000e4032803c007c037c0c28099026a02a404b009802be02f004f816200d406180b4016002b8056c0ad018e⟩, ⟨0x6f5c3500e8052021c0d0067028012407603801b80c0052026,13,0x330172005c0458031026e04ec09e80000072019401e003e⟩, ⟨0xdc9e8543500f907403941700b5054821c0e20680338124076030,32,0x10404680a401470292045c057809a013c02c0037019000360224033806b01f201a007b80fe021a047809b813901540000078806a02b4030405f8092⟩, ⟨0x1b0b07c834015203b,58,0x66000d0054000c065004e0148045408600fe008c015403580150024021008d81910124024406d018f017e03040ae01620178056c0ad018e00f803ec06f8134030a025805400ee02be04d40548137027a02a80b0009f01da026004c800001e200e4035018602d0019401e003e⟩, ⟨0x1ac8d20852019c0cc064019c052005,5,0x1f018e031005e015b⟩, ⟨0x36160f905a02a40c803b,50,0xb180c5019400ec03a00bd000601380230010002a020c08d8093015202980ac00a7014404e8076803900ca00f001f00d60140028c06d00a80124064c0488128024e02840c9015f00d406180000168013e04f4055016002bc03b804c8098⟩, ⟨0xd85ea681f20a9032013409203b,37,0x4e008c0168065003202c603b807680980132000001c80650146028406d0092012200ec03a006a030c05a004980a9014c00f806b00a00324057c05400a2007804f40550160⟩, ⟨0x685025c0f907883a01a20b505682a410e06702b015009803b,16,0x1fe04a805580cb0194030c062808e014e05780770099013003c409380a3⟩, ⟨0x36160f9054819009203b,43,0x31c0ca801f032c00ec0b50074012602a405300a2027203b401c8065007800f806b00a0015000740ad0193012204a009380a10324057c04f813d02bc03b804c809800d406180000168027002a80b00194⟩, ⟨0x1b0b07c82a40c803b,71,0x1fc00300a500a604cc08081040248044c0988126017005540a7010a029605200a28144028603f80558009018e02ec05e8197023c065008c010c003a05680c9805d00c8024804880da00bc017c04700a800ca029c0af00ee01d804e009c813d0154058004f80ed0130026400000f102ae01d4035018602d004640938128014602840c9015f⟩, ⟨0x6c2c1f20d505a82a409003b,68,0xf4045000100e5026000bc066006300a6048008e010402b0029c09b0039007800f8080009501ac028005400a30176057006380bd025002840af815e01dc0174032015901d8019402f805e028c05080a7014402aa051407f010b003a056805e009f00d4000009c00aa02c003c40c30119032403e806d819802d003b404c0099⟩, ⟨0x36160f905a82a409003b,54,0x98812f01bc02000168003033205380a40144028603f8085813e01da03c401c8065007800f808c812701ac028005400a30030055c03a80fa01b602f400e815a0178027c09c0041001402ec050815f02bc03b804c8098032402a80b0006a030c06600000168⟩, ⟨0x1b0b07c82a409003b,52,0x14a04840718154024a013c02a81060006004002000830236066803c000a003402ec05e80bc02b0029c0af00ee027004e80550160013e03b401c8065007800f80500095024e028c050819202be036c04c809800300660000015700ea01a80c30168⟩, ⟨0x6a6c1f20f1074039c1b00ce05c029814008e0438158076018,12,0x120011807c004a0196031c0ae015e01dc026404c00a3⟩, ⟨0xd8583e415203b,54,0xaa004f0246030007500420114010c0258049009801500ad819c017403300098027004005a803a019b01f4036c0cc00a301ac04a005080a0021004000640192007201a80c3000002d003b401f003c012602a0054806501dc026404c015f027604f40550160⟩, ⟨0xd4d06601b00b805b828010e018,4,0xa403d80780054⟩, ⟨0x37afa9a12c04001f20f607403601700b704380ec052005,19,0x2bc0588059002206780a50070028005540aa0123011a023809d013c003a05680ad8138⟩, ⟨0x1b0bd4d03e41e20e705c0124076005,60,0x10c03180038102021e041c0a600d7012802e805f00c8007a039c0148165006c00ac066019f023e0220034001d0038006400b007400ba056803480ef0212056c02f005f0126056005380ec0132026009b8138027a02a8088019d014604c80510160015200e8053003e0078009404880dc⟩, ⟨0x36160f9078839c1b20b802480ec052005,63,0x204096807e02340004087810e0290051c08100ca02980534083812b0252025005d00d7018e03200340165005c01c8010001c003201d00498158014e05780770099013004dc09900a2015200e8053003e007800940ae01a0022a0104002000800f00558088019d01ce00ac066013d0154058004880dc⟩, ⟨0x1b0bd4d83e41ec0f107383641aa0b8038012408803b,33,0x128018e025001a014f019603580a9812a02560480054015e01dc026404c013d0154028c09900a202c002a401d00a6007c00f00ae011502ac039c088019d⟩, ⟨0x3617a9bcdd03e41e20e706c82e01280870380154076005,36,0x28001400a800f501c8049c03c80d6020e03c002e0053000a02a00af00ee0132026009f00aa02c0028c00c009101b8002003c0116022a05580738110033a017402f805e⟩]
def os : List (Nat × Nat) := [(372,0x6c2c1f20f1070034015203b), (373,0x1b0b07c83c41a00c105682a40c203b), (374,0x1b0bd4d03e41e20d005c02a40c203b), (375,0xd8583e41e20d005c02b415206101d80d8068018), (376,0x36160f907883401800b8054818408203b), (377,0x1b0b07c83c41a00c005c02a40c203b), (378,0xd8583e41e20d005c02a40c203b), (379,0x372798c07c83c41d00e106803041700700300100076018), (380,0x6e4c3f00f907883a01c20d006082e016a099038018008003b), (381,0x1b0b07c83c41a00c105c02a408003b), (382,0x36160f907883641a00c1054826007603801600a4040019), (383,0x1b0b07c83c41b00d006082e015203b), (384,0x6c2c1f20f106c83401820a902080ec052019), (385,0xd8583e41e20d006082e015203b), (386,0x1b0b07c83c41a00b80548260076018), (387,0xd8583e41e20d005c02a4076018), (388,0xdc983e41e20e807083601a00b805681c00c003b), (389,0x6c2c1f20f106802e015203b), (390,0x1b0b07c82e415203b), (391,0x1b0b06a032018007101d80a4032005), (392,0x1b0bd0a03c01d00b8054821c0c803b), (393,0x6c2f4280f9078036415203b), (394,0x361624807803801980b403280ec052005), (395,0xd2004d02000f907403841b00b805a026411006501d80e0048018), (396,0x37afa41078033019007103280ec010005), (397,0x6c2f4280f907802a4076018), (398,0x3617a1407c834015203b), (399,0x36160f906802a40ca03b), (400,0x6f5c3500e8052021c0d0067028012407603801b80c0052026), (401,0xdc9e8543500f907403941700b5054821c0e20680338124076030), (402,0x1b0b07c834015203b), (403,0x1ac8d20852019c0cc064019c052005), (404,0x36160f905a02a40c803b), (405,0xd85ea681f20a9032013409203b), (406,0x685025c0f907883a01a20b505682a410e06702b015009803b), (407,0x36160f9054819009203b), (408,0x1b0b07c82a40c803b), (409,0x6c2c1f20d505a82a409003b), (410,0x36160f905a82a409003b), (411,0x1b0b07c82a409003b), (412,0x6a6c1f20f1074039c1b00ce05c029814008e0438158076018), (413,0xd8583e415203b), (414,0xd4d06601b00b805b828010e018), (415,0x37afa9a12c04001f20f607403601700b704380ec052005), (416,0x1b0bd4d03e41e20e705c0124076005), (417,0x36160f9078839c1b20b802480ec052005), (418,0x1b0bd4d83e41ec0f107383641aa0b8038012408803b), (419,0x3617a9bcdd03e41e20e706c82e01280870380154076005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 372 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1fd0f346be2f21720ad056229614209fc4fa27c13c09d449a2170ec07442b01490a384f827813809b84c825812508f84742120ff07e83e81f20f307703981b80d2068032418c0bc051028013e09c04b024011e08c04302040e6071034819c0cc061026812406c025 else (if page<2 then 0x54aa9954c2a5751fa7fd3549624afa4e922a8cc464a2ed15c8ad44c21dd0dc86c431204d0247e53d69dc4e9e74a38b9c48e0a6ad33d18f0c2260d2ec1740af45782b7955ca4a51928b94089f44f627513a49ba4cf26713349964c72529270934496239911c87042c else 0x6d6b6b1b48da26c93631b16d7269f34cda50d0867d33a59d0ce7661324990ac7b632313989ac4c625b129890c45620b0fd878c3b61d30d9866c3061630ad83ec1e60db065830c15609303d802bf45f8af8d7c4b245842c1d60ab0456bab29592ac75632b05530a96)) else (if page<4 then 0x9d14e7671f3739a84d2668d3449a04c666313109874bba5d52e8958c9ba4cf26693248fe479224900c7aa3871b88cec66e32d1818b5c58228f11f87cc39a1670b283541a60b503681a40c606102a8093fc5fe0fba7c63dd9edef4f76cb995cc8e626ffb7cdbccdc0 else (if page<5 then 0xc95637f1a58bfc53627f12588bc3f61af09f843c20e08704181ac0c5fa2fc97d4be55f1ef5f7aabcddcf2e3d6f5b795bc2dd56e4b6adb0ed716b7b58daa2d45681b39d9c2cdf668b1dd8cec6162db06d81ebdd5ebaf5576eb69595a9954bea37518a8653d293f451 else 0xe5ff2fb97bcbce5df2e7971cb7e5b72d7967cb2e49f16f89dc4cdb76b9f585a42d20e8ef473a38d1b68d7467a32d116883427a12d08e843403a00cffe7fb3fb9fcccfe677333980cbd65cf2cd963cb165872ad955))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 33, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 353) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg353 : ∀ k : Fin 1, 6832 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 6884 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (353+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg354 : ∀ k : Fin 1, 6884 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6945 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (354+k.val)-6884) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 6884 ≤ seedRef (i) ∧ seedRef (i) < 6945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-6884) := by
  have h := origin4Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6884 ≤ i) (hi : i < 6945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-6884) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6884+(i-6884)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-6884) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg355 : ∀ k : Fin 1, 7012 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 7072 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (355+k.val)-7012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 356) : 7012 ≤ seedRef (i) ∧ seedRef (i) < 7072 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7012) := by
  have h := origin6Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7012 ≤ i) (hi : i < 7072) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7012) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7012+(i-7012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg356 : ∀ k : Fin 4, 7231 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 7316 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (356+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 360) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg360 : ∀ k : Fin 12, 7316 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 7360 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (360+k.val)-7316) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 372) : 7316 ≤ seedRef (i) ∧ seedRef (i) < 7360 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-7316) := by
  have h := origin11Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7316 ≤ i) (hi : i < 7360) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-7316) := by
  simpa only [show 7316+(i-7316)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-7316) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7360, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs355 : i < 355
  · by_cases hs353 : i < 353
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs354 : i < 354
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
  · by_cases hs356 : i < 356
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs360 : i < 360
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12]
  by_cases h : i<7360
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7360 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7360) hj
    change Sat f (wantedMask (i-7360))
    rw [q]
    exact outGood f good _ hj
