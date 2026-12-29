import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x198e009002800c004, 0x66381d406803201600a004901d8048014004, 0x1a00ce0580280124076004, 0x10e004, 0xe005, 0x6f5c0ca04d0120050010005, 0x1bd7d7a6a6c1a80cc01a8090010005, 0x6f5c5400650248050018005, 0xdebe6e80aa0440120064018005, 0x6f5c0ca0550120064018005, 0x37af9bacc602600880350120078018005, 0xb401a005, 0x1bd7d7a03501980c801680a4028005, 0x1a806402a005, 0x99026803b01a80a4032005, 0x5200ca06102480a4032005, 0x5200e206702a8124032005, 0x1680a404a005, 0x3280a404a005, 0x11404a005, 0x150019404a005, 0x96025006803280a404c005, 0xa802500a803400a404c005, 0x4a015006701c00b4052005, 0x4b00ca04d01d80b4052005, 0x25806c01d80b4052005, 0x1bd712c019c0b005002480b4052005, 0x96025006803280dc052005, 0x342812c05600ec052005, 0x25807103280ec05a005, 0x6c2c1f20d40660114076005, 0xa802580a8036019c076005, 0x1a1507c82e4076005, 0x2a812408a005, 0x32812408a005, 0x35e80d4066032008a005, 0x290068026812408c005, 0x5200d006502c0140092005, 0x2900670308154092005, 0x2900710328160092005, 0x8741cc0d6067032014c096047022010e006, 0x3380a404e007, 0x11c04e007, 0x67a73760ae01d80c0052007, 0x1a1309403e41720a80340194052007, 0x33812408e007, 0x6f5c54026412c0920198061027812c01e008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0x6d9b61614803501980c205802a8124052008, 0x1b0b0a401a00c20580268124076008, 0x5200d00500248118088008, 0x5200d00610248118088008, 0x5200c20570278124088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x5200d006102b8124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d006102c012408c008, 0x290110048014009, 0x198e0248048014009, 0x7600b, 0x9601b007803001680a804800c, 0xa603300b8050026812808800c, 0x4b80dc03e01780a804c00e, 0x4b815c03e01780a804c00e, 0x11e00f, 0x76013, 0x4c80e4032015, 0x12a015, 0x4c0218076018, 0x19ba0cc03601aa0b80500220076018, 0x1a9c0640260090018, 0x45a0d806802c014009904a023010e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8258110018, 0x6630130018, 0x6a68130018, 0x492018, 0x9402a00d006501a80c0052019, 0x1c80d4052019, 0x1c80dc052019, 0x2800c002080ec052019, 0x96028004101f00f0052019, 0x5200d006702b8140092019, 0x308164092019, 0x33d00a805100a003c01c, 0x1440a104c810003c01c, 0x19ba050826403c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x2bc07e030017c09c01e, 0x7601f, 0xcf466ec144022, 0x76023, 0x4b00e204d01e00b4054024, 0x9704b012c03280ec05a024, 0x3280b4052025, 0x1c80d4052025, 0x5681b405a025, 0x14a025, 0x9402a00e204901a80b4052026, 0x3380bc052027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0x1b0b0540190076028, 0x19e80540288076028, 0xdb302a010c028, 0x66ec150028, 0x1b0bd4d84b01e20ed05680ec05a029, 0x960062029, 0x2080e406e029, 0x36160f905c819c076029, 0x6a6845a140050821c076029, 0x290067030815c092029, 0x34819c092029, 0x36cdb0b03501a4092029, 0x2c4092029, 0x3881a40ca029, 0x3881a40ce029, 0x7602b, 0x56021807602c, 0x6b01e20cd05e02b414802c, 0x6a6815802c, 0x4ba02c, 0x21d0da02e016a0ad055821806802d, 0xd646a6c2980cc03281840aa02d, 0x97015a02d, 0xa804c8258124033009c02e, 0x6b81dc0af055029811c02e, 0xd0a679c15c02e, 0x67a415c02e, 0xa804c8258124033819802e, 0x6202f, 0x37819c09e02f, 0x3881bc0ce02f, 0xa800e2031, 0xda03d01780b805a8290128034, 0x1b407283541700b50590290132034, 0xd20684c168034, 0x6854168034, 0x4ca034, 0xd20684c16c036, 0x685416c036, 0xd4d690016c036, 0x9240b2039, 0x172039, 0x7a03b, 0x7e03b, 0x1900c0033812008003b, 0x33741c008003041700b7056828008003b, 0x1b93cdd07802000e106c03340c003b, 0xd8587802000de06c03400c003b, 0xfc04001f20f407083540c003b, 0xd8581980c803b, 0x9e04e021c0ce03b, 0xd603b, 0x3440e203b, 0xe603b, 0xfa03b, 0xfe03b, 0x198d0e0828810c03b, 0x66e810c03b, 0xd85e7a010c03b, 0xcf4030414203b, 0x38414203b, 0xd8583e419203b, 0xdb283841a203b, 0x6e4c1d603b, 0x8083e41e203b, 0x1b0bcdd84041f203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a9c0640300090040, 0x1a9c073830010c040, 0x1b0bcdd830010c040, 0x10007c83d01d00d506082f0132040, 0xe004001f20c105a82b4140040, 0x960182041, 0x9704b01480340154092044, 0x328134092045, 0x328154092045, 0x35e9a9b06a03300ca045, 0x18a045, 0x5580ec05e02c015c0a4046, 0x1ac80788344098048, 0x6904190048, 0x6a68190048, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x3081640aa049, 0x3881a40ca049, 0x4001d80e106e036019a0c405002300c004c, 0x2000ec070836019a0c405002740c004c, 0xd646a6c2000ec07283841b00d505682800c004c, 0x2d807c03801b40c804c, 0x11683b01c80d006683201600ad050022010e04c, 0x11083b01a00ce066831011804c, 0x1ac8d4d87301e20dc068031015a04c, 0x3591a9b11083b01c80d0065032015a04c, 0xd646a6c19804c, 0x3081740aa04d, 0xd646a6c19c04e, 0x3881bc0ce04f, 0x5c01e007103701b00d0050, 0x1a2051, 0x5480a8053, 0x1af406b03500ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x1b2059, 0x8b42000ff07083601a00a004e0248114060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0x4001f20f407403841b80d806802e0140060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0xd9c6c2c1c8064, 0xce065, 0x1b40d2065, 0x1b0b07301f80f8065, 0x1ca065, 0x36cdb3707503980d4066, 0xcf486b817c0aa04701c40de067, 0x1ce067, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x4ba22308003c41d00d00500238110070, 0x10007e83c41d00d506682d415a070, 0x12c07c02000f10738334160070, 0x7c02000f107603a01a0070, 0x542070, 0xa801e2071, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0x6bd40fc07c, 0x6a68144086, 0x34c0e605b02a014e086, 0x264112087, 0x970112087, 0xf883401600ad04f026411c087, 0x27c11e087, 0x2bc11e087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x2000f907703a01ce0d806b82e014c087, 0x7382bc14e087, 0x73833c18e087, 0x6a6b376087, 0x8701a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x353408b, 0x24807282b414a08d, 0x33415a08d, 0x8741fe0e105b827c12c08e, 0x33c15e08f, 0x3534093, 0x11083d01c80d806b0354190094, 0x6c835418a095, 0x492098, 0x12c07801fe0f9078838413e099, 0xfc04001f20e806a82e016a099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x7083741aa09d, 0x6a6b3760a2, 0x8841e80ec07403941880a4, 0x11083e41d80e8072835419a0a4, 0x7282d415a0a5, 0x150039416a0a5, 0x10e83e41e20e7067831816e0a6, 0x5f82dc15e0a7, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7883bc19e0af, 0x7883bc1ce0af, 0xf804001e20ee07603a01a00b0, 0x6c816c0b3, 0xfc04001f20e806c03541700b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7c83dc1ae0b7, 0x7c83dc1ce0b7, 0x7f83e41ee0b7, 0x7e02000f907b03a01aa0b8, 0x7e02000f907a03a01ae0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x8841e80dc06c03581aa0c4, 0x1c406a03301900c5, 0x72819c0cb, 0x3c41a20cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7c83d41ca0d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x3fc1de0df, 0x1ce0e5, 0x7f83e41ee0e7, 0x36cdb0b07c83c41d40e9, 0x5420f0, 0x6d9b6160f3, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x41a153, 0x37ae157, 0x42a15f, 0x41816d, 0x42816d, 0x37ae171, 0x444199, 0x450199, 0x45a199, 0x4521a7, 0x4421ad, 0x4521af, 0x4421b3, 0x4421b5, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4421cb, 0x4421cd, 0x4381e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4381f9, 0x4401f9, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x9944b8258, 0xa804b8258, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x9402a00d006701b80a4032008, 0x29006802c012408c044, 0x1a9c0640288090004, 0x1a9c064028810c048, 0x198c11086d01d80bc05c02d41600ad052028810c034, 0xd85e6ec1f20f003280ec05a004, 0xd8581840ae04901d80a4010005, 0x3617ac70fc04001f20e805c01580a803b, 0xdc983e41e20e807083601a00b805681c00c003b, 0xd8583e415203b, 0x37afa9a12c04001f20f607403601700b704380ec052005, 0x1b0bd4d03e41e20e705c0124076005, 0x36160f9078839c1b20b802480ec052005, 0x1b0bd4d83e41ec0f107383641aa0b8038012408803b, 0x3617a9bcdd03e41e20e706c82e01280870380154076005]
def ts : List Step := [⟨0x1b0b07c83c41ce0d905c0124076005,65,0x8c010e010407980e9016400dc01d00930128052006f800a022803940c80141022e050806e819102f4017c039005b00e6063c02400070016048c041801402f003d801380e000c0018804d007f016a03e807c00a7014c05340a880b7024406300580149015e060805b003f016601180200022014203b80be818e⟩, ⟨0x1b0b15003e41e20e706a82e010e06102480ec032005,47,0x4140950106022402280b8008c025c04b4020809301d205e8012805b001a0168007806000c4026803f80f8014e02980a68151015a02c00a480af016c051c0c900c800280120003800b010605e0091018c016e060805080ee⟩, ⟨0xd8583e41e20e705c01c00c205402480ec052005,33,0x16c02e203d00c500d4031200600bf80fa014e02980a680b7016005240578182016c00fc059804600800284077017d031c020c092012302f003d8091018c⟩, ⟨0x6c2c1f20f107383541700700308124076005,23,0x2c80a20135026c05cc02700510326017c0390073032803780300062031802c00a480af030402d80c900f6⟩, ⟨0x36160f9078839c1700700308124076005,49,0x5d009801440b7005f021c03d009d807200e6021401980ca001203740ca8048000e04900058123010600500bc00f600c0018805180b602fe03e805380a602a2054805b818202440630058003f0166011802000a101dc05f40c70192⟩, ⟨0x1b0b07c83c41ce0b80308124076005,14,0xbb00530106016800e802701ee06580a68151016e060805080ee⟩, ⟨0xdc9eb1c4b010007c83a01c20d806802e00e20650300124076005,23,0x38805900dd01c602f806f80830070007406480cb01f4029c053014d02a202dc01f80b3008c010001100ac⟩, ⟨0xd8583e41e20e705c0124076005,21,0x12302f0062c07b0198015c03980cb819202fa063805080ee030204880c600b0029202bc0c100b6⟩, ⟨0xdc983e41e20e807083401700a8038019c0c806002480ec052005,37,0xc300c2036806d815502a60084063815702ac061000d00cf028a05080700024031601b403701230106005800f817801ec018807d00a7014c05300a6815102a802dc091007a⟩, ⟨0x361610007c83b01b00d405681800a804c02280ec06c005,28,0x21e05a005901040200027804b817c027a0178084017d0198033408700dc01ba0078030006201f4029c05301820158039805b00c2⟩, ⟨0x1b0b12e83e41e20b80300124076005,60,0x1c20468088810c016405cc07200ce01c402800a1819b007600d403680e0005e00c0094001a00ca00440918083013401fc0bf80fa029805340a880b7016000fc0598046008003e403d0075024402b0064819a015c0604073007001d8060005180ea0332029c0530149015e02d80c60182⟩, ⟨0x6c2c1f20f107603941b00d505c02c00c003b,20,0x28c027c095816902da02c80b9817201c402800a180b0029202bc0c100ae030202b007300b6⟩, ⟨0x37ae25808003e41d00d806a02e00ac05401d80d8052005,12,0x260063404b817c02fa036c06e00dd016c03e805380a6⟩, ⟨0xd8583e41e20b80300124076005,57,0xa20100006408a8169023404a007780b202e603900ce80e20140050c0cf011900b2060c008011400a605d80ce00c901ee066805600ae01cc06040a6014d02a202dc09100b0029200fc0598046008003e403d00ec015e06080c000b6014601f003800ea0332029c053018c⟩, ⟨0x6c2c1e20ed07282a00ce06102480ec052005,25,0x5a0068014c06a01760104048c00c801f027c04a0077817f01f4029c053014d02a202dc0c1003f01660118020007a⟩, ⟨0x1bd7054019c0b005002480a4010005,10,0x17801300da00e401e014c02a201e803a8122⟩, ⟨0x1b93d4d88841e20ef07603541a00c4056823009803b,11,0x2c80a0013c01a2034806a017f01f4029c0530167⟩, ⟨0x1b0bd4d08b41b00d505c00ec052018,13,0xfd0094014803c00fb023603e005380a602a002dc0c1015b⟩, ⟨0x36160f907883b01ca0d806a83101700b002600ec052018,27,0x688095813b01a8068c086811c02da05cc0b90170026c050c0bf80fa014e02980580149015e060805b012302ea014c091018c⟩, ⟨0x1b0b07c83c41d80e506c03101700b002b015009803b01b00a4030005,10,0xcf01a4016e04880c600b0029202bc0c100b6⟩, ⟨0x6c2c1f20f105c0124076005,43,0x3800d280c2006c0090036802f00600044041817500a601680d081a0004c01e4064019f00f801d403d007001d803a807c8199014c029c05180b6030002bc0a60151016e0608091018c007e02cc0230040⟩, ⟨0x36160f90788124076005,23,0x48050803100f601dc038817a004002640d3003f008c010005180b6016603e005380a6029802dc0c1018c⟩, ⟨0x96025806903280ec052005,6,0x418178003203d8074807d⟩, ⟨0x6c2c1f20f103280ec05a005,46,0x9001070274034c0b3016a02d603d40620074003000740580149015e02d80c3017e02fe03e8063001c01d603a80378015012a006c0d4014d029802dc0c1012200e205e80bd80f8014e02980c600c5034e02b40bc80b4⟩, ⟨0x36160f90788194076005,62,0x68012702c60350093000501700248023805d00b00290007011400a603d807f017702ec05e004181a9006206a000900eb00c0018804d009b02f202d00a6014f02a00488058018602fc05fc07d00c600c600f80320040008c049000e007102f403e005380a6031805ec06281a7015a053405b8182⟩, ⟨0x1bd712e09601f20f1074039419006702400ec052005,33,0x139010204700b2815d02c202ec0930125023c04bc04e009200b0003808a0053010c05dc0bb01780134026c0bc80b4029e05400580128003805ec062814d⟩, ⟨0x1bd7cdd09602000f907603a01ca0cd06402e016e06702400ec0720290120064018005,29,0x80184037408e011d02c20478097809d0156024804e005500b0026804d80fa014e02980bc80b402a005f4063017a003805ec062814d⟩, ⟨0xdebe6e81f20f107403941900b8054021c0e206702400ec052005,60,0x5004a408c012b00a005b80ad01090216042808180fd00ba012c0d6010101120438036006f012a0350017803000ca01f8052006000c4026803f8179016805f80bf80fa014e02980580004018c00f80320040008c01d40920147025000700bd80c5029a002c0088017010606ac091014c⟩, ⟨0x685025c08f043819c076029,8,0xd801100448101008a026c03f80b4⟩, ⟨0xdebebd04ba10007883b01d00d406803201700ad050026411c08703800a4030005,14,0x60048021c013c081010b02b203fc0b700f201ea049004180fd⟩, ⟨0x36160f907880ec030005,73,0x43011a01b0045802e0128010806a80d60046001807280c4027e04ec05700d9035e0374026805d0096014c0300062013601fc0c08152016005f4063003e00800118094001c029a002c00880830356048807b01ad00ee039c05a806300c8052405780b6035c02840d5007102f406300bd80c5030c069c0bf017f01f403e005380a6015a053805b8182⟩, ⟨0x1b0b07c83c4076005,67,0x44c0968139012005d008e016502c005900b081ac023e04bc092809d01560254049009c00ac015402c01b001ec06b400b80110016020c0d580770250028407381aa0038018c038817a02f603140c301a70134026c05a806402f202d00bf017f01f403e005380a6029805340a800b7015a04880c600b0029202bc0c100b6⟩, ⟨0x1b0b07c83c41d80ad050019c08003b,44,0x30e05800540161024a02f005d00b000f801dc035009300d000bc0a600b7030401d409100320052000001f80b3008c0100054807b00e40614056817e02fe03e807c00a7014c028c05b018c02f402a800181b1⟩, ⟨0x6c2c1f20f1056819c08803b,35,0x62c07000e6019203640c20036006a054405b8149015e060801f807b014600b40000040016601180c280ad02fc05fc07d00f8014e029803b8072000606c40c600b6⟩, ⟨0xd8583e41e20ec05682800ce03b,58,0x72803d0232038009b0170023803080d9804900ae02f40d9015002a202c00a480af005a01dc035012f012601a0017814c016e060803a8122006400a4000003f0166011802000a900f601c80c280ad02fc05fc07d00f8014e029805180b6031805e805500030362039c07400b5⟩, ⟨0x25c12c03a80d006402480ec072004,9,0x10192026007b017602f0011802000b3⟩, ⟨0x1b0b07c83c40ce03b,60,0x1be04d003c817001ca047005600c2036806cc03a0123010606d4097809300d001a8019002f01ce01dc01480e8016a05300a68151016e02c00a480af03040000054803f01660118020017d01f605e80550075024401ec0390003031806140d880ad02fc05fc07d00f8014e029805180b6⟩, ⟨0x35e9a9b08003e41ec0f107703b01d00b80580194092045,11,0x5b00b8812b026604ec06e80d4018002fc0bf817d⟩, ⟨0x36160f907882b407602d,60,0x316038007300c901b2061001b0035036e04c40150096005e00c003a0067029a0544058014901f600fc0bd007c0058028403d8185015a05f80bf80fa01f0029c053014c016e05e405a012a01d806d805781820300028c0158075024402a4039018c016c02a80018000036201000598046⟩, ⟨0x1b0b07c83c415a03b,69,0xbe018203740938116025605d00b6816402c4049805c809300b00150052011400a603d80bb0178010606e004d009b02a00544058014902fa03ec0bd007c0058028403d8185015a05f80bf80fa01f0029c053014c016e05e405a012a01d806d805781820300028c0158075024402a4039018c016c02a80018000036201000598046⟩, ⟨0xd8583e41e203b,16,0xcc019c0400123037202840db0072000606c405b014d016e0608091018c⟩, ⟨0xd8583e40ca03b,20,0x1520620001801d029a02dc0c100f1014e052c05b00a5014c06040418178029406e8091018c⟩, ⟨0x4001f20ec07403941b00d506682e016a0a4,3,0x5c0096811d⟩, ⟨0x33d21f907302e015e0ad054023810c071037819c06802d,15,0x48407e008801da02100af015c02c005bc0b90170012605e8078008e⟩, ⟨0x6e4c4420f907b83d01b00d5066831016e03b,5,0x13c016404e00990130⟩, ⟨0x6e4f42a22107c83dc1ca0d806a83341880b8054029010c06803380ec068029,16,0x9202440c1812c012c06f80b0015f029802dc01f0064008001180978093⟩, ⟨0x6c2c1f208601d80dc052004,82,0x5e005c0174012403b018300c001880b081bf026e06f408800d60056051c058812f0126021c06b808e01b001a40918158013000c8054809401ba00ec0be80fb018400d4016815100d400bc01f0064011e01ac0148000008002cc023014c016e020c0bc014a0244038000100c9030c05f80bf80fa01f002b40bd00aa00fc03c40dd00a7029602d805280a6030201dc05080e7037602d40c60182⟩]
def os : List (Nat × Nat) := [(402,0x1b0b07c83c41ce0d905c0124076005), (403,0x1b0b15003e41e20e706a82e010e06102480ec032005), (404,0xd8583e41e20e705c01c00c205402480ec052005), (405,0x6c2c1f20f107383541700700308124076005), (406,0x36160f9078839c1700700308124076005), (407,0x1b0b07c83c41ce0b80308124076005), (408,0xdc9eb1c4b010007c83a01c20d806802e00e20650300124076005), (409,0xd8583e41e20e705c0124076005), (410,0xdc983e41e20e807083401700a8038019c0c806002480ec052005), (411,0x361610007c83b01b00d405681800a804c02280ec06c005), (412,0x1b0b12e83e41e20b80300124076005), (413,0x6c2c1f20f107603941b00d505c02c00c003b), (414,0x37ae25808003e41d00d806a02e00ac05401d80d8052005), (415,0xd8583e41e20b80300124076005), (416,0x6c2c1e20ed07282a00ce06102480ec052005), (417,0x1bd7054019c0b005002480a4010005), (418,0x1b93d4d88841e20ef07603541a00c4056823009803b), (419,0x1b0bd4d08b41b00d505c00ec052018), (420,0x36160f907883b01ca0d806a83101700b002600ec052018), (421,0x1b0b07c83c41d80e506c03101700b002b015009803b01b00a4030005), (422,0x6c2c1f20f105c0124076005), (423,0x36160f90788124076005), (424,0x96025806903280ec052005), (425,0x6c2c1f20f103280ec05a005), (426,0x36160f90788194076005), (427,0x1bd712e09601f20f1074039419006702400ec052005), (428,0x1bd7cdd09602000f907603a01ca0cd06402e016e06702400ec0720290120064018005), (429,0xdebe6e81f20f107403941900b8054021c0e206702400ec052005), (430,0x685025c08f043819c076029), (431,0xdebebd04ba10007883b01d00d406803201700ad050026411c08703800a4030005), (432,0x36160f907880ec030005), (433,0x1b0b07c83c4076005), (434,0x1b0b07c83c41d80ad050019c08003b), (435,0x6c2c1f20f1056819c08803b), (436,0xd8583e41e20ec05682800ce03b), (437,0x25c12c03a80d006402480ec072004), (438,0x1b0b07c83c40ce03b), (439,0x35e9a9b08003e41ec0f107703b01d00b80580194092045), (440,0x36160f907882b407602d), (441,0x1b0b07c83c415a03b), (442,0xd8583e41e203b), (443,0xd8583e40ca03b), (444,0x4001f20ec07403941b00d506682e016a0a4), (445,0x33d21f907302e015e0ad054023810c071037819c06802d), (446,0x6e4c4420f907b83d01b00d5066831016e03b), (447,0x6e4f42a22107c83dc1ca0d806a83341880b8054029010c06803380ec068029), (448,0x6c2c1f208601d80dc052004)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 402 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x15a0ac45122881438a0c4fe27d13e09e84f027513589784ac255128082438c1bd0de06e436817f0a3850c28013609a04b0256125090846c2120f907983ac1d00e607203741b80d2068032418a0af051027010a08003881a40cc0630308134076029012808001e002 else (if page<2 then 0x49023c11d88d646623291848ad45521dd0d285041d203cff07f53f29f8cfc07c13d41e9cf3278e3c51db4ed074f3a519e8cc263c308983cc1a60a3041740b9857a2bc15acad05662929464a2e50227b13a89d24c8252926c93243820a8f3478a36e1b68cc86322f2 else 0x6aa3511a7acc265ab289942c7b6273135898c4b625312188cc4161fb0ed874c2c615b099848c2160fb079832c186093035802bf95fc2fdd7ccbe45f1af896e4b67583ac15608aca563ab19564a9152ba8b144ea1c50d285d42c9fc4ef273535496f4b1257d2ae92d)) else (if page<5 then (if page<4 then 0x97e4bb65d12b4958c9ba4d326691248063d51b88d4460a2d71698b0447e23110087e43e61d70e987341aa0d3032818c0c201efba7c63e21eecf737b7bd45e9ef10774bb65ceae62728b93dc6ae187063829c12e066e736d5b5adac6d43691b44d926ba35c9ae2d59 else 0xbd55e86f4179ebcdde3ee79737b7a5bc2dd56e7b725b62dab6d3b61db02d6f6a8b4e5a56d27681b3fd9d6ce7670b37d8b6c39607afe57d6bc55dbada5562a65531a97d4629f74f4a4fd1e28cd447a17d05681d3e99becdf26f33739b14d2e68931c98ccc5e615306) else (if page<6 then 0xd1de8e7471a36d1ae8cf465a20d0fe86f435a13d096847421a0fd0768033ff9fecfee7f33d19e4cdbe6c733f99dcce666f333980cbd65db2dd95ecaae5532a792ac8e646b2138f8c73e37f1a58bfc4fe24b11787ec27e10f04381cc03dfaefa97d0be6df2af8f7b1 else 0x39dfceee76f3b39d7ce9e6872e796bc90e3df17b8b9c4ee0d690b483a40))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 3, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6728 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 387) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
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
theorem origin9Pg387 : ∀ k : Fin 1, 7177 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 7231 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (387+k.val)-7177) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 388) : 7177 ≤ seedRef (i) ∧ seedRef (i) < 7231 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-7177) := by
  have h := origin9Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7177 ≤ i) (hi : i < 7231) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9) (i-7177) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 7177+(i-7177)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt9 (i-7177) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg388 : ∀ k : Fin 5, 7231 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 7316 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (388+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 393) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg393 : ∀ k : Fin 2, 7316 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 7360 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (393+k.val)-7316) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 395) : 7316 ≤ seedRef (i) ∧ seedRef (i) < 7360 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-7316) := by
  have h := origin11Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7316 ≤ i) (hi : i < 7360) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-7316) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 7316+(i-7316)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-7316) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg395 : ∀ k : Fin 7, 7360 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 7408 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (395+k.val)-7360) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 402) : 7360 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-7360) := by
  have h := origin12Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7360 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-7360) := by
  simpa only [show 7360+(i-7360)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-7360) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7408, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs388 : i < 388
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs393 : i < 393
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs395 : i < 395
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
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13]
  by_cases h : i<7408
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7408 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7408) hj
    change Sat f (wantedMask (i-7408))
    rw [q]
    exact outGood f good _ hj
