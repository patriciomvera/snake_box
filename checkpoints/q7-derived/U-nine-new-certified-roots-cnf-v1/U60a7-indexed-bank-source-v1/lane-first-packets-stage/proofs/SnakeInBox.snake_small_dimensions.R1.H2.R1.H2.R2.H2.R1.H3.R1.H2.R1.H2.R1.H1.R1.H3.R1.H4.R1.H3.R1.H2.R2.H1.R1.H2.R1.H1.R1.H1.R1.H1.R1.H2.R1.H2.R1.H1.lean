import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0xcdd046013005802a80e0032004, 0x34280ae05100a404e004, 0x6f5c0ca04d0120050010005, 0xe806402a005, 0x2a806402a005, 0x37ae06502680d4032005, 0x2b806402e007, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x8c02600c205701c007c032008, 0x4a015006801c00a4048008, 0x9402a00f206801a80b4052008, 0xa2009, 0x6f5c0bc03e010007c02c00e, 0xd0a679c25c0ae03700f804c00e, 0xa200f, 0x12a015, 0x5580ec05e02c015c0a4016, 0x2b807c032017, 0x4c80e4032017, 0xcdd026010c018, 0xcc7030c130018, 0x492018, 0x19ba08c02600b005502880e003e019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x66e82300980308154070019, 0x25c1240380072019, 0x3c81640ae019, 0xcdd021803c01c, 0xcdd663413801c, 0x3081740aa01d, 0x6a6b47e0ba04f00e804401e, 0xcdd663413c01e, 0x3f80fc05e01f, 0x198e08c030c13007902c015c0a201f, 0x50018007f02080f0070020, 0x50018008002080f8070020, 0xa2021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x5480a404e025, 0x3280b4052025, 0x3380bc052027, 0x5480e4052027, 0xc304c01e40a2028, 0x39210007883a01a00b805482200e0028, 0x66ec150028, 0x4b2028, 0x1a9a09402a00d006702880e005a029, 0x3c80e406a029, 0x3c8104072029, 0x3c81a40ca029, 0x3c81a40ce029, 0x4ba02c, 0x500180079030810406a02d, 0x7682f415a02d, 0xd0a679c15c02e, 0xd20684c4900e006082f4080034, 0x690342624805e82740c0034, 0xd20684c168034, 0x4ca034, 0x3c81d4072035, 0x3535a4005d02d8074036, 0xd20684c16c036, 0x50018007f0308104070037, 0xbc01f40f207403401840b0038, 0x2f007903981a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x8a02000fd060823c080039, 0x172039, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x1fc0ee03f, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x4b80e006082e4152040, 0x7002000c105f02f0170040, 0x6904180040, 0x26412e09201c0040, 0x4081fc0f2041, 0x960182041, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1c40a2049, 0xff078837819e0cd06182b409c04c, 0xa804c825812402b809c04c, 0x1ac8067033009c04c, 0x1900c304c01e40a204c, 0x1c20c304c01e40a204c, 0xd4d84001dc0d006182b40e004c, 0xd8584001dc0cd064830c0e004c, 0x3e01cc07e83c41d00cd06503100e004c, 0x3c419a0c906182b415204c, 0x7301d80d0066830c15a04c, 0x3980f1066830c15a04c, 0xa803820f1066832418604c, 0xa8039e0f1066832418604c, 0xd20833018604c, 0x7301fa0f1070833418604c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x35e9a9b070837c0ac04e, 0x4001dc0e106f03701a00cf06182800c004e, 0x8003c41d00cf06182bc0e004e, 0x10e83f41c20cf061827011c04e, 0xe703781a00cf065031811c04e, 0xa804c8258124033015c04e, 0x39c0f1067830c15e04e, 0x7382020ff068033c18604e, 0xe703b81bc0d0067832818c04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x1840a204f, 0x1c40a204f, 0x97019e04f, 0x36160c304c01e40aa051, 0x1fe0c304c01e40ae051, 0x1c40c2051, 0x1ac806603200c2051, 0x10107f830c0f2051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0x3a81740aa053, 0x35e80e106c83240ac054, 0x35e9ac706c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3c81d40ca055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3f81840be057, 0x3f81e40ee057, 0xd916c2c2c00e004001780b8058, 0x5e010007903b01d00d0058, 0x1b2059, 0x1ba05d, 0x1be05f, 0x10007083701b00c906182e8110060, 0x4001f20f407403841b80d806802e0140060, 0xf004001c20de06e0340140060, 0x25c12403e4172060, 0xd916c2c1c0060, 0x4081fc0f2061, 0x8083841b2061, 0xd85830c0cc064, 0x3f81e40ee067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x1de06f, 0x7e83c41c20c906182b4152070, 0x4001e20ec064830c152070, 0x1b0b0748324152070, 0x6d9c162070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703a01a0070, 0x6d9c1e0070, 0x542070, 0x1b6707e03c80f8072, 0x1ea075, 0x3727b0b07883a4152078, 0x1b6708083c8182078, 0x6d9c1f0078, 0x202081, 0x11083d01b80d806a8288114086, 0x92045a0d806803241700b00510280132086, 0x186087, 0x8c41a00b00500238118088, 0x3900e80680324186088, 0x7201d00d00648318188088, 0x11103a01c80d0066032418c088, 0x324132089, 0x324152089, 0x970192089, 0x8741b40ba04f027012408a, 0x8841b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x88c1b80bc050027412808c, 0x8c41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x33c13e08f, 0x186093, 0x19406a02d0130095, 0x5a8274132095, 0x492098, 0xcdd6634142099, 0x6082e4152099, 0x3900d80680324186099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7c8364192099, 0xcdd663413c09c, 0x7e82f415a09d, 0x7e83841ba09d, 0x70837c19e09f, 0x7e83e41c20de06a83401860a0, 0x3841820a1, 0xcdd66341820a1, 0xcdd66341c20a1, 0x1860a3, 0x5a82b41520a5, 0x4b20a8, 0x3c41620a9, 0x7c83041720a9, 0x3900f106c032418c0a9, 0x6a815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x7883bc19e0af, 0x7c83dc1720b7, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x11404041f20f207883a81b40ba, 0x36ce0bb, 0x8c02000fd07a03b01b80bc, 0x3f41ba0bd, 0x3f41da0bd, 0x3fc1de0bf, 0x8083f41e20c1, 0x18a0c3, 0x18e0c3, 0x3900f907883601920c3, 0x54025c0e403c41920c3, 0x1960c3, 0x3a80fd07c83841aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7c83a41b20c9, 0x7c83c41d20c9, 0x7e83841ba0cd, 0xdb38a803e010007e83c41d00cd, 0x7e83c41da0cd, 0x70837c1ae0cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7083741b20d5, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7e02000f907b03d01d00d8, 0x3f41da0dd, 0xa803e010007883b81d00e1, 0x1b6708083c81e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x8083f41f20f1, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae141, 0x37ae157, 0x37ae161, 0x37ae179, 0x462195, 0x43a1ab, 0x4621ad, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x45a1cf, 0x4501d5, 0x4461e1, 0x4501e1, 0x4601e1, 0x4381f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4501f9, 0xa844b8248, 0xa804b8258, 0x337598f, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0x3725b67, 0xdb, 0xd4d030008003a, 0x1b0b064830c0e2051, 0x1b0b1500960186079028810407a029, 0xd8583f818607e, 0x6c2c2020d8064830c0f2051, 0xd85ea6c1b00c906181e40a204c, 0x1b0bd4d83701b00c906182800f2051, 0xd85ea6f3740d8064830c0f2051]
def ts : List Step := [⟨0xd85ea6c1b00c906181e40a2040,41,0xc900e802fc094012901a00200046011001ae054006d0055028a050c0158151013801ec037806e029e051806080ca01ba00b005100a3028e040407700870232021407e811501f803ec07d0149⟩, ⟨0x1b0b06181e40d2029,3,0x27c01c0039⟩, ⟨0xd85ea681860a8034014407002d,20,0x13e00b801a800b02380458006802a016c050c0a2804d01dc013808a80fc01f603e806e802c⟩, ⟨0xd8583741b00c906181e40a2040,42,0x5a8126002a005c028801c009605500a9803a027e00a806f80a6022403c005b0087015a02a0056014b0232021407e814e01b600ac0a18145009a03b806e802c01fc05280a9004e022a03f007d80fa⟩, ⟨0xd8583601920c305401e40a2040,40,0x16a049800a801700a2007002580e602a8039001d0153027e00a806f80b6010e02b4054014b0232021407e814e01b600ac0a18145009a03b806e802c01fc05280a9004e022a03f007d80fa⟩, ⟨0x6c2c1b00c906181e40a2040,39,0x1bc04c006100a6033c02880e4024e03c4074012c014c038805e015602aa036c0158143028a0528026815201ba03d407f002c009c03b8056014b0232021407e811501f803ec07d014e⟩, ⟨0xd8584001b80d8064830c110060,9,0x980138028805180ee022a03f007d80fa⟩, ⟨0x6c2c1b00c906182a40f2051,45,0x9f011c02800240049011a0230036806f02b000dc0a98034027e039005a0117022404280740129014c038805e00b60182037407a81010242045805680ac0296046407e811501f803ec07d014e00ae055c0a68085⟩, ⟨0xd85ea681860a803c814408202d,16,0x2a800dc0a9802a0286051402680b601ba00b002700ee022a03f007d80fa⟩, ⟨0x36160d8064830c0f2051,21,0x27029800dc019815102b400e802c013f01be05640ab811e022c03ec07d0029015a052c0a68085⟩, ⟨0x1b0b06c0324186051,48,0x8a010c0a5006a00d8038403780df02b003a8025813f017a044407600e4022e044807400a9021204f409d012b0254046008380f60164056c0a68119010a03f40a38101023c045802700ee010e02b4056014b022a03f007d80fa⟩, ⟨0x66e82300d606a030c13006102c0144070019,13,0x400400000005000701160024004001d016c04040068029⟩, ⟨0x1b67d4d03e41d00d0064830c15a0a903800e405a019,31,0x4640758054029400f007400440036006801900a901da04e8093812b025404b005c80bc01e803d407e00fd02840400056004d01dc01380258149⟩, ⟨0x3617a9a064830c0f0051,63,0x17c034007300a0017801f00db01620110020814a0034006400d802a01be0578072003a003c05740158143028a00580268141016c037407e80fe01fe00b00a10100028e040408d8116009c03b804380ad0158052c04a81060206041006680d400fa01bc04e01050164045407e00fb01f4057005100a3⟩, ⟨0x1b6707c83a01a00cd06182b40e004c,12,0x15404f00768130025e019807380fc01fa03b80560149⟩, ⟨0x1b0b064830c0f0051,36,0x232043408480ab01da04e8095812a01ee03900b0007b00d8057c037807d0138041808280b201fa02880518147020203b804380ad0158052c08a80fc01f603e80ae0149⟩, ⟨0x6d9f5361f00e707301d00d006181c009c04c,13,0xab00f0043408c806400f601b007a00f801fa051c08080ac⟩, ⟨0x25c07001e4072029,6,0x2b0017008200dc00e0036⟩, ⟨0xd6383fc1b20c906181e40a8051,5,0x8101a202280460101⟩, ⟨0xd8589701f80ef064830c0c2051,28,0x11e0118057004702c6034c040016400f8043408c80fd02420458056011501f803ec07d009502b8054c01a013f015a052c0b0807d⟩, ⟨0xd7a6b1c4b817806c832413208003f81e40d0029,7,0x248024809002c603480698095⟩, ⟨0x6c2c4b8100064830c0c2051,37,0x490124058c04500610100059804e806d029a042408d0165015604040908116010e02540ae013a025403dc056011501f803ec07d01530068058405380df027e02b40a5806f⟩, ⟨0x361625c064830c0c2051,44,0x50052802780f30092053408c816301080278059816702c401bc03e80fd023c048408b004e0052021c04a815c025c04a40990128027404a807b80ac022a03f007d80fa02a600d00b080a701be04fc056814b⟩, ⟨0x1b0b12e0324186051,55,0x360011809a004c04480a0811900f80518040806e011802240308080014c040806980c0022802700b4013601be04a8096013f01ee030406500fd020203fc01600a2014605100a101000236045802700ee010e02b4056014b022a03f007d80fa012a05700b08149⟩, ⟨0x36160fd0708324186051,25,0x1c002c05500a081460118054c0400031014a0408069810101fe02b00a5811501f803ec07d015c02c200e80720169⟩, ⟨0x6c2f5340fe064830c130051,37,0x8a00da0248032804902a800700a98016010000c40808121022c02b00a5809502b800e8072016900de027404e016a023203f408a80fc01f603e805100a302c205340a080ff⟩, ⟨0xd85ea681fa0dc06803241860ad0548274132079038018409802d,34,0x2000cc0076052806100f30174029803280a701ea0508080011e022c03a005600bb019c00ac0a18145009a03b8027011501f803ec07d00dd005803f806300d6⟩, ⟨0x6c2f58fa9a07f0324186051,68,0x18603bc06600af0080025000600f302a60528015015a02d8035806300210044025804980910124023004800b602020508080011c0240048408b000d010e025401d00e801c805a4056014b00de027404e016a023203f405100a302c2053406880ce0056050c0a2804d01dc013808a80fc01f603e806e802c01fc03480b5815c⟩, ⟨0x3617a9a07f0324186051,47,0x1280aa00f3016e054c0a5012f026200a80ad00c800ce0194036816d019c02ec0b5802b0286051402680b601ba03f8016004e01dc021c05400ac0296058401d00e402d201bc04e016a023203f408a80fc01f603e805100a3⟩, ⟨0xd85eb1c5402580e403801b20d0064830c15c09903f81e409c04c,31,0x5c00a005e0024010404400420126025002480910124028404800b80118034805d80d10202047c0900121022c03ec07d0095013a027005100a3⟩, ⟨0x1b0b07f0324186051,45,0x410018054c02f0031019a05bc094812e01be01dc033806500d201ec036014602dc01bc03e809c02d4053408c80fd0144028c0a38101023804580068087015a02b00a5811501f803ec07d015c02c200e80720169⟩, ⟨0x1b0bd4d8324186051,27,0x434031007b00de01f404e00d3010005900a300a20146051c08080870158052c08a80fc01f603e80ae00e402d202100b80161⟩, ⟨0x6c2c19e0c906182a0132051,57,0x13300ee049403b0051002e039400e004b008001040aa000c02a60528015015a01be02d80a101000238045800680ad007403900b480ce0056050c0a2804d02e203b802700dd005803f803e8063021a02b008a80fc01f603e80a5806f0138034c0ae00a2014602100b80161⟩, ⟨0x36160cf064830c132051,25,0x13a017402ac053817200c6043407a80870158052c08a80fc01f603e8042017002c202ec037809c01a6057005100a3⟩, ⟨0x1b0b064830c132051,47,0x12c0aa005202a60528079002a02b4018c032806800be05cc037807d0138033806980b601fc02880518147020202b4056014b02b800e80720169010805c00b0802b02860514026817101dc013808a80fc01f603e806e802c⟩, ⟨0xd858324186051,32,0xda0194037815401380070044816402a600580408080006205d00a0817102e0039001d016902c20570056014b020203fc05100a3022a03f007d80fa⟩, ⟨0x1b0b07f83c41980c305482600a204c,31,0x4c809c807902260430086805f015a016c02e0059016001b003000f501f0052004381140138020c0ba814702020288051811501f803ec07d00fd⟩, ⟨0xd8583fc1e20cc06182a4130051,46,0x40008c0160043805580720278037009a002b00f4050c086010d028a01ec026005900dc01c002d0176010a037407a80f801fc00b00a4004e01dc021c04301140138020c0ba814702020288051811501f803ec07d00fd⟩, ⟨0x35379ba08c03841be0c304c01e40a204e,12,0x48009800f80d800e203f803d81470202050000a80b6⟩, ⟨0x1b0b07883301860a904c01e40a204d,73,0xc3007e00440030003013e0008017802d001e009401200d50192031403a8133007a04e009b80e901480268039017802200230040003101ea03e00a101000236047408b0010001a021c06680860228046407e814d02ee01ec0370059002a02d806e002b02860514026005a009c03b808a80fc01f603e806e802c0138020c0ba81470202028805180fe⟩, ⟨0x1bd7d0a04001fa0f907883a01c20de06e033c1860a904c01fc0e006e03001540a204e,39,0x6004a8030013200d0007809b027e00940720024022e03a006480a900ea04ec0998137013403d407c011b023a004004380cd015a005405b00dc0056050c06e802c01fc00f40398100⟩, ⟨0xdb3e6e82000fd07403841ba0d0067830c0e004e,8,0xe8032409c80d50154035c08900fe⟩, ⟨0x1bd7d63e8502000fd07c83c41d00e106f037019e0c305482600fe07003701800a204e,11,0x2300bd00d90202021c06e002b0286037401600fe⟩, ⟨0x6f5f5379ba070837c18607f028813805e019,13,0xe0026009401200d800e2025c07f0010005201ec0a38101⟩, ⟨0xd8583c41980c305482600a204d,48,0x14805f0039017d02f600f403980b0016405e406e00150056050c0a2807b00980164037007000b402d806e810001fc00b008b0148009c03b80438086022802700418175028e040405100a3023203f408a80fc01f603e80a68177⟩, ⟨0xdebeb1f42810007e83e41e20e807083781b80cf06182a413007f03801800a204e,10,0x52017c00e4021c06e002b0286037401600fe⟩, ⟨0x6c2c1e20cc06182a4130051,57,0xe00260094011809001b0042c04b817f007a05ec039802b00be050c02d805c002c051402c8141016002c8035006c00c005f80a6811902ee045004e0083010c037407e80ff005802880518147020205100a10100022c052002700ee022a03f007d80fa002000a40438175⟩, ⟨0x1b6707c83c41d00e106f833c19a0c3054826009c04c,38,0x6580de0186031006b00e4027c042407c80c701c601dc09e01350180049009100be024604c8098012f026204b4084006b0214046406c010c0182032807700cd01c0045007e8149⟩, ⟨0x8003f41e20e807083781b80cd06182e80a204c,15,0x208054809a027804dc0600130025e04c4035810a018203280438149⟩, ⟨0x24808003fc1e20e807083781a00cf066830c09c04c,10,0x89813c027c04d0072007900ba043407a80f8⟩, ⟨0x1b6707c83c41d00e106783341860a904c014409c04c,10,0xc101080232060c0c080ee010e033408a00fd⟩, ⟨0xdb383e41e20e8070833c19a0c305482600a204c,6,0xb000e400fc01fc0c20087⟩, ⟨0x4001fa0f107403841bc0cd06182e80a204c,2,0xc10108⟩, ⟨0x6bd358f9ba08c03e41c20d904c0144070019,8,0x200140460008021e02540068029⟩]
def os : List (Nat × Nat) := [(338,0xd85ea6c1b00c906181e40a2040), (339,0x1b0b06181e40d2029), (340,0xd85ea681860a8034014407002d), (341,0xd8583741b00c906181e40a2040), (342,0xd8583601920c305401e40a2040), (343,0x6c2c1b00c906181e40a2040), (344,0xd8584001b80d8064830c110060), (345,0x6c2c1b00c906182a40f2051), (346,0xd85ea681860a803c814408202d), (347,0x36160d8064830c0f2051), (348,0x1b0b06c0324186051), (349,0x66e82300d606a030c13006102c0144070019), (350,0x1b67d4d03e41d00d0064830c15a0a903800e405a019), (351,0x3617a9a064830c0f0051), (352,0x1b6707c83a01a00cd06182b40e004c), (353,0x1b0b064830c0f0051), (354,0x6d9f5361f00e707301d00d006181c009c04c), (355,0x25c07001e4072029), (356,0xd6383fc1b20c906181e40a8051), (357,0xd8589701f80ef064830c0c2051), (358,0xd7a6b1c4b817806c832413208003f81e40d0029), (359,0x6c2c4b8100064830c0c2051), (360,0x361625c064830c0c2051), (361,0x1b0b12e0324186051), (362,0x36160fd0708324186051), (363,0x6c2f5340fe064830c130051), (364,0xd85ea681fa0dc06803241860ad0548274132079038018409802d), (365,0x6c2f58fa9a07f0324186051), (366,0x3617a9a07f0324186051), (367,0xd85eb1c5402580e403801b20d0064830c15c09903f81e409c04c), (368,0x1b0b07f0324186051), (369,0x1b0bd4d8324186051), (370,0x6c2c19e0c906182a0132051), (371,0x36160cf064830c132051), (372,0x1b0b064830c132051), (373,0xd858324186051), (374,0x1b0b07f83c41980c305482600a204c), (375,0xd8583fc1e20cc06182a4130051), (376,0x35379ba08c03841be0c304c01e40a204e), (377,0x1b0b07883301860a904c01e40a204d), (378,0x1bd7d0a04001fa0f907883a01c20de06e033c1860a904c01fc0e006e03001540a204e), (379,0xdb3e6e82000fd07403841ba0d0067830c0e004e), (380,0x1bd7d63e8502000fd07c83c41d00e106f037019e0c305482600fe07003701800a204e), (381,0x6f5f5379ba070837c18607f028813805e019), (382,0xd8583c41980c305482600a204d), (383,0xdebeb1f42810007e83e41e20e807083781b80cf06182a413007f03801800a204e), (384,0x6c2c1e20cc06182a4130051), (385,0x1b6707c83c41d00e106f833c19a0c3054826009c04c), (386,0x8003f41e20e807083781b80cd06182e80a204c), (387,0x24808003fc1e20e807083781a00cf066830c09c04c), (388,0x1b6707c83c41d00e106783341860a904c014409c04c), (389,0xdb383e41e20e8070833c19a0c305482600a204c), (390,0x4001fa0f107403841bc0cd06182e80a204c), (391,0x6bd358f9ba08c03e41c20d904c0144070019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 338 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x44f22650647f33dd1eaceac7543929c48df46f43779b00d7867533798dcc686082fc178cbac59e2cd95f8ade5602a9951ca4250e27713509924b025692ac95248c24391f486e3ed1f40f907a236218f8c5051c24812088d44622280e8031c11408702580ac044013 else (if page<2 then 0x6082fcd7e2bed5f5afa57d0be75f32f957b0bd55dc2eb975ab8e5c6ae2570eb855beaded6f4b795b6adb16d6b3d59e2ced658b2b5942c9964aaf15772bb55d8a9254029894c2a5c52ca94d4a4a4d513a8113189684ada51526e936499a4c921090447f237d1a88d1 else 0x7b8bdc1ed8f607adbd1de86f41789bbe1d2ae86738b979ca8e50722b8c5c38e1b708b841c1edf96f33795bc6dc76d5b655b20d7c69fb47da1acff67a33b99bccc8653b281928c8364031f58f0c70635b1a58c6c5d62bb1558a8c4b621b109882c3c61630a183cc1d)) else (if page<4 then 0x93c49de4ed27593a49ce4e126b93549a64c926392ec93248524191fc8d644320e8fe47ea38b1b88d9c6ba3511a58ce462a3071748b844ce22b0fd87943c61cd0dd86242e214909c84dc26a133096840c1de0db0038013f8df86fa27cc3e59f1cf8b7c4be19f00f77 else (if page<5 then 0xab1d57aaa9543aa15506a7f52ca9554a6a19501a8053f69f94fba7d53e29ef4f0a7753b69d94eba6f53769b94b0a52d21a8f544ca19cfe27973b79d24e467113849bfcd6a6b33539a94d2e65131898b4c525f92f997bcbc25df2eb96c4b4a5a32d09674b364f5279 else 0x2e13708b83dc1ae09703b80db56d73592ac5d626b0f586ac2d612b03580))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 9, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 329) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg329 : ∀ k : Fin 1, 5775 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 5825 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (329+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 330) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg330 : ∀ k : Fin 8, 5825 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5898 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (330+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 338) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5898, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs329 : i < 329
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs330 : i < 330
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<5898
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5898 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5898) hj
    change Sat f (wantedMask (i-5898))
    rw [q]
    exact outGood f good _ hj
