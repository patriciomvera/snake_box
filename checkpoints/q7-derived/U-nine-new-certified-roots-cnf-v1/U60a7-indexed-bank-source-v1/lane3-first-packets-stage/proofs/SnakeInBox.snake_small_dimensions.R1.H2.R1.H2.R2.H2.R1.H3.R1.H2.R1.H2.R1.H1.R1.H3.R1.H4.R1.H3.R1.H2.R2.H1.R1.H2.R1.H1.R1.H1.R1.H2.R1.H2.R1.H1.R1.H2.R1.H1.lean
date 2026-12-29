import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xc3009002800c004, 0x66e800c004, 0x6a6800c004, 0xe806402a005, 0x6f5c49004d02480d403a005, 0x4a015006701c00b4052005, 0x290068026812408c005, 0xdeb821808c02600b0038010007, 0xa4012007, 0x13c01e007, 0x3380a404e007, 0x3380dc04e007, 0x27812408e007, 0x33813c08e007, 0x6f5c0a00300100038018008, 0x8c026007002000c8058028008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0xcdd89202500a803c8194070008, 0x5200d00500248118088008, 0x198e0248048014009, 0x66e8032009, 0x618260092009, 0x112009, 0x3a00b, 0x67a014400b, 0x353400b, 0x6f5c0b803c010007402800c, 0xa603300d805c028013408800c, 0x13403a00d, 0x13405a00d, 0x6f5c0bc03e010007c02c00e, 0xa703380dc050027812808c00e, 0x13c03e00f, 0x33780980430104042012, 0x19bc04e0260030013, 0x3a013, 0x3374013, 0x3534013, 0x12a015, 0x4d80ec03e01c00dc064016, 0x12e017, 0xcdd026010c018, 0xcc036014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258128018, 0xcc7030c130018, 0x492018, 0x3c8164072019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x8903c819c0b2019, 0x35e80d606a01e40b2019, 0x5e010007903b01d00d0019, 0xcdd021803c01c, 0xcdd663413801c, 0xcde663c13801c, 0x3e01d, 0x3e80f405a01d, 0x24803e818007a01d, 0x6a6b47e0ba04f00e804401e, 0xcde663c13c01e, 0x10404201f, 0x3f80fc06e01f, 0x50018008002080f0070020, 0xcdd0218082021, 0x33d00a80510218050022, 0x1a40d0986d01e80b2056828813009404301e4072022, 0xcf466ec144022, 0x186023, 0x3a80d4066025, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x3380dc05e027, 0x66ec150028, 0x4b2028, 0xc405a029, 0xdeb81e40dc06702b811805e029, 0xbc02000f207603a01a006a029, 0x3c80e406e029, 0x3c8104072029, 0xbc02000f207603a01a0082029, 0xd0a679c15802c, 0x4ba02c, 0x97006202d, 0x5c010007103701a009a02d, 0x3e81b409a02d, 0xd0a679c15c02e, 0x690342624805e82740c0034, 0xda03d01780b50590290128034, 0xda03d01780b805a82c8128034, 0xd20684c168034, 0x6854168034, 0x3c80e406e035, 0x3c8104072035, 0x3e81e40ea035, 0x3535a4005d02d8074036, 0xd20684c16c036, 0x685416c036, 0x3c8104072037, 0x3f81e40ee037, 0x5e010007903b01d00d0038, 0x3c81d40b2039, 0x3c81dc0b2039, 0x25c12401e40c0039, 0x172039, 0x68fc1900c005d012008003a, 0x34821c008002e81700b5056828008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x26412e09200c0040, 0x7002000c105e02e0140040, 0x6904180040, 0x328134092045, 0x368134096045, 0x33813c092047, 0x33815c09e047, 0x353410007083781a00c606202640c0048, 0x6a68190048, 0x3c81640aa049, 0x3c81640ae049, 0xd20833018604c, 0x6b183980ec06e032818804c, 0xd646a6c19804c, 0x6b1819804c, 0x3e81b40ca04d, 0x3e81c40da04d, 0x6bd01c20df06a01580a804e, 0x10e83f41c20cf061827011c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x3881bc0ce04f, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81640ae055, 0x3c81d40b2055, 0xd7a6b1c1ac056, 0x3c81dc0b2057, 0x1ae057, 0x3c81d40d2059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x8c43c010007e83841b00d70680248114060, 0x25c12402e4132060, 0x8003841b80c906182e8132060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0xd916c2c1c0060, 0xd85830c0cc064, 0xe6065, 0x3e81e40ea065, 0xe6067, 0x3f81e40ee067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x2480f804001e20e806802c00fa06d, 0x1da06d, 0x1de06f, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01a0070, 0x1b6707e03c80f8072, 0x1ea075, 0x1ee077, 0x1f2079, 0x1fa07d, 0x1fe07f, 0x22107a03601aa0a204a0248114086, 0x22107e83b41c20d806a8288114086, 0x32c0d605b027812e086, 0x21d06f03601ae0d20630278130086, 0x186087, 0x12406601b00b8050026412c088, 0x3900d80680324186088, 0x11a089, 0x11e089, 0x2a4132089, 0x324132089, 0x8841b40ba04f027012408a, 0x88c1b40ba04f027012408a, 0x8c41b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x8841b80bc050027412808c, 0x2b413a08d, 0x8c41bc0be050027c12c08e, 0x7381dc0de068033c18608e, 0x27c12e08f, 0x33c13e08f, 0x186093, 0x7501b80d806a8348188094, 0x19405a0270130095, 0x19406a0270130095, 0x5a8274132095, 0x5c82d4132095, 0x6a82d4132095, 0x19406a02d0138095, 0x2f413a095, 0x37413a095, 0xeb03841b00d7069031813e096, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x5b827c132097, 0x6b827c132097, 0x5c82dc132097, 0x6b82dc132097, 0x37c13e097, 0x492098, 0x5c82d4152099, 0x6082e4152099, 0x7581fe0e106b831816e099, 0x3900d80680324186099, 0xcdd663413c09c, 0x13e09d, 0x38414209d, 0x7e82f415a09d, 0x7083741aa09d, 0x7e83841ba09d, 0x37c17e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x7002000c105f02f01700a0, 0x4001fc0f807083781b80d806b83401860a0, 0xcdd66341c20a1, 0x1860a3, 0x7a01f00e907303901900a8, 0x4b20a8, 0x9601620a9, 0x3900f106c032418c0a9, 0x4ba0ac, 0x7e83c41da0ad, 0x7f83c41de0af, 0x6c816c0b3, 0x3e80f807a83901a80b4, 0x4ca0b4, 0x7e83d41aa0b5, 0x7f83dc1ae0b7, 0x36ce0bb, 0x8842000fd07a03b01b80bc, 0x3f41ba0bd, 0x3f41ea0bd, 0x3fc1de0bf, 0x18a0c3, 0x18e0c3, 0x1c807403601920c3, 0x1960c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7581ec0de06c035c1a40c6, 0x7083741aa0cd, 0x7e83c41da0cd, 0x7f83c41de0cf, 0x3c41c20d1, 0x3e80fc07c03d41c80d4, 0x7e83841ba0d5, 0x7f83841be0d7, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3fc1ee0ef, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x462199, 0x4421b3, 0x4421b5, 0x4401c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x4521cf, 0x4421d5, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4521f1, 0x4421f5, 0x43a1f7, 0x9704b0248, 0x337598f, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xdb, 0xcdd6634042019, 0x8003841aa0d00618274132060, 0xd4d030008003a, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x11607d82000ff07c03b81cc0de06b027c132097, 0x1b0b06181e40d2049, 0x1b0b06181e40e2069, 0x6c2c186051, 0x36160f006182000f2060, 0xd85830c0fc07c, 0x3900f106c0324186099, 0x8841f80f806e03601aa0c3, 0xd858404186079, 0x358c21d07f83c41bc0d8068030c0ac04e, 0x6c2c4ba1f40ea07003280ff07483601aa0c306082a014009803c81a0030008, 0x8741fc0f806f03601ae0c3, 0x6a6c39c0f106f030c13e04e, 0x4b81c806c03401920c3, 0xd85830c0f2061, 0x2000f407083701b00d5068030c174060, 0xd8583c41aa0c303c81a40ca059, 0x70830c142018, 0x6d9c3c010007903841b00d5068028013e060, 0x36cfac708003f81c20d5068030c13e09c03c81800b2039, 0xd85eb1c1aa0c304001e40ca059, 0x1b0bd4d03c41aa0c304e81e40d0059]
def ts : List Step := [⟨0x6c2f58c0dc06a834018609c03c81a00ca059,66,0x610083010a00300010004002600bc03a0014006201e404a005c018a01f407880ae0188052c0a980b101f002f007d80fc0270040c08b010e028e02a800d0026026e040801c012b0252046c093812c02ac03680728045027204ec037013c01e601bc07300460202023c04c009f014005480a6010d01fe03f807e8100⟩, ⟨0x6c2c1aa0c304001e40ca059,50,0x6a8078007801d0038001c003a020004d80e200fe029c0880106021602400ad003801b405640228139027601b809e015802a8026807c00e601f204000808046022e043803780f3021a03fc07f00fd028e053008481480130054804f80a0⟩, ⟨0xd4d07201a00c303c819c0b2019,5,0xb300f200d0018808f⟩, ⟨0x3e014e08003fc1e20d003e81b40a004f026811808a00e,7,0x8008400a3014c01d404080a2⟩, ⟨0x6c2f58da4011088743e01c806f03741aa0c304001e40b201d,63,0x32402e00ad00c002a0038015d00120008009800600ec053400a007b028a01e001e002e005e057003f813c016203e005e00c301f204e00818116023004380a3814c021205200478090020c0440053810b0130054804f80a00200043407f80fe01fa027004c815b003204d80128045027204ec0730046⟩, ⟨0x1ac7cc707581c20c304f81e40b2049,10,0x6880cd011600b803d803101f203f0082008f⟩, ⟨0x6f5f4801d60e707201fe0e106b834018609f03c819c0b201d,38,0x58007001200340008003001e02100ae0015027e00c0060002a00c40304068802901e4043c0668105016203e407e01010270040c09e81040224023c02281390276039802300e2⟩, ⟨0x6f5f48022c0fb07c02000ff07883781ac0d0061827c12e08003e81e40ce05c02c815c08c03c,31,0x1c0050808e013c03a4024804300980128027005801da028c031014401a002c407f0138020602a8046002f005c00cc09b0045027204ec0730046⟩, ⟨0x1b0bd0a08c41fe0f107783601900c304f82580f206702e015c09004601e007403000c,41,0x42003601ac01380d7008600ac059004e016a016005f80ed01ee028c058813a0270040c087006f01e6043407f80fe01fa039408080e20130054804f80a0023a00bc0170136008a04e40730046⟩, ⟨0x6c2f37419806c03201860a905002580b804801e007403000c,22,0x21001b00d6009c06b802b016402d8058813a0270040c087006f01e6043407f80fe01fa00bc0170136⟩, ⟨0x1b0bd2003741aa0c304e02000f2059,79,0x21802b00540286029409a804301ce03a00b1816202c201dc00e815000fc01e006c803c005c00bc019808b02c0057c0af011d026804a80990131025004940978130025604b809600e202ac00e006d00e5026c011409c813b016203e007300f90202011809e810402320438055014c021205200478090020c0440053810b0130054804f80a00200043407f80fe01fa027004c815b⟩, ⟨0x36160de06e835418609c04001e40b2057,59,0x104011005100e600ec0a70039013c01500258017004600b801500fa02a203a8059814a02420494099811b025204c0097012c012e01b40aa807b006602c407c8102022a043803780f3029804240a4008f0220029c085809802a4027c0500100021a03fc07f00fd013802640ad8164⟩, ⟨0x1b0bcdd89201860a804001f40f206702e016409a01d,22,0x8800a00100000002806700e0013402b8054028604d402580e80226043807f00fd0048006001e0152⟩, ⟨0x1b0bd20e6ec3900ff06f035c18609804001f40f206702e016409a01d,55,0x1c004800b0000018c003002901e401d8067010502a004a8094012b025c00f804b802e02aa0058018814500da03a80b30018004800e805880f901f8040808b010e029804240a4009802a4027c050008f00dc03cc037810d01fe03f807e80d5027201140730046⟩, ⟨0x1b0bd20e6ec3900ff06f035c18609c04c02000fa07903381700b204d,21,0xb300da00d0018802e0072059c081006f01e6043407f80fe01fa04240a4009802a4027c050008f⟩, ⟨0x36ce1c908003841b00d5068030c138060,12,0x2ac04b405d80b80248049809180bc01860400079813e⟩, ⟨0x1b67d2087201a00c303c819c0b2019,7,0x2cc0368034006201bc079808f⟩, ⟨0x1b0b06f03741aa0c304e02000f2059,48,0x5405a006880ce025402e0095812c012e022c0b280b10178030c07c80fc0208024008800a70216040004e007c020c04f003700f300de05540b5016402d2023c0a6009902b604240a4010d01fe03f807e809802a4027c050013e⟩, ⟨0xd8583741aa0c304e02000f2059,46,0x1c802e02cc0528075006d00f6022c06d010c01c405ac017816a027801f00370164014e0440083010b012003e408001010208040803780f3013802640ad8169011e04240a40098013e02800a9014c021a03fc07f00fd⟩, ⟨0x22107c03d41b80d806a830c138098,8,0x18a03c4062014b023604a407c00fc⟩, ⟨0x1b670e403841a00c305081e40ce059,9,0x13b027205a8022815501ca03980808046⟩, ⟨0xd85e9041aa0c304e02000f2059,43,0x1980ab8145027801b4037011a021c01bc05400b80178030c088809402da054c079809d029202ac0a5812c012a05b80b4810d01fe03f807e81090290026004f80a0029805480b6008f015402640ad813e⟩, ⟨0x6c2c3e00f1076030c0f2069,9,0xa4028c02780a601090130054804f80a0⟩, ⟨0x6c2c1aa0c304e02000f2059,56,0x28201c809e005f02ae01a8033017000b805bc04e814901e203d8057011101560484099014b017004c0097012c012a05b8054015302d805a405880bc0186039809c01030234043803780f3021a03fc07f00fd0154053008481480130054804f80a0011e02640ad813e⟩, ⟨0x36160d506182000f2059,53,0x7300e4017c02e813b02720114035002a00cc00d804e8170029203c407b00ae01560484099014b015004c0097012c02a6025406f014001b805c404c815b016202f0073004602340438079810d01fe03f807e80aa029804240a4009802a4027c050008f⟩, ⟨0x36ce2210e404001fa0f1070835018609d03c81800b2039,44,0x1d4012c036805100f401b0044013b027804e409b8045005c00a8063812101de04c007a00bd012a037406f80be01fa02c407300f902080408023006f01e602a8084808f00d4055407600eb00d200bc0180133⟩, ⟨0x1fa0f807083601ae0d0061828013e060,5,0x12b012c053c0708111⟩, ⟨0x35e9ac706b03500f2059,3,0x2240458088⟩, ⟨0x1b6711087202000fd07883841a80c303c81800b2039,23,0x21c03d807a00f203640170137027805d40ba00b802e602f00618104020403cc0550109011e0554018013e⟩, ⟨0xdb388842000fd07883841a80c303c81800b2039,43,0x10c05b0051027202c80a0813b005c038c037013701c0035009e00b802ea03d406f8092012e0254096811d024204900930176016202f006180e602080408023006f01e60424047806a005e0554018013e⟩, ⟨0x1b67d4d07201fa0e106a034018609c03c81800b2018,23,0x5d004380da00f601e802280790272036409d802e00dc04dc073010102080408023006f01e602a80478155⟩, ⟨0xd8583f418608003c81a00b2039,51,0x1cc0390052009603a8036813b0272011406d00e100f405d4044013c02f003d406f8097012a04b0091812002ee039807c81010208011808d010e00de03cc08680ff01fc03f40a601090290023c0b9006a00ce01a00aa80300130054804f80a0⟩, ⟨0x36ce248118887439010006f03601ae0d006182d814009e03c8180090039,23,0x1ac039005900c80178031006d01b202c005d00b10178030c07c80fc027404e0081806f01e601a8090813e⟩, ⟨0xdb3eb1c2000fc07883841a80c303c81800b2039,54,0x28004b00c603a809c806d008a011001500c601a2036c0bd00ee01e40338082810a02540494099811f023c046c098012b025c04b004b810c00f405d404400fd0162039807c80fc0208011809c010300de03cc0550109011e05540758069005e00c00880100⟩, ⟨0x1a9a08003fc1c20d4068030c14009f04c81e40c0059,15,0x3440670087025401ec03d012b00f0025c07100f801f203f0082008f⟩, ⟨0xdb3ea6849010007f83841b00d7068030c14009d04c81e40c0039,20,0x28201c802c806400bc018406c0121025404c00958097021803e409c010300d401b8079806f⟩, ⟨0x35e80d606a01e40b2049,3,0x21c03d807a⟩, ⟨0x6c2c18608003c81a00b2039,47,0xb008e80cc024c02dc04a014a00f205f80be80da02f8011409c813b005c01b809b813c02f604400bc8155005e00c003500e6020004040820102008c01bc079810d01fe03f807e814c0212052004c0152013e02800478172⟩, ⟨0xcdd066032c0dd06c03581860a004f0264110018,8,0x1a402bc016002b019803680588101⟩, ⟨0x6d9c2000f107083581a80c305001e40c0059,39,0x328064002b0164035006d8180023a047008d8045024c04880918139016e02500a50078027600b8037013700f204f0017817e02ea00d407c00e601f20410081004600de03cc084808f⟩, ⟨0x36cfa9a08003841ae0d4068030c14009f04c81e40c0059,6,0x88017c02e80400055008f⟩, ⟨0x49022108003f41f00f107203701a80b90500274132060,10,0x7780c801e802f406e80ec017c03ac0498133⟩, ⟨0xd85eb1b42824811083f41e20d4061827413209503c807c01c008,28,0x1c00fc00f005500e201fc02980eb020e03b007a00ef01e0031c0658103021c03f807e81470154053006f809802a4027c0500133⟩, ⟨0x3617a9a07f030c14009904001e40d0059,78,0x140047009e016403280400020010c05e8061016c02d00698029005800b40c20183004200bc0410088002800c403d011d00f204c009600e40128025406f8142022002c408001040226045008d010e0154023c0bf808d0034009809b810201b4011409c813b00dc0398080803d030406040b901090290026004f80a002a4053003780f3021a03fc07f00fd008c04e809c0103⟩, ⟨0x1b0bd4d030c14009904001e40d0059,72,0x20010c02400d600b4016c063805c00b2018003300ee01520360082810a005e04a8099811f023c0050018812b025801e004b814902180444056018501b406080228139027601b809b8026003402c407c00e601f203f00808102008c04e008181130234043803780f301540424047817f030205c80a40098013e02800a9014c021a03fc07f00fd⟩, ⟨0x2000f607083781b00d7068030c140060,6,0x95012b020a025c07c80fc⟩, ⟨0x36ce10007b03841b80d806b83401860a004c8180090036,14,0x6980cf00c404a8036812b0128025407c80fc0270040c03780f3⟩, ⟨0xd85830c14009904001e40d0059,50,0x9d806d02720364022812301b402e006f80e1031001940a101100218061c054806600f40228044013c030c02f006180e60200040408200460234043803780f30212023c0bf818102e4052004c009f014005480a6010d01fe03f807e813e⟩, ⟨0x6c2c4900f106a030c13c09c03c81940b2038,37,0x12002e03a8059806d00f4022009e006e027604e409200450172036805e00c301cc03e40808104008c044c087006f01e6043407f80fe01fa042404c0152013e0280047813e⟩, ⟨0x1bd7cdd03841be0d406182600f205902b00f8038016,11,0x8400f8082027e00c801b802a016204040820091⟩]
def os : List (Nat × Nat) := [(346,0x6c2f58c0dc06a834018609c03c81a00ca059), (347,0x6c2c1aa0c304001e40ca059), (348,0xd4d07201a00c303c819c0b2019), (349,0x3e014e08003fc1e20d003e81b40a004f026811808a00e), (350,0x6c2f58da4011088743e01c806f03741aa0c304001e40b201d), (351,0x1ac7cc707581c20c304f81e40b2049), (352,0x6f5f4801d60e707201fe0e106b834018609f03c819c0b201d), (353,0x6f5f48022c0fb07c02000ff07883781ac0d0061827c12e08003e81e40ce05c02c815c08c03c), (354,0x1b0bd0a08c41fe0f107783601900c304f82580f206702e015c09004601e007403000c), (355,0x6c2f37419806c03201860a905002580b804801e007403000c), (356,0x1b0bd2003741aa0c304e02000f2059), (357,0x36160de06e835418609c04001e40b2057), (358,0x1b0bcdd89201860a804001f40f206702e016409a01d), (359,0x1b0bd20e6ec3900ff06f035c18609804001f40f206702e016409a01d), (360,0x1b0bd20e6ec3900ff06f035c18609c04c02000fa07903381700b204d), (361,0x36ce1c908003841b00d5068030c138060), (362,0x1b67d2087201a00c303c819c0b2019), (363,0x1b0b06f03741aa0c304e02000f2059), (364,0xd8583741aa0c304e02000f2059), (365,0x22107c03d41b80d806a830c138098), (366,0x1b670e403841a00c305081e40ce059), (367,0xd85e9041aa0c304e02000f2059), (368,0x6c2c3e00f1076030c0f2069), (369,0x6c2c1aa0c304e02000f2059), (370,0x36160d506182000f2059), (371,0x36ce2210e404001fa0f1070835018609d03c81800b2039), (372,0x1fa0f807083601ae0d0061828013e060), (373,0x35e9ac706b03500f2059), (374,0x1b6711087202000fd07883841a80c303c81800b2039), (375,0xdb388842000fd07883841a80c303c81800b2039), (376,0x1b67d4d07201fa0e106a034018609c03c81800b2018), (377,0xd8583f418608003c81a00b2039), (378,0x36ce248118887439010006f03601ae0d006182d814009e03c8180090039), (379,0xdb3eb1c2000fc07883841a80c303c81800b2039), (380,0x1a9a08003fc1c20d4068030c14009f04c81e40c0059), (381,0xdb3ea6849010007f83841b00d7068030c14009d04c81e40c0039), (382,0x35e80d606a01e40b2049), (383,0x6c2c18608003c81a00b2039), (384,0xcdd066032c0dd06c03581860a004f0264110018), (385,0x6d9c2000f107083581a80c305001e40c0059), (386,0x36cfa9a08003841ae0d4068030c14009f04c81e40c0059), (387,0x49022108003f41f00f107203701a80b90500274132060), (388,0xd85eb1b42824811083f41e20d4061827413209503c807c01c008), (389,0x3617a9a07f030c14009904001e40d0059), (390,0x1b0bd4d030c14009904001e40d0059), (391,0x2000f607083781b00d7068030c140060), (392,0x36ce10007b03841b80d806b83401860a004c8180090036), (393,0xd85830c14009904001e40d0059), (394,0x6c2c4900f106a030c13c09c03c81940b2038), (395,0x1bd7cdd03841be0d406182600f205902b00f8038016)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 346 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2b29584aa653c2989490a4452128713e89e64f127713b09c84cf24391f48e846022f10dc80e3db1e88de46f036e1b68da867632b18a0c005e22de1618acc5602a41488a304f2271129093c48c241111083c3f01f30f387903901b90d9056421c0dd0438050026005 else (if page<2 then 0x5c3ae15704b7b57dabe55d8ae556a2b2555eaa8530a949468a0b50226312d09604ae256d2a49504a7a4ed22e90b482a4111fc8ec46ea3591a48d145da2d113c8323ec9f5cf687ab3d31ce0e4a71938b9c18dee6f43779a04cd86563251820bf05e82f19738b38572 else 0x7d9be59f0af807bbbdd5ee4f717adbd69ea2f507a03c99df0e947493a1dcf6e6d7333981c94e45718b849c22e0f6e3b6fdb7cdab6cab641af8d7b6ad3565a7ecff676b3b19d6cd2668b32994eca064a32398fcc7663831918c0c5d62baff17dabeb5eaaea5730b94)) else (if page<4 then 0x93ac9d24e726d935c9a24c9263926490e48323b91ac7fe3dd1e08ee475a3931b88d2c62a2eb1708b644561fb0e7872438a1bf0db86243061710b3857c29212d090840c1fe0db048821410607d03d81940c604f010807c02e011007801c006000fef7f1bf0df7efbc else (if page<5 then 0xb645ae6b17589ac3d61ab0b584ac0d602abb54baa3550aa6152ca95d4aaa53528a93d43ea15500a7c53c29dd4eda7653ae9bd4daa5f52e2925487a4151ea8cb41fa0c502e7f13df9dbce927233889c0cd6a6b332298c4c466052fc9784ba654727a93cc9e24ef276 else 0x31898c3c60e2ff17b8bcc5be2c715585fc17e0b30097e8beddf66fad7c3be05ee6f6177db85dc12dab6d0))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 62, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 318) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
  by_cases hh128 : i<128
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
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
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
theorem origin6Pg318 : ∀ k : Fin 1, 5775 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 5825 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (318+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 319) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg319 : ∀ k : Fin 4, 5825 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5898 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (319+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 323) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg323 : ∀ k : Fin 1, 5898 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 5952 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (323+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 324) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg324 : ∀ k : Fin 1, 6001 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 6044 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (324+k.val)-6001) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 325) : 6001 ≤ seedRef (i) ∧ seedRef (i) < 6044 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6001) := by
  have h := origin10Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6001 ≤ i) (hi : i < 6044) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-6001) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6001+(i-6001)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-6001) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg325 : ∀ k : Fin 4, 6044 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6094 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (325+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 329) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg329 : ∀ k : Fin 4, 6094 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6145 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (329+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 333) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg333 : ∀ k : Fin 3, 6145 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 6195 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (333+k.val)-6145) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 336) : 6145 ≤ seedRef (i) ∧ seedRef (i) < 6195 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6145) := by
  have h := origin13Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6145 ≤ i) (hi : i < 6195) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (i-6145) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 6145+(i-6145)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt13 (i-6145) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg336 : ∀ k : Fin 1, 6195 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 6242 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (336+k.val)-6195) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 337) : 6195 ≤ seedRef (i) ∧ seedRef (i) < 6242 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6195) := by
  have h := origin14Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6195 ≤ i) (hi : i < 6242) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (i-6195) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 6195+(i-6195)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt14 (i-6195) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg337 : ∀ k : Fin 9, 6299 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 6341 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (337+k.val)-6299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 346) : 6299 ≤ seedRef (i) ∧ seedRef (i) < 6341 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-6299) := by
  have h := origin16Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6299 ≤ i) (hi : i < 6341) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (i-6299) := by
  simpa only [show 6299+(i-6299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt16 (i-6299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6341, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs325 : i < 325
  · by_cases hs319 : i < 319
    · by_cases hs318 : i < 318
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs323 : i < 323
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs324 : i < 324
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs333 : i < 333
    · by_cases hs329 : i < 329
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
    · by_cases hs336 : i < 336
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs337 : i < 337
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State17]
  by_cases h : i<6341
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6341 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6341) hj
    change Sat f (wantedMask (i-6341))
    rw [q]
    exact outGood f good _ hj
