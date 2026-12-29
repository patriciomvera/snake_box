import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x8c02600b002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x11804c01e40aa0350148080032008, 0x9402a00d003801800a404c008, 0xa2009, 0x353400b, 0x6f5c0b803c010007402800c, 0x6f5c10207d010007402800c, 0xa200d, 0x2a8074032015, 0x2a80d4032015, 0x2a80d403a015, 0x12e017, 0xcdd026010c018, 0x342d98e0618288130018, 0x3c80e406a019, 0x3c80e406e019, 0x3c8104072019, 0x3c81640aa019, 0xd3766f331a0a201d008803c01c, 0xcdd663413801c, 0xcde663c13801c, 0x3e01d, 0x69bb47e14006002e80fe03a01c00b404001d, 0x3e80f405a01d, 0x7601d, 0x2e815409a01d, 0x3081740aa01d, 0x3e81740aa01d, 0x13a01d, 0xcdd663413c01e, 0xcde663c13c01e, 0x13e01f, 0xa2021, 0x69bb31a0a805100e8050022, 0x33d19b90540288050022, 0x6a6b485a13cdd82d806c022, 0xd3766341740a20508100074022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x1b80bc052027, 0xd402e01600a90530290110028, 0xd403a01700b00548290110028, 0x6a01d00b805a82a414c028, 0xd0b66ec150028, 0x4b2028, 0x4ba02c, 0x1b93cde66342800fe07e030013c09c040010407002d, 0x3727a6ed20e6f331a14007f03f018009e04e020007002d, 0xd0b67a415c02e, 0xa2031, 0xda03d01780b50590290128034, 0xda03d01780b805a8290128034, 0x3e81b40ca03f01f00e406a02f01700b50590270130034, 0xd20684c168034, 0xd216854168034, 0x4ca034, 0x5a829412a035, 0x372ba400e004001820b805a8280080036, 0xd20684c16c036, 0xd21685416c036, 0x172039, 0x34dda3f06002e808003a, 0x1a9ad1f830008003a, 0xdca69b747e0da067016809c03a, 0x3725a9ad3683680b403a, 0x1a6f07803680e003a, 0xd37690417403a, 0xd38690c17403a, 0x19bccc6827813803b, 0x19bccc6838414203b, 0x17603b, 0xdc969b41b403b, 0xdc983f81f803b, 0x372a03b, 0x17a03d, 0x4900fd06082f40c0040, 0xd2087002000bc05a82a4140040, 0x7002000c105e02dc140040, 0x7001820be05e02e0140040, 0xd3769043800be05e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02f0140040, 0x1a6ed2087001e20e105f02f0140040, 0xdcae904180040, 0x4081f40f2041, 0x37260fe07e02040f2041, 0x960182041, 0x974182041, 0x3729a6d06d03200b4048, 0x69bc190048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0x1ac8067033009c04c, 0x3729a6d06d03300b404c, 0x2000f1077034019a0c305802b40e004c, 0x1a6f11083b01b80d0062024810c04c, 0x2a013f09904b0248118834019e0cd054828011004c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0x1cc07e83b01c20d0066832811804c, 0xe603c41a00cd065031015a04c, 0xa804fc26412c092015c04c, 0x15007841e20d0066832418604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0xdcae9bc19804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x36159bccc683380b404e, 0xe806f033c1940c9061823811004e, 0x21d07e83841a00cf061827011c04e, 0x6b1839c0ee068030c11c04e, 0xe703781a00cf065031811c04e, 0x7381e20d0067830c15e04e, 0xe703b81bc0d0067832818c04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd6569bc19c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0x1c40c2051, 0x10107f830c0f2051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x1aa055, 0xd7a6b741ac056, 0x5801c008003081780b8058, 0x1b2059, 0xd6e83a81cc0e407003680c005a, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x1be05f, 0xf004001c20de06e0340140060, 0x11004001c20dc06c0324186060, 0xdca0380186060, 0xdca82040f2061, 0x9601c2061, 0x69bc1c2061, 0x1d2069, 0xdb203a818606a, 0xdc983f81f806b, 0x2040fa06d, 0xf804001e20ec074038415a070, 0xf804001e20ec0740340160070, 0xf804001e20ee0760340160070, 0xdcae9bc162070, 0x6d9c162070, 0xdca03c0186070, 0x7c02000f107703a01a0070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0x37260fe07e03e0102071, 0x1f2079, 0xdeb6e4c0fc07c, 0x6e541f807c, 0x1fa07d, 0x66e8176086, 0x3370086, 0x186087, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x3900e80680324186088, 0x142089, 0x324152089, 0x748364192089, 0x8741b40ba04f027012408a, 0x18608b, 0x8c41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x33c13e08f, 0x37c13e08f, 0x33c15e08f, 0x186093, 0x19406a0270130095, 0x37413a095, 0x6d817c0b805b82c814c096, 0x6e01f00b905b02d0150098, 0x492098, 0x38414209d, 0x6082f415a09d, 0x7e82f415a09d, 0x17609d, 0x70837419a09d, 0x7e83841ba09d, 0x38414209f, 0x6082fc16e09f, 0x17609f, 0x70837c19e09f, 0x7f837c19e09f, 0x3841820a1, 0xcdd66341c20a1, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x5b82bc1520a7, 0x4b20a8, 0x9601620a9, 0x7883a41920a9, 0x1aa07502e815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7301e20dc06803341860ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0xa804fc26412c09201980ae, 0x3dc0fe07803bc1cc0ae, 0x7f830417e0af, 0x7f83c41de0af, 0x15007c02000f107703a01c20b0, 0x1b207902e816c0b3, 0x1760b3, 0x4ca0b4, 0x8841fc0fc07903a81b40ba, 0x17a0bb, 0x17e0bb, 0x1fa0bb, 0x1fe0bb, 0x6f5b7260bb, 0x372a0bb, 0x3fc1be0bf, 0x3fc1de0bf, 0xdca84041c20c1, 0x8083f41e20c1, 0xdca84041e20c1, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0xdca6c2c1e40c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x6e536160c3, 0x7a01f00f007483981c80c8, 0x7083641ae0c9, 0x7e83841ba0cd, 0x4fe0ce, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0xd6eea734dfa1611083f81f80da, 0x3f41ea0dd, 0x8083f41e20e1, 0xdca84041e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x5420f0, 0x1bd6db283f81f80f2, 0x6e541fc0fc, 0x1fe0fd, 0x42a119, 0x37ae119, 0x37ae129, 0x428141, 0x37ae141, 0x37ae161, 0x442195, 0x4401a9, 0x4521a9, 0x43a1ab, 0x4421ab, 0x4421ad, 0x4621ad, 0x4421b3, 0x4421b5, 0x4401b7, 0x4621b9, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4501e1, 0x4521e9, 0x4521ef, 0x4581f1, 0x4421f5, 0x9704b0248, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x3487a41, 0x37ada41, 0x34dda43, 0x3535a6f, 0x36cda6f, 0x3729a6f, 0x3539a71, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x3781b95, 0x37adbc1, 0x1b9407f830c0f2051, 0x34dd9bccc7030c0aa03a00c805c02a00a, 0x3fc1c20c303c81c40c0051, 0x1a9bd3783fc1c20d606a033c18609c04c01e40c0051, 0x5400f106803341920c305d027813804c, 0xd8584001fe0e106e034019a0c305681c00c004c, 0x6a6c1fe0e106b035018609804001e40c0051, 0x1ac712e03fc1c20d606a030c13007903601800a2040, 0x3820f807883641ac0d4068030c152098, 0x1b0b0e004001fe0d006183041700ad05001c008002d, 0x372ba9bd2089742000ff07c03641ac0d4068030c1520a004c01c0080029, 0x685b37411806182600f205802b81540a2029]
def ts : List Step := [⟨0x1a9b07f83841ac0d406182600f206002880a403a015,63,0x398032806c00e201cc03f810800740560006001e014e031805280a20220024004900af01f403f007e80fb01b8011406c015f01a401580a28143004e0580046015001120518023004c029a053c0a8810301de04600aa0153011c0350014815c013a053802b815b015604580ab8155010a02a40430088⟩, ⟨0x353625807f83bc1c20c305682600f206002a814405201c,44,0x1e005800180cb00740568036007100e601fc084010a01cc00140110088010a04600aa015300500518023004c02aa05340a78151020603bc01480a7018c02940480150029c024805780d401f403f007d8157⟩, ⟨0xd4d84001dc0d006182b40e004c,17,0x6500e2054408180a5014404400480150029c024805780d401f403f007e80fb⟩, ⟨0xd4d83fc1dc0e106b035018609803c81800a2029,74,0x1500330008026801f00e5007e0290028005402bc04f809581390274032003e0158021201fc03981630068001407c00f9023202940480092015e03e807e00fb00600370022815f01a401580a28143004e0580046015001120518023004c029a053c0a8810301de04600aa0153011c0350014815c013a053802b815b015604580ab8155010a02a40430088⟩, ⟨0x6a6c1fe0e106b035018609803c81800a2029,45,0x161001005880b200d802be034802b01450286009c0b000090044022006a0029011c02180548085023005500a98146008c01300a6814f02a203bc0ab80890118054008180dc02b8015c04e815b0156055408b014e⟩, ⟨0x3591a9b15009904b024807f83c41de051,6,0x39806c00fe042008500e6⟩, ⟨0xd4de9bc4b00ff070835018609c04c01e40a204d,10,0xac01060130021802e005e00fe01cc0a88103⟩, ⟨0x1a9bd3789904b024808003fc1860a904f81c00a203a,20,0xee02f806880da016a01fc02e007300bc058c0b30044014e022007c80fa02a2040c06e0140⟩, ⟨0x7f830c13007902a814405001d,51,0x23c0ab808402d001140a80145029c050c0100141005c009c01d000f001c003000500070050006400e8154028c02ac0a9804602aa021407781160012008807d80fc01fa00a407d0092015e03500a6814f02a2040c0180140005e031800b801a⟩, ⟨0x1a9b07f03401860ad04e018009c04c,28,0x17c01e005b813100d4038408a80f10208023c04800bd02a001c403f814e01f602e006080f901f803f407d0092015e03500a88103⟩, ⟨0x6e57535a4013f03f81c20d4064830c13809803c81800b005102600e8050014,63,0x38c089806e01ae0368089010d005602cc01b00c2023e04b80990125023a04a8094803c01e8035401e804e008200e001d00110024004001f80010230055008a8153000a008804400f701f205100a1010101b8050006300b501b2008c017800f028200a00a301490294034c08000270286051406a0029⟩, ⟨0x34800fe07083501920c304f827013007903001600a204e02600e8050014,36,0x26c02c003d00bd017c0340032004202d6034c07c00f901f4040804900af028805080808081016a0364011814a02d403700a000c60110040001780270286051406a0029⟩, ⟨0xfe06a03241860ba04e02600f206002c014409c04c01d00a003c014,52,0x164009809a801200d2000407080bd017c0460039008002a8054008a8153011e02580b6001f004e050c0a28045000a008807d80f701f203f007e80fa012402bc05a80d9004604000078141005000a40a30149029405a806e0140005e031804400d4⟩, ⟨0x6182600f207102a814405001d,63,0xdc09f8125023a04a402880d2008200e40090010007e00040a18118004e025807800ad01e203b807480ed01d805b4009800a001e0504014014602920174021814a02d401d4041806101080014011008801f600a407d0102012402bc06a01440284040405480dc028000bc063008b002e006800f0169⟩, ⟨0x11083f01f00e406a02f01700b50590270130034,4,0x6e04fc092811d⟩, ⟨0x1a9a06a030c17609c04c01e40e005802880e8050014,63,0x36802e802c00c402d006b8051018804a4093011e02de03540128041007200e800680110024004001f80000002050c08c0027014603c005680f101dc03a407680ec000a008807d81440284040405480dc028003180538043012402bc08100fa01b2008c080002f001e05040140029028c05240a500d4⟩, ⟨0x1a9a07f03f01860ba056827c13007902c0144074014,40,0x19c014406e803d004c010401c00110024004001f80010230045004d8129013803ac002802201fa03fc0800144028404040218092015e040807d000f028200a0014814602920350022814a⟩, ⟨0xf707383901ac0d506a01fc0ec064830c1780ba05c02dc15a0a905201c00a2028,26,0x39807200f202f405d81500174024006d80e4014a035c06d002b016602d404400fb01f803f407d0092015e035006c802f⟩, ⟨0x6a681fc0fd06a030c17409f04e02600f207002880e8072028,67,0x414016807b01ae018c037006200be017802e81720224043401b00c2027a04f009c011f025c04c8092812202420474095012900a2033806f00d5007a00980208038007400440090010007e022007d80f701f203f00a881030288050808080a901b8050001780c6014e008c080000f028200a0014814602920350022814a⟩, ⟨0xdca6b183980f1064030c15a051,12,0xd60178043805b011003dc07c80fa0204024805780d4⟩, ⟨0x10007883b01a00c906182c0152070,6,0x97813e0166027c06d00b5⟩, ⟨0xd4d030c13007902a814405001d,70,0x5f007800840258098805f00c005d002d817501ea03880a800a3003002400a9811a015404440aa0117023000040b980ac02e2007c0138143028a01140b800130014003c0a0802801b205180118149008605280028022011003ec07e002901f404000810092015e03500a20142020200c006e0140005e03180458017003400780b4816e⟩, ⟨0x6e574dc1c008c03c418609803c81540a201d,28,0x1ec00f00130040007000440090010007e0004009800a001c009c0a18145008a001401100af01a800a408001440284040400d00f1⟩, ⟨0x6a6c1fc0c305682700a2049,5,0x16a00be01780300088⟩, ⟨0xd37030c13007902a814405001d,70,0x3d80e300fe020403980df00de043401b00de01aa00e001d0010007e0004009800a001c030801381380264049408e8143025404a40a28177008a008c0028022011003dc07c80290200050808081510206022c00d001e014e03c408c011101c4029407e00fb02dc03700a0002f018c0454082009002a005380bb0092015e035007d0169⟩, ⟨0xc304c01e40aa051027013405001d,70,0x29805602500134009003f00f0001c00080be002600280a280d3003e00380a1802e004805d4087808f003601d00048005004402200148100015c005c051011001fa046008880e2014a03f007d816e022a051802300f1020802400a8014e012402bc06a00fa029a053c00d005c02f205e00b4801e01b8050001780c600fe05d80a88103⟩, ⟨0x6182600f2055028813805001d,48,0x26c01e809880be012601ac0ac808d0038022804c809700e205a80bd007f011003dc07c00f902a2040c05380a502dc03c4082011c022202400a8014e012402bc06a00fa01f603f002e017902f005d80b4801e01b8050001780c6⟩, ⟨0x30c13007902a814405001d,56,0x16c02c804f00bf027c025004a8132026804d4066810700d6056403680bd021e01c40478073010405ec02e017902f00388051011501e202940880104012005400a70176014e05b80b4801e011003ec07b80f901f803f407d0092015e03500a8810301b8050001780c6⟩, ⟨0xd20833018604c,10,0x2280f1009801c003200fa0204024805780d4⟩, ⟨0x78834019a0c906182b415204c,8,0x25a04cc059806b01b403dc07c80b5⟩, ⟨0x69041920c305682a40a204f,11,0x114078804c0296028c053017e02fa01cc0418088⟩, ⟨0x372ba41078030c15a09c03c814409c04c,19,0x55c047816a02a002100a7004402940114078804c011003ec07e00fd01f4024805780d4⟩, ⟨0xcde03f81c20d0067830c16009c046022009c03b,10,0x580078017c012c0238048009403e80800102⟩, ⟨0x1a9ad3769041fc0c3060027813808003c80e805a019,21,0x12008200c808001440284040408d8148005005180a380290086024805780d4020403e80770045⟩, ⟨0x69bb42a0fc072035017c0bc059028013809803c8100072019,9,0x16f025200e40290010007e02a40a38145⟩, ⟨0x12e83241860b0054827013007902a814409801c,60,0x2ac0008000818301a401680c100a801dc03a407680ec0042010c02280140302001804b016a010801d8051815501fc05300c0017e017a05f40028022011003ec07f80fa0204024805780a90060022c08c0148016a004c0078016005005180a3817f028a050c01380150200035001480dc⟩, ⟨0xd4d69bb48225811087001fc0fc07883841860a004e01e405a019,25,0x120062016002c8055008603b40760049019e03ac07e80ff01f404000810092015e046c0a40028028c051c01480d4⟩, ⟨0x1fa0f107083401920c305802b4152070,3,0x5d408700e2⟩, ⟨0x3729a4112c03241860ad05482700f2070030014405a019,36,0xb00608020804301a40124067818501d60618095813002580538059815001b4024004b00a302aa03f80a6008801fa03fc07d0102012402bc06a01440284040406c80b5⟩, ⟨0x64830c13809803c81540a2028,50,0x86018602ce04b004780b302a003680a7004402940114078804c030e01d003a8184001e02d406c8016005c00a00a30147028a050c0138015011003ec07e00fd005203e80800092015e03500a78151020600c006e0140005e0318045817c⟩, ⟨0xd3789743681b208c04001fe0f807a03c41c20c9061830416009d04c01c00c00550288138080019,47,0x2c01a80c50002035806d00c301d000fc05000e701280140029813e0276049c0958139027004e803e8109021401f80028022011003e007c80ff02a2040c0a90091012402bc06a00fa01940528063808e010c029c06400dc⟩, ⟨0x34dfa4112e88842000ff07e03e01e20e1064830c1820b004e82600e006002a8144080019,17,0x6b02fa01cc0c4810b027e04c80928124011003ec07b80f901b8022c08c0148⟩, ⟨0xd4d88802000ff06183041780ad05001c00a2040,13,0x7300fa058c07980f200a804dc094808801f003e40a88103⟩, ⟨0x6e574820fc070832418609803c81540a2028,45,0xe301ca03a807000540102013c0ba815d02fe00b8007018a0316032002b005702b6011005080a7020c055c04280860156045404400af01f402a406e0140018c022c0a301470294011402600ca013000bc0638188⟩, ⟨0x69bc1fa0e106803241860b005682a40e003a,3,0x61802200fa⟩, ⟨0x69044b024807e83841920c305482740a203a,45,0xba01b600ec06000ea007402e409181200162019c09a813100cc044c03400e102fc05f403a818d00fc02040bf80b501b2022007b80c101f203f40a90091012402bc06a00fa0178011406500c70198032406e0140⟩]
def os : List (Nat × Nat) := [(353,0x1a9b07f83841ac0d406182600f206002880a403a015), (354,0x353625807f83bc1c20c305682600f206002a814405201c), (355,0xd4d84001dc0d006182b40e004c), (356,0xd4d83fc1dc0e106b035018609803c81800a2029), (357,0x6a6c1fe0e106b035018609803c81800a2029), (358,0x3591a9b15009904b024807f83c41de051), (359,0xd4de9bc4b00ff070835018609c04c01e40a204d), (360,0x1a9bd3789904b024808003fc1860a904f81c00a203a), (361,0x7f830c13007902a814405001d), (362,0x1a9b07f03401860ad04e018009c04c), (363,0x6e57535a4013f03f81c20d4064830c13809803c81800b005102600e8050014), (364,0x34800fe07083501920c304f827013007903001600a204e02600e8050014), (365,0xfe06a03241860ba04e02600f206002c014409c04c01d00a003c014), (366,0x6182600f207102a814405001d), (367,0x11083f01f00e406a02f01700b50590270130034), (368,0x1a9a06a030c17609c04c01e40e005802880e8050014), (369,0x1a9a07f03f01860ba056827c13007902c0144074014), (370,0xf707383901ac0d506a01fc0ec064830c1780ba05c02dc15a0a905201c00a2028), (371,0x6a681fc0fd06a030c17409f04e02600f207002880e8072028), (372,0xdca6b183980f1064030c15a051), (373,0x10007883b01a00c906182c0152070), (374,0xd4d030c13007902a814405001d), (375,0x6e574dc1c008c03c418609803c81540a201d), (376,0x6a6c1fc0c305682700a2049), (377,0xd37030c13007902a814405001d), (378,0xc304c01e40aa051027013405001d), (379,0x6182600f2055028813805001d), (380,0x30c13007902a814405001d), (381,0xd20833018604c), (382,0x78834019a0c906182b415204c), (383,0x69041920c305682a40a204f), (384,0x372ba41078030c15a09c03c814409c04c), (385,0xcde03f81c20d0067830c16009c046022009c03b), (386,0x1a9ad3769041fc0c3060027813808003c80e805a019), (387,0x69bb42a0fc072035017c0bc059028013809803c8100072019), (388,0x12e83241860b0054827013007902a814409801c), (389,0xd4d69bb48225811087001fc0fc07883841860a004e01e405a019), (390,0x1fa0f107083401920c305802b4152070), (391,0x3729a4112c03241860ad05482700f2070030014405a019), (392,0x64830c13809803c81540a2028), (393,0xd3789743681b208c04001fe0f807a03c41c20c9061830416009d04c01c00c00550288138080019), (394,0x34dfa4112e88842000ff07e03e01e20e1064830c1820b004e82600e006002a8144080019), (395,0xd4d88802000ff06183041780ad05001c00a2040), (396,0x6e574820fc070832418609803c81540a2028), (397,0x69bc1fa0e106803241860b005682a40e003a), (398,0x69044b024807e83841920c305482740a203a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 353 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x466a21d10c88143921650ae856424a10107e8053df1d4cea273c34a1a38d18678339988cb765ac2d59630b125792b995789fc4db26d13409964ca26313049724af25712ac95449223991588a044d2110fb077e3671b08d705a02921480a0c4a42120fc87c83d21e6 else (if page<2 then 0x5a12d0567eb3e59e2cc9662b2c5922c395d2ae8572ab895c0adf56dab695b0ad45672b05578abb559aaad54aa9b54b29794b8a5b52ca9614aea56526a7ad3d49d94eba6f13669b24d6a6ad3509a74d226512f696a4b125552969444a023f11f68f947a23711b08d4 else 0x7a7bd39e5af2178cbc51e24f0877cbbd5dd6ee67673a99d44ea17483931c84e10707382dc10dc56e036fdb74db86d6b691b46d9e6cdb64dae2d676aa35419c0cdd66532d996acad63a3105830c155faafb97b0bca5df2edd760b965caae51720b7e5a52d2168ab44)) else (if page<4 then 0x90bc85a42b214909c84a41920590247f63f51f88f4c7a23a91d38e5c72a38d1c58e045f22eb1738b3c58e2b91578a9454229714a8a3450227f13b899449a215106876436e1850a384642060dd06d833c1960c1054827c12e0910478223ff9fe4fb97d13e4dee2f56 else (if page<5 then 0xa7c53d69dd4e2a6e52d29674b2a5852be95d4ada55d2aa9534a2a50d28293f49ea48523a91948ba3f51d68df469a30d1768af456a29d1468673fd9d4ce9e6d13559a9cd066813379994cba60b30197ecbee5e92de95d4a9654529b94ac9da4d521f90f487643921b else 0x1594ac9d646b1f58eac5d62aaf957babcd5c2adf561ab0554aaa3550aa7d53aa9b54aaa4551ea8d545aa1d50aa83540a9fd4faa7550f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 21, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 341) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg341 : ∀ k : Fin 12, 5474 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 5525 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (341+k.val)-5474) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 353) : 5474 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5474) := by
  have h := origin1Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5474 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-5474) := by
  simpa only [show 5474+(i-5474)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-5474) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5525, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs341 : i < 341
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
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2]
  by_cases h : i<5525
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5525 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5525) hj
    change Sat f (wantedMask (i-5525))
    rw [q]
    exact outGood f good _ hj
