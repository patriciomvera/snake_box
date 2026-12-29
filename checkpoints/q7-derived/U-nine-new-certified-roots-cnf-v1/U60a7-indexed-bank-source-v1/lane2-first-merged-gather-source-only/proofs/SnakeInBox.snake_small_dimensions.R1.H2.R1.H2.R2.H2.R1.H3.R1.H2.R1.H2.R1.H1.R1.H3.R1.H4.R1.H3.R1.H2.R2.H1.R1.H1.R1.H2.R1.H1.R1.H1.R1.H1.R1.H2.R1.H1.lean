import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0xdeb89200ca05500a0030010005, 0x2a806402a005, 0x1b0a06d0330098005, 0xdeb821808c02600b0038010007, 0xf806402e007, 0x8c02600b002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0xd20684c2300b905a82a4130058010007c032008, 0x1b0a08c03681ac0d404c01600760380110080032008, 0xa2009, 0x1a9ad20e6e807400a, 0x337400b, 0xa200d, 0xd0a679c25c0ae03700f804c00e, 0xa200f, 0x1c806402e015, 0x2a80d4032015, 0x12a015, 0x2b807c032017, 0xfc03e017, 0x17c03e017, 0xcdd026010c018, 0x342d98e0618288130018, 0x3645b0b0b003801000790388178040019, 0x3c80e406a019, 0x3c80e406e019, 0x372b9ba12e896028008603c8104070019, 0x3c8104072019, 0x3c81640aa019, 0x3c81840b2019, 0xcdd021803c01c, 0xcde663c03c01c, 0xcdd663413801c, 0xcde663c13801c, 0xcdd663413c01e, 0x7601f, 0x3f81840be01f, 0x34dda4106001e4076020, 0x6e4f4dda4108083c4076020, 0xa2021, 0x69bb31a0a805100e8050022, 0x67a33721a805c02c014c0a40510220050022, 0x33d19b90540288050022, 0x6e533740c00430100074022, 0xd3766341740a20508100074022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x14e027, 0x648224076028, 0x34df9b906002a0080028, 0x7242000f107403401700b005482200e0028, 0xd403a01700b00548290110028, 0xd0b66ec150028, 0x4b2028, 0x4ba02c, 0x1b95d646a6c1e20ed056815409202d, 0xd0a679c15c02e, 0x3f81bc0ce02f, 0x690342624805e82740c0034, 0xda03d01780b805a8290128034, 0xd20684c168034, 0x4ca034, 0xcdd046013008602c0144070035, 0x1ac07a83b016a0b005682a8118035, 0x5a829412a035, 0xd20684c16c036, 0xd6e66e839017806e834019e0cd064830c11e07d03c81840b0038, 0x172039, 0x68fc1e00da06001c008003a, 0x69bb47e1c007f83041780ba05c027408003a, 0x34dda3f0e004001780ba05c027408003a, 0x69c34821c008002e81700b5056828008003a, 0x34dda3f06002e808003a, 0x1a9ad1f830008003a, 0xdca69b747e0da067016809c03a, 0x34de1f008003b01d00da06482c00e003a, 0x1a6f07803680e003a, 0xd37690417403a, 0x66e810c03b, 0x19bccc6830414203b, 0x17603b, 0xdc969b41b403b, 0xdc983f81f803b, 0x372a03b, 0x1e108003f81e20ec068033c1820bc05002780e0040, 0x7001820be05e02e0140040, 0x7002000c105e02e0140040, 0xdcae904180040, 0x67814409e047, 0x37ad9ba06402180b4048, 0x3729a6d06d03200b4048, 0x69bc190048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0x8003fc1e20ec068033c19a0c305801c009c04c, 0x3729a6d06d03300b404c, 0x8003b01c20dc06c034019a0c405002300c004c, 0x2000f1077034019a0c305802b40e004c, 0x1a6f11083b01b80d0062024810c04c, 0x2a013f09904b0248118834019e0cd054828011004c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0xdcae9bc3980ec070832813a04c, 0xe603c41a00cd065031015a04c, 0xa804fc26412c092015c04c, 0xd646a6c3980ec06e032818804c, 0xdcae9bc19804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x99419a04d, 0x36159bccc683380b404e, 0x21d07e83841a00cf061827011c04e, 0x7381e20d0067830c15e04e, 0xd6569bc19c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0xff06c030c0c0051, 0x1c40c2051, 0x10107f830c0f2051, 0x34820f0064030c174051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x1aa055, 0x1b0a06d03580b4056, 0xdcae9bc1ac056, 0x5801c008003081780b8058, 0x1b2059, 0xd6e83a81cc0e407003680c005a, 0x69b41e00da03801980c805a, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x1ba05d, 0x6d981d40e607203800d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0x11004001c20dc06c0324186060, 0xdca0380186060, 0xdca82040f2061, 0x9601c2061, 0xd9183a81c8064, 0x372a06b, 0x1de06f, 0xf804001e20ee0760340160070, 0xdcae9bc162070, 0xdca03c0186070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0xdca82040f2071, 0xa801e2071, 0x1f2079, 0x6e541f807c, 0x6f041fc07e, 0x66e8176086, 0x3370086, 0xd376907374086, 0x186087, 0x8801a00b00500238118088, 0x25812408c41a00a9050027411c088, 0x8c41a00cd060827411c088, 0x114834019a0ad054828011c088, 0x3900e80680324186088, 0x7201b00d00648318188088, 0x324152089, 0x748364192089, 0x8741b40ba04f027012408a, 0x18608b, 0x8841b80bc050027412808c, 0x8c41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x2b413a08d, 0x33415a08d, 0x33c13e08f, 0x33c15e08f, 0x77837c19e08f, 0x186093, 0x19406a02d0130095, 0x37413a095, 0x1f40ea06501f00e406c03541a40c406082f415a098, 0x7601f00d906b0350190098, 0x492098, 0x13e09d, 0x38414209d, 0x5e82d415a09d, 0x6082f415a09d, 0x7e82f415a09d, 0x17609d, 0x70837419a09d, 0x7e837419a09d, 0x7e83841ba09d, 0x37c0fe05f82d815c09e, 0x7f83841be09f, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x5b82bc1520a7, 0x9601620a9, 0x6082e416a0a9, 0x7883a41920a9, 0x1aa07502e815c0ab, 0x1760ab, 0x4ba0ac, 0x3c41620ad, 0x23008003f41e20e106a82f016a0ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0xa804fc26412c09201980ae, 0x6082fc16e0af, 0x7883bc19e0af, 0x7f83bc19e0af, 0x1820b1, 0x4ca0b4, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x17a0bb, 0x372a0bb, 0x8a02000fd07a03b01b80bc, 0x8083c41c20c1, 0x8083f41c20c1, 0xdca84041c20c1, 0x8083f41e20c1, 0xdca84041e20c1, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1a60c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0xdca6c2c1e40c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x7083641ae0c9, 0x4fe0ce, 0x3e80fc07c03d41c80d4, 0x7083741b20d5, 0x70837c1b20d7, 0x3f41ea0dd, 0x4041fa0dd, 0x8083f41e20e1, 0xdca84041e20e1, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x5420f0, 0x4041fa0f5, 0x6e541fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae12f, 0x37ae141, 0x37ae161, 0x37ae179, 0x442195, 0x462195, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x43a1ab, 0x4621ad, 0x4421b5, 0x43a1bf, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4421d5, 0x4501d9, 0x45a1d9, 0x4401e1, 0x4501e1, 0x45a1e1, 0x43a1ef, 0x4401f1, 0x4421f5, 0x9704b0248, 0x542265, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x3487a41, 0x37ada41, 0x3535a6f, 0x3729a6f, 0x3539a71, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x3781b95, 0x37adbc1, 0x342c0c305701b807600e, 0x8003fc1c20dc068033c19a0c3050018009c04c, 0x1b9407f830c0f2051, 0xd4d84001dc0d006182b40e004c, 0x3591a9b15009904b024807f83c41de051, 0x1a9a06a030c17609c04c01e40e005802880e8050014, 0xf707383901ac0d506a01fc0ec064830c1780ba05c02dc15a0a905201c00a2028, 0xdca6b183980f1064030c15a051, 0x10007883b01a00c906182c0152070, 0x6a6c1fc0c305682700a2049, 0x30c13007902a814405001d, 0xd20833018604c, 0x78834019a0c906182b415204c, 0x69041920c305682a40a204f, 0x1fa0f107083401920c305802b4152070, 0x64830c13809803c81540a2028, 0x6e574820fc070832418609803c81540a2028, 0x69044b024807e83841920c305482740a203a]
def ts : List Step := [⟨0x372ba4107e83841a80c3056827413007902c0144098019,36,0x1da012802d001d008c001c06080130172045008e812800d201ac06f8152001600a404380ad01e20300079813f0282050c07f00bb021c04f002800560196031c06700ca⟩, ⟨0xd3788802000ec07083701a00cf064830c1600a004601c00c003a,11,0x2b805f80b5013e013804b8098026204b402780f5⟩, ⟨0x372ba41070832418609803c81540a2028,57,0x103012e0258046005700b4005000e8006000e004c05c015a01c0041c03d804f014001d003b0159003c009000b803702b00328067010d02ae031c04d800b0052021c07d81440124024c05680d101ea022806300bb01b404cc01c00c5027404ec087013c00a001580658156⟩, ⟨0x1b95d20832418609803c81540a2028,49,0x1a00820100037807a002e04a401b812502a601b802780a400f601f80a90089010401fc03a808f02b605080a0013d00a0015804380f601e203cc07b80f80288024804980ad01a203d406d0133007003140658156027404ec087013c⟩, ⟨0xdca69041920c305682a40c2051,6,0xa980a102a4020803a8087⟩, ⟨0x37280fd07083401920c305802b4152070,2,0xaa80a1⟩, ⟨0xd20832418609803c81540a2028,67,0x68020000a00d404a007f810a00d6019c06f815302a401d80af00ce01da02640ae801e00fc006003e815400a4039402a8021028400dc013803300a8009404880ac00a0052407c813e02b800c0087013a027804ec0058029010e03c407980fa006203d407d80fd012602b4068808a02a2032c05d815601b404cc01c00c5⟩, ⟨0xdca66f04b024807f03841920c305482740e2051,42,0x5d00d801a402f806f80ca01cc02bc08d00e7023201a80940125021401ac0a980cc00cc01e003f00760100021c07880f301f003d407d80fd012602b406880cb0176036809980d5016803e407d00c7⟩, ⟨0x6e5337825812403f81c20c906182a413a051,16,0x24402c807400d702bc02840b0008701f003e807a80da0266032c06a80b4⟩, ⟨0x37299bc12c09201920c305482740f2051,16,0x2a60284033008200ea02640b08149010e03d407e8093015a034406d0133⟩, ⟨0xdcae6e84ba25804301e4082019,5,0x1c003a04400a30145⟩, ⟨0x7e83c41c00c906182c015a0a9038014408003a,30,0x478075028401c00a0004c01de04140a780e001ec03c407980f701f003d404980ad01a2050c07f0138026c03f009301220164035c04380b4⟩, ⟨0x1a4008c030c1720a904c01600a201f,15,0xfc0208009008c002c014813601f8005c01781370272034401880ad⟩, ⟨0x372a0f107003241860b805682a40f20700288100074028,10,0x418035021802c80b200d7010e035401c00b4⟩, ⟨0x372a27e12403f819e0cd064830c1820b8054828013a0700288130080028,37,0xcf029a010c0730040017c016009100b900d402c008d0118024204c008e011902520498094012500d6037c066810c010e03c407980c6019602ec05a00a4019203680998038⟩, ⟨0xcde66e84900e006a03241860b805482740f207002c0144050019,67,0x39801f001a00de034c0610045017c0404036006b0162048c09901260236047c08e80a8009004340b3807300f001f80a1007f00ea03240170091012a011c02780a201460598052008701ec03c407980f701f000c407a80fb0126034409c013601f8029c06580bb01b4014405a009d022405180a2816302c404cc01c00ad⟩, ⟨0xcdd046013008603c81600a2035,3,0x10400d0017⟩, ⟨0x19ba08c02600b005502880e003e019,7,0x280020010001c0058029⟩, ⟨0x6a41f00d4068030c1780b805a829013a0940260100074034,20,0xd2012408481040216040401f011e0264046c08b011501ec02b407880c0027004d807e00cb⟩, ⟨0xcf409201f00d4064830c1700b705a82741280710288100068028,26,0x85006f01ae035001b002b02d601f803b0080010e014401780d501680100069002c01a202ac0568031019003680998038⟩, ⟨0xdebe7a054024807c03501860b805b82d413a094044014409804001a00a002c007,26,0x2d807e020001bc00200d4006400ac0b580100016021c028802f01aa0100069002c01a202ac0568031019003680998038⟩, ⟨0x372b9e813f09904901a807083241860bc05c02dc14809d04a01c0080028,32,0x23a012405c00ee0198011c02780e101ae035001b002b01ea04e009b00fc019602ec06d013300a200bc06a8038016800b006880ab015a00c405200c7⟩, ⟨0xcf409201920c305c02dc16a09d03c81540a203901a00a0032015,42,0x8080ce007c02e0099011b022a05b803f007402da031c0b400a402d800000088002002603d8053808a017602d000f0146028a058c0b10135005e0100069002c01a202ac0568031019003680998038⟩, ⟨0x22107c03901c20d405e02e016a0a404e8250118034,7,0x404067003e017004c808d80c7⟩, ⟨0x6f074281a807083241860b805b82900e006402b014407c028,33,0x81015203fc01e008b0120028801d800f01ae035001900360056004007b00f701f803d407e809301aa02d0016013701a202ac0568031021e051804d8038⟩, ⟨0x342824806a03241860b805b829013a07903801900b005602880f8050019,29,0xa20116035c07f80b20166049008b817102d0021c07b00f101e403dc07a8093005e02d00a281620058034405580ad006204d409b8038⟩, ⟨0x1b95d9106a41b80c305e02e013a08c03c81c40bc05102000e8032005,28,0x1dc0124026001900e201c8001806b023c049808b01150052021c07880f301ea050c07f0138026c03f00658111028c051403b00a5⟩, ⟨0x32418609803c81540a2028,69,0x10a00de035c06a0036005605cc061007e02d801d80400172013800040000005002a005800a000602de011000d816a0190034801f804002d205940b1810e028c05140b1001e01680354012001700a200b00178135026e04e40af80bb018c0558007000b005203d806880f8006203ec05580ad026c03f005380da026600e0062808a⟩, ⟨0x12403201860ba05c02741180710288100074034,35,0x484094004900d603b8066008f007a0508025805000e4050002f005d00be01d80318082010e03d807880f301ee03e007a80fd012602b4068814301fc04e009b00fc⟩, ⟨0x1b95d3768fc1f00e106e03501a00c805e02e817009d04c018008003a,11,0x40c0620097012c04b00978120009203b802580c7⟩, ⟨0xdca89904b00f807083701a80c806182f01740b80580274130070028813008003a,25,0xe300f601a0083806400c201c4027805e02ec026c0438138026c03f00a20092012602b406880f501b404cc06280a4⟩, ⟨0x1a6f0700320186051,13,0x8f028401880a0005e027a03d807b80f801ea024c05680d1⟩, ⟨0x6e574dc0e0068030c1780ba05c02b413a070030013008003a,24,0x242012409400f000dc01cc0518142012a023c07b00f101e603dc07c00f5012602b4068809d009604e009b00fc⟩, ⟨0xdca89904b00f806e03501900c305e02e81700b70580274130070028813008003a,32,0x242016009400e200d601bc039007e00be01fc0310179005c012c0bc0177010e03c406880f3006203ec0a180fe027004d807e00bb01b404cc06280a4⟩, ⟨0x6e544c825807c03701a80c806182f01740b805b82c013a098038014408003a,20,0x11e05080bb014000bc017c03a806002f4021c07b00f701f003d404980ad01a204e009b00fc⟩, ⟨0x372a0e0064030c1780ba05c02b413a070030014408003a,15,0x17c0a00060028405e4047808701ec03dc07c00f5012602b40688178⟩, ⟨0x6e544c825812403801900c305e02e817009d03c81c00b8058028810007401f,24,0x294039004180a900de009803e007e00be023404d007f00c401d40be0087028603f806d0133014804440a30145⟩, ⟨0xdca89601a80c806182e81700b705a82c014809d04c01e40b005102000e806801f,26,0x30007100bc0124041811d021805c006700cc02fa030804a017b01ec04e009b00fc014e01000ba80bb0190036809980c5⟩, ⟨0x6e5337426412c09201900c305801c00a2040,27,0x1a007600e3009a019804c806400c2018003100a1005a0174043803101ea03f404980d1027004d807e00da0266014405680a4⟩, ⟨0x1b9512c03841a80c806182e81700b5054827413007902c014409804001d00d806801f,17,0x152019801100bb817e0190034809b00fc014e01000ba80bb01b404cc06280d5⟩, ⟨0x337425807083501900c305c02a413a09803c81600a204c02000d806801f,29,0x14b02180528078015900b40030042003f0300021c09b00fc028603f80068017014805fc06a8175017603680998051015402b402000c5⟩, ⟨0x6e5748025806a03201860ba05c02a413a09803c81600a204001d00d806801f,10,0xbf00d2008800fc09b00fc01b404cc06280d5⟩, ⟨0xcdd09601a80c806182e015209d04c01e40b005102000d806801f,17,0x18100c005e002f00ac030405fc06a804002ea02ec06d013300a202a805680c5⟩, ⟨0xcdd046018609803c81540a2028,47,0x38c03d814a00c8018403000ee02f0013c02f013e027a00d00150183014805d400d801d008c01000b50169010e00c405581440124024c06880f5011405d005500510040007800b80ad017600880a880fb01b404cc01c00c5⟩, ⟨0x66e818609803c81540a2028,49,0x1030188025c04b0106025c04ac0738127024a0330063814e00cc02640a100a10292018003100630122051402e0108028c04380c200220154021c07b00f701f003e807a80fb01fa024c05680d1014e03680998038018a02280a88174⟩, ⟨0xdca69041900c305d02c015a051,29,0x14701c60278034007d00cc0508014005400c20180031809100a0017407c813e002000a404380fa01ea03f404980ad01a204e809d8084⟩, ⟨0x1a4112c09201900c305802740aa051,52,0x1d60108073004001940360032011a01ce046407181480198049c094012500f605280a900a400da041c063806100c00188031803a02f0017809e805000ac061804200bb0196021c07980f801f4050c07f01440124024c05680d101ea00e406d0133⟩, ⟨0x1b95d2089741900c305802700aa051,27,0x19403d8152020e0540030806000c600e80bc005e027a021002800ea00ac021c0a180fe0288024804980ad01a203d401c80da⟩, ⟨0x18609803c81540a2028,53,0x7a025201900928040029c004802680a1014805080a6005302a001840318091030c01740a480f90310007800c0023030e035401b8030027404ec09c8137005e06140ba01510114021c07d003101ea03f404980ad01a204e009b00fc01b404cc01c00c5⟩, ⟨0x34dc1ac076030c1760b505802b4118028,9,0xd2017400a807480d900a6034401880fb⟩, ⟨0xdca09201900c304e01e40a2028,44,0xf202f407380b603140398032007a023404a4094012501bc02f006d814e00fa019804c80a101480508030806000c4018c048805d029203e409f0087016e030007c00fa01ea03f404980ad01a203680998038⟩, ⟨0x1b95d3707001e20c305a82600f2028,26,0x2c80dd01ac03c0017004b02c6005c01781370272014001500ad01a200c407d8138026c03f006d01330070031402b00ea⟩, ⟨0x4ca0f1066832018609c04c01e40a2028,32,0xca01ec083815000c205e002f013d0318048409400de00dc01dc04380f101e605100490093015a034407a818b01b603680998038018a03980530134⟩, ⟨0x1b95d378330190051,3,0x180038805e⟩, ⟨0x265078832018609c04c01e40a2028,55,0x37008600f0011e030c040804b003e02380b18169002e00bc0990113025404dc090811d02720630028018e01100508043018d01cc010007b00f101e803dc07c003101ea03f804980ad01a204e009b00fc014e0368099803803120158075010e028c05140c580c5⟩, ⟨0x1ac806603200c2051,4,0xbe01c80310075⟩, ⟨0x1b95d3703c41c20d506182d413e09803c81800a2028,34,0x4b810201a0021408600dc025e048409000dd0318021c06d002e01f603c00258163002e00bc09b813900a003440188133018a00e00568056027004d807e00ea⟩]
def os : List (Nat × Nat) := [(345,0x372ba4107e83841a80c3056827413007902c0144098019), (346,0xd3788802000ec07083701a00cf064830c1600a004601c00c003a), (347,0x372ba41070832418609803c81540a2028), (348,0x1b95d20832418609803c81540a2028), (349,0xdca69041920c305682a40c2051), (350,0x37280fd07083401920c305802b4152070), (351,0xd20832418609803c81540a2028), (352,0xdca66f04b024807f03841920c305482740e2051), (353,0x6e5337825812403f81c20c906182a413a051), (354,0x37299bc12c09201920c305482740f2051), (355,0xdcae6e84ba25804301e4082019), (356,0x7e83c41c00c906182c015a0a9038014408003a), (357,0x1a4008c030c1720a904c01600a201f), (358,0x372a0f107003241860b805682a40f20700288100074028), (359,0x372a27e12403f819e0cd064830c1820b8054828013a0700288130080028), (360,0xcde66e84900e006a03241860b805482740f207002c0144050019), (361,0xcdd046013008603c81600a2035), (362,0x19ba08c02600b005502880e003e019), (363,0x6a41f00d4068030c1780b805a829013a0940260100074034), (364,0xcf409201f00d4064830c1700b705a82741280710288100068028), (365,0xdebe7a054024807c03501860b805b82d413a094044014409804001a00a002c007), (366,0x372b9e813f09904901a807083241860bc05c02dc14809d04a01c0080028), (367,0xcf409201920c305c02dc16a09d03c81540a203901a00a0032015), (368,0x22107c03901c20d405e02e016a0a404e8250118034), (369,0x6f074281a807083241860b805b82900e006402b014407c028), (370,0x342824806a03241860b805b829013a07903801900b005602880f8050019), (371,0x1b95d9106a41b80c305e02e013a08c03c81c40bc05102000e8032005), (372,0x32418609803c81540a2028), (373,0x12403201860ba05c02741180710288100074034), (374,0x1b95d3768fc1f00e106e03501a00c805e02e817009d04c018008003a), (375,0xdca89904b00f807083701a80c806182f01740b80580274130070028813008003a), (376,0x1a6f0700320186051), (377,0x6e574dc0e0068030c1780ba05c02b413a070030013008003a), (378,0xdca89904b00f806e03501900c305e02e81700b70580274130070028813008003a), (379,0x6e544c825807c03701a80c806182f01740b805b82c013a098038014408003a), (380,0x372a0e0064030c1780ba05c02b413a070030014408003a), (381,0x6e544c825812403801900c305e02e817009d03c81c00b8058028810007401f), (382,0xdca89601a80c806182e81700b705a82c014809d04c01e40b005102000e806801f), (383,0x6e5337426412c09201900c305801c00a2040), (384,0x1b9512c03841a80c806182e81700b5054827413007902c014409804001d00d806801f), (385,0x337425807083501900c305c02a413a09803c81600a204c02000d806801f), (386,0x6e5748025806a03201860ba05c02a413a09803c81600a204001d00d806801f), (387,0xcdd09601a80c806182e015209d04c01e40b005102000d806801f), (388,0xcdd046018609803c81540a2028), (389,0x66e818609803c81540a2028), (390,0xdca69041900c305d02c015a051), (391,0x1a4112c09201900c305802740aa051), (392,0x1b95d2089741900c305802700aa051), (393,0x18609803c81540a2028), (394,0x34dc1ac076030c1760b505802b4118028), (395,0xdca09201900c304e01e40a2028), (396,0x1b95d3707001e20c305a82600f2028), (397,0x4ca0f1066832018609c04c01e40a2028), (398,0x1b95d378330190051), (399,0x265078832018609c04c01e40a2028), (400,0x1ac806603200c2051), (401,0x1b95d3703c41c20d506182d413e09803c81800a2028)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 345 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x42b210105a7d13de9d94e7869434719e0cce65e32d1908b765ac2d59630b165792bb95ccabc52729293ec9e04da25592a893e49723c11cc8ac45322811348624221f60eac75439e1c38d846aa3201720b4050226a12907dc3e81f20f4879832617b09a024c092016 else (if page<2 then 0x5a42d15688b425a0acf1658b0e580aba55d0ae55712b815beadb56a2b39596abc55daacd556aa554e2a6d528a5e52e296d4b2a5852ba95949aa4b51aa6f135a9a84cc25a92c49554a5a50d2788fb47ca3e11b88d846a23491a28d0467a33514a88643921c50bc859 else 0x7af3d59e9cf2d790bc51e24f0e7843be5deaeeb767bb39d58eab7553a89d20e4d7263909c28e0e7043755b86dc06dfb6e9b5ada36cf35edad2d0666eb32996ccb5656b2a590ac6d620b06182abfc5faafb97b0bc85e12ef976ebb05cb2e55728b935c82df96f8b4a)) else (if page<4 then 0x93b487a43b21c90dc85e42d21590a484e42520d90648164091fd8fd47e23ed1f38ed475238b1c08dfc5f22d51608afc5662a51508a5c52a27f13e89e44ee26913289344362150ec86dc30a14707282b41520a104f825c12208f0468224101ffcffa7fabe89f28f71 else (if page<5 then 0xaa6d52aa8f545aa1d50aa83540a9fd4faa7951ca87d3e29e54eba6ed3729b54cba6552f295f4aea5652aa9534a1a50527a92148fa475236919485a37d1868ad455a2a514a8a3437a19d0ae7fb3a99be4d5668334099f4cca65d30597ecbee5eb2f49644af657529b else 0x15c2ae056f2b755b3ad956c6b615acad4d6a2b4d5a4acd565eadf56dab5d586ac1552aa8d542a9f54e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 7, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 327) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg327 : ∀ k : Fin 3, 5474 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 5525 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (327+k.val)-5474) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 330) : 5474 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5474) := by
  have h := origin1Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5474 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-5474) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5474+(i-5474)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-5474) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg330 : ∀ k : Fin 15, 5525 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5571 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (330+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 345) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5571 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5525) := by
  have h := origin2Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5571) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-5525) := by
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5571, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs327 : i < 327
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs330 : i < 330
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<5571
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5571 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5571) hj
    change Sat f (wantedMask (i-5571))
    rw [q]
    exact outGood f good _ hj
