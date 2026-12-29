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
def ws : List Nat := [0xd37663814403a011002800c004, 0x66e800c004, 0xe806402a005, 0x2a806402a005, 0xdeb821808c02600b0038010007, 0xf806402e007, 0x2b806402e007, 0x33815c08e007, 0x8c02600b002000c8058028008, 0x8c02600ae0380100064028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x46013005802b81540760380110080032008, 0x1b0a08c03681ac0d404c01600760380110080032008, 0x11804c01e40aa0350148080032008, 0x9402a00f206801a80b4052008, 0xa2009, 0x8140b403a00f007002400a, 0x67a014400b, 0x353400b, 0x8240b803c010007402800c, 0x8300b803c010007402800c, 0x6f5c0b803c010007402800c, 0x49012c05601f40d806001800b404800c, 0xa200d, 0x9702b80dc03001780a804c00e, 0x342d9e905701b807600e, 0xa200f, 0x3534013, 0x2a8074032015, 0x2a80d4032015, 0x12a015, 0x2b807c032017, 0x1c20a20508100044018, 0xcdd026010c018, 0x342d98e0618288130018, 0x3c80e4052019, 0x3c80e406a019, 0x3c80e406e019, 0x3c8104072019, 0xd3766f331a0a201d008803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x3e01d, 0x1e80d405a01d, 0x2080f405a01d, 0x3e80f405a01d, 0x3e80f406a01d, 0x3e810407a01d, 0x13a01d, 0xcdd663413c01e, 0x685b31c11806182600f205802b814405201f, 0x13e01f, 0xa2021, 0x69bb31a0a805100e8050022, 0x33d19b90540288050022, 0x69bb31a0ac05100e8058022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x1a80b4052025, 0x1a40ce027, 0x648224076028, 0x4b2028, 0x3c81a40ca029, 0x3c81c40d2029, 0x5c82a4112029, 0x7482e4152029, 0x5681b405a02b, 0x4001d80c105c02d415a0a9050023008002c, 0xd0b67a415802c, 0x4ba02c, 0x3e80f406a02d, 0x1b95070837419a08003a01b006a02d, 0x3e810407a02d, 0x1b95d646a6c1e20ed056815409202d, 0x3e81b409a02d, 0x3e81b40ca02d, 0x7682c415a02d, 0x7682f415a02d, 0xd0b67a415c02e, 0xdcae9bc1e008003701b00d0030, 0xa2031, 0x19bb06002d0080034, 0xda03d01780b805a8290128034, 0xd20684c168034, 0x4ca034, 0xcdd046013008602c0144070035, 0xd20684c16c036, 0x5e010007903a01a00b0038, 0x5e010007903b01d00b0038, 0x380100060823c07a039, 0x25c12401e40c0039, 0x172039, 0x69c34821c008002e81700b5056828008003a, 0x34dda3f06002e808003a, 0x3725a9ad3683680b403a, 0xd37690417403a, 0xd38690c17403a, 0x66e810c03b, 0xdeb03981c803b, 0x372a03b, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x26412e09200c0040, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x7002000c105f02f0140040, 0xdcae904180040, 0x3729a6d06d03200b4048, 0x69bc190048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1c40a2049, 0xd6304001fe0f1070834019a0c3038018009c04c, 0x1ac8067033009c04c, 0x2000ff078834019e0cd06181c009e04c, 0x3729a6d06d03300b404c, 0x2000f1077034019a0c305802b40e004c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0xe603c41a00cd065031015a04c, 0xe603c41b80d0066832815a04c, 0xa804fc26412c092015c04c, 0x15007841e20d0066832418604c, 0xdcae9bc19804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1c40a204d, 0x3e81740aa04d, 0x97019a04d, 0xe703fc1a00cf065031811c04e, 0xe703b81bc0d0067832818c04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd6569bc19c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x4fe04e, 0x1c40a204f, 0x6e502000ff06181c00c2051, 0x1c40c2051, 0x3881b40d2051, 0x10107f830c0f2051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0x3729a6d06d03500b4054, 0xd7a6b1c1a8054, 0x6b701a8054, 0x3e81e40ea055, 0x1b0a06d03580b4056, 0xd7a6b741ac056, 0x3c81dc0ce057, 0x6bd358e17806b035010007d03c81a00ce058, 0x5e010007903b01d00d0058, 0x1b2059, 0x1a6f06d01980c805a, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x1ba05d, 0xf004001c20de06e0340140060, 0xdca0380186060, 0x1b95d85830c0cc064, 0x1b40d2065, 0x3e81c40da065, 0x6e4f66fa6f07301e40e2069, 0x1d2069, 0xdb203a818606a, 0x372a06b, 0x1de06f, 0xf804001e20ec0740340160070, 0xf804001e20ee0760340160070, 0x6d9c162070, 0xdca03c0186070, 0x7c02000f10770334192070, 0x7c02000f107703a01a0070, 0x1b0b07803981c8070, 0x542070, 0xdca82040f2071, 0x3781b9307e03e0102071, 0xdc96d941e4072, 0x372a073, 0x1ee077, 0x1f2079, 0xdeb6e4c0fc07c, 0x6e541f807c, 0x1fe07f, 0x3370086, 0x186087, 0x8c41a00b00500238118088, 0x3900e80680324186088, 0x324152089, 0x748364192089, 0x8741b40ba04f027012408a, 0x8841b40ba04f027012408a, 0x8a01b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x8c41b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x37413a08d, 0x33415a08d, 0xe703b81bc0d0067832818c08e, 0x33c13e08f, 0x14208f, 0x33c15e08f, 0x186093, 0x19406a0270130095, 0x37413a095, 0x6e83641aa095, 0x7601f00d906b0350190098, 0x492098, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0xcdd663413c09c, 0x3b80fc06e835019809c, 0x38414209d, 0x6082f415a09d, 0x70837419a09d, 0x38414209f, 0x7f830417e09f, 0x7f83841be09f, 0xcdd66341c20a1, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x4b20a8, 0x6082e416a0a9, 0x7883a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7301e20dc06803341860ad, 0x7883b419a0ad, 0xa804fc26412c09201980ae, 0x7f83bc19e0af, 0x7f83c41de0af, 0x15007c02000f107703a01c20b0, 0xa801e20b1, 0x4ca0b4, 0x1fe0bb, 0x8a02000ff07b03b81bc0be, 0x3fc1de0bf, 0x18a0c3, 0x18e0c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0xdca6c2c1e40c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x7083641aa0c9, 0x7083641ae0c9, 0x4fe0ce, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0x7083741b20d5, 0x7a83741b20d5, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0x1fe0fd, 0x408119, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x422129, 0x37ae12d, 0x37ae12f, 0x428179, 0x37ae179, 0x442195, 0x4421b5, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4401d9, 0x4501d9, 0x45a1d9, 0x4421dd, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x9704b0248, 0xa804b8258, 0x337598f, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3535a6f, 0x3729a6f, 0x3539a71, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x366db0b, 0x3781b95, 0x37adbc1]
def ts : List Step := [⟨0x6e501860ac04c01e40b805502880d405201e,34,0xa802c0070004403201140224045c00f000e0030004001a80fe01fe040c009801c0046050c0a6814f0140040408100a2018003f401d003b029005240a580e6⟩, ⟨0x1a6e06182b013005c02c01540a204101d00e003c019,16,0x226002800a001d005a00a001c0018002000d4081803a0290052401d80e6⟩, ⟨0x1b9407f83341860ac03c81c00a204c,68,0x22e0030032015600d001580aa8034018c038405180a4021e02cc09e00c801d60494094012401d200fc02e00fb028203b0008003501fc032406a00ff01ec027803f00b501b2008c06d0143029a00e801d81480292052c04a810701320420037007200e802c40a780a00128041404900a5011c024405100c001cc040408100fd⟩, ⟨0xdca03fc19a0c303c81c00a204c,68,0x6c003c0320118022e0454005001e004a015803e80e9008e03ac05500fb015c049009f012a025803c803d80ef00f0055c0848076012a008c06c810701b401b80390074002000d404a00fe01f203f007f8103020a02780490143029a053c05001010204028806000fd007405200a4814b0076039807a00b1016a02940470091⟩, ⟨0x6e501fe0cd06181e40e0051,29,0x12e0274021c057810a021603bc04580ec010402140ac009401f403f00a780a00202040805100c001cc03f407a00b1016a02940470091⟩, ⟨0x37280ff06181e40e0051,83,0xd800780640230045c08a800a003c009402b00f001a603a406080ce008e03ac06200aa01bc03ec05980a4024604f809c00c8026c04b80988130026404bc043810a0216025401180d90116023008380da0104024c03b8159014a023807a00b1016a004001a809401fc032406a00fa01f803fc0818105022203d804f00920122050c0a6814f0140040408100a2018003f401d01480292052c01d80e6⟩, ⟨0x1fe0f106f034019e0cd06182b409c04c,8,0x25c04a4043807b021603e407d00fc⟩, ⟨0x37280ff06182a00f205c02880e805a01e,43,0xb800a00bc0226045c0050024003a00d801400600030004001a8103017c027801180da028605340a780a00202040801d003b029005240a58095020e01b80398092014a023c0ad00fd020a028806000e6⟩, ⟨0x6e504ba1cf07f830c0f2051,64,0x1a009008b803e00c8057006180c101a200d006300e10146013803c807a019004a8099012f002000d404a00fe01f2032406a00fc01fe03d804f008b011a041c084002301b401b80398105012402940478143029a00e801d81480292052c02380cf01d80204041815a029e028008081020144030007300fd⟩, ⟨0x342c0c305701b807600e,6,0x1c801a00c60300073003b⟩, ⟨0x372825d07f830c0f2051,48,0x27004ac052007901c2037401c8145028e01840af00d101a403c40568086010e057406780ec0036025007c80fa01f800ec08180f6012205200a4814b0102020c085008b011a053c05001010204028806000e601fa0294047815a⟩, ⟨0x8003fc1c20dc068033c19a0c3050018009c04c,12,0x196021803c8130025404e009b80a401f203e807e010a⟩, ⟨0x37280ff06181e40a203a,65,0x59013002dc08d80bc02a8045808b800a003a00a8070816001ca00e40a2814700c0018400800350128040c05f011101ec027805d80910116023404080830046050c0a6814f01400404081003a007605200a4814b012a041c02e0041007e05000af80d901b401b803980a20180039808280fd01240294047815a⟩, ⟨0x1b9407f830c0f2051,40,0x22e0030032016100b8057c04c809500460364084010701b401b80528073011e05680a1814d0074053c0a400a0029204040a58010006a03f807f8102007603f408280a20180039804f0092⟩, ⟨0x34dd9bccc7030c0aa03a00c805c02a00a,8,0xa00a0000001d0006039801d8103⟩, ⟨0x35e80e106c83240ac054,4,0x134025c0840107⟩, ⟨0xd3704001fe0e106c834018606002a013809804801d0070032017,25,0xe102c00200045007002c80080014002a00740520031014c029c054008300e5007205140a3806101ec039801d8103⟩, ⟨0x34dc0ff070830c13007903881800a2038,48,0x21a058004b0080011405340380164000c0000001016502c6002c0050010006a025004f00920122045c0aa0153007401cc0468083002403940818023028400e40a2814700c200ec0a4006200ca05880a6014e02a0041807b00e6⟩, ⟨0x1c108003fc1f00f507083641a00c3050018009c048,15,0x22808500700148041c087010c01fc05400830111027e047c09c8121⟩, ⟨0x19bacc6878032810007f83841b20d004c02540c001d,8,0x148035c07200d5006400c401580e5⟩, ⟨0x1a6e07f838418609803c81c40c0051,63,0x1d408500790148033006b002a02d001500b381390254047808e8121023e01a407680e700aa0160076005f006c0094013005c004e009002e81660046036404a00f901f805180a20104012402ec048814800c405300a70150020c01cc04680830284039401c8145028e018407b006502c4039801d8103⟩, ⟨0x6e5758e0d606a030c0fa07903881b40b0051,15,0x27005300900150041808e015402a602d8050014f0144030007300fd⟩, ⟨0xd3703fc1c20c303c81c40c0051,56,0x1c601b002f803000ce01980b5012202640218068802a01ba0384051809802c00258040008a029a01c006d00db01b805a40728039028a051c030809401cc03e807e003b0206054008301460288041007b009e0124024403280bd022205500a98073011a020c05b0162⟩, ⟨0x3fc1c20c303c81c40c0051,92,0xa600a802a00e3009400b806a80c600cc013c074004901c2028c086007a00f203dc09f812a023c0474098012f010e02b4028815b019e03b002380ba00b8017404e80590152054804c00a001b205a804b014f0214042008380da029a01fc044806f029405ac05b0083011a01cc029009401fc03e406480d401f403f007f8103020c054405080a20180039807e80f6013c024805d8091017a044405c00b9020402ac0560100023805500a98162⟩, ⟨0x2000fc07c03c41dc0e106f03641ac0d4068033c18609f04e02600e0060,16,0x1bc02c805200d8027c04e009a0136026204c009780d001a2038807d00fc⟩, ⟨0x1a9bd3783fc1c20d606a033c18609c04c01e40c0051,36,0xfe020805900d8011004ec099812f018c05b4085810a0128032406a00fa01f80540083011101ec024805d809102c402d0050014f029a028806000e601fa03fc07f016c⟩, ⟨0x5400f106803341920c305d027813804c,12,0x1d801ec07d81290248031406300f90192035007e00fd⟩, ⟨0xdcae90444010007f83c419a0c906182800e003d,14,0x36006d009403e002380b201f604ec092011f017a044405a8067⟩, ⟨0x685b3d224805601f40c003d,6,0x2b00680090012802300ec⟩, ⟨0xdcae90439a10007f83e01e20e106c83581a80cd06182600e003d,11,0x3600b80134019004a8095812d0192035007e80f6⟩, ⟨0x1a9bcf483fc1c20d606a033418609803c81800a203d,40,0x2dc0228070808201dc01ec0b9009401f203f004900bb012202d0050014f029a028806000e601fa03fc07f016c00c2051c0a2817101b205200310065029805380a8010601ec02f40b10111⟩, ⟨0x1a9bcf483fc1c20d606a030c13008003c81800a203d,70,0x36805b0094030402c8047018802a807d80f3024604f8091012e026204c806600df010e05b8085810a011401bc041007100fe05cc0b88061028e051404a00fa01f802780490091023805500a9814800c401940a6014e02a003d805a80d90130025808300bd02c4044405a00b0022002800a7814d0144030007300fd01fe040007f016c⟩, ⟨0x6a6f3d02a00bc04001fe0f107083641ac0d4068030c16009804001e40e804e,27,0x9001b805901d602a807980d8027c04d00988130010e042c085008a01f403f005f8150020c027805d80220072039801d80c0⟩, ⟨0x1b0b08003b81a00cd064830c0e004c,13,0x12701f604f807600b200f002d405a00b0022003fc08000fe⟩, ⟨0x24803e818007a01d,6,0x2b0068008e00bc018002e⟩, ⟨0xd4d83fc1c20d606a030c13008003c81800a203d,57,0xca003e04b40040079004003840668029005405dc040008202ea0088072803902e8019c0080035012803e407e003b0206054004f00920122045c08e015402a602d406c8098012c02f40b10111016802c008800a00144030007300fd01fe040007f016c0134053c0a68106⟩, ⟨0x6e5758f9ba06b035018609804001f40f206d03001600a2016,30,0x2003d000e0270053004d0002011c001805c0010002c00d8010006a045c08e015402a6036404b00a00144039807e809a029e041801100c0⟩, ⟨0x6e5758f9ba06b035018609804001f40f206002e01600a203c,17,0x16003a00a401001790044006001a80c00134053c033015402a6026004b0106⟩, ⟨0x34de17806182000f207403681600ae038,9,0x9f014e026c02c805a01fa028806000e6⟩, ⟨0x1a9b07f83581a80c304c02000f207003001700a203c,61,0x1900a000f407900ad013801e005300800088013402600ec008e01700bd8061028e051401c817a00cc014800d8094007602780490091023404700aa015302900188032814c029c054007b00d90130025805e8162022202d005801100140028806000e601fa03fc08000fe0134053c0a68106⟩, ⟨0xd8584001fe0e106e034019a0c305681c00c004c,19,0x29009c00c8021e04ac096807800f8032406a00fc01fa03d805a00b0022003fc08000fe⟩, ⟨0x6a6c1fe0e106b035018609804001e40c0051,39,0x298020009b00b2016801f805c028003b00be80800108028c0be01780128054004f0092012204700aa015302d8036405000a20180039807e8098012c02f40b101110134053c0a68106⟩, ⟨0x685b3d224809602b00fa06c030014406a029,5,0x3c002e01180290018⟩, ⟨0x2000f1066830416a0ad054828008002c,4,0x8a033c07780ea⟩, ⟨0x1ac712e03fc1c20d606a030c13007903601800a2040,58,0x6c00fb026a0498090812000bc05fc075006d028e051401c802100ae003807a805601d200fc034005c0280004001a803b013c024805d8091017a044408b811902a8054c0a4006200ca05880a6014e02a003d805a80d9012c041805a00a0029e028806000e601fa03fc07f016c⟩, ⟨0x3820f807883641ac0d4068030c152098,8,0x18403ac06180d8026a04980908120⟩, ⟨0xd38690438010006082e816a0ad054828008003a,2,0x2f00ea⟩, ⟨0x1b0b0e004001fe0d006183041700ad05001c008002d,19,0x4f406380af01c603e002780e000d601a806480d401fa03d805a00b0022003fc08000fe⟩, ⟨0xdcaea6f4de25d11484001d00d006182200e0055,23,0x12c03780ae018404f40930150020c02d005801100140053c0a680a20180039807e80ff020003f802380ec⟩, ⟨0x372ba9bd2089742000ff07c03641ac0d4068030c1520a004c01c0080029,36,0xd803e002780b3015c04f009280c201b004d00c2804200860610036806101ec019404b010601600440080004701d8060805a00a0029e053405100c001cc03f407f80fe⟩, ⟨0x685b37411806182600f205802b81540a2029,10,0xe80290012009001980220284004001a80c0⟩]
def os : List (Nat × Nat) := [(341,0x6e501860ac04c01e40b805502880d405201e), (342,0x1a6e06182b013005c02c01540a204101d00e003c019), (343,0x1b9407f83341860ac03c81c00a204c), (344,0xdca03fc19a0c303c81c00a204c), (345,0x6e501fe0cd06181e40e0051), (346,0x37280ff06181e40e0051), (347,0x1fe0f106f034019e0cd06182b409c04c), (348,0x37280ff06182a00f205c02880e805a01e), (349,0x6e504ba1cf07f830c0f2051), (350,0x342c0c305701b807600e), (351,0x372825d07f830c0f2051), (352,0x8003fc1c20dc068033c19a0c3050018009c04c), (353,0x37280ff06181e40a203a), (354,0x1b9407f830c0f2051), (355,0x34dd9bccc7030c0aa03a00c805c02a00a), (356,0x35e80e106c83240ac054), (357,0xd3704001fe0e106c834018606002a013809804801d0070032017), (358,0x34dc0ff070830c13007903881800a2038), (359,0x1c108003fc1f00f507083641a00c3050018009c048), (360,0x19bacc6878032810007f83841b20d004c02540c001d), (361,0x1a6e07f838418609803c81c40c0051), (362,0x6e5758e0d606a030c0fa07903881b40b0051), (363,0xd3703fc1c20c303c81c40c0051), (364,0x3fc1c20c303c81c40c0051), (365,0x2000fc07c03c41dc0e106f03641ac0d4068033c18609f04e02600e0060), (366,0x1a9bd3783fc1c20d606a033c18609c04c01e40c0051), (367,0x5400f106803341920c305d027813804c), (368,0xdcae90444010007f83c419a0c906182800e003d), (369,0x685b3d224805601f40c003d), (370,0xdcae90439a10007f83e01e20e106c83581a80cd06182600e003d), (371,0x1a9bcf483fc1c20d606a033418609803c81800a203d), (372,0x1a9bcf483fc1c20d606a030c13008003c81800a203d), (373,0x6a6f3d02a00bc04001fe0f107083641ac0d4068030c16009804001e40e804e), (374,0x1b0b08003b81a00cd064830c0e004c), (375,0x24803e818007a01d), (376,0xd4d83fc1c20d606a030c13008003c81800a203d), (377,0x6e5758f9ba06b035018609804001f40f206d03001600a2016), (378,0x6e5758f9ba06b035018609804001f40f206002e01600a203c), (379,0x34de17806182000f207403681600ae038), (380,0x1a9b07f83581a80c304c02000f207003001700a203c), (381,0xd8584001fe0e106e034019a0c305681c00c004c), (382,0x6a6c1fe0e106b035018609804001e40c0051), (383,0x685b3d224809602b00fa06c030014406a029), (384,0x2000f1066830416a0ad054828008002c), (385,0x1ac712e03fc1c20d606a030c13007903601800a2040), (386,0x3820f807883641ac0d4068030c152098), (387,0xd38690438010006082e816a0ad054828008003a), (388,0x1b0b0e004001fe0d006183041700ad05001c008002d), (389,0xdcaea6f4de25d11484001d00d006182200e0055), (390,0x372ba9bd2089742000ff07c03641ac0d4068030c1520a004c01c0080029), (391,0x685b37411806182600f205802b81540a2029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 341 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x34a1968c7e5ec2dd96b0b5657e2bc95ccabc4fe27393689a04c225e92e49704b725712a892e49222b114089a4462110fb079439e1c38d846b833c1900ba85b82d014f0a4051828b14189f84b825210a07e43ee1f60f907a43d01e60df065432617b049824402c00a else (if page<2 then 0x56fab615a8ad15672af1576aa554daa5d52ca8f52e29654b0a5752b29353789b24d726b534e9954bda5c52d495849e23f11f68f446a234919a8c4459a2a915088642f21650ac8404132014ffe7be3c59e28ef276e3b29d64e9e74b39e1cdce3670a3801bd8dda6e7 else 0x7263859c1ce0b70437d1bd4dda6e3370db80dba6dc36b9b5ada46cf366daf6d696aa3541a96d1268733d596ccad636b105830c15600afb97b6bda5e9af29784bbd5d92ec1754b965caae51720b845bf2df5694b455a22d09682b3f59f2cd1600aeb574ab955c4ae0)) else (if page<4 then 0x90a484e42520c905c8164091e98f2c72e2f916c8b3c58e2c11528a5451a27f13b893443620d0db861428e119072834c18209f04782240f206902f816c0a1ffcffa7d9be89f26f717ab3d41e9cf47796bc91e46f2178cbc49e10eff77e3be9df2ef5775bb39d4ce90 else (if page<5 then 0xa7c53d69e94f3a7953c69bb4dca6d533a9974caa6452d29674b2a5852be95d4ada5652aa9534a2a50d28293f49ea4ed24291f48ea4651be86742ba14cdf26eb3659aacd4e6a53519a84d3e68330197b4afa57b2ba952ca8a537276939c87a43b21c90dc85e42d215 else 0x1561ab05566aa5551aa8553ea9d54daa5551ea8d542aa0d502a7f53ea9d54e6a2d50f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5474, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
  have v := h (seedRef i) (by omega)
  rw [origin0Lift (seedRef i) lo hi, ← eq] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1]
  by_cases h : i<5474
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5474 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5474) hj
    change Sat f (wantedMask (i-5474))
    rw [q]
    exact outGood f good _ hj
