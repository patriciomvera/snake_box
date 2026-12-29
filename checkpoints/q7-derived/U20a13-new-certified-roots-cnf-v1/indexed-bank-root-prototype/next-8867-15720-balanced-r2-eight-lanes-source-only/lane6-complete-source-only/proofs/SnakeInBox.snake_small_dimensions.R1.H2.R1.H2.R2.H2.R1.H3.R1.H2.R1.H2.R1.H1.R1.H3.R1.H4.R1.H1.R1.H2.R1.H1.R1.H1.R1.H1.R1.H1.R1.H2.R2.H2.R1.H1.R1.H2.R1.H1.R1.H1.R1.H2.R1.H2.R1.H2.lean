import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0x6520114004, 0xe005, 0x6f5c08802400a0030010005, 0x127046005202000c8058010005, 0x148044012005, 0x148064012005, 0x37afb22d6381840b203b0100064018005, 0x4401a005, 0x9401a005, 0x6402a005, 0xd402a005, 0x9402a00d003501800a4032005, 0xf007582a00e004d01a80c0032005, 0x34dc2ac09403ac1620910340100032005, 0x19e608c02a013005f02c00a4040005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x3280a404a005, 0x9402a00d003801800a404c005, 0x36fba6e13804d01d60c105c8264052005, 0x67982300a804c0160082005, 0x10e831814c096047022010e006, 0xcf3046015009e04c0160040007, 0x4400600200088038018008, 0x8800bc05202000f8044018008, 0x8c01e40c20290100064028008, 0x3370270132046013c0980148080028008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x1d600b, 0x6f5c0b803c010006802800c, 0xdeb81840b603c010007c02800c, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x11e00f, 0x1ac8075836c1a00a00470220098010, 0xcbb0240114010, 0x184042011, 0x2080c4052011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x122011, 0x32ec013, 0xba015, 0x1b807c032017, 0x12e017, 0x359027007583701b00d0048821c098018, 0xca483ac130018, 0x66e0130018, 0x184042019, 0x1c80dc052019, 0x2080e4052019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x132019, 0x47817e08f02f008003e01a, 0x16c03e01b, 0x13601b, 0xcf02f814009f04d025811c01e, 0xcf037814009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x3f810407e01f, 0x1d60b1048810407c020, 0x3591a9bcdc047812208f043816c07c020, 0xb003800fe07903081780aa020, 0x16007001f40f206102f01700b0020, 0xb0038010006102f01700b0020, 0x184082021, 0xfc05e027, 0x14e027, 0x6798150028, 0x1c80dc06a029, 0x1b2209a03ac16807d03c80f0070029, 0x2aa12701e4072029, 0x1b2307581e40d2029, 0x1b5007581e40d2029, 0xf807803ac0d2029, 0x1a1405702b005c02c, 0xaa807a02d, 0xd370aa81740ae056010407a02e, 0x162031, 0x7803ac16809204801840a2034, 0xda03e41aa0bc05c02d4148034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x10407a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x3f81dc0ce037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x60810407e039, 0x19e612702a0130039, 0x172039, 0xd37690417403a, 0xbe03f010007d03d01b00b803c, 0x15509380fa03d, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0x2aa12704001820b004c8258110040, 0xe0030417c0bc05c02c0140040, 0x2000ff07d03d81dc0c105b82d4140040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0xdbd83f81f00f204081c80c2041, 0x1f00f00758380102041, 0x6082e4162041, 0x6082fc162041, 0x1d40ca045, 0x18a045, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0x30814409a049, 0x30814409e049, 0x3881840a2049, 0x192049, 0x6c881d60c9048822009c04c, 0xeb06e033c19a0a0048822010e04c, 0xcc03ac1b00d0067833418c0b8050026410e04c, 0x1d60de06b03501a00cf066832410e04c, 0xeb06e034019a0a0048823811004c, 0x7703b01cc0d006783341940c8062024811204c, 0xe603b01b80d0066832811804c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x8841d60d4068033419004c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x3881840a204d, 0x99019a04d, 0xd646a6c19c04e, 0x30817c0a204f, 0x3881840a204f, 0x19e04f, 0x30817c0b2051, 0x36440eb04881c40c2051, 0x1a2051, 0x1b22d6381680ac054, 0x35edac706b03500ac054, 0x1840ba055, 0x3e81e40ea055, 0x3f81840be057, 0x3c81dc0ce057, 0x3f81e40ee057, 0x3645ac703c81840b4059, 0x37540f807581840b4059, 0x1b2059, 0x3f81840be05b, 0x3f81f40f605b, 0x35edac706c832413205b, 0x1af6d6383581a805b, 0x1b605b, 0x6eac1f808003e81e80e805c, 0x1f40c205d, 0xdd5eb202000eb06482440c205d, 0xdd584001e20eb07403400c205d, 0x37561fc08003ac0c205d, 0x6b2043a0eb066832414009a04b02380c205f, 0x1be05f, 0x4081fc0f2061, 0x37ae0eb0700304152061, 0x36a1b2107303900cc064, 0x1d40da065, 0x1d2069, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0x1d6073, 0xd9183e01d6078, 0x1ba907f03f00fc07c, 0x37561fc08003ac19a07c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0xdd587f82000f907582f816e07e, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x648244112087, 0x648264112087, 0x19907403601a00c904c8244118087, 0x6401a00b00500244118087, 0x1d60d806783341920b8050026411c087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0x6601b00b8050026411e087, 0x67827c11e087, 0x29c11e087, 0x31c11e087, 0x3ac19e0c90580280122087, 0x6a701f00f007583601a00cf06482a0122087, 0x7381d60d00678324122087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x6b827c12e087, 0x1d60d806783341920b8050027c132087, 0x67832418e087, 0x6b832418e087, 0x6401a00a00488238118088, 0x64019a0c90580280122088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x6601b00b8050026412c088, 0x3300c105a826412c088, 0x1fe0f906f03601ae0c6060826412c088, 0x7201b00d00648318188088, 0x1c80e203a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x648264122089, 0x8741dc0eb068033c124089, 0xf883601a00b004c824812208a, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x12a08d, 0xcf037817c0a004f826812c08e, 0x7381dc0d0067832818c08e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x7341a00cd0580280124091, 0x65203200cf0668324132091, 0xc8034019e0cd058028013e091, 0x304142091, 0x788304162091, 0xf883ac1a00cf06082d4132092, 0x12a093, 0x12e093, 0x136093, 0x1aa093, 0x6c8b58e093, 0x1ba095, 0x8741ec0de06c035c18c096, 0x304142099, 0x6082e416a099, 0x6082e416e099, 0x7c8304172099, 0x24e0808304172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x6f81fc0bf05d02d815c09e, 0x7781fc0e006f836819c09e, 0x49e09e, 0x1c008003041780b805b82c014009f, 0x30414209f, 0x6f835c19e09f, 0x6f836c19e09f, 0xe004001820be05e02e01600a0, 0xd203ac1500a5, 0x34c0e605b02b81500a7, 0x7a01f00e907303901900a8, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01a00b0, 0x80830417e0b1, 0x8083c41820b1, 0xd903ac16c0b3, 0x3e80f807a83901a80b4, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x4ce0b6, 0x7c83041720b7, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x7e02000f907b03d01b00b8, 0x8083e41820b9, 0x1d60bb, 0x15509c01820bd, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x74832418e0c5, 0x1c407203501900c5, 0x6a83341920c5, 0x7483641920c5, 0x1c407203501980c5, 0x7c83a41b20c9, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x3f41ba0cd, 0x7f837c1b60cf, 0x3e010007883ac1d00d0, 0x1b22d6383681ac0d4, 0x3e80fc07c03d41c80d4, 0x3dc1be0d7, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae161, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x46219f, 0x4421a5, 0x43a1a7, 0x44a1a7, 0x4421b3, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4581c1, 0x4621c1, 0x4381c5, 0x4421c5, 0x4381c9, 0x4401c9, 0x44a1c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4601cf, 0x43a1df, 0x4601df, 0x4401e9, 0x44a1e9, 0x4521e9, 0x4401f1, 0x4521f1, 0x4601f1, 0x4421f5, 0x44a1f5, 0x4581f9, 0x4501fd, 0x4581fd, 0x43a1ff, 0x15509c04c824e, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37ae0eb07003040c2050, 0x22908003e41d60d006482c4150090, 0xeb068033c1920a604f826411c087, 0x7381d60d0067832413e087, 0x1a6e0db03ac1820b805902c414c096048810404001f, 0x36fba6e09a04041d60c105c8264052005, 0x6f5f5900eb06082e016009904381fc0c205902880a4022005, 0x359029008083ac1b00c906082a013209304301c40c2051, 0x6f5f6460eb07003040c2059, 0x1ac704981680ac054, 0x3ac1bc0d8068033c1920b80500264124087, 0x1d60d8068033c1920b8050027c132087, 0x35380eb06402400c2051, 0x4600b00380100064010005, 0x1bab1550404182079030817c072029, 0x6f5f647ac90758380182061, 0x37af9e608003ac1a00cf06483041500980438160040011, 0xdebec8c2020eb07003040c2011, 0x6f5f6460eb070030410e061, 0x7a03ac1820b50540264126088, 0x3f41d60d0060824c12204c, 0x6f5f6461000758380182061, 0x1b23d640a402f010107583241820a804c824410c071030817c0b0051]
def ts : List Step := [⟨0x1bd7d9183ac1c00c906081c40c2020,55,0x398088015701d805c00a600e8014a03a400b8000001e068c0530046014202dc0d08085011402200460134028805200a48138025600780c1813d012006340c50195009402a001580f201e2038405e019f017603b4012019e034406000c0813c030806180ce00e2⟩, ⟨0xdebec8c1d60e006483040c2020,41,0x94032c017404d809503360118050804e017402dc05981220242048005601a4029005240a00141027406140c1813d0314065402500a801c202f00cf8180030204f00c201860338038805d81a2⟩, ⟨0x6b205201f408083d41d60c906082a013209104301c40c2051,16,0x26403f80d08194011004d404800f301c202f00c00181027806100c300e2⟩, ⟨0x6f5f6460eb0700324182061,44,0x264048409000ac034c05e40a981a001ac045406f00fb02fe00c001f806b0064010002381a5026804d40a00141027402a00c680f101e003cc07080bc033e03b4012019e034406000c0813c030806180ce00e2⟩, ⟨0x37afb230758380182061,33,0x10e021205d80b981200222021004280ac00e801d803981a7034403cc07080bc033e06000c0813c030806180ce00e2026a04d80a00183027a02a0048018d⟩, ⟨0x8804001f20eb06c034019e0cd0648304150099048021c0980290100044018008,17,0x2600ce00600c700c40044055408080c100f4066007d01410274034807b80be⟩, ⟨0xd4e08a41f00f007583601a00cf054022010e048,7,0x428039017502cc04d409b013d⟩, ⟨0xd9104d02000f807803ac1b00c606082a013209004401840a2048,41,0x5900aa01ac02600f80028018403d00b502aa05f00d500b0027e02b409c813e0164024007a0185000202f009d804a00520214013808a005000900c00181027806100c300e2030604f40c400f7⟩, ⟨0xcc84402000f1075834019e0c60100044018008,12,0x300150011010f01ce05dc0b6815502a404dc09c012b⟩, ⟨0xdebec882000eb06c03241820a804c82400c2051,47,0x5940b500db010601c400180110016015c07c007a035806ac0d48143028e0430086811e026e04ac0480077004a0020002804a0002021401380d2011400a00120180030204f00c20186030604f40c400f7017c02f009d80e2⟩, ⟨0xdebebd849c0fe07c03c01d60e006b03500e006102f0160052020,21,0x970124017802200a7009a02e8058013f015a01400a40149027204f80590141027406140c1813d⟩, ⟨0x6eac2000f107583641a00cd06481840ba04c,8,0x10605ac094017c0146029009b812b⟩, ⟨0x6f5f5ec24e08003e01e20eb07003641ac0d4068033419208003081780980290100030010005,32,0x601c000900a9012c017802e804d009e0630057813f035e0248049802c008c05200a48135026c04e405901410274062c09f0187030a060c09e809a⟩, ⟨0x1bd708003ac1c00c90608264120061,74,0x25801c00b602ac02a00ce0260043c06c80ef0022045402c017f00d601b00d801ac035c040408280a6025e01ec09880fe01fa03f004d01ad017c050c0a3010c021a047809c8137027002c80a0813a031604f8048018901e8061401280290010001402500a80002021401380d2011400a00120180030204f00c20186031a060c09e8188017804ec0d400e2⟩, ⟨0x6f5f4280eb030816c05201f00a0044018008,10,0x290051004000640a1810c021a050409d0025⟩, ⟨0xdeb84001d60e00648304120061,59,0x2480820127007a020c040815702d205c00b7002e032003180818004007c00fc0d9018200c4001c01b800a006c00d40ce8031036202280428005001000a001380250048051008f0137025606140c1813d012006340c48001017804ec071004a015006000c0813c030806180c401a8⟩, ⟨0x6a701d60d8068033c1920c10540264122087,15,0x39406600d401f405440aa00ca02e005bc07700c30196032407680bd⟩, ⟨0x1a6e10e870036410007c83ac1bc0d806b83181820bc058829813c09904b0244110020,16,0xd4064407f8112023603d806d010d023c03b407d015d02bc00f80c0813c⟩, ⟨0x6f5c0880350148030010005,3,0xc008800b⟩, ⟨0x3ac1820b10488104072020,2,0x2f8042⟩, ⟨0x2ac148096049c10007f83d81d60c105a8280098040,7,0x460043006900d604e00a0813a⟩, ⟨0xd91096033210007c83ac1c00d806803381920c104c8244098020,62,0x2080b9008401bc0dc0114023804cc08001b5007c04040a101310184031c0620125025c04b006a00c00106020803f808002f6057c0a7817e02e205e40b4816202b602fc0ab015502a4054c09a0135026e04e009d012b030a060409e0184030c03b405e80bc0276038807200850310060c09e80fa⟩, ⟨0x6c884b010007c83ac1c00d806803381920c104c8244098020,15,0x1f007a80c5019806e407d00ed017a02f009d80e2010a06200c1813d⟩, ⟨0xcc83e01e00eb06c03401920a804c8244118087,6,0x850175017e055409a8136⟩, ⟨0x36440eb06d034014009904b824411004c,13,0x12c00f804c406200cf030a02f009d80e2010a06200c1813d⟩, ⟨0x6c882680f807803ac1a00c906082a013209103801840b204c,35,0x1b8075006b00fe005007a80d801ae06f00dd809f013002c00568139027c02c807a01850002012809e0184030c03b405e80bc0276038804d00e4010a06200c1813d⟩, ⟨0x364413408003ac1c00c906082a013209103081640a2020,23,0x38008780ee037a06e8043808a0368026809b81380216024007a0185030604f40c30188017804ec071008f⟩, ⟨0x3539948075834019e0c906082a0132091,22,0x6e00eb021405440ba016502c403f80b8016f02dc03b80da00cb01a4032409a813601da02f405e00e2⟩, ⟨0x364425808003e41d60e006803381920c104c8244098020,2,0xdd00fe⟩, ⟨0x6b202c010007c03c01d60e006c034019209104381c00c205e02c0130040018,17,0x2f00d604b803680b7008c011405100b0027e02b409c813e016402140c1813d⟩, ⟨0xd6405802000f807583801b00d00648304132092048821c0e006102f0160098020,8,0x1c0043c07701c101c404dc09c0038⟩, ⟨0x1bd708003ac1c00c906082640c2020,55,0x11405100b6016004fc08980ad01b203b80be817a02a803a80b6016a00fe03100968023026203f407e01c203800214043808b011406fc0df0147029004d409c813e0164042c054009001e806140c1813d030c062001500ed011e063405e81b3017804ec0d400e2⟩, ⟨0x6c881d60d006783241820a804881e00e0019,43,0x4a806d80dc0252015808b01170112041c058005700b005940b1015c02b002b4006816f02dc03b802a007801960348064808d0218043408f0135027204f80590001030806180c400ed017a02f009d80e2⟩, ⟨0x1bd7dd5ebd849c0eb06c034019a0c9054028012208e04381840b604c01c00c005202000f8050010005,23,0x7000480ab0040037403200d302ca02dc04f014e025c04b006a007c028c050409d0185030604f405e80e4⟩, ⟨0x6eaf4dc1c908003e41d60d006682f81700b7050013007e01f,10,0x20806a017002080b0017e02d2059c0b18164⟩, ⟨0x6f5f757af6d6404001f20eb06c03401920c1054027813009104381840bc05b02600c0040005,46,0x29806b0040006c024000900b0007400e000c015603740e30039008603200e2811900b600b401d000400c000f80808144028a0518086010d023c050409d00ed017a0018025000a0062060409e0184030c02140c1813d⟩, ⟨0x37afbabd7b6b202000f907583601a00c906082c4150098048821c0c205e02d8130040005,36,0x68004c00700490156005806e80d001a605940a1009e029c0530097012c01a801f006101c700a805180c28002009403b405e8031030204f00c2018601c802140c1813d⟩, ⟨0x69b843a1de0e004602000f907583801b40d806b833818c0c105e02c014009e0148080032005,18,0x80011a01ec041808d811900b600b40170004007c0404086010d023c060409e0006⟩, ⟨0x6bdb4dc11808003e41d60e006c034019c0cd06483041600a8049024410e05b0260080032005,32,0x2040464084001601a003080e480d3013c057c0ac812c02e405400a6008200fe038c06a80ea021a04d80c28183027a0008025013c01da02f4072009f⟩, ⟨0x6f5c2000f907583801b00c906081840b6020,38,0x9f80ad039003b80e5013e031203d00c280bc01160214043808a0388006800500060094000409d80e2028800c40e18181027806100c3008f03660240054018d031006a00c1813d⟩, ⟨0x69b823010007583401820a804c02441180880438160040005,23,0x57c0a8006a01a80168061011f00660184080806b0334004000a810c028204e8076800600620604025013c⟩, ⟨0xdeb84001d60e006483040c2020,48,0x2f0038c08780ee015a02c00e58037013407300720085010e02280e2001a0014001801881c3028804e409b8138027c02c804800f4030a060c09e80010302012809e0184030c062005400ed011e063405e81b3017804ec0d400e2⟩, ⟨0x6f5c2000eb0700324182061,40,0x1a803900a7808502aa021c06c808a022a06fc06680c202fe00c401f003f00d600c80200047039a02f407681b3028204e80c1813d015002400c680bc027603880c0813c030806180c401a8⟩, ⟨0x1d60d006783341900a0048822010e04c,7,0x2100a6812c01a801e406180e4⟩, ⟨0xd6403ac1900c1049021c0c2051,25,0x12c00fc04980b4016100fa037c0e780e4010a0228076807400ea06640398135026c04dc09c012b030604f40480186⟩, ⟨0x1bd707c83ac1c00d806082640c2011,55,0x840358193004c015005d0018027e0298011003e015a065c06081980248048008e8143028a052009f01410274042c0480181017607380e800bc01e80614012802900100014025013c030806180540001027603880428027011400a00c68183027a06200d400f7⟩, ⟨0xd4e04d02020f807803ac1b00d0067833418c0c105402641100870380130090005,10,0x3d0155032406a8056813e009404f00c200f7⟩, ⟨0x6f5f59010107f03e01d60d8064830416009e04c821c0c205902880a4022005,38,0x1c803a00d00208013009902be05a400c00ba02ac054c011019300f4030407d803e0202050c0a28090030204f00c20186004a00200028085004e03480450028030604f407b808e⟩, ⟨0x3ac1b00d006783341920c1054027c132087,11,0x4200ad00f902de03440c78190018c043409b00f7⟩, ⟨0xdeb83ac1c00d806082640c2011,57,0x6b004c008400c00a60044065c06080fb03a600f808081d4024404440e901d1028605140a38148028204e80858090030201dc05d81ce004a00a40040005009404f00c2018601500004042802701a4022801400f7017c074005e013b01c403d00c28183027a06200d4018d⟩, ⟨0x6f5c1d60e006082640c2011,62,0x2f004d009e063004b80af027e02d005b80910242028404981ae020201180978105014c01ec098809d01fc03f407e009a03aa05200a48141027402c4059018b027c04e40480189009404f00c20186015002ec0e701d0017804ec07100f4030a00940148085004e0228014018d030604f40c401a8⟩, ⟨0xdebeeaf6a1b2207f03f01d60c105002000c205902880a4032011,61,0x6500b8016803300a90078055c055003b02e0018c00f802e032003180320004007c00fc0d901820140018804e0007006e02380a2014a0296043008f0135026c050409d01870120060409e0184030c074005e00f4030a00940040005011400a00c1813d03100028000813b01c402e805080b7⟩, ⟨0x6f5f3cc0e0054026010006102e0160040005,5,0x46001e05100a4004a⟩, ⟨0x6f5c1f20eb07003040c2011,47,0x6c801f0182020601880eb8007006e076005080b7027e02b405701230248048008f013e028002ec0e701d0017803d00c28183027a0094014818d0010001402500a8001400c40eb0181027806100c30188000204ec0d400e2⟩]
def os : List (Nat × Nat) := [(420,0x1bd7d9183ac1c00c906081c40c2020), (421,0xdebec8c1d60e006483040c2020), (422,0x6b205201f408083d41d60c906082a013209104301c40c2051), (423,0x6f5f6460eb0700324182061), (424,0x37afb230758380182061), (425,0x8804001f20eb06c034019e0cd0648304150099048021c0980290100044018008), (426,0xd4e08a41f00f007583601a00cf054022010e048), (427,0xd9104d02000f807803ac1b00c606082a013209004401840a2048), (428,0xcc84402000f1075834019e0c60100044018008), (429,0xdebec882000eb06c03241820a804c82400c2051), (430,0xdebebd849c0fe07c03c01d60e006b03500e006102f0160052020), (431,0x6eac2000f107583641a00cd06481840ba04c), (432,0x6f5f5ec24e08003e01e20eb07003641ac0d4068033419208003081780980290100030010005), (433,0x1bd708003ac1c00c90608264120061), (434,0x6f5f4280eb030816c05201f00a0044018008), (435,0xdeb84001d60e00648304120061), (436,0x6a701d60d8068033c1920c10540264122087), (437,0x1a6e10e870036410007c83ac1bc0d806b83181820bc058829813c09904b0244110020), (438,0x6f5c0880350148030010005), (439,0x3ac1820b10488104072020), (440,0x2ac148096049c10007f83d81d60c105a8280098040), (441,0xd91096033210007c83ac1c00d806803381920c104c8244098020), (442,0x6c884b010007c83ac1c00d806803381920c104c8244098020), (443,0xcc83e01e00eb06c03401920a804c8244118087), (444,0x36440eb06d034014009904b824411004c), (445,0x6c882680f807803ac1a00c906082a013209103801840b204c), (446,0x364413408003ac1c00c906082a013209103081640a2020), (447,0x3539948075834019e0c906082a0132091), (448,0x364425808003e41d60e006803381920c104c8244098020), (449,0x6b202c010007c03c01d60e006c034019209104381c00c205e02c0130040018), (450,0xd6405802000f807583801b00d00648304132092048821c0e006102f0160098020), (451,0x1bd708003ac1c00c906082640c2020), (452,0x6c881d60d006783241820a804881e00e0019), (453,0x1bd7dd5ebd849c0eb06c034019a0c9054028012208e04381840b604c01c00c005202000f8050010005), (454,0x6eaf4dc1c908003e41d60d006682f81700b7050013007e01f), (455,0x6f5f757af6d6404001f20eb06c03401920c1054027813009104381840bc05b02600c0040005), (456,0x37afbabd7b6b202000f907583601a00c906082c4150098048821c0c205e02d8130040005), (457,0x69b843a1de0e004602000f907583801b40d806b833818c0c105e02c014009e0148080032005), (458,0x6bdb4dc11808003e41d60e006c034019c0cd06483041600a8049024410e05b0260080032005), (459,0x6f5c2000f907583801b00c906081840b6020), (460,0x69b823010007583401820a804c02441180880438160040005), (461,0xdeb84001d60e006483040c2020), (462,0x6f5c2000eb0700324182061), (463,0x1d60d006783341900a0048822010e04c), (464,0xd6403ac1900c1049021c0c2051), (465,0x1bd707c83ac1c00d806082640c2011), (466,0xd4e04d02020f807803ac1b00d0067833418c0c105402641100870380130090005), (467,0x6f5f59010107f03e01d60d8064830416009e04c821c0c205902880a4022005), (468,0x3ac1b00d006783341920c1054027c132087), (469,0xdeb83ac1c00d806082640c2011), (470,0x6f5c1d60e006082640c2011), (471,0xdebeeaf6a1b2207f03f01d60c105002000c205902880a4032011), (472,0x6f5f3cc0e0054026010006102e0160040005), (473,0x6f5c1f20eb07003040c2011)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 420 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24b1250910487234916088844221e10e8870425212107c82440f2028f907863a91b88d4469834a1a38cd466032018f0c1859627d13c09a83e61ee0f1075c36e1b10d085b826e11a08183f41f80f507703701b20d8064031812809304701f00ec05d01a80a4050003 else (if page<2 then 0x4dca6c53549a54d226793349874b9a5652aa9534a7252d24492147ba3d51d68d0464a2f51748b4453a2490fe87142e20d905882b40ca0310167eb3e79f34f127693af1d6ce8a72c35b1a9cd0c665332198cc9664231c9898b9e5bf2ab9508a8253f28a14409784a8 else 0x67e33d19e2cc465ab26992cc8c636b1ad8bac406113031804c016002fd17e6bf25d4ae296ecb615aaabd95d6ad4569ab4559cac8561ab09582abc55c2aad524a8e544aa19506a75537a9794b0a5351fa8b5442a1250828354029dc4ea274d39e9c94e2a70d37c9bc)) else (if page<5 then (if page<4 then 0x7ad3cbde5af2c792bc91e44f1f78b3baddbaeb2755baa1d4eea6748ba0dceae71738398dc5ae2a711b865c10e076f3b785b94dc56d1b675b26d926c73619b06d816bd35e5aead676aeb571a7ad34698b4c1a5ed29691b481a3cd106873435a16d0a684b419a06cfe else 0x8fdc7ea3ef1f58f9c7ca3e31f08f7c7863b31c08c8c5f22f11698b1c54e2a31508a144ba1f50f6878c3ba1d50e5872438e1c50e185f42be135093843c21210107e836c1aa0cf064831c17609304781fc0ee06901d7ee3f6dfb0fbd7d0bdf9eeaf747b33d91ec6f61) else (if page<6 then 0x9f6cf7e7bb3dc9e8cf0e7853c09df4ef27593ab9d54e8a73b3909c6ce327173899c44e1e70d3859bf4df26f737a9bccdba6db36c9b5cd866ab3509a54ce666f3329984ca66513279934c9663d31d98e4c6e6353199834bfe5e32c5935495e48923d918486e42f1fc else 0xb1958c6c49623b09d846c1b609afc573ab7b5a8ad3d5caa71536a98d4be9ff4e7a4ad1768b7438a1bd0d286142da15d0a6851427a12d086831416))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5182 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5182 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5182 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5182 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 13, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5182 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 397) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg397 : ∀ k : Fin 2, 5182 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 5241 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (397+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 399) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg399 : ∀ k : Fin 1, 5241 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 5306 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (399+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 400) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5241) := by
  have h := origin2Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg400 : ∀ k : Fin 1, 5306 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 5370 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (400+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 401) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg401 : ∀ k : Fin 2, 5370 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 5424 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (401+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 403) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5424 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5424) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg403 : ∀ k : Fin 7, 5424 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 5567 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (403+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 410) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg410 : ∀ k : Fin 2, 5567 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 5629 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (410+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 412) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5567+(i-5567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-5567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg412 : ∀ k : Fin 8, 5629 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 5683 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (412+k.val)-5629) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 420) : 5629 ≤ seedRef (i) ∧ seedRef (i) < 5683 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5629) := by
  have h := origin7Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5629 ≤ i) (hi : i < 5683) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-5629) := by
  simpa only [show 5629+(i-5629)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-5629) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5683, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs401 : i < 401
  · by_cases hs399 : i < 399
    · by_cases hs397 : i < 397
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
    · by_cases hs400 : i < 400
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs410 : i < 410
    · by_cases hs403 : i < 403
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs412 : i < 412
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8]
  by_cases h : i<5683
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5683 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5683) hj
    change Sat f (wantedMask (i-5683))
    rw [q]
    exact outGood f good _ hj
