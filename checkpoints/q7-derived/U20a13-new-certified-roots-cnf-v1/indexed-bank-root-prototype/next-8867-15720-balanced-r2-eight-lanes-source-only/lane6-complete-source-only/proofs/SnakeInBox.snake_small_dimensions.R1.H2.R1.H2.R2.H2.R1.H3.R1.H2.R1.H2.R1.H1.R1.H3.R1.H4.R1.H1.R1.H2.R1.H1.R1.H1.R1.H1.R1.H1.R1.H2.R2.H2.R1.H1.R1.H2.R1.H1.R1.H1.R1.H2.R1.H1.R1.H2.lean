import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x12704600b00290100064010005, 0xd9183ac15008003c81a00b003801800a4010005, 0x148044012005, 0x33d00a804c0044012005, 0xcdd02601240900148048012005, 0x148064012005, 0x4401a005, 0x6f5f6fa27007c03ac0b00300100064022005, 0x6402a005, 0x15402a005, 0x4600b00410148080032005, 0x4600be0580148080032005, 0x9382300580148080032005, 0x19e608c02a013005f02c00a4040005, 0xcf309382300a804c0160040005, 0x9402a00d003801800a404c005, 0x67982300a804c0160082005, 0x2a813408a005, 0x4400600200088038018008, 0x6f5c4e005801800a404001900a0044018008, 0x8800bc05202000f8044018008, 0x4600b002000c8058028008, 0x8c01840ae02000f8064028008, 0x27008c01600ae0290100064028008, 0x8c01e40b00290100064028008, 0x36fa0f807901c80b00350100064028008, 0x4600b00380100064028008, 0x1b2307c03ac0b00410100064028008, 0x1c80a4032009, 0x1d60c8054024010e009, 0x6f5c0b803b010007c02800c, 0x93c0be00f, 0x11e00f, 0x32f19490490240024010, 0xcbb0240114010, 0xca483ac120010, 0x184042011, 0x1880b4052011, 0x308144092011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0xdeb81f40f205c02c0154088014, 0xdebeb242020f107583040c205f02e0160088014, 0xba015, 0x66e03300d805c028010e015, 0x1b807c032017, 0x2b807c032017, 0x1c80dc032017, 0x4f817c03e017, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x184042019, 0x1c80dc052019, 0x12700e4052019, 0x19b80cf037814009a04c823810e01e, 0xcf02f814009f04d025811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x6b241fc0fc07002000b001f, 0x3f81840be01f, 0x3e01d60a8048810407c020, 0x16007001f40f206102f01700b0020, 0xb0038010006102f01700b0020, 0x184082021, 0x4081840a2021, 0x337409804802280c2021, 0x1b2307c03ac13c021, 0x1dc0ce027, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x388104062029, 0x3c80e406a029, 0xcf387002000eb06082f014009f03c8100072029, 0x3c8104072029, 0x2aa12701e4072029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0x162031, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x67a33739770540260072035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0xcf383ac16c036, 0x4ce036, 0x1b2307582000fa07903881600ae038, 0x1ac908083f41d60c104001600ae038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x172039, 0xd37690417403a, 0x3f81dc0be03f, 0x2aa12704001820b004c8258110040, 0xe004001820be05e02e0140040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0x4081e40c2041, 0x4081f40c2041, 0x6082fc172041, 0x18a045, 0x30814409e049, 0x3881840a2049, 0x1d60de06b03501a00cf066832410e04c, 0x7301d60dc066832412204c, 0x6a743980eb06e034012204c, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x3980eb068033417a04c, 0x353a1cc075834018804c, 0x6a744420eb06c834019004c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x3881840a204d, 0x1840ba04d, 0x30817c0a204f, 0x3881840a204f, 0x3f81840be04f, 0x4081840ba051, 0xcbb87381d609103f81840be051, 0x4081c40c2051, 0x1a2051, 0xd6481680ac054, 0x1ac903f81840be054, 0x3e81e40ea055, 0xd6481840ba056, 0x1ae057, 0x375627013201840be05b, 0x1f40c205d, 0xdd584001e20eb07403400c205d, 0x37561fc08003ac0c205d, 0x1ba05d, 0x1be05f, 0x4081f40f2061, 0x4081fc0f2061, 0x4081fc0fa061, 0x37ae0eb0700304152061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3647a9c07883ac160099048821c0f2069, 0x1d2069, 0xd9184001d60d0058024810c070, 0x6c8c2000eb06c03401600a004c824410e070, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1e2071, 0x1d6073, 0x1ea075, 0xd9183e01d6078, 0x6b241f0078, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac1f807c, 0x55a07c, 0x2000ff07d03b81b80db065030413e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x32c0d605b027812e086, 0x4c8244112087, 0x648244112087, 0x648264112087, 0x1f1075834019e0b0050024411c087, 0x4f824411e087, 0x67824411e087, 0x3601a009f04d8264122087, 0x7c41a00b80580264122087, 0x3ac19e0c90580280122087, 0x4f826412e087, 0x6b826412e087, 0x67832418e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x19f06c034014009904b024411c088, 0x3200d0058024411c088, 0xcc03e41920c1050026412c088, 0x3300c105a826412c088, 0x7201d00d8068032418c088, 0x648264122089, 0x8741dc0eb068033c124089, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x13608d, 0x7381dc0d0067832818c08e, 0x67827c12208f, 0x6c01e00b105702b0150090, 0x304142091, 0x788304162091, 0x11083ac1bc0dc06b0350134092, 0x21d07703781a00cf06302e8158092, 0x21d07f83781a00cf06302e8158092, 0x6c82e4132097, 0x304142099, 0x6082e416a099, 0x7c8304172099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x1ac907c83681b2099, 0x8b41f40de06e036c19409a, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x7f837c19e09f, 0xe004001820be05e02e01600a0, 0x2700e003fc1fa0c105f02f01700a0, 0x11004001f00f107583401900a8, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x80830417e0b1, 0x8083c41820b1, 0x4ca0b4, 0x6082e416e0b5, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x7f830417e0b7, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0xfe03fc1fa0f907a03b01b60bc, 0xab03f80fd07a03ac1b80bc, 0x3f41820bd, 0x15509c01820bd, 0x7f83dc1be0bf, 0x93c1be0bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x74832418e0c5, 0x6a83341920c5, 0x7483641920c5, 0x7381dc0de068033c1940c6, 0x6b833c1920c7, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83a41b20c9, 0x7c83c41d20c9, 0x1d60cb, 0x3741b60cd, 0x3f41ba0cd, 0x7f837c1b60cf, 0x3e010007883ac1d00d0, 0xd6483681ac0d4, 0x7f83e41ee0d7, 0x7c83d41d20d9, 0x7c83dc1d20d9, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae161, 0x37ae179, 0x440191, 0x452191, 0x45a191, 0x440197, 0x438199, 0x440199, 0x450199, 0x43a19f, 0x4401b1, 0x4521b1, 0x4381c1, 0x4401c1, 0x4621c1, 0x4381c9, 0x44a1c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x45a1cf, 0x4381e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4401f7, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x4401ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x3755b23, 0x37ae0eb07003040c2050, 0x1b2308003ac16009204802180c2051, 0xd4e88841f20eb06803201780b805a82a0098034, 0xd4e87382200eb068032410e0300100044010005, 0x7381d60d0067832413e087, 0xd91ea742000f107583241600a004902440c2051, 0x7c02000f907883ac1a00c9, 0xd4e83ac1920a0048821c09c04c, 0x6f5f6460eb07003040c2059, 0x3e01e00eb068033c1920a8048822010e04c, 0x6f5f647ac908003ac1c00c104c81c40c2005, 0x1bab07c03c41d60d006082e416807c, 0x6a7419c04e, 0x6a7419804c, 0x1a9b067033009c04c, 0x69bc190048, 0x3592013, 0x3592093, 0x1bd7d91eb242000eb0700324182099048021c0c2005, 0x1d60c804801840a204d, 0x364616008003ac1c00d806403041700a804c824010e07003081600a2005, 0x37afb2308003c41d60e00640304172099048021c0c2005, 0x6c8f53a16008003ac1c00db06a032012008704001c00c205c02c0144010005, 0x35380eb06402400c2051, 0x6a743fa0eb06a034019004c]
def ts : List Step := [⟨0xdebec8f5921000758380182099048021c0c2005,50,0x3c811b01d603bc07600f201b2029803500a4015001b00488166014002300b401050218042c06b80d6021003800a2813800f005740b3816402ca058c0108162021a047c08801110208046808980e20124020c0a8014f02b002680ad0118⟩, ⟨0x6f5f647ac908003ac1c00c104c82400c2005,45,0xc801f6057003b815f029c0450012014a021000580050006005800ac0150028029004c009c013400ae0094061804c015402ac0a880ac02d204700620111020805240a581150124020c0a8016002c202680ad0118⟩, ⟨0x37afb23d6484001d60e006082640c2005,51,0x18c04a8066014a0570022006d00fa023803380460094036404780b2016602780ad80bd0118034006980d200c8048c0a20140016a04ec09b8138015c026404c0097019805a804d015a01a2047c09001180234044c049008302a0053c0ac0161⟩, ⟨0x19e8cbb846015009802f8160040005,5,0xf009a00dc0a4014b⟩, ⟨0x1bd7d91e6e03300f807583601700a004c021c0b00300100044010005,6,0x35000b003e00e00188117⟩, ⟨0x6f5f647a9d08003ac1b00c905c02a0130092048021c10006102f81600a2005,42,0x298005009a05b40118016013c025803a805702ac04200ae80990134001c005002b005a00980b601370260049406700b902b801f4047011c023a038c0770111023004680898083009203100a58115⟩, ⟨0x3801b008c04001d60df06082f01700a8050026012007103081600a2005,16,0x20013407a00370290037801300ca005a026c07180e4009203100a58115⟩, ⟨0x1a9d0e704401d60d006482a01300870180080022005,3,0x54c0038115⟩, ⟨0xdebec8f593a9d08003ac1c00d8064830417009004382000c2005,58,0xe0008009a00dc0a4002602e0027802b8156013202680b780d8021203f003a007500ee04b409d0132025404cc0788088028605080a0813f02ba0288043808c00f80228018008d008c05b808e011d023e044c08201180124020c0a8014f02b005800b0804902d603100a58115⟩, ⟨0x6f5f647ac908003ac1c00d8064830417009004382000c2005,25,0x870034011800600400010004401c0012009c052808a014e02e2047408f809202b005800b0804902d603100a58115⟩, ⟨0x6eaf593a9d08003e41e20eb06c03401920c105c02040c204c,27,0x414066810901e60428054006801f801b004880ed00ec01d003a8077014004b409f0131028004f009c8138020605580b0815d⟩, ⟨0xd91eb2753a29012c04001e20eb06c03401920c105c02040c204c,26,0x3c80d901d6037007600df00ea04b40990143028203c403500a801400288051806b0120023c04f017302ba0468089814f⟩, ⟨0xd91eb2753a29008c04001d60d806483041700a804c024010e08103081600a2005,29,0x13b026a05580aa009f01b2007000800080018013401b8148004c0570015807a02e80388041816002c20124062014b022a02680410118⟩, ⟨0x37afb23d6484001d60e006c03241820b8048021c0c2005,40,0x298015803280290044006000b800a001800980350040001000e00a40014002401380a50114029c05d40400172021a047008e80e301c803b8049015002b005800b0804902d603100a58115⟩, ⟨0x6b273d197708c02a013009002c00e0040005,9,0x8003c003002680370290052c0b00161⟩, ⟨0x4600b00380100064010005,2,0xf000c⟩, ⟨0x2000f907883ac1b00d0067832418c092,8,0x18004bc0610139026e040c0ab0111⟩, ⟨0xd9185802000eb070034019e0c6054024810007903801840b00380148080010005,15,0x118047008c019c050009b81380132015c00280e301dc04440a78055⟩, ⟨0x6c8f53a16008003ac1c00d806803241820b9054024810e070030816009c04c0148080010005,31,0x36403c80dd01d6033c09f80e900d402a0050015b014601ac048008f02f402780bc80b902b8057408680e301dc046808980e2029e019004d0118⟩, ⟨0x1bd7d91eb242000eb07003601920c1048021c0c2005,27,0x5380bd8114009a052801c0178000e00b0015802d004c05dc03201760092047408f80c402960454049008302a005600b0816b⟩, ⟨0x1a9d075832414009104381c40c2051,3,0x55c03d807e⟩, ⟨0x6c8f53a1000758324182092048821c0c2051,6,0xaa80cc013405f408c00cb⟩, ⟨0xdebec8f59210007583801920c1048821c0c2005,43,0x4b409e006900c8055804d0082008c0174043809f01b200e800d801c002203c80020178001800e4035000900700050027014a022805380bf00cb023a047c07181180234044c049008302a005600b0816b⟩, ⟨0xdebeb241d60e0054026012007103081600a2005,21,0x1a0080021c010003b008c0030026817702d800dc0a40026005a020808e811f009203100a58115⟩, ⟨0x375616008003e41e20eb07003641a00cf066832410e0800308160098020,7,0x118047008b00e204040810100⟩, ⟨0xd9185801f00eb07001840b002000c805c028008,18,0x22808a006a028c02000d9028e05180350059003e007404f0112013804680898117⟩, ⟨0x37afb23d64ea7737010007583801b20c9054026012008703081600a2005,36,0x12202a00508107020a04240388181020204080800182003205700ae8007005800ac00600260070052008e811f022004440898083029e0124062014b022a02680c00118⟩, ⟨0x6c8f53b9e70b004001d60e006c83241820a8049021c10007003081600a20290100044010005,24,0x26604ac0aa005101b403c806c806a00a601480bd009e030202e40ae015d005800ac08d01130106053c04d0118⟩, ⟨0x1bd7d91eb2753a10007583801920c104382000c2005,30,0x4380330080011800c8010001805b001b80260308047408f8049018806000a50008009a060c0be015802a002480b5817f02c205800a58115⟩, ⟨0x6eaf59210007c83c41d60d9068033c19a0c904382040c204c,13,0x91015002840838105021201c40808102020004400888113⟩, ⟨0x1b23d64ea742000f1075836419208704081840a2011,20,0xee03f409900a10282041805000a2011e02780c3015c02ba00b001581100222044c041814f⟩, ⟨0xdebec8f593a9d08003ac1c00c9060821c0c2005,46,0x340064025a04f006d815601b403c802f018201b201a801a0019002000380060177006e00980c38185001001340a50183023a047c08d0113010605800b080490188052c08a817c013406000bf816b02b005400490118⟩, ⟨0x6f5f647ac908003ac1c00c9060821c0c2005,45,0x12d027801a40ab005d0304019001900da01e400640bc000c0080036403500080070004800a004e029404500a7018801340600024817f023a047c07180c402300468089814b022a0248041815002b005800b0816b⟩, ⟨0xdebeb273cc0e0054026010006102c0080010005,12,0x10e006c023000c00d4004401c0014009c052808e811f⟩, ⟨0x37afac907583801900a804c024010006102c0144010005,22,0x4380330080011800c8010001801340b6003702900098015015f0228062808e811f009203100a58115⟩, ⟨0x1bd7075832015009803081700b00510100044010005,24,0x298015803280290044006000b800c008001a801c0012002801380a5011402be0028015011c023a038c07200ee⟩, ⟨0x6f5f647ac908003ac1c00c1048021c0c2005,44,0x25801a00a900db01b403c802c005e03040364035005b0068019000c8010001c0030026814a02ee00dc0a40026031802000c5816702c60084024811d023e031008d011302960454049008302a005600b58189⟩, ⟨0x3647a9d08003ac18209104381840a2049,11,0x2c404c80cc016602680ae007000de046004180cb⟩, ⟨0x37afac9cf3038015009804001840b0005,6,0xc50039001200e0027014a⟩, ⟨0x3647a6f08003ac1900c1048821c0c2051,3,0x6380af814e⟩, ⟨0x37afb23d6484001d60e0060821c0c2005,39,0x4b409e00de01320174066003400c8036404d00f2003205e0008000c0104012003500090070063c00a004e029404500c800cb031a062408e80e3023004680898092010605400ac016b⟩, ⟨0x1bd7d91eb242000eb07003040c2005,33,0xdb00bc01a006d00f20068019006c806a029400640bc0010001c003001c8148001204b001b00c3009802ac056019102d60474062011a022602480ac0161⟩, ⟨0x6c8f593a9dca485802000eb070032415009004301840b0051,37,0x8e008a03f807d80a0013c057003b815d02ac0420016002b00500328012815101c6039008881040292052c08a808302c004a409a0138015604c0046013f01540584062014f⟩, ⟨0x3757a9dcbb87f83ec1ce0cc06582000eb064830413209104301840be051,21,0xbe01d402b407f80dc01d8029c07f00a501500570040807d011c043c08881130208020c06880c1⟩, ⟨0x1b2308003ac1a00c1049024410c070,4,0x198025c04d0118⟩, ⟨0x1babd4ee5dc3fc1f60e7066032c1900b004001d60e00678324182099048823010c08003081700b0051,11,0x32405d803e008201180ca00c101a2052c08a8083⟩, ⟨0xd91eb2753b977ca485802000eb07003241820a804301840b0051,37,0x46011c00e407f003601fe0658084810501f80318039807702ba057003d807e010406540c981110208020c0908124024c04d009e8145015604c0046013f01540584062014f⟩, ⟨0xdebec8f5921000758380182061,23,0x65401380700054057c0cb814e0004000000180010324047c07180e401dc0310049008302a005600b00161⟩, ⟨0x1a9d07803ac1bc0d006783241820a804c824810e04c,22,0x7080c0017c035005c007101f801dc09b0130025c049406700e301dc0438087811101a202c00ae80b9⟩, ⟨0x3647ac9d4e85802020eb07003241820a804c824010e07103081600a2020,31,0x51c035005900a4014004f006101f002880518087011401180470199009a05200ae002600f601f8016809b0188045408d01130106053c0b080a9⟩, ⟨0x37afb23d64ea741d60e006483041320900438184040005,30,0x3b8131002a01b809a002f01740570006808e00fe0214022808a0150028804f00f701ec03d404d019a023e0460049008302a0053c0ac0198⟩, ⟨0x1bd7d91eb2753a0eb0700324182099048021c0c2005,48,0xc4017002800960144027807280f601ea039c04d007e02b8055009d0133024e049405f80b7009a03a002c803e02900518020002600d4010401400470336048006201180234044c0a581150124020c0a8014f02b002a40cc00b0⟩, ⟨0x1bd7d91eb273cc0eb0700304120061,34,0x310053010c010004280450114015402100a80144027807b80f601ea02680168028004c0520027014a023e048006201180234044c0490150029e05600548198⟩, ⟨0x6f5f647ac907583801920c1048021c0c2005,38,0x98813400ee02e800a806e02b800b8006808e00fe0214022808a0150028804f00f701ec03d404d0180009206700a70114033a047c062011802960454049008302a0053c0ac0198⟩, ⟨0x6f5f647ac9d4e83ac1c00c9060824410e061,48,0x12c016802e00e500be016409e0079028c031403500c6008e0574023007a00fa0100045015c008402a0051011b013c02d807b80f601ea039c04d017d021a047c09001180234044c0710092010605400a7815802c202a40cc00cb⟩, ⟨0x1ac9cdc04041f20e006f03401920c104c824410e058,13,0xbc007802dc05900b4007e010806a80f801f202a406580af⟩, ⟨0x6f5f647ac907582a010007d03c81c40c205f02c00e0052005,22,0x27801300d4012c04480590126021002e0094010c01800318062023c0480087010f029e015008c8112⟩, ⟨0x1bab1550404182079030817c072029,11,0x3e8054011b0086051c020006a00b2014c0290050⟩, ⟨0xdebec8f5920eb070032418208703881840be005,43,0x4c80a0807201e0041807880a2014602740d08062034405780ac809e03400238090011a0226053408b0083029e02bc0a5018f015206600ac009b00fc01ec0a80054023204480270114029c067c0cf0092⟩, ⟨0x1b23d6484041d60c103081740b0029,16,0x28e01a802c805200a0027803080f80144028c043808a0234044c0a780a9⟩, ⟨0x6f5f647ac907583801920c104381840be005,33,0x86010a018805400a20344025407b80f601ce027804d01a00346023809001180234044c0418150029e0528027018f022805380cf819e015206600ac0092⟩, ⟨0x37afb23d6483ac1c00c9060821c0c2005,40,0x7a031c07300bb017a04880940127024a02fc07400b70164051801f804000d401040238046034a06900c7804e029404500a7019f015e032c0cf011f0234044c049008302a005600548198⟩]
def os : List (Nat × Nat) := [(361,0xdebec8f5921000758380182099048021c0c2005), (362,0x6f5f647ac908003ac1c00c104c82400c2005), (363,0x37afb23d6484001d60e006082640c2005), (364,0x19e8cbb846015009802f8160040005), (365,0x1bd7d91e6e03300f807583601700a004c021c0b00300100044010005), (366,0x6f5f647a9d08003ac1b00c905c02a0130092048021c10006102f81600a2005), (367,0x3801b008c04001d60df06082f01700a8050026012007103081600a2005), (368,0x1a9d0e704401d60d006482a01300870180080022005), (369,0xdebec8f593a9d08003ac1c00d8064830417009004382000c2005), (370,0x6f5f647ac908003ac1c00d8064830417009004382000c2005), (371,0x6eaf593a9d08003e41e20eb06c03401920c105c02040c204c), (372,0xd91eb2753a29012c04001e20eb06c03401920c105c02040c204c), (373,0xd91eb2753a29008c04001d60d806483041700a804c024010e08103081600a2005), (374,0x37afb23d6484001d60e006c03241820b8048021c0c2005), (375,0x6b273d197708c02a013009002c00e0040005), (376,0x4600b00380100064010005), (377,0x2000f907883ac1b00d0067832418c092), (378,0xd9185802000eb070034019e0c6054024810007903801840b00380148080010005), (379,0x6c8f53a16008003ac1c00d806803241820b9054024810e070030816009c04c0148080010005), (380,0x1bd7d91eb242000eb07003601920c1048021c0c2005), (381,0x1a9d075832414009104381c40c2051), (382,0x6c8f53a1000758324182092048821c0c2051), (383,0xdebec8f59210007583801920c1048821c0c2005), (384,0xdebeb241d60e0054026012007103081600a2005), (385,0x375616008003e41e20eb07003641a00cf066832410e0800308160098020), (386,0xd9185801f00eb07001840b002000c805c028008), (387,0x37afb23d64ea7737010007583801b20c9054026012008703081600a2005), (388,0x6c8f53b9e70b004001d60e006c83241820a8049021c10007003081600a20290100044010005), (389,0x1bd7d91eb2753a10007583801920c104382000c2005), (390,0x6eaf59210007c83c41d60d9068033c19a0c904382040c204c), (391,0x1b23d64ea742000f1075836419208704081840a2011), (392,0xdebec8f593a9d08003ac1c00c9060821c0c2005), (393,0x6f5f647ac908003ac1c00c9060821c0c2005), (394,0xdebeb273cc0e0054026010006102c0080010005), (395,0x37afac907583801900a804c024010006102c0144010005), (396,0x1bd7075832015009803081700b00510100044010005), (397,0x6f5f647ac908003ac1c00c1048021c0c2005), (398,0x3647a9d08003ac18209104381840a2049), (399,0x37afac9cf3038015009804001840b0005), (400,0x3647a6f08003ac1900c1048821c0c2051), (401,0x37afb23d6484001d60e0060821c0c2005), (402,0x1bd7d91eb242000eb07003040c2005), (403,0x6c8f593a9dca485802000eb070032415009004301840b0051), (404,0x3757a9dcbb87f83ec1ce0cc06582000eb064830413209104301840be051), (405,0x1b2308003ac1a00c1049024410c070), (406,0x1babd4ee5dc3fc1f60e7066032c1900b004001d60e00678324182099048823010c08003081700b0051), (407,0xd91eb2753b977ca485802000eb07003241820a804301840b0051), (408,0xdebec8f5921000758380182061), (409,0x1a9d07803ac1bc0d006783241820a804c824810e04c), (410,0x3647ac9d4e85802020eb07003241820a804c824010e07103081600a2020), (411,0x37afb23d64ea741d60e006483041320900438184040005), (412,0x1bd7d91eb2753a0eb0700324182099048021c0c2005), (413,0x1bd7d91eb273cc0eb0700304120061), (414,0x6f5f647ac907583801920c1048021c0c2005), (415,0x6f5f647ac9d4e83ac1c00c9060824410e061), (416,0x1ac9cdc04041f20e006f03401920c104c824410e058), (417,0x6f5f647ac907582a010007d03c81c40c205f02c00e0052005), (418,0x1bab1550404182079030817c072029), (419,0xdebec8f5920eb070032418208703881840be005), (420,0x1b23d6484041d60c103081740b0029), (421,0x6f5f647ac907583801920c104381840be005), (422,0x37afb23d6483ac1c00c9060821c0c2005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 361 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x24a124890e47c213909083e412208103c7a43c61e20f0c7563a91c90e4469834a1a38d0c6643301910c8061230618289f047c21c0ee076c3b21d50ea07443941b70da86c427613708183d41dc0d306903401960c6054024c0f807a03c01d80d005e014009c04c013 else (if page<2 then 0x50da8494209e54ee27513a69cd4e3a70d3809be4dd26e53489594aaa4891f48d2468a32517a8bc453a21506c82c406202d00e8053eb9f40f9a7a43c09dbced27623961a18cc66613259918c8863c31a1898c486232e715d8ad25602ab9508a8250f2691338950496 else 0x6c1b609ae0d6d6b3b58dab8d31697b479a32d13684b419a02cf4678b3bd99ecc465fb2f996ac9a64c3259920c84637b1b58bcc5d611b089832c0c5feafc97debe95f42ea5750b8c5bbad856aeb555aa2bd95c2ad4569ab39572a8a53ba9d54c8a59529a8e5466a31)) else (if page<4 then 0x885441e1ed0f1875439a1cb0e4871c38a1c30cf86642fa17b0b985c42be12308483f41ea0d1067824c11e07703480ebf71fb6fd67c03df9eeef717b6bd99ec6f4779bbccde5ef2d7923c7de2cef874e3a6dd2ae8373ab949c5ae23704b81dbcede16e5368db3ad93 else (if page<5 then 0x9eccf3e7913c09dfcefa77b3bc9ddcea671f38c9c5ce2270d3859bdcde66d93689b3cd1a68932b9944c9a64b32098ecc726352f1962c95e47b23090dc85e4151fc8fcc7de3ed1f58f947c63e11ef8f0c76638119d8ce46562f31698b1c54e2a314289ac4ba257129 else 0x15beaded6f2b755b8ad956baafb57bab5d586ac155caa9d50ea81538a9353da9db4e7a58d2aa8d545ba1a509e84b421a0d506282f4169ff4fb67c13df9ef4f767b93da))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 16, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 336) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg336 : ∀ k : Fin 2, 5182 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 5241 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (336+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 338) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg338 : ∀ k : Fin 2, 5241 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 5306 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (338+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 340) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5241) := by
  have h := origin2Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg340 : ∀ k : Fin 3, 5306 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 5370 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (340+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 343) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg343 : ∀ k : Fin 1, 5370 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5424 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (343+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 344) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5424 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5424) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg344 : ∀ k : Fin 17, 5424 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5567 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (344+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 361) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5567, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs340 : i < 340
  · by_cases hs336 : i < 336
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs338 : i < 338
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
  · by_cases hs343 : i < 343
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs344 : i < 344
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 62 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 62, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<62) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<62) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6]
  by_cases h : i<5567
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5567 < 62 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5567) hj
    change Sat f (wantedMask (i-5567))
    rw [q]
    exact outGood f good _ hj
