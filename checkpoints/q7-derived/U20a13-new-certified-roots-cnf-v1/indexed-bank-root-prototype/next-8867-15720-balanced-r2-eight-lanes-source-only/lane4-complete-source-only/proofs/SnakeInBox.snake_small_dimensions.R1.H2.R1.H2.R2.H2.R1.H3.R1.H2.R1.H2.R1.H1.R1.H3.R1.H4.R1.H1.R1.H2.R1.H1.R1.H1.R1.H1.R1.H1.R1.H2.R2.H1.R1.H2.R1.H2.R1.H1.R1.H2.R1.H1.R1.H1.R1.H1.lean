import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x44009e0300100044010005, 0x127046005202000c8058010005, 0xcdd02601240900148048012005, 0x148064012005, 0x2480a4012005, 0x4401a005, 0x13401a005, 0x22005002080a4022005, 0x26005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x4600b00410148080032005, 0x6f5c19805c02d814009e04d01e008003e005, 0xcdc046013005802080a4040005, 0x66e023009802c0104052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0x26812408a005, 0x114831814c096047022010e006, 0x118831814c096047022010e006, 0x4400600200088038018008, 0xd656a7419c0300100044018008, 0x5200b00500248118088008, 0x6f5c0b803c010006802800c, 0xa603300b8050026812808800c, 0x11e00f, 0xcbb0240114010, 0xcbb0248120010, 0x2080c4052011, 0x308144092011, 0x3881840a2011, 0x1b807c032017, 0x12e017, 0x19ba04f026003c018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x2080e4052019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x3c81840b2019, 0x47817e08f02f008003e01a, 0x16c03e01b, 0x13601b, 0x4480de058028013e096048823811001e, 0xcf02f814009f04d025811c01e, 0xcf037817c0a004f825811c01e, 0x6781bc0be04f825811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0xd6485801c008002c014004001f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x30817c0b601f, 0x3f81840be01f, 0x1ac9cbb03ac13009002800c0052020, 0xa0020008203e01e00e0060020, 0x19b808f024411e08702d813c07c020, 0xb003800c205e02e01600a0020, 0xdd583f01c008003081600a0020, 0x359216008003ac1c00be04001600a0020, 0xb0038010006102f01700a0020, 0x184082021, 0x388104062029, 0x2080e406a029, 0x5882a4112029, 0x7482a4112029, 0x5882a414e029, 0x7482a414e029, 0x7482c4152029, 0x960152029, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0x162031, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x10407a035, 0xdb03d817c0b805b829812c036, 0x1a6e0db03d81d60be05c029812c036, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x99816e037, 0x359217c07e02000fe06c02e01640ac03c, 0x60820408203d, 0x15509380fa03d, 0x60820408203f, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1f00f00758380102041, 0x6082c4142041, 0x6082e4142041, 0x6082fc142041, 0x808304142041, 0x6082e4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x9c0182041, 0x2f813c096047, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x30814409e049, 0x3081640a2049, 0x3081640ae049, 0x1ac903081680b2049, 0x3c81840b2049, 0x6a742000eb06802440f804c, 0x3b01b80d006683281820a9050024812204c, 0x6b203981c4075836c12204c, 0x353a1cc075834018804c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x30814409e04d, 0x3881840a204d, 0x1840ba04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881840a204f, 0x30817c0b604f, 0x3f81840be04f, 0x5801c008003081780b0050, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0x69bf2900eb04881c40c2051, 0x1e00eb0700338190051, 0x1a2051, 0xd6481680ac054, 0x35921f808003e41d00d805b82d40ac054, 0x1ac906b03500ac054, 0x1af6d63836c0ac054, 0x1aa055, 0xd6481840ba056, 0x17c0b2057, 0x3f81840be057, 0x1ac903c81840b4059, 0x4081840ba059, 0xdbee6e01d60c105c82a40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x3f81f40f605b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x4001e20ec07403601a00c906202c0110070, 0xdbe07c01d60d006482c0152070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0x1d6073, 0x35920fc07002000f4074, 0x1ea075, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x10007e83c41d60d0054824411007c, 0x10007e83c41d60d0058024411007c, 0x364610007c83ac1d00d805e02e016a07c, 0x6eaf5921fc08003ac1ac07c, 0x6eac1f807c, 0x6eac2000eb06f03041780b805b82c014007e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0xde06783281920a00488230110087, 0x1560aa84400d805c02c01520a004c8244110087, 0x548244112087, 0x548264112087, 0x6482a4112087, 0xeb068033c1920b0050024411c087, 0x4f824411e087, 0x67824411e087, 0x67827c11e087, 0x29c11e087, 0xf883401820b00548264122087, 0x6401a00cf05802a4122087, 0x126087, 0x4f826412e087, 0x31c12e087, 0x5b82a414e087, 0xe403e41b00d70680324152087, 0x67832418e087, 0x39c0eb06f034019e087, 0x3200d0058024411c088, 0x6401a00cd0580280122088, 0x6601b00b50548280132088, 0xd403a01700b00548298148088, 0x7e039010007c83601aa0d006482e0152088, 0x7201d00d8068032418c088, 0x10e03a01c80d806a032418c088, 0x8741dc0eb068033c124089, 0x7041b00b8050026412808a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x17a08d, 0x7381dc0d0067832818c08e, 0xe707281dc0de06d033c18c08e, 0x39c0eb06f033c18c08e, 0x6f833c13e08f, 0x304142091, 0x6082c4152091, 0x688334192091, 0x68833c192091, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x21d07703781a00cf06302e8158092, 0x4420f206d03581a8092, 0x45a0f206d03581a8092, 0x2d4132095, 0x13306d817c0b805b82c814c096, 0x304142099, 0x6082e4152099, 0x7c83641aa099, 0x7c83641ae099, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x1a407202d01580a5, 0x7883041620a9, 0x6082e416a0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01d00b0, 0xd902e81680b3, 0x4ca0b4, 0x30417a0b5, 0xf907403601aa0d0066832418c0b5, 0x7c83d41aa0b5, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x8083fc1820bf, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x6a83341920c5, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x37c1b20d7, 0x3dc1be0d7, 0x7f83e41ee0d7, 0x1d60e5, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae17d, 0x440191, 0x448191, 0x45a191, 0x44a199, 0x45019f, 0x45a19f, 0x46219f, 0x4421a5, 0x4521a9, 0x4621a9, 0x4501b3, 0x44a1b7, 0x4501b7, 0x4581c1, 0x4421c5, 0x4381c9, 0x4401c9, 0x44a1c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x4481cf, 0x4521cf, 0x45a1cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4581f1, 0x4601f1, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4421fd, 0x43a1ff, 0x4401ff, 0x4501ff, 0x4581ff, 0x4601ff, 0x4b224f, 0x9c04c8259, 0x9c44ca259, 0x4ce259, 0x55a259, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x6df35380eb06c034019e0b0054821c0e0048, 0x1acb, 0x6b241c008002c01580a0020, 0xab03f80fd07a03ac1b80bc, 0x6a772ec0eb06e03041520a004901840a2049, 0x1b707583a01700b405802a414c088, 0x1ac80c803ac1600a004401840a2049, 0x1b2311483ac1d00e006c02c015208804381840a2048, 0x6eac1f20eb06f03041780b805b82c014007e, 0x7201d60e806c024011008703881840a2048, 0x1ac907c03ac1c006102c0140082029, 0x3757b2308083e41d60c10400140082029, 0x1ac907c03ac1c00610280124082029, 0x3e20eb07403601700b00548280132087, 0x36fdac907482a40f0070, 0x6f5f75626407583801820a904c821c0c2029, 0x6c881d60c9058028012204e, 0x6f5c4c80eb07003041520990438184090029, 0x1bd7d9109c41d60e006082a41320870400184092029]
def ts : List Step := [⟨0x37ae26407583801820a904c821c0c2029,67,0x1ac00d0018007c01fc009800800fc038006f80770180007000480e302c803a00748096024e04e8099816b0284050007c00f401de028c051005e00ba02d40b8000602de054c0aa011402ae05640ad011902b805b407380b901cc04700908122024603480890110022202940ae811802ac04580610000008401700a7804a⟩, ⟨0xdebeeaf593a6e07c83ac1d00e006082e016e0b0054829814009804402000c20590280104052005,29,0x16300a403fc07d8069016802c004c009e0082022c0480022005200a80018005004c055008a011d02460538021016902b401540a8804a⟩, ⟨0x3757ac9d4e85802000eb07003241820b805b82c0140091044021c10006102c8140040019,14,0x5b00d5010002c004c0082013c01040458090005200a8084815f⟩, ⟨0x1babd91ea742c010007c83ac1d00e006c03241820b805b82d41600a004c024410e0800308140082018,17,0xbb01ba02f00400023010600dc058009e0082026c05680fb02aa0454021015f⟩, ⟨0x6f5f757ac913203e41d60e807003601920c105c02dc1600a9050024410e08003081640a0029,33,0xcc01dc04b4096014602880400053800b00880034028004f02e80550013017302ae05c8062811f024603d40878000008405c405d016902b401700a7804a⟩, ⟨0x6f5f757ac9d3709382000eb070030416c098048821c10006102c8140052020,29,0x12b029a00cc05880ec0168027805e0098008200d4045809000420088014802a00060014013015400a6045008e812301ea03d80810000⟩, ⟨0x3ac19e0c90580280122087,3,0x2ec05e80dd⟩, ⟨0x359216007002000c2059028013c040019,6,0x41004101160240014802a⟩, ⟨0x3757ac908003ac1d00d80648304140098048822010e06102f816409e018,21,0xc40064033c0950149029802c405e00ec011e008c05a008b0070020c0410091013c043c0aa8115⟩, ⟨0x37afbabd6489901f20eb07403801b00c906082e01600a9050024410e08003081640a0029,24,0x1b801ec03a807e013601040bc8178010005dc0ab817602ea048c0a7004202e202e80b4815a00b8053c025015f⟩, ⟨0x1bd7dd5eb244c80f907583a01c00d806483041700b0054828010e08003081640a0029,41,0x14b027a02c406c00ec017c031c05a0034013c020004c00390082055c0458090022805e0014802a02a800940a9801d02f405a40918155022a030802101710012000002e014f009404700ad015f⟩, ⟨0xdebeeaf59226407583a01c00d806483041700b0054828010e08003081640a0029,29,0x157010004500bb808202a800700208026004a025c0160093015205ec09180d202aa045402101710012000002e014f009404700ad015f⟩, ⟨0xdebeeaf59226407583a01c00d806082e01600a9050021c10006102c8140090029,26,0xb900c502ec05a405500b800580070013015302a80450037017c01a4053802101710012000002e014f009404700ad015f⟩, ⟨0x359216007583801820b905802a414009804382000c20590280120040010,22,0x40017701040070020806e02ae009404b81140058024c0aa00a9012a03c40690155022a045c0ad015f⟩, ⟨0x1ac90b003ac1d20e006482c01520a004c021c10006102c8140082029,24,0x2ae020008a008202ee0550020803b004c009404b80430058024c05080a901e403cc08d0155022a01080ad015f⟩, ⟨0x37afbabd6489901d60e006c03041600a9050021c10006102c8140090029,54,0x28813001fe03ac02a80b4006000d40bb0098013c02f401c81690082020004580aa012000880bc0029005800a80018005003800980a98154022801b4037017f009001180be817e023a048c0690116029c054402101710012000002e014f009404700ad015f⟩, ⟨0x37afbabd6483ac1c00c104c02000c20580280104052005,17,0xec016801000118092020c00d80b40160010800fc007011d0246055408a8042⟩, ⟨0x6f5f59226407583801820b1054821c10006102c8140090029,46,0x948014006602f80638034013c020001c804100dc055c0458090004404500bc00290054000c0aa002502a6001000e8045008e019c06d811d0246055408a80c2000200280a7004202e20024000005c029e012808e015f⟩, ⟨0x37afbabd6489901d60e006082a410e0800308140090029,27,0xe4020808b012000a401500250068007407500da0300060804b01810246055408a80c2008405c4004800000b8053c025011c⟩, ⟨0xdd5eb201d60c104b024410e06102f816409e019,25,0x12b029a00cc05900ec020e02a405a00350056020c01c0082013a0278088811302b0055808b01540228055c0ac802c⟩, ⟨0x1bd7dd589901d60e006082a410e0800308140090029,41,0x7601b801e803f009c0082061003f802202ee036806d8003000a0070008002602a6055008a006d02ae05640c1811d02460348088010902ac0458061014e008405c4004800000b8053c025011c⟩, ⟨0xdeb89901d60e006082a410e0800308140090029,33,0x410104025c0b700da01b600ac00e0010004c054c0aa011400da055c0ac815a02b8061408e812301a405600ab0116008405c4004800000b8053c025011c⟩, ⟨0x1bd7d6483ac1c00c104c021c1000610280124082029,47,0x31001900d7027c04a809c814c0294020005e00b201d8055c01180b40228036801c8098010402780aa001c00820098012809a012000a00398072030205a40ae016a02b4048c06901110226055408a80420012000008e015f⟩, ⟨0x6f5c4c80eb070030415208704001840a0029,16,0x50004001301540228055c0ac8187030c0474000004200b8053c0250171⟩, ⟨0xdebeb274dc24e08083e41d60c104001700b205602080e0052020,19,0x12c026003c00ac010c02c00b4014202bc0838105020c0480092011a0236044c0ae015a⟩, ⟨0x6b274dc26409a04001d60e807002e01600a9044021c10007803081640ac05402880e0052014,32,0x1fa0234027010e001602d002c0099015e029800900a7020204000a3016501ea03d8081011b022600000a7005c029e01280ae015a012c01c4055008b⟩, ⟨0xdebeb274dc26407583801820b0054828012208704001840b2029,45,0x790214049403b00c100f601f4044806d02d803d0079818a031202a8014802c0054009c0060095004c055008a011f0220042408b011a018400000a7004200b8053c02501710114045c0ad008500e2062005c015f⟩, ⟨0x6f5f59226407583801820b0054828012208704001840b2029,21,0x14301a603dc07900d4014201ec040807c010005dc037015703160468061008a02b401c40c4015f⟩, ⟨0x6f5f593a6e13203ac1c00c105802a412008704001840b2029,49,0x1700da034005d013f031403dc0c480a102d802a8010001e000e00a4016002a004e003000e0095004c054c0aa0114023e0348088811602340538021005c029e0128045011702b402140388188000803080b8800a0000055408a815f⟩, ⟨0x3647a9d08803ac1920b0054821c0c205102080a4022008,20,0x27604fc06b00f701e4031c00d80a1002e0058010001e000e0444084811a00000108045015f⟩, ⟨0x3593a9dcbb86d823c0eb06783241700b0054821c0c20590288080032017,53,0xfe00a20234016805401f801ec017002101dc01f401a00cc0142036405f80f701ac050809700e1027604b009b8138026804d406700c701ea04080878111021204680aa8115018402280ad0096010c02e80aa01530044022c014802a01e602a8016015f⟩, ⟨0x37afac913203ac1c00c105802a414008704001840b2029,54,0x4680c6021004d804f8141020a03dc050807b010201f0040018f0262059407980f1015400a4016002a0006009400e818e017401b80ab818d0008063008e011d023c044008d0155022a03080050000029c010802e014f009405c4045015a012c01c40c4015f⟩, ⟨0x1bd7d6489901d60e006082a414008704001840b2029,51,0x2340868108019001e003d8080020201b80ab80aa022800a4016002a02a8051c09d813a004a054c09b8134026a00740b3807d010200800508045009203bc03300db00d0064003880960234055408a80c200b8053c0250171011406200ad015f⟩, ⟨0x6a741e20eb06482c01520a0048821c0c2051,12,0x1a8034c03d814300f803dc04000f202ee0308045015f⟩, ⟨0x1b23d37e5db2900eb06082c01520a0048821c0c2051,18,0x9280790182042803d808002c401bc038006e03240284044011a018402280ab815f⟩, ⟨0xd91e9bf2ed94808803ac1820b005482801300870308144082029,14,0x37018e003e0070002019301a4055408a80c2001400000ab815f⟩, ⟨0xdebeb244c80eb07003041520a004382000c2029,27,0x80050801c01de036c0ca0114004a00900aa000e0022064408e011d01a404680aa81150000010802e014f009405c40c4015a⟩, ⟨0xdebeb244c80eb070030415208704001840b2029,55,0x3e404600e5025e05180988165018a03cc02a00aa00440084014802c0054000c0aa0034004a054c00e818e0174055c037018d00e2025808e011d020405380a8804203100568075006500c8018c031005c029e012800200da032a03080b8800a0000055408a815f⟩, ⟨0x6f5f59226407583801820a904382000c2029,31,0x1b80c7001f02ae007008a002502a8003800881960008018806d019502b4047008e80d202aa0454061000a0000010802e014f009405c40c4015f⟩, ⟨0xd6403ac1b00c906082c015209104381e00c2051,28,0x148031805000e20270050c092810b0214034c065007601a801e8040807c00fe05dc06d0112022004240528156022c030804500ba⟩, ⟨0x6b202200eb06c03041600a904381e00c20510240104052008,34,0x67013601e604f005200d602bc031c00d807f002c0080001001e000e00700cc00d20224044408480a502ac0000021008a02a6055008a0157017401b40ac8116⟩, ⟨0x37ae26407583801820a904382000c2029,46,0x9c001500d8031c00d807f002c0008003801c0092011c06d804d033202e8036802200e202580160003000a0040013015302a804500ab8159032e02280c4011c023a03480ab0116000200000a7004200b8053c0250171⟩, ⟨0x1ac908003ac1820a903f01f00f0070,24,0x21802cc080810e015c05140a48148028204fc0a000f801de02d007880a102b802a80b6015a02200444089811a⟩, ⟨0x1b2308003ac1920a904882200f8070,6,0x6f00ab015e02840ae011a⟩, ⟨0xdebeb2055810007583441920c105c02c012c09104701f80f807002e016c0a004f01e0080028005,28,0x26404a80768031020603b001780af016800d400c8119001e0020051007a01bc037008c011b0226055808b01540228055c0ac80da⟩, ⟨0xdebeb2055810007c83ac1b40d80648304152096048823810e07e03e01c00b805b02800f0040014,20,0x1c403180668145026c049809280c9033a03c408900c2000002e003f817701b603680ab0116⟩, ⟨0x37ae26407583801820a904381840a0029,63,0x2b006f00af00c2028c0cf003d011c00ac0ad819c00fe05dc05c00da01b60074004811c023c0448052815d023005600ab00c202a4016402b8153001800a8014809601280088001814e000a01b401400100000010808e802602a804500ab817102b2066c02f005d00be018002e014f009402d40cd0116⟩, ⟨0x1bd713203ac1c00c1054821c0c2029,21,0x87033e00400aa011402ae05640cd805e00ba017c03000b5033405c4021005c029e0474000004a⟩, ⟨0x66e04480b0050026412208804381fc0c205f,6,0x1800bc018600d401d009e⟩, ⟨0x1ac915607f01d60bc05a81840ba059,9,0x161015e02a0049809b012e02700ae015a⟩, ⟨0x6b24558160075838019c0c105a82c0152099048821c10006102c8140080020,29,0x11402ae055004001a1010601040d100b40208016c02d01480250034405b80cb01c8034808d811301e003ec0ae015a012c036805c015f⟩, ⟨0x6eac2c010107c8380182080030814009e020,7,0x104041809b016802bc0838106⟩, ⟨0xb0038010006102d814009e020,3,0x1040410097⟩, ⟨0x3592160075838019c0c906082d4152098048821c10006102c8140040018,22,0x4d8041015a05e40d200f30154024c0d2808002ae04500aa002601e003ec0ae015a012c036805c015f⟩, ⟨0xdebeb241d60e006483041600a9048821c10006102c8140052020,33,0x10702ec02d00b30098013c055c0208080011602a80480178005200b001501a6034605dc0918152029c03c007d80fa00d405400d0004a02b8056806d015f⟩, ⟨0x1ac9d4e05801d60e006403041700b5058028010006102c8140080020,23,0x41c02d80b401a202600720041004c02a804b815400e801cc014011400da055c069011601f605700ad0096⟩]
def os : List (Nat × Nat) := [(369,0x37ae26407583801820a904c821c0c2029), (370,0xdebeeaf593a6e07c83ac1d00e006082e016e0b0054829814009804402000c20590280104052005), (371,0x3757ac9d4e85802000eb07003241820b805b82c0140091044021c10006102c8140040019), (372,0x1babd91ea742c010007c83ac1d00e006c03241820b805b82d41600a004c024410e0800308140082018), (373,0x6f5f757ac913203e41d60e807003601920c105c02dc1600a9050024410e08003081640a0029), (374,0x6f5f757ac9d3709382000eb070030416c098048821c10006102c8140052020), (375,0x3ac19e0c90580280122087), (376,0x359216007002000c2059028013c040019), (377,0x3757ac908003ac1d00d80648304140098048822010e06102f816409e018), (378,0x37afbabd6489901f20eb07403801b00c906082e01600a9050024410e08003081640a0029), (379,0x1bd7dd5eb244c80f907583a01c00d806483041700b0054828010e08003081640a0029), (380,0xdebeeaf59226407583a01c00d806483041700b0054828010e08003081640a0029), (381,0xdebeeaf59226407583a01c00d806082e01600a9050021c10006102c8140090029), (382,0x359216007583801820b905802a414009804382000c20590280120040010), (383,0x1ac90b003ac1d20e006482c01520a004c021c10006102c8140082029), (384,0x37afbabd6489901d60e006c03041600a9050021c10006102c8140090029), (385,0x37afbabd6483ac1c00c104c02000c20580280104052005), (386,0x6f5f59226407583801820b1054821c10006102c8140090029), (387,0x37afbabd6489901d60e006082a410e0800308140090029), (388,0xdd5eb201d60c104b024410e06102f816409e019), (389,0x1bd7dd589901d60e006082a410e0800308140090029), (390,0xdeb89901d60e006082a410e0800308140090029), (391,0x1bd7d6483ac1c00c104c021c1000610280124082029), (392,0x6f5c4c80eb070030415208704001840a0029), (393,0xdebeb274dc24e08083e41d60c104001700b205602080e0052020), (394,0x6b274dc26409a04001d60e807002e01600a9044021c10007803081640ac05402880e0052014), (395,0xdebeb274dc26407583801820b0054828012208704001840b2029), (396,0x6f5f59226407583801820b0054828012208704001840b2029), (397,0x6f5f593a6e13203ac1c00c105802a412008704001840b2029), (398,0x3647a9d08803ac1920b0054821c0c205102080a4022008), (399,0x3593a9dcbb86d823c0eb06783241700b0054821c0c20590288080032017), (400,0x37afac913203ac1c00c105802a414008704001840b2029), (401,0x1bd7d6489901d60e006082a414008704001840b2029), (402,0x6a741e20eb06482c01520a0048821c0c2051), (403,0x1b23d37e5db2900eb06082c01520a0048821c0c2051), (404,0xd91e9bf2ed94808803ac1820b005482801300870308144082029), (405,0xdebeb244c80eb07003041520a004382000c2029), (406,0xdebeb244c80eb070030415208704001840b2029), (407,0x6f5f59226407583801820a904382000c2029), (408,0xd6403ac1b00c906082c015209104381e00c2051), (409,0x6b202200eb06c03041600a904381e00c20510240104052008), (410,0x37ae26407583801820a904382000c2029), (411,0x1ac908003ac1820a903f01f00f0070), (412,0x1b2308003ac1920a904882200f8070), (413,0xdebeb2055810007583441920c105c02c012c09104701f80f807002e016c0a004f01e0080028005), (414,0xdebeb2055810007c83ac1b40d80648304152096048823810e07e03e01c00b805b02800f0040014), (415,0x37ae26407583801820a904381840a0029), (416,0x1bd713203ac1c00c1054821c0c2029), (417,0x66e04480b0050026412208804381fc0c205f), (418,0x1ac915607f01d60bc05a81840ba059), (419,0x6b24558160075838019c0c105a82c0152099048821c10006102c8140080020), (420,0x6eac2c010107c8380182080030814009e020), (421,0xb0038010006102d814009e020), (422,0x3592160075838019c0c906082d4152098048821c10006102c8140040018), (423,0xdebeb241d60e006483041600a9048821c10006102c8140052020), (424,0x1ac9d4e05801d60e006403041700b5058028010006102c8140080020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 369 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x277139c99a4b0253125092248b24211848b04562279138896448218107c81640620210088003fd1f68f687b03d71d80eac7143171870c045de2ee16a899849c1cf0cd06342a415008e83f01f40db06b031817e0bd05c82cc15e09004601e80ec07402c8158056028 else (if page<2 then 0x4c4257d2ac94e4a5252528c94249d24cd23a8e8472a3891b48d846b23491a28ce45ba22510c882440a1fd0fc87d43e21ed0ec862430a1810bc856421a10902c8043fc1f9cf207633b11d74eb671d37c1bd0d8c64b3189850c246103071824c0e5db2ea141c9e24ef else 0x62db1698acc53627b119886c40619b0c581cbf35f8afb17d2be25e3aeed748b9f5cf2df16f4b785b8ada56c6b585abad25690b435a0294d492a4251a28a5444a1e50da849414a024ffa7cd3dc9e74f327493a09ce4e527113869b14d2268d34499d4caa64d31a989)) else (if page<4 then 0x7e0bef5f54fa77d23e79f1ef787b9bdb1eaaf3b79abcd1e5af2178ebb89d70eab753ba81cdee6d72ab945c42e0a6f03775bb0dcc6e53719b88dc36dcb6cdaf2d696b43591aa2d486943489a18ce466ab35199accb66532dd964ca664fb271924c8163cb1bd8d6c64 else (if page<5 then 0x978cb165892c3960caf256d2b4959cac65612af9524a8651d28d94149e24ed26893349964c925d929c9464a12358fdc76e39b1ba8d045ea2e71668a6c4ca26313089744b225712a893c49a24b124887432a18d0c1842c2120ed02580cc06202affe7fe3f95f8efc6 else 0x1569ab35582ab5540a94d49e9eb4e7a62d2fe97b4b6a53d286933434a13d0826d53699b34d8e6bf35e9aecd6e6a134e9a64cc665d32d9964c9663531998c4c5a62b310983cc1a60b30497b4bd65e72f2))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4977 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4977 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4977 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4977 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4977 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 30, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4977 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 350) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg350 : ∀ k : Fin 3, 5116 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 5224 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (350+k.val)-5116) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 353) : 5116 ≤ seedRef (i) ∧ seedRef (i) < 5224 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5116) := by
  have h := origin4Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5116 ≤ i) (hi : i < 5224) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-5116) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5116+(i-5116)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-5116) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg353 : ∀ k : Fin 3, 5224 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 5290 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (353+k.val)-5224) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 356) : 5224 ≤ seedRef (i) ∧ seedRef (i) < 5290 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5224) := by
  have h := origin5Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5224 ≤ i) (hi : i < 5290) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-5224) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5224+(i-5224)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-5224) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg356 : ∀ k : Fin 5, 5290 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5359 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (356+k.val)-5290) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 361) : 5290 ≤ seedRef (i) ∧ seedRef (i) < 5359 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5290) := by
  have h := origin6Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5290 ≤ i) (hi : i < 5359) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-5290) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5290+(i-5290)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-5290) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg361 : ∀ k : Fin 3, 5359 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 5428 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (361+k.val)-5359) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 364) : 5359 ≤ seedRef (i) ∧ seedRef (i) < 5428 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5359) := by
  have h := origin7Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5359 ≤ i) (hi : i < 5428) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-5359) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5359+(i-5359)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-5359) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg364 : ∀ k : Fin 5, 5428 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 5482 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (364+k.val)-5428) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 369) : 5428 ≤ seedRef (i) ∧ seedRef (i) < 5482 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5428) := by
  have h := origin8Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5428 ≤ i) (hi : i < 5482) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-5428) := by
  simpa only [show 5428+(i-5428)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-5428) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5482, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs356 : i < 356
  · by_cases hs350 : i < 350
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs353 : i < 353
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
  · by_cases hs361 : i < 361
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs364 : i < 364
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<56) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<56) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<5482
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5482 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5482) hj
    change Sat f (wantedMask (i-5482))
    rw [q]
    exact outGood f good _ hj
