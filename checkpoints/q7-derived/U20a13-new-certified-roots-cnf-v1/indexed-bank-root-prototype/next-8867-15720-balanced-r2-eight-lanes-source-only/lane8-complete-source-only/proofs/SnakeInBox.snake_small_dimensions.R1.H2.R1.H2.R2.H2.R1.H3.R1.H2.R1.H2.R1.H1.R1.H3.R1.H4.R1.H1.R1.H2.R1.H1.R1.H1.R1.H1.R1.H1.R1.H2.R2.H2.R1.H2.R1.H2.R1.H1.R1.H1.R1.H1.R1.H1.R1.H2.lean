import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x12805401a008203501800a4010005, 0x54012005, 0x94012005, 0x2480a4012005, 0x114012005, 0x8801400920410180044014005, 0x337011004c02401140500180044018005, 0x37afb22d6381840b203b0100064018005, 0x82409204401a80a4018005, 0x4401a005, 0x13401a005, 0x4400e2050020804401c005, 0x4400a00410148080022005, 0x26005, 0x6402a005, 0xd402a005, 0x5300fa071028013402a005, 0x37ae04d02480d4052005, 0x10a05f02980eb04001f40e205002680f0060005, 0xcc04001f40e20680268124060005, 0x1a6e08803ac1800900280124060005, 0x32ec0900090040014006, 0xaa8180080028010407c0300100044018008, 0x4400a00300100044018008, 0x37541600a403ac1c008003e81c40de06d0280124022008, 0x35380eb0640248120009, 0x20903d01780b805b027013003400a, 0x42005a01d007803600a, 0x42206a01d00b805800a, 0x1d600b, 0x4400a0030010004401c00c, 0x88013c09a030010007c02200c, 0x8640b803c010006802800c, 0x6f5c0b803c010006802800c, 0xdeb81840b603c010007c02800c, 0x3645a9bcdc082423c0b80580280132091046022010e06102c813c09203e01e00ec04000c, 0x10881f40e203c01800b404800c, 0xa603300b8050026812808800c, 0x11a00d, 0x2f80fc03e00f, 0x4f80fc03e00f, 0xfc05e00f, 0x2f813c09600f, 0x11e00f, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x388104062011, 0x359027007583701b00d0048821c098018, 0x6f5b4dc0f9075836018009104382040c2018, 0xcdc06601f20d805a824410e018, 0x66e0130018, 0x308164092019, 0x3645ac703081680b2019, 0x6ea83900f107583401920c604401840b2019, 0xfc07601b, 0x16c07601b, 0x17c0b601b, 0x13601b, 0x19b80cf037814009a04c823810e01e, 0x19b80cf02f814009a04b024410e01e, 0x4480de058028013e096048823811001e, 0x6781bc0be04f825811c01e, 0x66e013c01e, 0x49e01e, 0x2080fc07601f, 0x30817c09e01f, 0x30817c0b601f, 0x6ea81d60e004001f40e2061028013c052020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0xa0030010004101f00f0070020, 0x55414006002e41520990400104076020, 0x1d60b1048810407c020, 0x19b808f024411e08702d813c07c020, 0x1b2207583401800800278134082020, 0x6c8b58e16007002000fe07102e0140092020, 0x3645ac70b0038010005e02e013c09a020, 0xb0038010006102d814009e020, 0xb0038010006102f01700a0020, 0x1b22d6385801c008002f01700a0020, 0x1b220b003ac1c00cd064028012208003881700a0020, 0xe806c02dc1600a904c822010e028, 0xd403a01700a90530290110028, 0x6798150028, 0x4b2028, 0x388104062029, 0x2080e406a029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3881b40ca02d, 0x36a017007581f40e2068028013c082030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x1a1407581c4082031, 0x162031, 0x22107a03ac1780b805b02d4128034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x2080e406e035, 0x11203d41b80b50500268118035, 0x5a82cc14a035, 0x34dc0ba05b02b8158036, 0x2080fc076037, 0x2aa138099c082039, 0x172039, 0xd37690417403a, 0x3e81ec0b603b, 0x3f81ec0b603b, 0x15509c008203d, 0x17e03f, 0x34dc0c005d02b8158040, 0x6c882020eb068813c09a041, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081f40c2041, 0x348164092045, 0x6a734da0e806c0340132094048823010e048, 0xd4e69b4190048, 0x3081640ae049, 0x3c81840b2049, 0x1b5007581c40d2049, 0x192049, 0x6c881d60c9048822009c04c, 0xd9103ac122088030817c0b604c, 0xeb06783341900a0048822010e04c, 0x8841d60d4068033419004c, 0xd646a6c19804c, 0x1840ba04d, 0x1b2207803ac1920c0054028012204e, 0x6c881d60c9058028012204e, 0xd646a6c19c04e, 0x3591a9bcdc03601700b0050026412208804381840be04f, 0x3645ac703c81840b4059, 0x3645a6d06401840b4059, 0x37540f807581840b4059, 0x4081840ba059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x1b605b, 0x1f40c205d, 0x6b203980eb06482440c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x21403901a80cc064, 0x3f81c40de067, 0x1d606b, 0xdd507c02000eb05802a40f0070, 0xdbe07c01d60d006482c0152070, 0xdbe6d3c1e0070, 0x1bd6dd56dec2020f207881f00f0072, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x37adba908083e40fc07c, 0x7f02000fd07c83ac16a07c, 0xdeb6ea41f807c, 0x55a07c, 0xff04001fe0fa077037817c07e, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x3ac1bc0d806783241700a004c8238110087, 0xcc03601700a004f8264110087, 0x3fe0eb06f03681b00b80500264110087, 0x4c8244112087, 0x648244112087, 0x548264112087, 0x6482a4112087, 0x4f824411e087, 0x31c11e087, 0x33702700cc03e41b00b80500264122087, 0x2000f907a03a01b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x31c12e087, 0x3e20eb07403601700b00548280132087, 0xab05202580cc03f81b00b80548280132087, 0x2000fd07c83a01b00b805a8280132087, 0x6601f20d805a8280132087, 0x2000f907883ac1b00d006482e0132087, 0x5b82a414e087, 0x6401600a00488238118088, 0x6401a00a00488238118088, 0x3200d0058024411c088, 0xd9103ac1d00d80678324122088, 0x6601b00a004c8258128088, 0x6601b00b50548280132088, 0x1d608b, 0x22106602b012008d, 0x33412208d, 0x13608d, 0x6c01e00c005882b8158090, 0x7882c4152091, 0x688334192091, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x6c8b58e093, 0x2d4132095, 0x1ba095, 0x13306d817c0b805b82c814c096, 0x7c82e4152099, 0xff06f82000ff075837818009e, 0x49e09e, 0x7883a41620a9, 0x7c82e416a0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x3f417a0b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x1d60bb, 0x4e20c0, 0x3ac1c00c1, 0x78834419a0c9, 0x78834419e0c9, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x8901f80e006e83681a80cc, 0x3741aa0cd, 0x37c1ba0db, 0x5220e0, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x5560fa, 0x55a0fc, 0x410111, 0x418111, 0x42a111, 0x432111, 0x37ae111, 0x40a11f, 0x41a129, 0x432141, 0x37ae141, 0x41a149, 0x42214d, 0x37ae14d, 0x408161, 0x410161, 0x420161, 0x42a161, 0x430161, 0x37ae161, 0x422171, 0x428171, 0x41217d, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x4521a9, 0x4521b1, 0x43a1b7, 0x43a1bf, 0x44a1c9, 0x4421cd, 0x4381f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4421fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x36f9b2211484041f20f107583241520a004c8104062011, 0x16107e03ac18008003f81f40b8041018008002800c, 0x6ea81f00eb07003241500a003081640a0020, 0x1b220b003ac1c00c905482800f206102d81640a0020, 0x6c881f20eb07003241520a004882000e206102c8140040019, 0xdeb09c02000f907583a01b00b8050026410e07c, 0xd9103ac1c0080030816c0a00310100050022008, 0x36440eb070026012008003081640a0020, 0x8003c41d60e806c03241700b00548280132087, 0x37adbaa07583801920a003081640a0020, 0xdeb6ea81d60e006c03201500a004001e00c205b02b0140040018]
def ts : List Step := [⟨0x37adbaa07583801500a003081640a0020,53,0x760004002807e806401f003dc017000b024001cc00b80a4006601d409b800500ac007c07a80ee01c2022c0540001001e000007780c300e2038007100da01b2048409100f0024a022001b0079013801e803c0136024e04a009480f101da028009500f2⟩, ⟨0x6c8832016107582c014009104401e80c205b02080ec04000d,24,0x86010402600b0003801f805e800c0050007c00000a801de030c09100f0024a049c094008c0074041007e0103⟩, ⟨0x6c884e01900b083ac1700a004882200fa071030816c0b20500248104062020,44,0x86010801280c5023e007003f008100c800480088022027201b400f812401e2000005400ef018601bc07a80ee011800d401b012201e0018401d006c02460180092812702500380082010701f8040c0808105⟩, ⟨0xdeb6c884e016108083e41d60b80500244110071030816c0b20500248104062020,40,0x44004409c806400dc048005080a40274041c04f00a0025403c8076800000de03d4077008c02180444059008b006a00d809100f0015003bc0618061007401b00918060024a049c09400e0⟩, ⟨0x6f5b64410107c83ac1c00b8050024411008003881840b60590280124062020,35,0x31805e803d008a024c04a005202760184093012401e201c407000da01b20230089010e0218044405900e101c4022c01a8036024403c00928127025002a007780c3⟩, ⟨0x1b50d6405841d60c8050024411008704001f40e205002080f0060005,16,0xfe0204042801400ba049003d8078024e03c40830109020204140858104⟩, ⟨0xdeb6ea82c210107c83ac1900c005002441100800388140060020,41,0x9500b8025802d80a1027a012002f805e01fc04240830107020a025c04f012a01e4000005400ef018601bc038812501c0036806c80f501dc038403d8078024e04a009480f10256027c07680a0⟩, ⟨0x1bd6dd504041d60e0050024410007103081640a0020,41,0x15014201f8029804e00a404f809e009e024c049007100000118022005700a801de030c0688138006a00d809100f0024a027003d012a01e401ec03c0136024e04a009480f10256027c07680a0⟩, ⟨0x6f584e01fc08003e41d607c,12,0x1b8048005100a3014803d4077009e014004a807900ed⟩, ⟨0x6f5b6442240ff06f832010007583801700a0048822010007d03881840b60590280124062020,36,0x16800fc06900a6008a024c04a004e00a404e8030809e014004a807900ed024c049007880e1015003bc061807101c0038806d00d9011800d401b012201e004940938128⟩, ⟨0xdeb6ea81d60e0050024410007103081640a0020,58,0xa807e00a6014809e8141028004fc03d8126024804ac04f800000de01c407000da01b203d4077008c011002b8088011d021e045808f010e0218044405900e101c4034409c008b006a00d809100f0024a02a007780c3013801e803c0136024e04a009480f101da028009500f2⟩, ⟨0x6f5b7540eb070028012208003081640a0020,47,0x1c804280810198032c06d809801b0032004d01420236044405900eb01d80490070808b013e02a007780c300e2038007100da01b2034409c0035006c04880780125013801e803c0136024e04a009480f101da028009500f2⟩, ⟨0x6f5b7540f907583801b40d805c028013208804001c40b80500248080022008,49,0xa501560284053009400340138029005f00bc041c085010000e003e807c80f80030001c018807b01d8007c07a80ee013c04a80790126024803c4095809f01da02800540071024a049c09400e001c4036806c800b000003bc09480c3⟩, ⟨0x37adbaa08083c41d60e004001e00c205b0280080022008,35,0x4b8099801100a201900468120014c03d807a00f3013603d4077009e01c201c409281270250038007100da01b2023004e00ed014004a8079000b000003bc09480c3⟩, ⟨0x375410007583601600a905002640f0070,15,0x2dc04c00a801de04a406180d101b0026804f809c01da028009500f2⟩, ⟨0x37adbaa075838014008003081640a0020,65,0xa6014a02ac046809400a4041c03800fa0030001c0308146028a02680a2000b0036005c0a180ec003e03d4077009e0116027c066812602480004007800000e2038007100da01b20484047008c011002b805400ef0186034409c0035006c04880780125013801e803c0136024e04a009480f101da028009500f2⟩, ⟨0x1bd6dd503ac1c00a003081640a0020,38,0x6a009a0264051803a0075014e051c0688138006a027001b007a00f004d8078812a01e40384045809f01da028005400ef018601c407000e201b4036409100f0024a049c0940129⟩, ⟨0x37540f807583801920a003081640a0020,11,0x4c00978089013803b4050012a01e404a40840148⟩, ⟨0x1baa0a003c01d60e006482a014009104001840a0020,28,0xc8048002c80a4008e011802c008300ac03c00378071024a049c094012901c0036806c80f501dc0384071009a013e03b405000f2⟩, ⟨0xdd503c01d60e0064828012208003081640a0020,52,0x8002d003800410096011004300930128014804801120230043808780b201a2021401a80c00262035c0a5009a01e4049809200f101c2022c04f80ed014001c407000e201b4036409100f0024a049c09400ff021005200a480ad015003bc09480c3⟩, ⟨0x6ea81d60e0064828012208003081640a0020,38,0x3b80cf018a00d40190081006e0134028008501800328073014b024c049007880e1011601c407000e201b4036409100f0024a049c0940108029001f00a480ad015003bc09480c3⟩, ⟨0x37540eb070032414009103081640a0020,62,0x12003e00e000a0063004b017c02fc05880b6006e00e001a010d022e0440089011c0234046400880e501b8019006501200134029003a0075014e053005680f2024c0490078808b013e03b40500000015003bc061812201e001bc0388125024e04a009480e001b4036407a80ee01c203880a40149⟩, ⟨0xdebec8b58e0e004001840b605001e008002800c,5,0x3b004601480460108⟩, ⟨0x6f5f6440eb07002000fa0710308140060024010005001e00c,30,0x13001e003a00e4014802300a4023c04b801f021000ac02400ff029c01bc0388125024e04a007000da01b203d407700e101c4049809200f1⟩, ⟨0xdebedf36440f007583a01c00d8050026412008804001840a0020,48,0x18e045002a011100d0030803280dc00c80480052014f000600100238019001a00c404d00f200de03d407700e101fe01cc054000b001c005c000801f02420488078000f01f601c409281270250038007100da01b2000007780c3⟩, ⟨0x6df364429012c03e41e20eb06c03241520a004c8104062011,13,0x111017003d809680f401e604d403080a801de030c06b80d1⟩, ⟨0x6c882020f907883ac1d00e006c02f81520a004c8220072028,36,0xce034002a80b5017801a00328113022a03700320111021c048005c00f601e803cc07500a801de030c02b80d100d4038407a80ee00e20494093812801c0038806d00d9⟩, ⟨0x37540eb070032414008003081640a0020,65,0x2c004e013c04100850102039007180bb02a401c000300200090011c00c815102a0034409a0126024803c4075008b013e03b4050006f01ea03b807080ff0204042000580af01ae01cc054014900ae003800b814d0002007c090812201e0003c07d814800e20494093812801c0038806d00d9000003bc09480c3⟩, ⟨0x1bd7dbe6c8852025807c83c41d60c905482800c205902080c4040011,24,0xd80024091803500b40544018002f01b203680700126024803c4045812201e0049409381280016000007780c3⟩, ⟨0x1baa07583801920a003081640a0020,80,0x1ce03a401e8066004203780890085018802040598110021c043c07200e3005a02e406700c20176008000401540078008c06a801101b80190090009a014801d00450075014e054c02b80d7015e00380058073002e05340a480f2003e049007880ea0116027c07680a001500004007800001de030c037807101c0036806c80f501dc03840710121024403c00928127025004a407d8148⟩, ⟨0x37afb220758380132080030816c0a0020,39,0x1f805600170018002c0a7001100c8047c021004500a4007c093012401e202a0000800f000003bc061806f00e2038006d00d901ea03b807080e2024204880780125024e04a0084008c⟩, ⟨0x6b204e022107883ac1b00c8048821c098018,7,0x3a001900800196020409200f1⟩, ⟨0x37afbaa13808842000eb06c032014009103c01c006a018,23,0x3200a300560026055c00000a801de030c03c00f1006a04880780125024e04a0094809a013e03b405000f2⟩, ⟨0xdd503ac1c00a003081640a0020,48,0xc2051800b007302b0043c05d00dc00c80480052007400ea029c0ab0035013800d803d008800f0055407d8148024401c407801250150000009380ef025004a406c80da01c0030c07680a001e203d4077012a01e40384071008b⟩, ⟨0xdebec881d60e0064824410006102c8140040019,27,0x1f40060050029c00dc0080126024803c4084000000de01c409281270250038006d00d901ea03b807080e2015a02a007780c3⟩, ⟨0x1b2213803ac1b00c904881840ba018,11,0x32404080320104024809200f1025002a007780c3⟩, ⟨0x6c882800eb06c03241800a004c8238110080030817c060020,32,0x224043802000aa016801040220085015201c00358048008e049007880a801de030c09100f000de01c409281270250038006d00d901ea03b80708094⟩, ⟨0x6c881d60e0064828012208003081640a0020,40,0x1820440067003f01b802d008f804100840110042006102b8024c04a005202b600d40ad00ad01ea03b8093012401e20384071008b01fe04200960159015003bc061812201e004940938128⟩, ⟨0x1b220b005002200eb07003601920a004c82201000710308140040011,30,0x15004201a60244028815c00d400b40240047001a00c4075006f01ea03b80708057001c01c409281270250038007100da01b2000007780c3⟩, ⟨0x6df364414007583601920c0054828013208003800c4040011,32,0xe4021404080e401c6026405b8135009401b0091805a006000bc03080f501dc049007880a801de030c0388125024e04a007000da01b2035804d00f2⟩, ⟨0x1b220b005002200eb07003601920a004c822010006102800c0040011,30,0x15004201a60244028815c005a01a80100048008e03a803780f501dc03840058057001c01c409281270250038007100da01b2000007780c3⟩, ⟨0x36440eb070032414008003081640a0020,68,0xc4037c06e810f01ec02e8067012000c60190032804900d201a002a006c01a2035c091809d00b4057c018002f00c205800af008702ac02bc007013400e6005c0ae80ed0140007c093012401e2022c07d80ff021004b00ac80a80002003c00000ef018601bc03880e001b4036407a80ee01c20388090812201e004940938128⟩, ⟨0x1b22075838014008003081640a0020,14,0x1a8156006c022003c016101e204b00ac812201e004940938128⟩]
def os : List (Nat × Nat) := [(312,0x37adbaa07583801500a003081640a0020), (313,0x6c8832016107582c014009104401e80c205b02080ec04000d), (314,0x6c884e01900b083ac1700a004882200fa071030816c0b20500248104062020), (315,0xdeb6c884e016108083e41d60b80500244110071030816c0b20500248104062020), (316,0x6f5b64410107c83ac1c00b8050024411008003881840b60590280124062020), (317,0x1b50d6405841d60c8050024411008704001f40e205002080f0060005), (318,0xdeb6ea82c210107c83ac1900c005002441100800388140060020), (319,0x1bd6dd504041d60e0050024410007103081640a0020), (320,0x6f584e01fc08003e41d607c), (321,0x6f5b6442240ff06f832010007583801700a0048822010007d03881840b60590280124062020), (322,0xdeb6ea81d60e0050024410007103081640a0020), (323,0x6f5b7540eb070028012208003081640a0020), (324,0x6f5b7540f907583801b40d805c028013208804001c40b80500248080022008), (325,0x37adbaa08083c41d60e004001e00c205b0280080022008), (326,0x375410007583601600a905002640f0070), (327,0x37adbaa075838014008003081640a0020), (328,0x1bd6dd503ac1c00a003081640a0020), (329,0x37540f807583801920a003081640a0020), (330,0x1baa0a003c01d60e006482a014009104001840a0020), (331,0xdd503c01d60e0064828012208003081640a0020), (332,0x6ea81d60e0064828012208003081640a0020), (333,0x37540eb070032414009103081640a0020), (334,0xdebec8b58e0e004001840b605001e008002800c), (335,0x6f5f6440eb07002000fa0710308140060024010005001e00c), (336,0xdebedf36440f007583a01c00d8050026412008804001840a0020), (337,0x6df364429012c03e41e20eb06c03241520a004c8104062011), (338,0x6c882020f907883ac1d00e006c02f81520a004c8220072028), (339,0x37540eb070032414008003081640a0020), (340,0x1bd7dbe6c8852025807c83c41d60c905482800c205902080c4040011), (341,0x1baa07583801920a003081640a0020), (342,0x37afb220758380132080030816c0a0020), (343,0x6b204e022107883ac1b00c8048821c098018), (344,0x37afbaa13808842000eb06c032014009103c01c006a018), (345,0xdd503ac1c00a003081640a0020), (346,0xdebec881d60e0064824410006102c8140040019), (347,0x1b2213803ac1b00c904881840ba018), (348,0x6c882800eb06c03241800a004c8238110080030817c060020), (349,0x6c881d60e0064828012208003081640a0020), (350,0x1b220b005002200eb07003601920a004c82201000710308140040011), (351,0x6df364414007583601920c0054828013208003800c4040011), (352,0x1b220b005002200eb07003601920a004c822010006102800c0040011), (353,0x36440eb070032414008003081640a0020), (354,0x1b22075838014008003081640a0020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 312 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x253927c93c48c244120490046222f916086842e216109c6be35b1ac8d5c64831d18b0c446202db1588aa453e2941470a3450a28414009b44c425e12b076c38e1c50b184d026612f08b835c1aa0d306582e01460a004e026812e093046822411008704181b8052028 else 0x4e6270536c9a14cea64931697a4bc24e11f68f847b23d11ce8b3444a1850c0859427a10500c7f53ea9f3cf2c7943c49e10ea27423939c98e1e6d635f9ac4cd066132a194cc7c61b2b2158cac454c2a21508a7453629a14b8a5451c28b94349e44ec26e12e496e4ae) else (if page<3 then 0x6db36b5b56d926c33605afad7b6bd35c9ad6d6a6b1b53da94d4069634a5a4ed2568c345da1ecf96753339990ca4650b2158ecc4461db0e9872c3861b30ad84cc1a5feaf39754b2d590ac61618b0a5832bed5deaec571ab35596aca563a969496a4a524a87940c9ff else (if page<4 then 0x967cb3a53d28993dc9ea4f327793b499a4c5252928c91648524091f48f647923b91d482e3df19b8c846022dd16d8b5c4962490f9861c2fa1730b2843c1fa0cf04c82341160670307d6be9deccf2e7933c59df6ed676a3b41d9aec474e3945c9ee47714b73db82dbe else 0xa5952aa94f4a6a52d28693748fa46d226911484a3fd1fa8f9477a39d1ca8e346fa35d18e8c3449a1c50aa84b40aa04d02280d3d19e34eb27413919c5cdda6e73729b8cdc26d13679a2cc9e64d310987cc3a61b30b9854bc25db2de))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 45, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 301) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg301 : ∀ k : Fin 11, 5253 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 5299 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (301+k.val)-5253) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 312) : 5253 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5253) := by
  have h := origin1Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5253 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5253) := by
  simpa only [show 5253+(i-5253)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5253) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5299, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs301 : i < 301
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<5299
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5299 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5299) hj
    change Sat f (wantedMask (i-5299))
    rw [q]
    exact outGood f good _ hj
