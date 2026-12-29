import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x82408802400a0030010005, 0x33cc11107582a006a03000c8030010005, 0xda8679841212807582a006a03000c8030010005, 0x12805401a008203501800a4010005, 0x148044012005, 0x33d00a804c0044012005, 0x114012005, 0x13401a005, 0x4400e20500148080022005, 0x26005, 0x6402a005, 0x9402a005, 0xd402a005, 0x34dc2ac09403ac1620910340100032005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x11404a005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xa603300e206502e014009a005, 0x32ec0900090040014006, 0x4400a00200088038018008, 0x8c01840ae02000f8064028008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x42005a01d007803600a, 0x40a06a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x8240b803c010006802800c, 0x8400b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x10481840b603c01d808002800c, 0x33010007103701b00b8050026811006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0xcdc047813c09802f00f806e00e, 0x27807c02200f, 0xf806c02e00f, 0x2f807c03600f, 0x11e00f, 0x1b22075834010004f0268104040010, 0x184042011, 0x2080c4052011, 0x3880c4052011, 0x122011, 0x1b22d63838010006102f00e004001f00d806402c014, 0x9a02d00e803c01c00d4048014, 0x1640aa015, 0xd9103f41f20eb06482440f8015, 0x5600f005902b0150090018, 0x66e0130018, 0x184042019, 0x3c81840b2019, 0xfc07601b, 0xcf02f814009f04d025811c01e, 0x6781bc0be04f825811c01e, 0x66e013c01e, 0x49e01e, 0x3645ac70b003800f206102c814004001f, 0x18404201f, 0x30817c09e01f, 0xcf304401500900438140060020, 0x1d60b1048810407c020, 0xb0038010006102d814009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0x1b22d6385801c008002f01700a0020, 0x184082021, 0x142021, 0x1bc0ce027, 0x6798150028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0x1c80dc06a029, 0x2080e406a029, 0xb802000e206e0340134082029, 0x1b5007581c40d2029, 0x1b5007581e40d2029, 0x1a1405702b005c02c, 0x3881b409a02d, 0x3881bc0ce02f, 0x2000fe07903a01c40d005002780dc06a030, 0xb801e40e2067030814009e030, 0x36a017007582000fa071034014009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x10407a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x19e612702a0130039, 0x172039, 0xd37690417403a, 0x7a03b, 0x60810407e03d, 0x7e81f40da03d, 0x15509380fa03d, 0x17e03f, 0x290127088438019008083ac1820b805802a013e0940488238110040, 0x2000c105e02d41600a004c8258110040, 0x2aa12704001820b004c8258110040, 0x10007883ac1d00c105c02c0140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02c0140040, 0x1a6e0e004001d60be05e02e0140040, 0xe004001820be05e02e0160040, 0x4e2040, 0x67982200a8048021c0a0041, 0x4081f40c2041, 0x6082e4162041, 0x1640aa045, 0x192049, 0xd646a6c19804c, 0x1840ba04d, 0x3e81c40da04d, 0xd9103ac1a00c9058028012204e, 0xd646a6c19c04e, 0x3f81840be04f, 0x3591a9bcdc03601700b0050026412208804381840be04f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5801c008003081780b0050, 0x1d40b2055, 0xb6055, 0x17c0b2057, 0xb6057, 0x1ae057, 0x37540f807581840b4059, 0x1b2059, 0xd646a6f370091047821c0c205f, 0x1be05f, 0xd916b1c1c0060, 0x4081f40e2061, 0x4081f40f2061, 0x4081fc0fa061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x3f81c40de067, 0x3f81e40ee067, 0x1baa07c03c01d6069, 0x1d606b, 0x7e82040fa06d, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1f2079, 0x9602000fd075833c1920a0048822010e07c, 0x9c02000fd07c83ac1920c104c824410e07c, 0x10007e83c41d60d0058024411007c, 0x7f02000fd07c83ac16a07c, 0xfe03f41f40f4076037017807c, 0x3f810007e83d01d607c, 0xdeb6ea41f807c, 0x55a07c, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0xcc03601700a004f8264110087, 0x648244112087, 0x648264112087, 0x7381d60d0067832411c087, 0x4f824411e087, 0x25c11e087, 0x4f826412e087, 0x5b826412e087, 0x270132026412e087, 0x10007c83c41d60d00648304132087, 0x39c0eb06f034019e087, 0x3200d0058024411c088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0x7041b00b8050026412808a, 0x1d608b, 0x93c17e08f, 0x22908003e41d60d006482c4150090, 0x1a9cca403ac19e0c906082a0132091, 0x304142091, 0x788304162091, 0x788344192091, 0x1b205d02d8166092, 0x6c8b58e093, 0x8841fa0f907202f01700b505902b0150094, 0x2d4132095, 0x142095, 0x304142099, 0x6082e416a099, 0x7c8304172099, 0x2701270304172099, 0x7c8364192099, 0x37c1b609b, 0x1ba09b, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x26407f830417e0b1, 0x80830417e0b1, 0x4ca0b4, 0x7c83041720b5, 0x4ce0b6, 0x6082fc1720b7, 0x7f830417e0b7, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x2ac1550a404e025807f83301820bf, 0x8083f41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x78834419e0c9, 0x7883a41a20c9, 0x7c83c41d20c9, 0x1560aa8520270133096049c0cc, 0x7781fc0e006f83681ac0ce, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x369c0eb, 0x5560fa, 0x55a0fc, 0x408111, 0x410111, 0x418111, 0x422111, 0x42a111, 0x432111, 0x41a119, 0x40a11f, 0x41a129, 0x422129, 0x432129, 0x412135, 0x40a14b, 0x41214d, 0x42214d, 0x41a159, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x430161, 0x410171, 0x422171, 0x428171, 0x430171, 0x40a17f, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x4421b3, 0x4501c1, 0x4581c1, 0x4621c1, 0x43a1cf, 0x43a1df, 0x4381f1, 0x4401f1, 0x4481f1, 0x4581f1, 0x4601f1, 0x4421fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0xbf03f810007f03b01b80bc03b, 0xdeb83ac1c00c1, 0x6c882c00eb07002000fa05b0280050022008, 0x364411107e03ac1c008003e81d00b40500220050022008, 0x5802000eb070032418208002e0140040019, 0x2000fd07c83a01b00b805a8280132087, 0x8884001d60e807003601980c906082e011008003c014009a03c010006002800c, 0x1baa0b003e01d60e006482e014009904401f40a0020, 0x6f582c010007c03ac1c00c905c028013208804001f00a0020, 0x1baa0b003e01d60e004001fc0a0020, 0x2000fd07c83ac1820b805802800f8040, 0x375416007c03ac1c008003e814009e020, 0x7583801820a9, 0x4600f20610148080032005, 0x1b2208883ac1c008003881a00a004f0180080018008, 0x6ea82c20f107583401820b0054028012008003e81840a004f, 0x2aa0e004001fe0f906082c0140040, 0x1d60e00668324182050, 0x1b50075833010007d03881700a004d0148080022005, 0x10107583801920c104001f40a0020, 0x6ea84220eb06602000e206c03401700a004f, 0x3ac1c00c9060828012208003e81c40a0020]
def ts : List Step := [⟨0x1d60e0064830414009104001f40a0020,61,0xfa004a040c02f004300d4035803380b6010e02a8055802900d801b405880da0232043c0380120023e00a80678079017402ec04a0146014e00b806680ce01b003a007480f001e203ac04b80ea0130029407600b5024a03b4094012a00ee01d80a1012c011204b409801320252049c0778144⟩, ⟨0x1baa0b084001e20eb06803241820b0054028012008e04001f40c2050,15,0x468054811c00f4033c0a000e801d2049c077812c014a03b009680b5⟩, ⟨0xdd505842000f107583241820a8050024010007d030814004000c,50,0x4a80d4006c034c01a00100244031001d802600d601e807080e0029001c0014805900e2005801f80f901ec041408300ea013003c4075812e01e0049c07780a5000c0054000801d02480494005804801da04a0095012c000003b009680b5⟩, ⟨0x3ac1c00d006483041600a004001f40a0020,50,0x58007a023404f008e00af019e03a007480a5006804d40440044029202500a18015000200740920125001601200768128025404bc04b80ea013003c00a381440012000007600b5027a01dc03b014202580224094812701de04b40980132⟩, ⟨0x1d60e006483041600a004001f40a0020,57,0xa6022400e8061811e007c04f0068007a01c203800a500e801d201100430042015000d009a81490128050c00a8001003a04900058048025e025c075009801e0051c0048000027a01dc03b0142011204a409380ef028804940768128025404b005280ec025a04c009900b5⟩, ⟨0x1f00eb07003241820a004001f40a0020,56,0x1a0064030813300a004e00428095025c001802100a8006804d40a4809402860054000801d0248002c024012f012e03a804c00f00012000003b807602840224094812701de051009280fb01ea00fc02c814b028e029407600b5027a03b4094012a025804b40980132⟩, ⟨0xeb07003241820a004001f40a0020,66,0x328134004804dc03a00310100020401980c301c402680a60102020003d407a003f00b2052c0540082010c00d00220042026a052404a0143000c00540a380f0003a04bc04b80ea01300294000800b02480494024013d01da04a009500750012000007600b500ee01d80a1012c011204b409801320252049c0778144⟩, ⟨0x7583801920c104001f40a0020,49,0x27005e00a000b001e01ec04100830135001801980300007006800e806400150182032405c814d028803b800e80f101d600040058124024a03b4094012a027a002400000ec016a01dc03b0142025802240968130026404a409380ef⟩, ⟨0x2000ff07c83c41d60c90608280122040,10,0x8c81200282033c05d00bb01d003a407880eb⟩, ⟨0x2000ff07c83c41d60e806082c0140040,8,0x23204800a080d001d003a407880eb⟩, ⟨0x36a1a6e10484a02000ff07c83c41d60d006483041500a00438100018005,30,0x3700d401a2016802d8004022e00d005b80af019a033806c00da00e003c40758006002a053c000801d02480494005804801da01640a800e2⟩, ⟨0x1b50d910824250118075833015008103e81840a004f0180080032008,28,0x26005c049803b01e40488091805b0008003007880eb025203b4094012a0012000007600b500ee01d8096012701de01c00390100⟩, ⟨0xd370a404b010007f83e41d60e806c03301820b5050026410e040,12,0x1b601b807900b4026c02fc05a80da00e003c407580c3⟩, ⟨0x1b50d910a401fe0f907883ac1980c906082a014008103e81840a0020,52,0x230045003700b301a202b8069815301860314054003402a401e8070015101f603e407a80f4007e01640a80006002a053c00e80a50002002c09201250198012007681280254002403b012c024e03bc00000ec016a029007100da00e001c807880eb⟩, ⟨0xa402000ff07c83c41d60e8066030416a0b00540250124040,22,0x5f00f20178036c06b806f02320458090011d01a0033406c00e601d003a406600da00e003c407580d4⟩, ⟨0x3ac1c00c906081f40a0020,63,0xc01f805902aa034c02d8122000e00d006400150182032405c80c002a803880518070012a0250046007201160228052014e01dc007407880eb012c04b807800e5017a0224094812f012e03a804c00a50002002c092012501da04a0095013d001201d80a1012c024e03bc00000ec025a04c009900b5⟩, ⟨0x4421de0e00678320101075838019c0cc06082e014009604a024411008003e814008001e,53,0xde01c802140420083002601fc08001060212051404400c600ac01e002780390070025006900ba00b201a007800e5025e025c07500980000012009e807700ec0224094803b015400e809280ed025004a805280ec016a01e809380ef025804b40980132⟩, ⟨0x1d60e006703301820a004c824411008003e814008001e,71,0x6400400fd0044043003f005600f0013c02600a30128017406580ba00b201b80350157019a025809700f0025e025c0750098001201dc03b008902520368062007a024e03bc008805b0000012009e80bf0222045408d8110021c044c08c0114016402b001d012501da04a0095012c014a03b00968130026402d40698122007603c40758070⟩, ⟨0x1d60e006483040fa050,47,0x2e804a006a011402900ac00b80158029c01a003a0076005401a803d008a00ac023015601e0007407880eb012e03a804c00890252049c07780a50002002c00000ec016a049009280ed025004a8096012d026004c809e8142⟩, ⟨0x8083ac1c00c906082000a0020,69,0x131003601ec025004900f4016005c0090011e00d00470015027c005000500f9020203d8085010d020a0418081813a01cc039c049001d025604bc000800b000003b005a8124024a012009e80ed025004a803b8076028404b0044812d0252049c0778094012e025404880dd0260037005180df0142056404b0098025c03c00750132⟩, ⟨0x8083ac1c00c90608280100050,84,0x132015004f8059018e01a001c0118021c045409081140226044008880ca017e01e8059005f01aa034c02d80b8015802a807180c40246029c01a003a007601c000a8035007a0114015815a0146024404a809401be037406e00e8003a03c407580e5012e0224094812701de0294000800b000003b005a8124024a03b4094012a025804b409800cc027a050805100d9014205640990096013004b807800ea⟩, ⟨0x2000eb070032418208003c8140040019,23,0x3e4082813e026a000007600b5009004f40768128025401dc03b0142025802240968130026404a409380ef⟩, ⟨0xf807583801920c105802801100800388140062020,58,0x10003a020802b009c80690184003803100d300b60498091805100e00128024804b019a033806c00f101d60294024013d0012000007600b500ee01d80a100890252049c07780a201b202840ac80960068057004a80ea013004b8078015b024a03b4094012a025804b40980132⟩, ⟨0x5582aa14809602000cc06082f01600a004c822010e040,9,0xe301aa032005680ac00d2034c0918070⟩, ⟨0x5841d60cc03c81c40c20500278134060005,10,0x46801400aa04040850107020c024804c0077⟩, ⟨0x7c03ac1c00c906082c014009104001c40a0020,34,0x4280410084057c0ae8095000001dc03b0142011204a403d009b014e056c05280ec016a02840ac8096013004b807800ea019804f409380ef025804b40980132⟩, ⟨0x10007e83e41d60c105802800f8040,8,0x1a60350091813b00e003c407580a2⟩, ⟨0x1b5010883ac19808003881700a004f0268104052005,13,0x8e00fa0050027010102140398073812b0252049c077804f⟩, ⟨0x3ac1c00c906082c014009104001c40a0020,46,0x3e00c3010c00d00220042026a04180b1016102c004bc04b8000024a01200768128025401dc03b0142011204a403d009b014e056c05280ec016a02840ac8096013004b807800ea019804f409380ef025804b40980132⟩, ⟨0x6ea81f00eb0700330100071028013c060020,20,0x10a0104021015f012a03a804c012e01e0000007600b500ee01d80960089025a04a409380ef⟩, ⟨0x10007583801920c10588244100071028013c040019,31,0x3c0b100fc020c04d400000ec016a01dc03b0142011204a409380ef01440564027812f012e03a804c0048027a03b4094012a025804b40980132⟩, ⟨0x1d60e0064830414009104001c40a0020,55,0x6801f00370082011000f810600c805880200070013800d00b2803202c801640b1807a0136029c00e812f012e029409280cc009004f407681280254002400000ec016a01dc03b01420258022409681300252049c07780a102b204c804b0098025c03c0075015b⟩, ⟨0xeb07003241820a004001c40a0020,63,0x700108023001a004803180180036011c0298052011c016002b8014021603ec08000ff027e03dc07a80f401e600b40050006002a059802780e601ce024800e812b025e025c07500980002002c0920125009004f407681280254002400000ec016a01dc03b0142025802240968130026404a409380ef⟩, ⟨0x10007e83c41d60c9060824410e07c,4,0x13a02e805d80a7⟩, ⟨0x1f00eb07003241820b005002000a0020,59,0x30802d0139000a042007d80f801ea00b0038815e015000d00ae0050012a033406700d801e203ac072812f0198050805100d9000c00540b4009402ce025c0ad80a1012c026009700f001d405640528001003a0490092800b009004f40768128025404b000000ec025a04c009900b5⟩, ⟨0xeb07003241820b005002000a0020,48,0x600134008805c001c026402d00a0013c03f809080f4023a01c4068016101c405a406680ce01b003a00748000009004f40768128025404b00b4009402ce025c0ad80a1012c026009700f001d4056405280ec025a04c009900b5⟩, ⟨0xf807583801920c105002000a0020,47,0x310038003b00e600f009c8095008402a001a0135021003e001f805902d405a004a0167012e028404b0098025c03c00750159027a01dc03b0142011204a409380ef02b604940768128025404b005280ec025a04c009900b5⟩, ⟨0x7583801920c105002000a0020,69,0x110004016803a0031026c00cc06180e2013405ac04100860068011002101350210040807c00f501e800fc02c816a000c00540b4009402ce033406700d8003a025c0528001001604900928048027a03b4094012a00ea002400000ec016a01dc03b01420258022409681300252049c07780a102b204c804b0098025c03c0075015b⟩]
def os : List (Nat × Nat) := [(327,0x1d60e0064830414009104001f40a0020), (328,0x1baa0b084001e20eb06803241820b0054028012008e04001f40c2050), (329,0xdd505842000f107583241820a8050024010007d030814004000c), (330,0x3ac1c00d006483041600a004001f40a0020), (331,0x1d60e006483041600a004001f40a0020), (332,0x1f00eb07003241820a004001f40a0020), (333,0xeb07003241820a004001f40a0020), (334,0x7583801920c104001f40a0020), (335,0x2000ff07c83c41d60c90608280122040), (336,0x2000ff07c83c41d60e806082c0140040), (337,0x36a1a6e10484a02000ff07c83c41d60d006483041500a00438100018005), (338,0x1b50d910824250118075833015008103e81840a004f0180080032008), (339,0xd370a404b010007f83e41d60e806c03301820b5050026410e040), (340,0x1b50d910a401fe0f907883ac1980c906082a014008103e81840a0020), (341,0xa402000ff07c83c41d60e8066030416a0b00540250124040), (342,0x3ac1c00c906081f40a0020), (343,0x4421de0e00678320101075838019c0cc06082e014009604a024411008003e814008001e), (344,0x1d60e006703301820a004c824411008003e814008001e), (345,0x1d60e006483040fa050), (346,0x8083ac1c00c906082000a0020), (347,0x8083ac1c00c90608280100050), (348,0x2000eb070032418208003c8140040019), (349,0xf807583801920c105802801100800388140062020), (350,0x5582aa14809602000cc06082f01600a004c822010e040), (351,0x5841d60cc03c81c40c20500278134060005), (352,0x7c03ac1c00c906082c014009104001c40a0020), (353,0x10007e83e41d60c105802800f8040), (354,0x1b5010883ac19808003881700a004f0268104052005), (355,0x3ac1c00c906082c014009104001c40a0020), (356,0x6ea81f00eb0700330100071028013c060020), (357,0x10007583801920c10588244100071028013c040019), (358,0x1d60e0064830414009104001c40a0020), (359,0xeb07003241820a004001c40a0020), (360,0x10007e83c41d60c9060824410e07c), (361,0x1f00eb07003241820b005002000a0020), (362,0xeb07003241820b005002000a0020), (363,0xf807583801920c105002000a0020), (364,0x7583801920c105002000a0020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x28c13849804b825712b094649f23b116087042b20d0f107823a11c70db06a23501a50ca063c30617e0bdc5d82b21568aa052c28f1448a1c4fc27113409804021fd0f106e82be1500a784242060fc07203481a20d006402e413e08703f01f00d804702300c0052028 else (if page<2 then 0x529a94549ea4d52628f9478a19509a7f132a93b48a23c51d88e746fa36d1ac8d546a23051808be454221d102878427a1350868423f79f9cfca7a53c29de8e8871938c1c30e106f53759b10d4267f33e99a0caa6533271914c8663f2f0162cad65552aa1534a80528 else 0x785bbe5de0eda762bb01d64ea5746b9d9c34e046deb6edb50d9b6bdb589ac0d5f69c34d1a64d2068eb4399e0ce1662b26d930c9664131f18e6c71637b15588cc3961830bd85ac206012fc97acbc75e1ae8573eb835c02dd96deb2158aab61580ab8557aab1536a9a)) else (if page<4 then 0x96bca9252b29394949f64f126e936c9b24d726a934c96a4ad23991b48d6469232918c8c245f22e91048623ff1978c4c5d22cd161892448e24512088343ee1f50ed86142f61790a8852c21610907e83ec1ca0b701a7d7beadf48fa17cb3e51edaf647b13d75ea8f0f else (if page<5 then 0xb145892c2b603af5572ab835b4ad4d6a2b37591ac3555ea31478a39d1ca8e146ba34d19e8cd465a31d17e8af455a1ed0b28333ff9ff4ff27f73fa9ee4f2a7573aa9d4ce266d53689b3cd9a6cb3649ae4d6e67f31c98dcc6a6313039814c066012ff97f4bd25c32df else 0x591ac8b644b2158f6c6d631))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 49, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 305) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg305 : ∀ k : Fin 1, 5370 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 5415 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (305+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 306) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg306 : ∀ k : Fin 1, 5455 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 5499 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (306+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg307 : ∀ k : Fin 4, 5499 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5545 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (307+k.val)-5499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 311) : 5499 ≤ seedRef (i) ∧ seedRef (i) < 5545 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5499) := by
  have h := origin7Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5499 ≤ i) (hi : i < 5545) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5499+(i-5499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-5499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg311 : ∀ k : Fin 4, 5545 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 5584 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (311+k.val)-5545) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 315) : 5545 ≤ seedRef (i) ∧ seedRef (i) < 5584 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5545) := by
  have h := origin8Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5545 ≤ i) (hi : i < 5584) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-5545) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5545+(i-5545)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-5545) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg315 : ∀ k : Fin 1, 5584 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5629 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (315+k.val)-5584) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 316) : 5584 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5584) := by
  have h := origin9Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5584 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-5584) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5584+(i-5584)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-5584) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg316 : ∀ k : Fin 2, 5629 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5665 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (316+k.val)-5629) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 318) : 5629 ≤ seedRef (i) ∧ seedRef (i) < 5665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-5629) := by
  have h := origin10Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5629 ≤ i) (hi : i < 5665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-5629) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5629+(i-5629)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-5629) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg318 : ∀ k : Fin 9, 5665 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 5703 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (318+k.val)-5665) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 327) : 5665 ≤ seedRef (i) ∧ seedRef (i) < 5703 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-5665) := by
  have h := origin11Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5665 ≤ i) (hi : i < 5703) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-5665) := by
  simpa only [show 5665+(i-5665)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-5665) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5703, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs311 : i < 311
  · by_cases hs306 : i < 306
    · by_cases hs305 : i < 305
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs307 : i < 307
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
  · by_cases hs316 : i < 316
    · by_cases hs315 : i < 315
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs318 : i < 318
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 38 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 38, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<38) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<38) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12]
  by_cases h : i<5703
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5703 < 38 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5703) hj
    change Sat f (wantedMask (i-5703))
    rw [q]
    exact outGood f good _ hj
