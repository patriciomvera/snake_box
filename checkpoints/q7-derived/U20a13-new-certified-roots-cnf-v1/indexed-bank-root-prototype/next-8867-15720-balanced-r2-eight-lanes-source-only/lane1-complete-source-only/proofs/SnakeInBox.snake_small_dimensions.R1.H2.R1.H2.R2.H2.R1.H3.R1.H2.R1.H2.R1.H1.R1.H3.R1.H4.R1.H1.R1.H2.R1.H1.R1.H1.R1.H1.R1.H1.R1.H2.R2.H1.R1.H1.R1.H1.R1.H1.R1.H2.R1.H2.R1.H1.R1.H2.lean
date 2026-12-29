import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6f5c08802400a0030010005, 0xdeb819409203500a0030010005, 0x148044012005, 0x114012005, 0x4401a005, 0x4400e2061017804401c005, 0xd402a005, 0x1a80a404a005, 0x3280d404a005, 0x26812408a005, 0x2a812408a005, 0x2a813408a005, 0x32815408a005, 0x4400600200088038018008, 0x4400a00200088038018008, 0x8800bc05202000f8044018008, 0x4400a00300100044018008, 0x9402a00d003801800a4048008, 0x5200d00500248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x32ec0920480228092009, 0x112009, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb8aa80b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0xdeb81f40b603c010007c02800c, 0x156033010007d03c81c40a004d02200f006a00c, 0x8f02780bc02000f806802c00e, 0x66e023c09e02f017402c00e, 0x8f02780bc03e010007c03400e, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x17807c02200f, 0x27807c02200f, 0x11e00f, 0xcbb0240114010, 0x1880b4052011, 0x3880c4052011, 0x3880c405a011, 0x288134092011, 0x28813c092011, 0x308144092011, 0x388144092011, 0x28813c09a011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0xcbb6524124012, 0x32ec013, 0x6f5c0e805c02c0154088014, 0x1dc0ae017, 0x27012705e010007903b01a00b0017, 0x19e605c82d4050018, 0x132019, 0x16c03e01b, 0xba01b, 0x13601b, 0x66e013c01e, 0x1f80dc05e01f, 0x30817c09e01f, 0x30817c0ae01f, 0xdd583f81c008003081700b001f, 0x30817c0b601f, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x5a80e406a025, 0x34280ac054021c06a025, 0x19905f02e81700b705802a414c09604400d806a028, 0xd403a01700a90530290110028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0xf406a02d, 0xfc06202f, 0x964072031, 0x162031, 0x4ca034, 0x3c80e406e035, 0x5a80f4072035, 0x5a81d407a035, 0x1f407a035, 0x3c81d40aa035, 0x3e81e40ea035, 0x5a82cc14a035, 0x7a82d4166035, 0x5e82e416a035, 0x7a82e416a035, 0xdb03d817c0b805b82c812c036, 0xd20684c16c036, 0xd21685416c036, 0x4ce036, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x9940ea039, 0x172039, 0x3595a4106002e808003a, 0x68501d603b, 0xbe03f010007d03a01b00b803c, 0x1b230758300126040, 0xd3703ac180040, 0xd65690c180040, 0x18a045, 0x1dc0ce047, 0xd6569bc190048, 0x3c81840b2049, 0x1b2307581e40d2049, 0xe603b01b80d0066832811804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0xeb068817409e04d, 0x1740b604d, 0x1f40ba04d, 0x3e81c40da04d, 0x4480c5056024011a04d, 0x4480d1056024011a04d, 0xd656a7419c04e, 0x5801c008003081780b0050, 0x3081740b2051, 0x30817c0b2051, 0x30817c0ba051, 0x7081840ba051, 0x1a2051, 0xd6481680ac054, 0x3c81840b2055, 0xd6481840ba056, 0x3c81840b2057, 0x1dc0b2057, 0x3c81dc0ce057, 0x3f81e40ee057, 0x1ae057, 0x5e010007903b01d00d0058, 0x7081840ba059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x1bab08003ac1c20d806802800f8060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xf004001c20de06e0360140060, 0x6b241c0060, 0x522060, 0x4081e40e2061, 0x4081f40f2061, 0x8083841a2061, 0x70837c1ba061, 0x8083841be061, 0xa401c2061, 0x36a5b2307303900cc064, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0x1ea075, 0xd9183e01d6078, 0x4081fc0fa079, 0x6eac1e20eb070834016007c, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa076037017807c, 0x37561fc08003ac19a07c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b807c, 0x3f810007e83d01d607c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x9941fe07f, 0x9c01fe07f, 0x202081, 0x6520114086, 0x648264112087, 0x27012706601b00a90500264128087, 0x6601b00b80500264128087, 0x5b826412e087, 0x6b826412e087, 0x31c12e087, 0x1c806c03541a00cf0668324132087, 0x5b82a414e087, 0x31c14e087, 0x67832418e087, 0x6b832418e087, 0x39c0eb06f034019e087, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x12c06a01d00b805802a414c088, 0x7201b00d00648318188088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x1d608b, 0x14208d, 0x7381dc0d0067832818c08e, 0x6c01e00c005882b8158090, 0x1f00d804001e20eb0680324180090, 0x7f42000f10758340180090, 0x21d07703781a00cf06302e8158092, 0x21d07f83781a00cf06302e8158092, 0x2d4132095, 0xdb03d817c0b805b82c814c096, 0x384142099, 0x27012702e4152099, 0x5c82dc16a099, 0x708364192099, 0x1ac907083681b2099, 0x6f81800bf05d02d815c09e, 0x6f81fc0c005f82e815c09e, 0x49e09e, 0x4b20a8, 0x7883a41920a9, 0x684815c0ac, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x3f417a0b5, 0x7e83d41aa0b5, 0x4ce0b6, 0x7f83dc17e0b7, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0x8002020fe07e03e01e00c0, 0x4e20c0, 0x6a83341920c5, 0x70834419a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x70834419e0cd, 0x78834419e0cd, 0x3841ba0cd, 0x70837c1a20cf, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f837c1b60cf, 0x7f83841be0cf, 0x8083841be0d1, 0xd6483681ac0d4, 0x3841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x7f83841be0d7, 0x3dc1be0d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x8083fc1c20df, 0x5220e0, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x364a0eb, 0x36fe0eb, 0x8083fc1fa0f1, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae11f, 0x37ae129, 0x37ae149, 0x37ae161, 0x37ae179, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x4521a9, 0x4521b1, 0x43a1b7, 0x43a1bf, 0x4381c9, 0x44a1c9, 0x4521c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x43a1cf, 0x4401cf, 0x4381e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4521f1, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4581fd, 0x4601fd, 0x458201, 0x15509c04c824e, 0x522259, 0x55a291, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3539a6f, 0x3591a9d, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x110837016a0a50500268118035, 0x13306d817c0b805b82c814c096, 0x3e00f107583a01a00b0, 0x16007001840b8058028013c04001f, 0x4400a004f024807c022005, 0x7381dc0d0067832812e087, 0x6d4b5920e607201a00b40580280124010005, 0x1ac903c81680b2049, 0xdd587f01d60e105e01e40ea035, 0x4420dc06d02f01740a004f025012408c, 0xbc02000fe07903a01a006e035, 0x6b242000dc06c03401700a004c825010e060, 0x1b2307c03ac13c021, 0x1b23cf383ac18009e04c82400f2020, 0x1b23075830013c09904801e4082020, 0x1a6f08803c41d60e1068807c022005, 0x8003fc1d60e106c034019e0c9050024810e060, 0xd91e9bf3cc0f107582d413209204802040f206002800d404001f]
def ts : List Step := [⟨0xdd5ea744e024e0fe03ac1a00c904c824810e08103c81800a2011,33,0x11700ea03b807580e300ba037402e00dc02a803e803a002d00f8056405c80ac0128037808801450226014c06c80e8027a045808900bc0136036c04d0144⟩, ⟨0x6c8f4df9e612703c41d60c004c824812008103c818004001f,42,0x9781310192026007f80b9015802c007d007c00e800a8014806f02b6056806b0158028a044c08c0148028c014c074013d01e204580890025000002f401880320280050406880bc01b602680a20143⟩, ⟨0x1babd6484001fe0eb06802640f8060,13,0x10701be026004a00db026804e80590108016802680890110⟩, ⟨0x67984e024e0cc04a01b00b5050026410e07103400d4022005,10,0x900030010009c01b0066017e030001b80d9⟩, ⟨0x3647a6fcf309381d60c004c824812008103c818004001f,50,0xb014f00de024006f00df011c0578041015d024204e40590108016802e405400a90148029c0ae00db013404380878110028a044c0a38114023405200a3005301d004f40788116022400940000144028602f401880320280050406880bc⟩, ⟨0x6a742c00f107583801a20c9030816004001f,9,0x14c00ec01f003a00f501e805140898082⟩, ⟨0x1b23d37e5d81e20eb0688248120079030816004001f,23,0x1d007c800a00f800500a6801600e201bc0b00158010405140898118023604700a40146004a050c00000d1⟩, ⟨0x1b23d37e79849c0eb060026412409004081e404001f,43,0x30019808300800108017008a015401d00840092016202cc05800b201ac058405a00a7011a027404e015f017804400a28113023805200a300250288050c0038000028005040688053027a03c408b0112⟩, ⟨0xd6485801c008002c014004001f,5,0x3e010a01f4021809a⟩, ⟨0xd6485801c008003c814004001f,8,0x8801000428083010c02100b1809a⟩, ⟨0x37ae290075830013c07903081640a2040010007c022005,42,0x25807500060184007003c00a00080011004e016a0508027805700ce006c01c001a010601f803f80860108039807380ed028a044c08c01190288050c035800700a604f4078811602240388002802e⟩, ⟨0x3757ac907583801a00cf066831812408003c81700b004c01a808003e014,19,0x1b4019807300b004b004180d8008000f80498045007e0398076811001ec04700a4009a⟩, ⟨0xdebe6e04e00f107583801a00cf066832418c0c404f022010006102f0160098020,19,0x38c01080e400480338069812a025e04b809600730220044407b01160224046408e003b⟩, ⟨0xd91e6e04e021d07583801b60d0067831813c09204001e40c205e02c015c04001a,25,0x4d006a012c044801e004202e401200fe01a6035c09780e601da044407b01160224046408e011d02900518071003b⟩, ⟨0x6c8f5939b813803c41d60e0068033c19a0c904f026412408003c8160098020,59,0x12c03a804d01d6022c0608089019402e4069005d0154045403900ae016404b008f813702d004040790167022003d808e80d901d0042805f0092007202000b2011c0290022804280ef016a02d00488166018e02f40188032000e00000a000d10076014c09e81160224038804d0146⟩, ⟨0x1b23cdc03ac1c00d0060027813208003c8100040011,27,0x29c018016902ca01d0037807c005c00ac0178164013404280a28113023805200a300f100760000035014001a205100a1806b⟩, ⟨0x37afa14cf309c049c21c06c03401920c605a82b014009904380d4022005,15,0x4001806d008e00d806680bf018004a408f803701b2001c00280be⟩, ⟨0x6f5f3cc24e07583841a00c004c82480c2051020008003e011,50,0x9580c40244040406580fd01f8053806b812f02d6050803380de017c031c03a001a00de01f00170081005600bc07300ed022203d80a2811301b203a00a2014300d602f40188032000e014c09e80f1022c044800280000280050406880db⟩, ⟨0xd91ea7443a0eb070834019e0c904c825012408704001e40c205001a8080022005,45,0x1d00e8015c05300c4016400100290135025604e00078018024404800808024019603f407e00a0013e034c0a700d7025e039807681100222044807b0145022604600a401460288001406d813f014202f806f00c7⟩, ⟨0x3647a9dcf303ac1c20d0067832416a09904902000f206102800d4040011,27,0x4001800800da00d806680c00252047c0b680c70290051801b80d9000e001400000db017c02f401880320280050406880de⟩, ⟨0x36479b807583a41c20c906002a413c08003c81840bc040018808002200e,40,0x6a00d000f808c010a00680338142009c00a000300a701c8029407300e701da05140898118023204740a40146007605100a1806b000e014c09e80f1022c04480710005000001a80a000d1⟩, ⟨0x36479e607583401920c004f02641000790308100040011,51,0x31806600d002de04ac09281220180012801b000300a4003c00c0023007a01f00b700de017c05140898118006e014c06c80e8027a03c408b0112028601ac05e803100640014000014001a2036c09f00a102d805a8035003b028203880a40146⟩, ⟨0x36460eb068030013c09904801e40c2020,34,0x20808f0080053c00b007000e201bc0b8016c021c043c0a28113028e045008e0148028c00000a2014302d40588035006b007603880ab8025028003440a08156⟩, ⟨0x1ac907581e40d005a0280124010005,6,0xa78150021c043c0a38114⟩, ⟨0x9942f014804001e40d006702c0140092008,5,0x6500c6022c0370015⟩, ⟨0x36479e613809381d60e106c034016009904381e40ea0680100068022005,25,0x1240276057805700a701d2024805680b40032016402b00aa022004680a4014601d0001c029813d022c044800280db⟩, ⟨0x1bd71550a404e024e03c816c072031010007c02800c,13,0x75016a01dc030801c0032014402a005500a603a009e8038⟩, ⟨0xd91ea773cc29013809381d60e1068026410e08003c814009202000f8044010005,46,0x968073026001d0064800a00da03fc00980b900dc028c032017502e8037c01c009002e4014803e0011029a044007b01450226046008d811d028801c40510002000e014c09e8116022405200a30005021c051c08a010f⟩, ⟨0xdeb81f40b6035010007c02800c,2,0xe0057⟩, ⟨0x3757ac907883ac1c20d004c81800b6035010007c02800c,8,0x216025005a017701be02400a400db⟩, ⟨0x37afac905a82000f2074034019c0b404901a8030010005,10,0x5808300020220023008b00c404740038150⟩, ⟨0x1b23d4ee7984e024e07583841a00990490240100079030012404001f,39,0x220041806300b001940bc815002f0029c01601760144000800b0071021c043c0a38114023a05200a300e8028802f40188032000e014c09e811602240014000002502800504068809b⟩, ⟨0x1bab07883ac1c20d806802800f8060,3,0x42c04a00b4⟩, ⟨0x35920fd07883ac1c20d8068030016a099048021c0c0035,11,0x3b802e80d602a8042008580e90220044806c80db⟩, ⟨0x11484001e20eb0680324180090,3,0x35409a8126⟩, ⟨0x1ac908003c41d60e1068032418009904a024010e060,12,0x2020308081010601960258091013302fa036c05f00de⟩, ⟨0x1bd7d2167984e024e0cc03ac1b00a004c821c0d0036010007c022005,24,0x9c018001300100024000c00400dd006c019805f80c001cc039c08c011a006e014c06c80e8027a04580890005⟩, ⟨0x37afa42cf309c049c0eb05c82640d0036010007c022005,22,0x270060004c004000900030010037401b00dc00cc03980738118023400dc02980e8027a04580890005⟩, ⟨0x3647ac907582000fe07903a01a00b403801a8030010005,17,0x1001a002404180a2010e028c0310064021c043c0a38114023a05200a30007⟩, ⟨0x1b23d64e7983900f107583601a00c905a822010007f03c81d00d005a01a8030010005,11,0x33c072006d009400040260046030205200a30007⟩, ⟨0x1b23d64e90b3cc2ac14809c049c0f107583841a00c904c824010e08003f81f40f206802d008003e005,46,0xa48049007401e80630019019e034003c00fa01c801d407b804a0096000c0c10180025604940908122024005fc030815301cc04740a4014601d0001c00280250280050406880db017c037802b805900a604f408b0112⟩, ⟨0x36460f807883ac1a00c004f026412005a,84,0xea00b4075801801b4008c02d010300f8012402900c8018e0318061814b01a0038409a812b024a04d809401270244047c060004a006c012c02680a5030602e4086017e022e05f00bd80e701da043c08c0148028c00dc02980d901d004f408b011200d80510002800001b6026c05f00bd006200c806f006f02f405c40a180f1028a044c0b5016200d401ac01d80e202ae00940a000d1028205580aa80ab⟩, ⟨0x12c07203500e806c03401920b805802a4110087,3,0x31806600d0⟩, ⟨0xeb06002d8080036,11,0x1a0033806000be03b407280e601ce01b00a28113⟩, ⟨0x19e60cc82f81740b805b82c012c08804380d806a028,3,0x120062804a⟩, ⟨0xd91e79849c199075830017c0b004c822010007f03c81d00d005a020008003e011,32,0x302000c0260187018206180c0015301da04740a4014600a604f40788116022401b00a281130288050c03580bd006200c8002800000d405000a080d1⟩, ⟨0x6eac3f80eb07081e40ea035,7,0x3bc05a00b502a2016408b0112⟩, ⟨0x36479e60cc83ac1800b004f026411008003f81e40e806802d0100040011,11,0x3840c400bb01ce03b407100f100760504094011f⟩, ⟨0x1bab07f83ac1c20d806802800f8060,3,0x43404a00b4⟩, ⟨0xf003fc1fa0e106c0340140060,3,0x2580868108⟩, ⟨0x1ac90f004001fe0e106c0340140060,6,0x8081020208041c04b0097⟩, ⟨0x6b2b53a17c07e03841ba08003e81d00e203c,5,0x7900e801a407d0092⟩, ⟨0x1b2307c03ac1a00c004f026412005a,63,0x254084818e031a063002b818b017206280c480d40264049809c0121024404800af00a4014e061007300e7028e045008d011e0290051802980e8027a045808900000288036c05f00bd006200c806f006f02f405c40a180f1028a044c0b5016200d401ac01d80e202ae00940a000d1028205580aa80ab⟩, ⟨0xd9183e01d60d00600278132090,76,0xbc04140608101030c03a802e805b02a6025407080ae031204c809401270270048408f812002bc029005c810801d2029c0c580b402f005dc048018f01bc01bc0bd017101b605a807380ed0220051408981470228046808e8148028c03a00a20143017a00c4019000700a604f40788116022400140000025028003440b1006a00d6055c01d814102ac055407100ab⟩, ⟨0x1b23cf306641d60df06e03441800b004f026410007f03c8100040011,43,0x5c007818a004605dc03e00b201f6040008801450226001c00280a4014e0560000006a0280034408c01470228062409c012002c802080a2014300d600ec0a0811c0290014c09e80f1022c04480710146⟩, ⟨0x1b23cf306641d60c0058027813208003f81e40d005a0280100040011,32,0xde05c805f0017031405140898000017a00c40350032028003440c48138024005900a2014300d600ec0a0811c0290014c09e80f1022c04480710146⟩, ⟨0x6c8c1fc0f807583701b00c004f0264120060,88,0x18a038c0a5007500b601ec057015201d203c004c819102200364093813c024604c809080e101da04a008f8061030001b00a28113018206180a981890270048008e8090016a05dc0c900b901a8049809100e601ce057806d80bd006200c8074011a0148029c0ac01640288050c08e0118028e0450041019002c401ac0028025000e000003501570280034401d814102ac02ac029813d01e2045808900e202aa05200a3009b⟩, ⟨0x1b2307f03e01d60d80600278132090,58,0x4f01930164042005a0177032402e40880007000a04e009000d4024c04880af00a4014e051c08a00db017a00c401900e800a604f408b011201e2046807300e702b00590041016201c405100a1811c03200000035006b02ae00940a000d1007605040ab0155015604600a40146⟩, ⟨0x6eac3f80ff075838416a07c,7,0x2bc086810801d202d00880112⟩, ⟨0x1ac90fe07802000ff07e83ac1c20dc06c02d414007d,12,0x20204100838099014203a809f80ee016c03a40880112⟩, ⟨0xff06f82000ff075837818009e,13,0xec01c002e005b80e701da044405d013d01e2045808900e2⟩, ⟨0xbe03f010007d03a01c409a03c,3,0x1a403c0079⟩, ⟨0x1acad3784401c20d1066807c022005,7,0x53403e006f01f003cc0a18082⟩]
def os : List (Nat × Nat) := [(347,0xdd5ea744e024e0fe03ac1a00c904c824810e08103c81800a2011), (348,0x6c8f4df9e612703c41d60c004c824812008103c818004001f), (349,0x1babd6484001fe0eb06802640f8060), (350,0x67984e024e0cc04a01b00b5050026410e07103400d4022005), (351,0x3647a6fcf309381d60c004c824812008103c818004001f), (352,0x6a742c00f107583801a20c9030816004001f), (353,0x1b23d37e5d81e20eb0688248120079030816004001f), (354,0x1b23d37e79849c0eb060026412409004081e404001f), (355,0xd6485801c008002c014004001f), (356,0xd6485801c008003c814004001f), (357,0x37ae290075830013c07903081640a2040010007c022005), (358,0x3757ac907583801a00cf066831812408003c81700b004c01a808003e014), (359,0xdebe6e04e00f107583801a00cf066832418c0c404f022010006102f0160098020), (360,0xd91e6e04e021d07583801b60d0067831813c09204001e40c205e02c015c04001a), (361,0x6c8f5939b813803c41d60e0068033c19a0c904f026412408003c8160098020), (362,0x1b23cdc03ac1c00d0060027813208003c8100040011), (363,0x37afa14cf309c049c21c06c03401920c605a82b014009904380d4022005), (364,0x6f5f3cc24e07583841a00c004c82480c2051020008003e011), (365,0xd91ea7443a0eb070834019e0c904c825012408704001e40c205001a8080022005), (366,0x3647a9dcf303ac1c20d0067832416a09904902000f206102800d4040011), (367,0x36479b807583a41c20c906002a413c08003c81840bc040018808002200e), (368,0x36479e607583401920c004f02641000790308100040011), (369,0x36460eb068030013c09904801e40c2020), (370,0x1ac907581e40d005a0280124010005), (371,0x9942f014804001e40d006702c0140092008), (372,0x36479e613809381d60e106c034016009904381e40ea0680100068022005), (373,0x1bd71550a404e024e03c816c072031010007c02800c), (374,0xd91ea773cc29013809381d60e1068026410e08003c814009202000f8044010005), (375,0xdeb81f40b6035010007c02800c), (376,0x3757ac907883ac1c20d004c81800b6035010007c02800c), (377,0x37afac905a82000f2074034019c0b404901a8030010005), (378,0x1b23d4ee7984e024e07583841a00990490240100079030012404001f), (379,0x1bab07883ac1c20d806802800f8060), (380,0x35920fd07883ac1c20d8068030016a099048021c0c0035), (381,0x11484001e20eb0680324180090), (382,0x1ac908003c41d60e1068032418009904a024010e060), (383,0x1bd7d2167984e024e0cc03ac1b00a004c821c0d0036010007c022005), (384,0x37afa42cf309c049c0eb05c82640d0036010007c022005), (385,0x3647ac907582000fe07903a01a00b403801a8030010005), (386,0x1b23d64e7983900f107583601a00c905a822010007f03c81d00d005a01a8030010005), (387,0x1b23d64e90b3cc2ac14809c049c0f107583841a00c904c824010e08003f81f40f206802d008003e005), (388,0x36460f807883ac1a00c004f026412005a), (389,0x12c07203500e806c03401920b805802a4110087), (390,0xeb06002d8080036), (391,0x19e60cc82f81740b805b82c012c08804380d806a028), (392,0xd91e79849c199075830017c0b004c822010007f03c81d00d005a020008003e011), (393,0x6eac3f80eb07081e40ea035), (394,0x36479e60cc83ac1800b004f026411008003f81e40e806802d0100040011), (395,0x1bab07f83ac1c20d806802800f8060), (396,0xf003fc1fa0e106c0340140060), (397,0x1ac90f004001fe0e106c0340140060), (398,0x6b2b53a17c07e03841ba08003e81d00e203c), (399,0x1b2307c03ac1a00c004f026412005a), (400,0xd9183e01d60d00600278132090), (401,0x1b23cf306641d60df06e03441800b004f026410007f03c8100040011), (402,0x1b23cf306641d60c0058027813208003f81e40d005a0280100040011), (403,0x6c8c1fc0f807583701b00c004f0264120060), (404,0x1b2307f03e01d60d80600278132090), (405,0x6eac3f80ff075838416a07c), (406,0x1ac90fe07802000ff07e83ac1c20dc06c02d414007d), (407,0xff06f82000ff075837818009e), (408,0xbe03f010007d03a01c409a03c), (409,0x1acad3784401c20d1066807c022005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 347 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1e40f187883a81cf0de06ec3661a90c6060630215b8a6c52027f13e89e84f227713b09d44e826e13609a04be249112088c42020d10608203be1cf0e707343961c20cd86682bc15b0ab054024e12409084801840c005f02f414609e041019c0c405a02880e4068028 else (if page<2 then 0x41ba0d9064821401a008ffe7fc3fc9fb4fd47e73f21f58f3e7943c01dcceb870b3831bd8d5869c34099fccfa6663319988c6663031798a0c2a6143099834c0c6002fc97e0bcc5e32f096a8b1a55c29d947c9fc4e02671334972499232918083c41b20a904c8243ca else 0x55baa494e8a67531298149aa4b52328e144aa23510a879434a1750a28494149ea4f2276d3789bb4daa6d12e696e4b3250927093749aa4c524691e48ea46522290f48724312168e646ea33517a8b3453227112088d443a21510888143da1e90e686642aa13d07883a)) else (if page<4 then 0x74cba61d2ee95748ba29d08e8374139e9cb6e5972c38a9c2ae1470137ddbd8dc56df36d9b60da96bbb589a92d41692b2cd958ca964331f98e4c7163630f184ebf95fc2f0d782bbf5c8ade56a8b0a584ac1d60cb045792bc55c2adc56dab5d5a4acf5632b0157eab9 else (if page<5 then 0x89b44a2239118886c43221510988443da1db0d686ac3521a50bb85d42da16b0b4855c2aa15109084241d60df05982c415e0ad05582a40ba040ff47e33e19ee6f5f7a53d19e6ef2b7943c85e3ef1e7883c21df6ef677abbcddd6ee476e3b65d8cec57603ae1d5cea5 else 0x5466a31516a8ad43ea0d4ffa7251e28bf3f69e44ef674f334949c8ea2fb16b8b3c5922bd1588ab454228f145))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4460 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4460 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4460 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4460 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 9, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4460 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 329) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg329 : ∀ k : Fin 1, 4460 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 4528 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (329+k.val)-4460) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 330) : 4460 ≤ seedRef (i) ∧ seedRef (i) < 4528 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4460) := by
  have h := origin1Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4460 ≤ i) (hi : i < 4528) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4460) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4460+(i-4460)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4460) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg330 : ∀ k : Fin 1, 4603 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 4675 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (330+k.val)-4603) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 331) : 4603 ≤ seedRef (i) ∧ seedRef (i) < 4675 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4603) := by
  have h := origin3Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4603 ≤ i) (hi : i < 4675) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4603) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4603+(i-4603)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4603) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg331 : ∀ k : Fin 1, 4736 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 4799 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (331+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 332) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4736+(i-4736)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4736) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg332 : ∀ k : Fin 1, 4854 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 4957 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (332+k.val)-4854) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 333) : 4854 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4854) := by
  have h := origin7Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4854 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4854) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4854+(i-4854)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4854) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg333 : ∀ k : Fin 3, 4957 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 5088 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (333+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 336) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4957) := by
  have h := origin8Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg336 : ∀ k : Fin 1, 5088 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 5166 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (336+k.val)-5088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 337) : 5088 ≤ seedRef (i) ∧ seedRef (i) < 5166 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5088) := by
  have h := origin9Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5088 ≤ i) (hi : i < 5166) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5088+(i-5088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg337 : ∀ k : Fin 2, 5166 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5245 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (337+k.val)-5166) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 339) : 5166 ≤ seedRef (i) ∧ seedRef (i) < 5245 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5166) := by
  have h := origin10Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5166 ≤ i) (hi : i < 5245) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5166) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5166+(i-5166)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5166) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg339 : ∀ k : Fin 1, 5299 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5349 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (339+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 340) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5349 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-5299) := by
  have h := origin12Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5349) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt12 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg340 : ∀ k : Fin 7, 5349 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 5402 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (340+k.val)-5349) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 347) : 5349 ≤ seedRef (i) ∧ seedRef (i) < 5402 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-5349) := by
  have h := origin13Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 5349 ≤ i) (hi : i < 5402) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (i-5349) := by
  simpa only [show 5349+(i-5349)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt13 (i-5349) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5402, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs333 : i < 333
  · by_cases hs330 : i < 330
    · by_cases hs329 : i < 329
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
    · by_cases hs331 : i < 331
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs332 : i < 332
        · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin5Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs337 : i < 337
    · by_cases hs336 : i < 336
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
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs340 : i < 340
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14]
  by_cases h : i<5402
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5402 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5402) hj
    change Sat f (wantedMask (i-5402))
    rw [q]
    exact outGood f good _ hj
