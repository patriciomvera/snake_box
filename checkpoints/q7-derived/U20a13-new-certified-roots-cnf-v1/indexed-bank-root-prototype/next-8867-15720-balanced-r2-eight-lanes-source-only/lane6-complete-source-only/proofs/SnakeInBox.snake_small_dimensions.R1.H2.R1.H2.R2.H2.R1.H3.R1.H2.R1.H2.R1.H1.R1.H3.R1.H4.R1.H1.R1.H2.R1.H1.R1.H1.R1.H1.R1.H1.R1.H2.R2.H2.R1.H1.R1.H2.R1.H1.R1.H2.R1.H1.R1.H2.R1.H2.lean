import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0xdeb819409203500a0030010005, 0x36460eb05400d406002900c8030010005, 0x679849c11805402600ae0290100050010005, 0x6c8c2500f007582a007003001780a4010005, 0x1b2307581a00b00500278124010005, 0x34012005, 0xc8044012005, 0x54012005, 0x248064012005, 0x2480a4012005, 0x114012005, 0x1ac807803ac1c80e006d83381900c105c02a41400910438130012005, 0x88014409e0410148044018005, 0x337011004c02401140500180044018005, 0x1b2307581600a00490220064018005, 0x4401a005, 0x9401a005, 0x11401a005, 0x13401a005, 0x1bd713801600a00290100064022005, 0x4400e20500148080022005, 0x19e808802a013004f0180080022005, 0x22005002080a4022005, 0x6402a005, 0x9402a005, 0x11402a005, 0x15402a005, 0xcdc04600ae0410148080032005, 0x12805401a007003001680a4032005, 0xcdc04601300790248104040005, 0x1b23cf303ac15009803880d4060005, 0x67982300a804c0160082005, 0x2a812408a005, 0x3591a6d066032008a005, 0x53019807d0388134092005, 0xa603300e206502e014009a005, 0x23008a03c812405202000c8028010006, 0x4400600200088038018008, 0x4400a00200088038018008, 0x6f5c4e005801800a404001900a0044018008, 0x4600f202000c8058028008, 0xcdc04601300380100058028008, 0x46006e035010007c032008, 0x9402a00d003801800a404c008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200e20670278124088008, 0x5200d00580280124088008, 0x1d600b, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x7a00d, 0xba00d, 0x11a00d, 0x27807c02200f, 0x93c02e00f, 0xbc04e00f, 0x11e00f, 0xcdc06401820a9046021c03c010, 0xcbb0240114010, 0x1880b4052011, 0x1880bc052011, 0x2080c4052011, 0x3880c4052011, 0x288134092011, 0x28813c09a011, 0x38814409a011, 0x122011, 0x6f5c0e805c02c0154088014, 0xba015, 0x8f02780bc03e010007c034016, 0x1b807c032017, 0x1640ae017, 0x12e017, 0x66e0130018, 0x2080e4052019, 0x3c8164092019, 0x3c81640aa019, 0xec03e01b, 0x16c07601b, 0x16c09601b, 0x66e013c01e, 0x49e01e, 0x2f815c09e01f, 0x3591a9bcdc047812208f043816c07c020, 0x19b804c0240114021, 0x6f5c0e806c0340194088024, 0x1b40ca025, 0x14a025, 0x3380dc052027, 0x14e027, 0xd805b82c01520a404c822010e028, 0xab044a0eb06c02e01600a9050026410e028, 0x22507583a01820b0054826410e028, 0x6798150028, 0x388104062029, 0x1b2307581a4092029, 0x1a1405702b005c02c, 0xd370aa81740ae056010407a02e, 0x1b2307581f40e2068028013c082030, 0x5c010007103701a00a0030, 0x60810407a031, 0x60810407e031, 0x1a1407581c4082031, 0x608204082031, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x3e81d40ca035, 0x7a82e416a035, 0x1a6e0db03d81d60be05c029812c036, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x172039, 0xd37690417403a, 0x7a03b, 0x3e81ec0b603b, 0xbe03f010007d03d01b00b803c, 0x1f408203d, 0x60820408203d, 0x15509380fa03d, 0x17e03f, 0x2aa0800304152099048823010e040, 0xe004001820b50548280122040, 0x155093838010006082a4122040, 0x3e41e20eb06082a4140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02c0140040, 0x4e2040, 0x67982200a8048021c0a0041, 0x4081f40e2041, 0x1f00f00758380102041, 0x9c0182041, 0x5200d0058028012408c044, 0xa401e40ce058028013c092044, 0x1640aa045, 0x18a045, 0x2b813c092047, 0x33813c092047, 0x1640ae047, 0x1bc0ce047, 0x1dc0ce047, 0x18e047, 0xd4e69b4190048, 0x3c81640aa049, 0x3c81640ae049, 0x1b2307581c40d2049, 0x2d813c09a04b, 0xfe83ac1b80d806683201700a9050026410e04c, 0xe603b01b80cd065031011804c, 0x6b203981c4075836c12204c, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0xeb068817409e04d, 0x1740b604d, 0x9c419a04d, 0xd646a6c19c04e, 0x1a2051, 0x75834412207003001680ac054, 0x1d60e003001680ac054, 0xd7a6b1c1a8054, 0x1d40b2055, 0x1f40ba055, 0x3e81d40ca055, 0x5e010007903b01d00d0058, 0x1b2059, 0x1ba05d, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x36a5b2307303900cc064, 0x1b40d2065, 0x3e81c40da065, 0x1d40da065, 0x1d2069, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1e2071, 0x1ea075, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x3a20fd07d03d01d80bc05c02c0152099048822010e07c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01aa07c, 0x6eac3f810007d03b01b607c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0x6520114086, 0x1560aa84400d805c02c01520a004c8244110087, 0xcc03601700a004f8264110087, 0x548244112087, 0x6401820a904f8244118087, 0x67824411e087, 0x6601b00b8050026411e087, 0x6601b00b80500264128087, 0x5b826412e087, 0x67832418e087, 0xc803041520a00488238118088, 0x6401600a00488238118088, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0x12a08d, 0x1ba08d, 0x7381dc0de067832818c08e, 0x6601700a904c8258128091, 0x304142091, 0x6082c4152091, 0x68833c19a091, 0x78834419a091, 0x78834419e091, 0x354132095, 0x1ba095, 0x13206d01820b805a82c8148099, 0x6082e4152099, 0x7c83641aa099, 0x7c83641ae099, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0x30414209f, 0x6f836c19e09f, 0xe004001820be05e02e01600a0, 0x1ba0a1, 0x4b20a8, 0x7c83041720a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0xd903ac16c0b3, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x6082fc1720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x3f41820bd, 0x15509c01820bd, 0x1c407203501900c5, 0x7401e00e006883381980c8, 0x7a01f00f007483981c80c8, 0x78834419a0c9, 0x78834419e0c9, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x3e010007883ac1d00d0, 0x37c1b20d7, 0x7c83d41d20d9, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x440191, 0x448191, 0x452191, 0x440199, 0x44a199, 0x450199, 0x46219f, 0x4421b3, 0x4421b5, 0x4401b7, 0x43a1bf, 0x4401c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x45a1cf, 0x4601cf, 0x4481d1, 0x4521d1, 0x44a1e9, 0x4381f1, 0x4401f1, 0x4581f1, 0x4601f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x7381d60d0067832413e087, 0x1af507003680c005a, 0x358e0e006d03581a8060, 0x2000f907883ac1b00d0067832418c092, 0x6f5c0880350148030010005, 0x1bd70758380182061, 0x6b1c1fe0e006f835019e060, 0x364610007583401820b805802800e0040, 0x10007883ac1d00c1054826410e028, 0xd91eb202900f1075834419006802c0140010005, 0x1ac811084001fa0eb068032017804c, 0x6f5c2000eb0700304132090, 0x37561fc08003ac0ba04d, 0x7381d60d0067832411c087, 0x4400e20200088038018008, 0x6f5f37019e050026813008002080f0070030010005001e008, 0xd6407382200eb06803241200870180080010005, 0x6f5c0fa05b01d808002800c, 0x3ac1c006002d0164092019, 0x6f5c2000eb0700304152090, 0x1bd707583801a20a804c02400c0049, 0xdeb84001d60e00640304120040]
def ts : List Step := [⟨0x6f5c2000eb0700320182090,82,0x3a812701ea03d80aa0114018a03180ad807a028801dc03c006801e403cc030003f00c200f8028007100e40080017802d000a00a4023815c00a40114044802302be057805a00be000600a00338097020c045408b011801dc03bc07b8107021000d0088810b029202c80a38145021e000406380d3002601700050042003601440aa80000284050c06a00b101d601940ae810d028c0520059814f⟩, ⟨0x1bd707583801a20c90540260120060,57,0x8f029c02a40390056000c050001a805900f6028c01e807a014c02880a200ff01fc005c03400ba011001100218018003400a800880a7022a045807700ef01ee0440089010c0164051c0a2810f002601700050042003601440000142028603500588065021a05180a400b3⟩, ⟨0xdeb84001d60e006082400a0040,69,0x15b015203100478074029c0544078807201ce00180a0005800b200f4053015700f404c009e0144026e04e003400b9008001100218070002e00600150011022a045807700ef01ee044808601490164051c0a2810f018e034c009805c0014010800d8051000005080a180d4016201940868146029002cc0b0816002ba05540a78088⟩, ⟨0xdebec8f59027008003ac1a00c905e02a013009004381c40a2005,41,0xf8017a04080160113007c04f00a08140026201c403900a202b40088024804602b0045408b00ee01de03dc084811202180514087801300b80028021014201a8006c028814300ca04340a30148⟩, ⟨0x1bd70fe04001d60e0060828412003b,37,0xac015200d8003015b00b0039806180e701d40458084810c029202c80a38145021e004c02e000a0084006c0288155000005080a180d4016201940ae810d028c0520059814f⟩, ⟨0xdeb84001d60e00608240080031,72,0x14202880480048029c0298039014a0280016002c804e00ee00b407a0079010e05440b2007a025604c0097013c028804e809b813800d002e4022004300e0045807700ef01ee0424080001300b80028021001b00a201940b1816201f40448086008802c205800ae8155018e034c0000142028604340a3014801a802c40590147028a043c059814f⟩, ⟨0x6f5c2000eb0700304120040,52,0x5802f801f014d0280034003900af014c001401580290032059405d016302c403e80440115022c04380880112021802c80a38145021e031c069801300b80028021001b00a200000a1014301a802c4032810d028c0520059816102c005740aa814f⟩, ⟨0x1bd7d91eb203f81cc0cf04001d60d005402600e20510208080022005,32,0x2b2022805000c000d2027c0510007009202ec08c00ee01de03dc089010c028a043c0a4801b00a400a40228065001401440a1810d028c052008a8013⟩, ⟨0x37ae1000758380182090,77,0xb0006a030c02b015b00f405100340069007e02a4010002f00a802e005f0103029a02e80b38139024804b809e00d0026404cc09880a602b400a40578052003e00400228089004605980b0816000ca057400d800a00a201700aa80130084045408b011801dc03bc07b81090220044808601490164051c0a2810f0000031c0698142028604340a30148016602c40a780d4⟩, ⟨0x6f5c3f819008003ac1c00d10668304152068024808003200c,35,0xdc0ae00800010039805300410196030006e00d5022404300a480b2028e051408780c701a601280b400a7003600300000142028604340a3014801660350058814f⟩, ⟨0x37ae2290fe04001d60e006883201820a9038808003200c,37,0xd701a4030c066002601f802880b4813502400468084810c0292000006d00ca018e034c0a10143021a051805880d401b605a005d809a0164051c0a28097029002cc0a7810f⟩, ⟨0xd37070023010007583041520910200080032008,17,0x2e00ec01c402c80e6010e020c04200ee01de03dc06d00db01f40220089010c⟩, ⟨0xdeb84001d60e006883201820a90388100040019,56,0xba01cc05b00b4006401c805301400180033007300a201a2032c00a0015002c00f00b5009a0232041c08401110216044808601490164051c0a280da0194031c0698088027804a4090012a02d6003004b810f000005080a1810d01a802c40b40146029002cc0a78116⟩, ⟨0x6f5c2000eb07003441900c10548100040019,29,0x530024005805f00250144021406e80ba02d804400590147028a00000a10143021a051806a00b101b405a004b81480166053c08780a7⟩, ⟨0x37afb23d3703ac0fa071034016c0a004f020808002800c,6,0xa2007a00dc056c03500f7⟩, ⟨0x6f5c2000eb070034419a0c105c02a40e2049020808003200c,43,0x20402d80e901a204ac090013f027c03e406000c502dc057000400a601b8035408b814901b4029c06500c701a6036c0b4001b001800000a10143021a05180a400b301a802c404d00b2029e051c0a2810f⟩, ⟨0xdeb84001d60e006883201820a904c01c404000c,48,0xd601b003f80350128015c05a0038004e02900ae003100240094051016f0232046808d81070210044408580a70036003007600be004205b40288116000005080a1810d028c0350058809a0164051c0a28097029002cc0a7810f⟩, ⟨0x37afbabd6404001d60cd06082a412208c04381c40d006502e016c08804101e00c4048020,32,0x1f0040807c80bc00fa017403e00b6018004f008f007a01a4051002d806e00de01b408b811d01ee04240860145021e050c08681460290036806500db⟩, ⟨0x6f5c2000eb07003441900c105482600e2020,64,0x102016c07480d10256048009f813e01f20300062806a02e202d001900a602b8037001980a20028005400b003c007600e80b8009a022e046408381080222042c0a480da014e032806380d301b605a000600ec017c00840b68051012e04580000142028604340a301480166035005880b2029e051c0a2810f⟩, ⟨0x37ae10007583801a20c806082a4130020,33,0x9b007005700518012002c029801280a201bc037405d017200a2046808800b2028e05140000142028604340a300d4016205a004b81480166053c08780a7⟩, ⟨0x3757ac80a604001d60c105482641220870388124080005,17,0xc3004c04f0051012901aa035c0430082021204480860145021e036806d80e2⟩, ⟨0x1af40e603ac19a08c026012408a005,10,0x8080aa013a009004801090200051c0a2810f⟩, ⟨0x6f5c4420eb070036019a0c1054826412207102d013c0980490140050018008,45,0xe100e201c8078000400c402d002f8032000405d40a5809e025c04b00930125023203b807780f7020e0420088810b0164051c0a2810f0000032806380d30284050c0868146029002cc058814f01a8036c07100d5⟩, ⟨0x11003601820a904c8244118087,7,0x3340688121023c036806500e2⟩, ⟨0x37ae0eb07003341820a904c82440fa071028013c0920410100050018008,27,0x5d80b700a5011805dc05780080000035406380d30284050c0868146029002cc05880d400cc01a804d00b2029e051c0a2810f⟩, ⟨0xdeb84001d60e0066830415209903e81c40a004f0248080018008,41,0x171015202d004980320062007000e801e009805e0035007e0232041c0840111021605d006380d30292046806a8168001000000a10143021a05180a400b301a802c404d00b2029e051c0a2810f⟩, ⟨0x37ae10007583801a20cd06082a41320710248080018008,29,0xc0027805e40bb80af0010029806e00d50292000006380d30284050c0868146029002cc05880d402d0029c04d00b2029e051c0a2810f⟩, ⟨0xdeb84001d60e006883201820a90388080018008,57,0xd10198048005301230064033805a00d701c0009c06181560278032005780c60066009801280a202f4046408d010702100424088810b022404300a4800001b4029c06500c701a605080a1810d028c02c406a00db02d003880b9809a0164051c0a28097029002cc0a7810f⟩, ⟨0x19b806c0304152099048823010e01e,9,0x1220192047c02c00410094036806500e2⟩, ⟨0x37afaf407583801820a904c824411807d02d016409e03e01d808002800c,32,0x240048c06580ce009a037c027805a015402a40560055006c05f00578117028e051408780c701a605080a1810d028c052005980b1029e035006d00e2⟩, ⟨0x6f5c1d60e006d030415209904882300fa071028013c092044020808002800c,31,0x12c05680ac016802a40490091011a05f403d0144029601b8036816e00d4046407b8107021004440858146029002cc04d00b2029e051c0a2810f⟩, ⟨0xdeb84001d60e006883341900c105481c404000c,56,0x1f6038c04e80fd025e019009b012d013804f809e8102018003140bf000f014c029406e00d5020e0420084810001b4029c06d80e2017602300ba017302d0031c06981490164051c0a2811a001a025c087800e001605ec0000142028604340a3014801660350058814f⟩, ⟨0xdd584001d60d806082a4132091047021c0f8028,15,0x35c06880c3023e04f003180c80212044808600da0194036c07100c6⟩, ⟨0x6f5c3f810007583801b20cc04c81f00e2068030014008e041,38,0x57008b017c025407200b40178053001380c4018203080ab011a0238041c08401090218044408581490164051c0000142028604340a3014801a802c405d80a20166051408780af⟩, ⟨0x37ae100075838019e0cc06403041520990388140088028,68,0x19e039407400d902a0053006b00e3020803a406880fd01b004ac0900064026c04880980128027e04f809e813b0302025804680af0300033008c80ef01ee041c084010a0200036806500db01c402ec04d017402d0031c06980f9018a0098051011a000005080a1810d028c03500588097029002cc0a480b2029e051c0a2810f⟩, ⟨0x6f5c2000eb07003441900c105481c404000c,49,0xfd020a018c0320136017e04d007e018201f203140630026014405fc007000d02f604680838108021204300a480b2028e051400000da012e043c05380ca018e034c0a10143021a05180a400b30162053c06a00db02d003880b980bb⟩, ⟨0x37ae10007583801a20c806082a40e2020,55,0x2a4055817100ba01a805b00c0016804f00190177014c024c05780dc006200cc0510014002a002400b003c007600e80c181740134046408d01070210044408581490164051c0a28000018e034c0a10143021a051805880d402d0025c0a400b3029e043c0538173⟩, ⟨0x29010007883ac1820a904c821c0ce0500278124088008,5,0xb802a400c40180092⟩, ⟨0xdebec8f59010007583441900c105482641220870380180010005,33,0xa8003c024c001003102a6017805a80b4030a046408381080222042c04b81480072026c01c00a30234029c00b00250144037405300de017404400a2810f⟩, ⟨0xeb06882440f207003001680b2049,3,0x2a004c0099⟩, ⟨0x1bd708003ac1c00d10640304152020,54,0x2580b7015002d0048808e011a061c05f00ed01700548005800d030c026c01c80380146005805300250144037806e80ba030805cc08c811a020e04200880111021602c80a381450000031c0698142028604340a300b101a805a004b81480166053c08780a7⟩]
def os : List (Nat × Nat) := [(352,0x6f5c2000eb0700320182090), (353,0x1bd707583801a20c90540260120060), (354,0xdeb84001d60e006082400a0040), (355,0xdebec8f59027008003ac1a00c905e02a013009004381c40a2005), (356,0x1bd70fe04001d60e0060828412003b), (357,0xdeb84001d60e00608240080031), (358,0x6f5c2000eb0700304120040), (359,0x1bd7d91eb203f81cc0cf04001d60d005402600e20510208080022005), (360,0x37ae1000758380182090), (361,0x6f5c3f819008003ac1c00d10668304152068024808003200c), (362,0x37ae2290fe04001d60e006883201820a9038808003200c), (363,0xd37070023010007583041520910200080032008), (364,0xdeb84001d60e006883201820a90388100040019), (365,0x6f5c2000eb07003441900c10548100040019), (366,0x37afb23d3703ac0fa071034016c0a004f020808002800c), (367,0x6f5c2000eb070034419a0c105c02a40e2049020808003200c), (368,0xdeb84001d60e006883201820a904c01c404000c), (369,0x37afbabd6404001d60cd06082a412208c04381c40d006502e016c08804101e00c4048020), (370,0x6f5c2000eb07003441900c105482600e2020), (371,0x37ae10007583801a20c806082a4130020), (372,0x3757ac80a604001d60c105482641220870388124080005), (373,0x1af40e603ac19a08c026012408a005), (374,0x6f5c4420eb070036019a0c1054826412207102d013c0980490140050018008), (375,0x11003601820a904c8244118087), (376,0x37ae0eb07003341820a904c82440fa071028013c0920410100050018008), (377,0xdeb84001d60e0066830415209903e81c40a004f0248080018008), (378,0x37ae10007583801a20cd06082a41320710248080018008), (379,0xdeb84001d60e006883201820a90388080018008), (380,0x19b806c0304152099048823010e01e), (381,0x37afaf407583801820a904c824411807d02d016409e03e01d808002800c), (382,0x6f5c1d60e006d030415209904882300fa071028013c092044020808002800c), (383,0xdeb84001d60e006883341900c105481c404000c), (384,0xdd584001d60d806082a4132091047021c0f8028), (385,0x6f5c3f810007583801b20cc04c81f00e2068030014008e041), (386,0x37ae100075838019e0cc06403041520990388140088028), (387,0x6f5c2000eb07003441900c105481c404000c), (388,0x37ae10007583801a20c806082a40e2020), (389,0x29010007883ac1820a904c821c0ce0500278124088008), (390,0xdebec8f59010007583441900c105482641220870380180010005), (391,0xeb06882440f207003001680b2049), (392,0x1bd708003ac1c00d10640304152020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 352 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x17b8ba45c02be15e8acc53629613f09f04f026a0fd87e43ec1f40f9879839a1cb0da86c83621530a4850827e13909b84901e20d7067832c1920c706302e01660b0053825c12c094049823c11808b041820410007d03d81d40e806d032017008a03e01c80d4052027 else (if page<2 then 0x432a1910b883d41c20d90587d73e79f34f947b73d01da4ebc72c38f1c74e347173801b9cd6c68632b98d0c4c6002ff97b8b9e5ba2d39694b0456c28a131c92c49423211788aa43921b10948243e41f00f0c75a3a91c80d446903461a08cd866a3331990c8061c306 else 0x620b089842c195feafc97deba95c52e25708b775a22d0d646ae1555aa2d4e6a7153629994aaa54529a8354069e44eb273d38a9c04df26f135899d4bd25bd2c095e4a724e927293849a24a525092248e24092008ff475a36519a8c945c22dd1628ac455a291124871)) else (if page<4 then 0x891c48623d11c87742fa17b0bb857c22e10907f836c1aa0cf05d81a4076004ff47ee3e49efcf757b33d8deb4f35799bc6de30edd767ba39d18e8a73db9d5ccae2470bb821c0ede16e53595ac8d5c69834a5a16d0967eb3c19c4cde66231bd8dac6b632b1858bec5d else (if page<5 then 0x9ef4f727b73da9eccf0277f3bc9ddceae7293939c84e3e71938b9c44e1a6df36e9b64daa6d13619ab4d426953309944c9e64d31c98dcc6a5ff2f196f4a9652f25792248f646121d90dc85e4151fc8fbc7da3eb1f28f8c7c23df1e18ecc70233918c8b4c54e2a1142 else 0xb7adbc2ddf6e3b715b7edb56d8b69db32d976c8b57dabad4b673b38d916b9f579aaf539e869429a14509e84b421a0c505a7fd3ed))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 10, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 330) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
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
theorem origin3Pg330 : ∀ k : Fin 1, 5306 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5370 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (330+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 331) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg331 : ∀ k : Fin 2, 5424 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 5567 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (331+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 333) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg333 : ∀ k : Fin 1, 5567 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 5629 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (333+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 334) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5567+(i-5567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-5567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg334 : ∀ k : Fin 1, 5683 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 5737 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (334+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 335) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg335 : ∀ k : Fin 2, 5737 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 5791 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (335+k.val)-5737) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 337) : 5737 ≤ seedRef (i) ∧ seedRef (i) < 5791 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5737) := by
  have h := origin9Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5737 ≤ i) (hi : i < 5791) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-5737) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5737+(i-5737)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-5737) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg337 : ∀ k : Fin 4, 5791 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5835 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (337+k.val)-5791) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 341) : 5791 ≤ seedRef (i) ∧ seedRef (i) < 5835 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5791) := by
  have h := origin10Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5791 ≤ i) (hi : i < 5835) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-5791) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5791+(i-5791)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-5791) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg341 : ∀ k : Fin 11, 5835 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 5878 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (341+k.val)-5835) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 352) : 5835 ≤ seedRef (i) ∧ seedRef (i) < 5878 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5835) := by
  have h := origin11Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5835 ≤ i) (hi : i < 5878) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-5835) := by
  simpa only [show 5835+(i-5835)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt11 (i-5835) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5878, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs334 : i < 334
  · by_cases hs331 : i < 331
    · by_cases hs330 : i < 330
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs333 : i < 333
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs337 : i < 337
    · by_cases hs335 : i < 335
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
    · by_cases hs341 : i < 341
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<41) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<41) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12]
  by_cases h : i<5878
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5878 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5878) hj
    change Sat f (wantedMask (i-5878))
    rw [q]
    exact outGood f good _ hj
