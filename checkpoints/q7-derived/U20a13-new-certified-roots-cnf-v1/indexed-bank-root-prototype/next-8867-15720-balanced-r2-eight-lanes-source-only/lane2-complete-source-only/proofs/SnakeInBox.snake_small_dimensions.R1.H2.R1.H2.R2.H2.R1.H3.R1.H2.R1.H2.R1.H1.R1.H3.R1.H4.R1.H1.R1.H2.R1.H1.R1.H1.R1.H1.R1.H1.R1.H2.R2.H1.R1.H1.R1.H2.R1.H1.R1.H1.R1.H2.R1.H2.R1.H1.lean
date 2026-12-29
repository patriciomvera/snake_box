import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x6f5c08802400a0030010005, 0x3647ac907582000fe07903a01a00b403801a8030010005, 0x127046005202000c8058010005, 0x4401a005, 0x13401a005, 0x19b808c015c07002000f8064022005, 0x6c8c1d60a904001f40ee071034017007003501800a4022005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x6f5c0b804501e0080034005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0x4400600200088038018008, 0x4400a00300100044018008, 0xcdc04601300380100058028008, 0x1d600b, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0xdeb8aa80b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0x6f5c0f605b01e008002800c, 0x4200d, 0x11a00d, 0x17807c02200f, 0x27807c02200f, 0xf806c02e00f, 0x11e00f, 0x32f19490490240024010, 0x19760490240024010, 0xcbb0240114010, 0x84032011, 0x104042011, 0x2080c4052011, 0x3880c4052011, 0x388144092011, 0x38814409a011, 0x38814409e011, 0xcbb6524124012, 0x6c93592013, 0x4600ae04701c0080032014, 0x2f011803c81c40d00570208080032014, 0xd4032015, 0x42015, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0x1330990042019, 0x2080e4052019, 0x12700e4052019, 0x3c81640aa019, 0x3c81640ae019, 0x13601b, 0xcdd65dc13c01e, 0x66e013c01e, 0xcf387f82000f9075810407e01f, 0xa0020008203e01e00e0060020, 0xa0030010004101e00e0060020, 0x155050018004101f00e0060020, 0x7a021, 0xba021, 0xeb04f0260120021, 0x142021, 0x6f5c0ec06e034019c08c026, 0x964062027, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x364617007e03c01d60800280134060029, 0x388104062029, 0x2080e406a029, 0x2080e406e029, 0xb802000e206e0340134082029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x7482a414a029, 0x5c82c4152029, 0x7482c4152029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0x1f407a02d, 0x1b2307582000fe07d03881a00a0030, 0x5c010007103701b00d0030, 0x4ca034, 0x6c8c2020eb07083041000790340170070035, 0x1f407a035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x7a82d412a035, 0xcf383ac16c036, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0xd37690417403a, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01c409a03c, 0xaa82f810107f838410007d03c81b00b803c, 0x6b2b53a17c07e03841ba08003e81d00e203c, 0x1f408203d, 0x15509c008203d, 0x17e03f, 0xe004001f20c105a82c0140040, 0x12c87002000f906082c0140040, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40e2041, 0x4081f40e2041, 0x35921fc07582040e2041, 0x4081f40f2041, 0x6082fc162041, 0x9c0182041, 0x1640aa045, 0x18a045, 0x34de0eb07083440e0048, 0xd6569bc190048, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x38814409e04d, 0x1f40ba04d, 0x3e81c40da04d, 0x96419a04d, 0xd656a7419c04e, 0x3881bc0ce04f, 0x1a2051, 0xd6481680ac054, 0xd7b6b241ac056, 0x1dc0b2057, 0x3f81dc0ce057, 0xd926bdc1b405a, 0x1f40ba05b, 0x3f81f40f605b, 0x1b605b, 0x6eac1f808003e81e80e805c, 0x1ba05d, 0x1bab07883ac1c20d806802800f8060, 0x1bab07f83ac1c20d806802800f8060, 0x1bab08003ac1c20d806802800f8060, 0x1d60e106f03701b00d0067828010e060, 0xf003841bc0dc06c0340140060, 0xd6487802000dc06c0340140060, 0x1ac90f004001fe0e106c0340140060, 0xf004001c20de06e03601a0060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3f81c40de067, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0x4081fc0fa071, 0x1e2071, 0x1ea075, 0x1ee077, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0x6eac3f80ff075838416a07c, 0xfe03f41f40f4076037017807c, 0x6eac1f807c, 0xab01fa07d, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x67832418e087, 0x1d608b, 0x8841b80bc050026812808c, 0x22106602b012008d, 0x13608d, 0x17a08d, 0x7381dc0d0067832818c08e, 0x6c01e00c005882b8158090, 0x11484001f20f10758340180090, 0x7f42000f10758340180090, 0x11083ac1bc0dc06b0350134092, 0x6c93592093, 0xda03d01780b805a82c8148094, 0x8941e80dc06c0354188094, 0x142095, 0xff06f82000ff075837818009e, 0x38414209f, 0x7f830417e09f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x17a0a1, 0x3841820a1, 0x1ba0a1, 0x4b20a8, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0xd903ac16c0b3, 0x4ca0b4, 0x30417a0b5, 0x7c83d41aa0b5, 0x7e83d41aa0b5, 0x3ec0f807b83981ac0b6, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x8083e41c20c1, 0x8083fc1c20c1, 0x6a83341920c5, 0x3d41aa0c5, 0x7883841a20c9, 0x1d60cb, 0x7883841a20cd, 0x3841ba0cd, 0x7883841a20cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0xd6483681ac0d4, 0x3e80fc07c03d41c80d4, 0x7f83841be0d7, 0x7f83841be0db, 0x8083fc1c20df, 0x8083fc1e20e1, 0x8083fc1f20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae141, 0x37ae171, 0x37ae179, 0x37ae17d, 0x4521b1, 0x43a1b3, 0x44a1b5, 0x43a1bf, 0x4401bf, 0x4621c1, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x43a1f7, 0x44a1f9, 0x4501f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4581fd, 0x43a1ff, 0x4401ff, 0x15509c04c824e, 0x4b224f, 0x9c44ca259, 0x4ce259, 0x522259, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0x9903980eb06e034019a08c, 0xd6481f40ba056, 0x22005002080a4022005, 0x359225908083ac1c20d806802800fe0710280134060005, 0xd6483841ba0d6, 0x4400a004f01800a4022007, 0x1a9d12c83ac1c2099, 0x1a9d12c83ac1c20d9, 0xff07c83ac1c20d706802800fc060, 0x1a9d12c83ac1c2091, 0x1e20eb07083701b00d006082a4140060, 0xcdd02601240900148048012005, 0x35920eb060024010007101c00a401a005, 0x1bab07583841b00d006082800f8060, 0x3e41e20eb07083701b00d00548280120060, 0x1bab07c83ac1c20d806802800f8060, 0xd6489641d607f03e81c40ac04d, 0x35920eb07083701b00d4068033c140060, 0xd6489641f20eb07083701b00d005002400fe050, 0x6b241d60c004801c4062029, 0x364797712703ac18009803f81c40a0029, 0x6a744b20eb070835c1a007f, 0xd6489381d60e106c03581a00a104c02400fe029, 0xd64e79c49c0eb07083701b00d006002a414009003f8180052019, 0x1a9dcf383f01d60dc06801fc0fa07102080e0052020, 0x1a9dcbb89641d60e106801fc098020]
def ts : List Step := [⟨0xd4ee5dc4b20eb07083400fe020,55,0x11002180560110026804c002c00b40504040007f029400b802b811e00de052407900f301f603d807e80ff020204bc01a80aa0246027c09f012d009a027009d8148024e0494018012801f004d40a38146027404dc08f8138012e0488065812e01f40114095812a⟩, ⟨0xdebe79c1f80eb03f81f40e206e0340134078029,12,0xa4011c023006200ac0190040012c01f203fc080809f⟩, ⟨0x6a772ee25907583841a007f,69,0xa500b0037c04a0110021401ec03e814c013401dc04c0004001e04f002d000300ae00800198023008000bc01f801a0296013404f80aa013804f809d8148006a049c0180125016803c807980f401c804b009700fa024c04a007c002b017c03e4080812f025a04ac06581230242025c0910135028e051809d0138026e011408f812a⟩, ⟨0x1d60dc06a834019e0cd064823810e04c,9,0x10c021002e403d80b301c203d007a80e4⟩, ⟨0x1a9d12c83ac1c20d003f81f40e204c,70,0x94805300c2015000b801502640078004801c000c002c01a803a0062049c07b8079029c007c0088041018a02480a10082004e00a402a809f01a0034406e00fb01ec03f007e812f025a025c0910135028e051809c011f016400a809e0137005604a007c0007000402f8026812e01f404ac09500260044053409d00b4008a01f409600f9⟩, ⟨0xd4e89641d60e106801fc0e204c,61,0x8c01d4001406b005c0150046c085807b00ee0010006000f01a6015c098011e014a037805780dd028004f804880a9029e01f407a00e401f603d8096012f025a048c04b8122026a051c0a30138023e04f009b802b025003e00038022027400080a680be01f202d0026812e01f40114095812a⟩, ⟨0x6a744b20eb07083400fe071,31,0x15404f0091014a04d00a1802802a00098026812e01f404b40958097024404d40a38146027004dc022811f000402f809500f90044053409d00b4⟩, ⟨0x353a25907583841a007f,46,0x46808a0116001402d8057014c0138098011e014a0378055013f0276023c04e0151000e04f00110002029a051c09a8146016803ec07b012801f000ac05f00f9025a04ac09500cb0246047c0228097024404dc09c013a⟩, ⟨0x6b241fe0eb07083601a00a905001c00c0029,11,0x144074809b0228044004a80ef013803d007a812b⟩, ⟨0x6a743980fc07583701a008003e81e40e20350148030010005,18,0x3d807700fa0010031800c001e016c02c80f401c804b007c8101025e04b4095812a⟩, ⟨0xd4e89642000eb07083701a00b105002000f2011,52,0x1d00208055802900e804cc037812400ae055000380fb01ec04b007e012f0154024009181090238043409e00010162043805a0137017c00ac07c812801f002e8068013a01a202800a98045019604080880095015c0548096812b012e048809c012a⟩, ⟨0xd4e89642000eb07083701a00b105002000f200c,65,0x39018c00600558085006c01d0033802d001a01bc019812400ae055007d80f601fa0400097811f024202a80480123009a04b807d01090238043409e00ba01a003440500153008a032c0810110001600c00108155005604e809b812801f00004058810e012a02b80a9012d0256025c0910138017c04a807c80b4⟩, ⟨0x353a22107583701a000d,14,0x3e807a0010006c07a00e40258042400080b1017c04a807c80b4⟩, ⟨0x353a22107f83d41d60e106e03581a004c,15,0x3b405e80ea016e038803d007b00fa03d0072012c017c04a807c8109⟩, ⟨0x15509380fa03d,5,0x11e00ae01bc02c8067⟩, ⟨0x6a744b210007583841b80d0058828010004d,32,0x1b40284052006302ac040409780aa0246054c0ac8090023e03ec07b0116021e055c0870095015c0548096812b012e048809c012a00a001440658045⟩, ⟨0x353a25908003ac1c20dc06802c414004d,66,0x700410070031005a806c0008017406a000c001e034c02b80da023c0290037809d00e2056805b007f010204bc0ac8090023e03ec07b0116021e041c088813c000202c405a0137017c00ac07c812801f0055c087005000a202e8068013a01a202800a98045019604080880095015c0548096812b012e048809c012a⟩, ⟨0x353a25908003e41d60e106e03401620a0,20,0x2b0036809c810e022c043c04a80ae02a404b40958097024404e0095005000a2032c022815b⟩, ⟨0x1a9d12c84001d60e106e03401620a0,19,0x55804e80a502b802400a980450196055c0870095015c0548096812b012e048809c012a⟩, ⟨0x3e80fc07c03d41c80c5,2,0x7100eb⟩, ⟨0xa003fc1d60c105f826012008002080f0070030,4,0x8200f00620069⟩, ⟨0x1a9d12c84001f00eb07083701a00a0,77,0x7d009804c404180b80130031c04c80cd00c0020806b80ec014403a005680ab02be012406f006f0248015c0aa009d0260029407900f301ea04b007f00ff020004bc0550123009a054c065812e01f40564048011f01f603d808481150238043408381110278000405880b4027404dc02280be005603e409400f802ae043804a80ae02a404b40958097024404e0095015d⟩, ⟨0x1a9d13207f83981c008003f01d60e106e03401820be05c02c014008003f01c4060029,18,0x3f004800fa04c404100b801d0031c055812c01f203fc09780ae025a04ac09500a0⟩, ⟨0x6a744e225908003ac1c20dc06802e0140080,42,0x93803100bc00d0025815f01b00584024812001bc01bc07f012f026e04e8055012302a6011406581590120047c07d80f60212043808e010d020e044404a80ae02a404b40958097024404e0095015d⟩, ⟨0x19ba138050013009204802000e204101e00d4052012,8,0x4200c00120032007a01280248075⟩, ⟨0x6a744e024e0e607002000f907583401600a004c024010007101e00a4018005,39,0x1f003e80280024008c0110031024a049c036814400d4058c03b80040018003c0698057023c034005a00f401c803ec07b012c01f803f8097812d025604f005f002b025403e409400f8⟩, ⟨0x1a9d12c84001d60e106e0340140080,35,0x3380b100de02c804dc09d0153008a032c0ac8090023e03ec07b0109020e044400080b1017c03e405a0157021c02540570152025a04ac04b8122027004a80ae8160⟩, ⟨0xd4e89642000eb07083701a00a0,61,0x7c00fa00a0009002300ee00880020031024a0030007812700ae01b40a2011e00d601bc038816502c005740ab813c0002041c05881090222043804a80d0016803d007200fb01ec04b009400f8005602f807c80fc025e047c09b813a0120054c0570152025a04ac09c009702440114065812a⟩, ⟨0x6a744b20eb07083701a00a0,42,0x9e01540002055c058810900ae043808f00a50126037807800ee01c002bc0b300b401f603d809400f8005602f807c811f026e04e805500900246054c0570152025a04ac09c009702440114065812a⟩, ⟨0x353a25907583841a00a0,50,0xaf804901580378037811c0248043402b809500b60194033009d02600294040013901d801f409a80e6011c059c0ac81530154024007a80fb01ec04b007c80fe020204bc0658123023e011404b8122026e04e009d00ae02a404b4095812a⟩, ⟨0xd6489381d60c0054824010007d03c81c4052020,33,0xa004400080928132024e021c036806000be00f402d815901a002d009600be01f203f8080012f025a015c08f00de009a04b807d012b028804c007d80f6⟩, ⟨0x6b2449c10007f83ac1c20dc06c030015209e04c025012008003c81c4052020,37,0x770180035800200ea027a0030007813c01da03b000080c201600470082811a0230029c0548169026002d009400f8005602f807c812f025a04ac02b80d3023c037807d80f6⟩, ⟨0x1b2308003fc1d60e106c02f016a0a904a01f00f0029,16,0x1a402fc06c804f01b6036808b01040206046808c00a3014e04b406600a4⟩, ⟨0x6b2449c10007f83ac1c20dc06c03001780a904f026012809004001c4052020,42,0xa801e002604c800880070278002400580350044000801d0031024a049c036816302b205ac0b5014401a002d0096012801f000ac05f00f901f803f407f012f025a04ac02b80d3023c037807d80f6⟩, ⟨0x6b242000ff07c83c41d60e106e03601a00c005a82a4120060,11,0x3a806a80ed01d8036804b01170220033005d80cf⟩, ⟨0x6c8c4b21f008003ac1a0070,8,0xa203a404d80f401ea032c022809c⟩, ⟨0x6a744b210007583841a0080,63,0x224043001901da03b000600c200020470082815701620448089816e011a04c8043806000be01700270130014a05b40ac80aa014e02f004e016c016802f807c8100025e032c0918045012e048809b8138027402b80a9012d025604a802100c101900328061805701a6047806f00c902d003ec07b011f⟩, ⟨0x6a744b210007883ac1c20d0,53,0x85002c00dc01b000d007400c40060127000201b40ab80b100e6044c05280a702dc05b405e00a001a002d009600be01f203f409780cb008a025c0910137027004e80570152025a04ac09500420194030c02b80d3023c0378064816801f603d808f816f⟩, ⟨0x6a744b222108003ac1c20d0,55,0x21403b00160012003401a8022007400c40928004024e0030007813c00da000403900a702ae02c408c80d0016804b009400f8005602f807c80fd025e011409b813a015c054809680420194030c02b80d3023c0378064816801f603d808f816f013805c0095812a⟩, ⟨0x35939b8075827813009002780c0052020,18,0x880070278007401100020074049405a012801f000ac05f00f901f804bc096812b⟩, ⟨0x353a25908003ac1c20d0,41,0x16b00e201c0036812702e4020807400c2023a04180b88144013805c00b780d0025803e40658045026e04e009d00ae02a404b4095812a0084030406400c301a6047806f00c902d003ec07b011f⟩, ⟨0x1a9d12c83ac1c20d0,21,0x169014a02a404e00f001e203bc0578173019201080b400ae02a404b4095812a0196047c022813a⟩, ⟨0xd6489382020ff07583841800a904801c4052020,8,0x2d2029405480f001e204b409580af⟩, ⟨0x1ac9cbb03ac13009002800c0052020,15,0x48003813c0044000805a012801f000ac05f00f901f804bc096812b⟩, ⟨0xd6489381d60e106002a41300900388140052020,36,0x72031801d80ac02380460052007200e001a401e806802ea00f803680ae006a049c0a28030024a05d80a200d001ea03ec07b012c01f204a007c00fe025e04b409580de⟩, ⟨0x1ac907583841a209804801c009e04d01a80c0052020,23,0x4d801000000006004003c00f7024e04940bb00b40028049809400f8005602f807c80fc025e04b40958084⟩, ⟨0xd64e79c1d60e1068830012007002680d4062029,19,0xc0100010004a01e003680f701a002d00960126025003e001580be01f204bc096812b⟩, ⟨0x353a2590758384180020,38,0x370079026600400110002024a049c0bc8178010401f407180e701ca02700bb80b4025802f807c80fc025e04b4095812a0196011409b813a010805d002b811e01bc03ec07b011f⟩, ⟨0x19b804c0240114021,4,0x4600880188125⟩]
def os : List (Nat × Nat) := [(331,0xd4ee5dc4b20eb07083400fe020), (332,0xdebe79c1f80eb03f81f40e206e0340134078029), (333,0x6a772ee25907583841a007f), (334,0x1d60dc06a834019e0cd064823810e04c), (335,0x1a9d12c83ac1c20d003f81f40e204c), (336,0xd4e89641d60e106801fc0e204c), (337,0x6a744b20eb07083400fe071), (338,0x353a25907583841a007f), (339,0x6b241fe0eb07083601a00a905001c00c0029), (340,0x6a743980fc07583701a008003e81e40e20350148030010005), (341,0xd4e89642000eb07083701a00b105002000f2011), (342,0xd4e89642000eb07083701a00b105002000f200c), (343,0x353a22107583701a000d), (344,0x353a22107f83d41d60e106e03581a004c), (345,0x15509380fa03d), (346,0x6a744b210007583841b80d0058828010004d), (347,0x353a25908003ac1c20dc06802c414004d), (348,0x353a25908003e41d60e106e03401620a0), (349,0x1a9d12c84001d60e106e03401620a0), (350,0x3e80fc07c03d41c80c5), (351,0xa003fc1d60c105f826012008002080f0070030), (352,0x1a9d12c84001f00eb07083701a00a0), (353,0x1a9d13207f83981c008003f01d60e106e03401820be05c02c014008003f01c4060029), (354,0x6a744e225908003ac1c20dc06802e0140080), (355,0x19ba138050013009204802000e204101e00d4052012), (356,0x6a744e024e0e607002000f907583401600a004c024010007101e00a4018005), (357,0x1a9d12c84001d60e106e0340140080), (358,0xd4e89642000eb07083701a00a0), (359,0x6a744b20eb07083701a00a0), (360,0x353a25907583841a00a0), (361,0xd6489381d60c0054824010007d03c81c4052020), (362,0x6b2449c10007f83ac1c20dc06c030015209e04c025012008003c81c4052020), (363,0x1b2308003fc1d60e106c02f016a0a904a01f00f0029), (364,0x6b2449c10007f83ac1c20dc06c03001780a904f026012809004001c4052020), (365,0x6b242000ff07c83c41d60e106e03601a00c005a82a4120060), (366,0x6c8c4b21f008003ac1a0070), (367,0x6a744b210007583841a0080), (368,0x6a744b210007883ac1c20d0), (369,0x6a744b222108003ac1c20d0), (370,0x35939b8075827813009002780c0052020), (371,0x353a25908003ac1c20d0), (372,0x1a9d12c83ac1c20d0), (373,0xd6489382020ff07583841800a904801c4052020), (374,0x1ac9cbb03ac13009002800c0052020), (375,0xd6489381d60e106002a41300900388140052020), (376,0x1ac907583841a209804801c009e04d01a80c0052020), (377,0xd64e79c1d60e1068830012007002680d4062029), (378,0x353a2590758384180020), (379,0x19b804c0240114021)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 331 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25891948c4460219902480e3e11db0ed07483a21cf0e6c7243901900c7060830217d0bb85ac2d31678b085822bc15a8ac453a29c14c89e44e827312a891444021c10d086042e2090bb05a02bc0db06682e01620aa054025811407b03b813408a03801580a8052003 else (if page<2 then 0x46ca3211868be45ea2b509a847414208900c7fe3f41f9cfc87e33eb1f3cf987c93e31f04f4e77c3bc9dccedc7643b19d50e9072438f9b9cd8a6be35e1accd4e69234618bcc585e22e016dcb5e5ae2d5167cb3a58d2c115fcaf25732b895bcad851a285934c9984c2 else 0x6a53515a4ccf367933b997acaa651b265910c7d5fe2e19702b805bc2d796b4b575aa2d21664b1e58c2bc95dcaec5752ba15c6ac6562ab05580abb55ca9914b0a4351ca849416a0850327b53b89db4eca6e934899f4cc264d31e96c4b2a58127e93948623fd1e48dc)) else (if page<4 then 0x8adc4061750ad84a41e60ed072838c1ba0d906b82ec15608b04482040d604b00e7fd3fd9fcefe17ed3f45f9afc17d2be05ee2f607af3d71e92f3378bbc51e1ef0877f3be5df0ef27763b89d78ea5745b9f5cf2e727333879c2ce147053825c06dfe6fa37a9ac6d52 else (if page<5 then 0x9fdcfd67cf3e69f1cf827bd3bd9c84e026fb36b99acbf25e12bd95bcace5612ab9554a9a53d29794aca5252727b93c49da4eb27493649aa4bb25c92d49624af256926c93248923b91cc8e244b223911488644120890348164072028f4c77e3bd1ce8e3470e2f916e else 0x5052825411a07d03680f405a01d0068013ff))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4792 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4792 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4792 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4792 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 48, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 304) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg304 : ∀ k : Fin 2, 4792 ≤ seedRef (304+k.val) ∧ seedRef (304+k.val) < 4852 ∧ seedMask (304+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (304+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 304 ≤ i) (hi : i < 306) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg304 ⟨i-304,by omega⟩
  rw [show 304+(i-304)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg306 : ∀ k : Fin 1, 4852 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 4916 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (306+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg307 : ∀ k : Fin 2, 4916 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 4976 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (307+k.val)-4916) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 4916 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4916) := by
  have h := origin3Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4916 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4916) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4916+(i-4916)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4916) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg309 : ∀ k : Fin 3, 4976 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5030 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (309+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 312) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg312 : ∀ k : Fin 1, 5030 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 5081 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (312+k.val)-5030) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 313) : 5030 ≤ seedRef (i) ∧ seedRef (i) < 5081 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5030) := by
  have h := origin5Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5030 ≤ i) (hi : i < 5081) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-5030) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5030+(i-5030)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-5030) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg313 : ∀ k : Fin 18, 5081 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 5141 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (313+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 331) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5141 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5081) := by
  have h := origin6Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5141) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5081) := by
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5141, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs307 : i < 307
  · by_cases hs304 : i < 304
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs306 : i < 306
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
  · by_cases hs312 : i < 312
    · by_cases hs309 : i < 309
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs313 : i < 313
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<5141
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5141 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5141) hj
    change Sat f (wantedMask (i-5141))
    rw [q]
    exact outGood f good _ hj
