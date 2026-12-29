import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x9002800c004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0xe005, 0x84408802400a0030010005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x148044012005, 0x148064012005, 0x8801c40a004100c8044018005, 0x4401a005, 0xb401a005, 0x19b808c015c07002000f8064022005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x1a80a404a005, 0x3280a404a005, 0x6c8c1d608003f81e40e807102680e006a005, 0x10e831814c096047022010e006, 0x4400a00300100044018008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0x148064022009, 0x1d600b, 0xdeb81f40b6035010007c02800c, 0x6f5c0f605b01e008002800c, 0x4200d, 0x7a00d, 0x11a00d, 0x32f19490490240024010, 0x19760490240024010, 0xeb0708284030010, 0xcbb0240114010, 0x84032011, 0x2080c4052011, 0x3880c4052011, 0x38814409a011, 0x38814409e011, 0x13201d00d8066012, 0xd9183e01d60e1068030013009104401c0072012, 0xcbb6524124012, 0x6c93592013, 0x9a01d007803801a80c8048014, 0xd4032015, 0x42015, 0x15406a015, 0x7a015, 0x1640ae017, 0x19ba04f026003c018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0x12700e4052019, 0x3c81640aa019, 0xcdd65dc13c01e, 0x66e013c01e, 0x3f810407e01f, 0xa0030010004101e00e005e020, 0xa0020008203e01e00e0060020, 0xa0030010004101e00e0060020, 0x155050018004101f00e0060020, 0xa0030010004101f00f0070020, 0x2aa127050018008003c810407c020, 0x1b23cf3e5241d60c004f02400f2020, 0x60810407e021, 0xeb04f0260120021, 0x142021, 0x5480c4052025, 0x3280d4052025, 0x4b2028, 0x2080c405a029, 0x388104062029, 0x2080e406a029, 0xbc02000fe0790338160070029, 0xb802000e206e0340134082029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x548294112029, 0x7482a4112029, 0x35959e707580e805c02c, 0x37afac907583901b80d006681d40d806602600f006002d, 0x3e81c40da02d, 0x3f810407e02f, 0x5c010007103701a00a0030, 0x1b2307582000fe07d03881a00a0030, 0x5c010007103701b00d0030, 0x162031, 0x2e807c03a81900a8034, 0xda03d01780b805a8290128034, 0xda03d01780b805a82c8128034, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1ac907e02000fe06c02e0158078035, 0x1f407a035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x3f810407e03b, 0x3f81f40f603b, 0xbe03f010007d03d01c409a03c, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01b00b803c, 0xbe03f010007d03d01d00d803c, 0x6b2b53a17c07e03841ba08003e81d00e203c, 0x60810407e03d, 0x1f408203d, 0x15509c008203d, 0xbf03f810007f03b01b80bc03e, 0x4081fc08203f, 0x3f81ec0de03f, 0xeb070834418009204881f40e2040, 0xe004001820b50548280122040, 0x12c87002000f906082c0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081fc0e2041, 0x4081fc0fa041, 0x28806402a0130090045, 0x2c8144092045, 0x1640aa045, 0x1d40aa045, 0x1b40ca045, 0x1d40ca045, 0x18a045, 0xd6569bc190048, 0x38814409e049, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x38814409e04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0xd656a7419c04e, 0x3f817c0b604f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1a2051, 0xd6481680ac054, 0x1ac906b03500ac054, 0x1d40b2055, 0xdd58aa81f808003881940b8055, 0x3e81d40ca055, 0x3e81e40ea055, 0x1ae057, 0x3f81f40f605b, 0x6eac1f808003e81e80e805c, 0x1ba05d, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0x35920eb06882440e0060, 0x1bab07883ac1c20d806802800f8060, 0x1bab08003ac1c20d806802800f8060, 0x1fe0f907b03ac1c20d706802800fc060, 0x1d60e106f03701b00d0067828010e060, 0x45a10007903841b00d0050027c124060, 0x8a02000e106c03401820be05c02c0140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06c0340140060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x1d2069, 0xd9184001d60d0058024810c070, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0x4081fc0fa071, 0x1e2071, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa076037017807c, 0x6eac1f807c, 0xab01fa07d, 0x6eac1fc07e, 0x9641fe07f, 0x202081, 0x10e8248114086, 0x1108248114086, 0x1188248114086, 0x6520114086, 0x548244112087, 0x6482a4112087, 0x6401a00b00500244118087, 0x364619807c03ac1d00d1060824411e087, 0x6b832418e087, 0xc803041520a00488238118088, 0x7201d00d8068032418c088, 0x1d608b, 0x8c41a00b0050024812208c, 0x14208d, 0x1ba08d, 0x31c0ce057027812008f, 0x43a0f606f03601ae08f, 0x11484001f20f10758340180090, 0x7f42000f10758340180090, 0x384142091, 0x6082c4152091, 0x7882c4152091, 0x708344192091, 0x8841e40e106f835013e092, 0x6c93592093, 0x8941e80dc06c0354188094, 0x142095, 0x1ba095, 0x37c1ae097, 0x38414209f, 0x70837c1ae09f, 0x17a0a1, 0x3841820a1, 0x1ba0a1, 0x5f82dc1660a7, 0x4b20a8, 0x7883041620a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c01e20eb07083401820b0, 0x7c01e20ee07603a01a00b0, 0xd903ac16c0b3, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7e83d41aa0b5, 0x7e02000f907b03a01b00b8, 0x1ba0bd, 0x4e20c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x37c1ae0c7, 0x7a01f00f007483981c80c8, 0x1d60cb, 0x3841ba0cd, 0x1ac9070837c1a80cf, 0x7c02000f107703b01d00d0, 0x70837c1ba0d1, 0x3e80fc07c03d41c80d4, 0x1ae0d5, 0x3dc1be0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x3f41c20dd, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083f41f20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x420133, 0x37ae135, 0x37ae141, 0x42a145, 0x37ae171, 0x428175, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x43a18f, 0x452191, 0x44a199, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4401c9, 0x44a1c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x43a1cf, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x44a1e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x44a1f9, 0x4381fd, 0x4481fd, 0x4501fd, 0x15509c04c824e, 0x4b224f, 0x522259, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0xd6487381d60e106a034019e087, 0xd6481f40ba056, 0xe403601a00c90630310152087, 0x353b9b812c84402000f107583841be0d706802c009a005, 0x8841d60d4068033419004c, 0x353a0eb0708218098010, 0x1b23cf384041f20eb07081c40a0029, 0x36479e7075830010007f0388140070029, 0xb801e40e206e0340134082029, 0x22005002080a4022005, 0xd648aa84b208003f81f40f206e03681a00ce04f, 0x1ac90f004001c20d8068033c140060, 0xd6483841ba0d6, 0x4400a004f01800a4022007, 0x1a9d12c83ac1c2099, 0x37561fc08003ac1c207c, 0x1a9d12c83ac1c20d9, 0xd6483e01d60c004c02000fe0710278134070029, 0xd6483ac1c20d806082440e0060, 0x1ac908083ac1c20c10388134082029, 0xd9183f01d60710280134082029, 0x353a25907583841b8091]
def ts : List Step := [⟨0xd4e89641d60e106082440e2041,25,0x15b0266023006580890120058c0b2014a01ae052402400a80284058006900cd0206022007d01650296044006980e2⟩, ⟨0x6b242020e106e83040d8035,12,0x178018007b00be0134025c0ae00610174040c0a6014a⟩, ⟨0xd6483f00fe07103601700ac035,6,0x3000b300c202e80a6014a⟩, ⟨0x6a744b20eb0708304122071,53,0xf8018c040406780d501fa02f006400c5018604d00b4011f0240030009301250246049003a816701dc01780a0007902cc034c06501080212044808680d701c405040b000d20134033404b815c0168022c04400fa0296044005d010302ca05300a50149⟩, ⟨0x35920fc07583841a20c004881c409a029,8,0x2c801d004800d7022002e80a6014a⟩, ⟨0xff07c83ac1c20d706802800fc060,2,0x8080a0⟩, ⟨0x353a2590758384122071,36,0xda02c403180b602d605a805e016800c201780a000f202d2022c089010d023805380a0804801500508069009a011003e80a581100174040c0a6014a012e05700b28149⟩, ⟨0x1a9d12c83ac1c2091,61,0xa901580228033006000c600a405e00b600a202b40830104017c018407580af00bc04e80a000cb01e403500b1009d016005b004b80ba0110057008180fa019a02680b280d202100424085010b022404340a5814d022200ac06b8110023605380a6014a029203880a08048015005080af0160⟩, ⟨0x6b241f80eb03f81f40f206802b0134070035,17,0xa901580228033006000c601840840109029a044408d814e029805280a880b7⟩, ⟨0x6a744b20f807583841ba0d706802800fe070,71,0x5002800e101d8028c02d805c01c801740a3815301ee036c00200ce014e03f80a80001014404c8097011e0276048809080ae027004e409a813601e603a807180f2028801780b7008801f4036807880e9021004300a580d70220044c0a700e202da025c07f814f02820448086804f016c012005d809e016002a00a10160029805280a48143⟩, ⟨0x1e20eb07083701b00d006082a4140060,6,0x9900a5027203cc07500e3⟩, ⟨0x353a25907c03ac1c20d706802800fe070,66,0x28008001604540110002005000d00160038005e02000238091015201a004c00ac0132017c033006500c0018c030805e028003c80b8016f016e054405d809e0160032808401090290043c0a681110056035c0880116023605380a600e2028602a00a1015e02c005b404b814f02820448086804f016c01200a50149⟩, ⟨0x35920fc07581fc0f20710340158070035,17,0xac01520198031006302a202e80840109029a044408d811c029c05300a500b2⟩, ⟨0xcdd02601240900148048012005,4,0x6800800048008⟩, ⟨0x35920eb060024010007101c00a401a005,18,0xe803e009401dc0a381450040002c00e00e8029600ac06b8110022e05380a6014a⟩, ⟨0x1a9d12c83e01d60e106e035c1a00c005001fc0e8005,69,0x780094020c02c0152011c03dc04600a402a004c409480bf025c04b4096012a010e02000410006000e05d00b980880026003c065010a01f2052c0a4010f0056035c088011901c402a00a1015e02c005b407f8047015202b003300b202e2053c027811b029c053005b0108029405240a68111021201780a000f2022404340a08048⟩, ⟨0x35920eb07083701b00d7068030014009804801e40c0004,21,0xdd008402900a38023025e051400f8033018000080018001019405180a4010f029400ac06b8110⟩, ⟨0x6a744b20f807583841b80d7068030014007f,49,0x87011005840460150025a02fc097013f027a0208032000602ea05d00b9800f002205d802f014001e4032808500f902960520087802b01ae04400a7014c029402a00a1015e02c005b407f814f02820120089010d016405c405b0149⟩, ⟨0xd6483ac1c20d8068030414007f03c81d40e20680300158070035,6,0x4f80f500c605c80a6014a⟩, ⟨0x353a25907583841b80d4068021c0fe07903a81c408a034,47,0x568046005a02a004680970118025401f0043007d0110015802c015801560130054807f010202080840109021403e40a58110029a044408c811b029c05300a78141009e05280a480b2009401e40a2005e028604480868048⟩, ⟨0x353a25907c03ac1c20dc06b834014008703f810402a005,38,0x4600a1004e03740ac8032004400ec01a003d001c00b801800ca029604400a4010f0226045c0a7014c029402a00a1015e02c005b40a781410224043405900b6029201280240171⟩, ⟨0xdeb83f818208003f81d80dc05e02d810402800c,6,0xd804300dc026c038811d⟩, ⟨0x353a25907583841b80d0060828010e07f03c81d40e20560220050018005,47,0x230050808d013805ec0488093015602b002600a900240018084010902960534088811b029c053005e80b202e605b40af00d7005604400a4010f00f2051002f0178009e05280a781410090058005401420292050c089010d⟩, ⟨0x35920eb04802000fe04101c00c001a005,19,0x51c029014500ce0154010003d0018002c00e801c029600ac06b8110022e05380a6014a⟩, ⟨0x1a9d12c83e01d60e106e035c1a00a004381fc0ea005,28,0x2f805e80bc80ff02fa012803c814400bc05e00bb804f0294025c0b000a80284050c0590171029e02d80a08048022404340b68149⟩, ⟨0xd4e89641f00eb07083701ae0d005001fc0ea005,48,0x1f602300520027001404bc00f8033018003080bf017d009401e40a2005e02f003280a581460290043c01580d70220044c0a7014c028602a00a1015e02c005b404b80ff029e0504089010d009e01200a500b202e202d80a48177⟩, ⟨0x6a744b20eb07083701a80d005002180e2005,33,0xfb011802900138015004a002c011812f003e00cc06000c20194052c0a30113029c05300a500a8028405800b9816d02bc012006b802b029204400a4010f⟩, ⟨0x6b241d60e106e03601a80d0067828010e060,2,0x5080fb⟩, ⟨0x1bab07583841b00d006082800f8060,3,0x3d404f80ba⟩, ⟨0x6b241f80eb03f81f40f207403881a00ac038,19,0x24404c0094013202a4056006602100424089010d029a044408d814e029805280590151⟩, ⟨0x353a25907c03ac1c20dc06b834014007f,45,0xa4013804bc04d80c0015602b004c0001015202440bf80aa012c060c05d818202ee03280840109029a044406b8110023a05380a60143015005080b000bd012e053c0a08112021a013c024014a016405c405b0149⟩, ⟨0x1a9d12c83e01d60e106b834014007f,36,0x9a01e4055814401520178055018302e402e8044010301f406100590171009e053c05b010802120448086814b022005340888119029c05300a50149028605040240097⟩, ⟨0xd4e89641d60e106e81fc0e2056,37,0x91012a0260054806900da02ac037804d00f2051002f01680166022c027010802120448086814d0222046408e014e0286012004d008801f4052c08800ba020605300a50149⟩, ⟨0x1a9d12c83ac1c20dd06b834014007f,30,0x7280ed01e0040808000a7026404f009d8139026e04d807e00e7020802c00c3010302100428085814a02920388054014202c0025c07f8185⟩, ⟨0x3e41e20eb07083701b00d00548280120060,5,0x13101a002940b80104⟩, ⟨0xe403e41b00d70680324152087,4,0x18e032407300c4⟩, ⟨0x6a744420eb06a034019004c,4,0x2a802200a58110⟩, ⟨0xb801fc0fa07103701a00a004d,3,0x23c04580b3⟩, ⟨0x1bab07c83ac1c20d806802800f8060,3,0x41c04f80ba⟩, ⟨0xd6489641d607f03e81c40ac04d,31,0x24404a8098015201ac03500ab00de013403c814400bc05a00458108021204480868119023805380a6004e029a0444024014a0176050c0a880b3⟩, ⟨0x35920eb07083701b00d4068033c140060,8,0x2660304052018101f6032806b8110⟩, ⟨0x6a744b20eb07083701a80d005002180e204c,21,0x15d004e00940000155030000640158113029c05300a50048011806380b000a8028405240a58110⟩, ⟨0xd6489641f20eb07083701b00d005002400fe050,31,0x4c809380a500ec055803b8147028a0080025002500b2015c074014b0056035c088004e029a044402400b303180530058018801500508071014a⟩, ⟨0xd4e89641d60e106b834014007f,71,0xf80380046008801dc079000601ac03d0041001e014802980438085026004ac09481280312020c087000e006e051c01a014500400210013819002e600040c7808c031c02200c680b3031802c00c40187030a03a0086010a01f20448086814b0290043c01580d70220045c0a7014c029405240710141009002a00a1015e02c005b404b80ff⟩, ⟨0x6b241d60c004801c4062029,11,0x51c0a280770040012801280e8029600ac06b8110⟩, ⟨0x6b2449c0eb070828412007f0388140052010,15,0x1e803b8157028e00dc0a28021004003a00a5814a0056035c08800df⟩, ⟨0x364797712703ac18009803f81c40a0029,12,0xf401dc0ab8037028e00d00a280e8029604400a4010f⟩, ⟨0x6b2449c0eb070828413009003f81c40a0029,19,0x540058173000406500c980ca0290043c01580d70220044c0a7014c029401140c900df⟩, ⟨0x6a772ec0eb07083701a80d004802300e2051,19,0x4b80950150010a02300440027004c0308011002a0194042807c814b0056035c0a48110⟩, ⟨0xd4e89641d60e106b83400fe071,34,0x1f007a00e001dc01b8147006805140cb0195032403a0089010d029604400a4010f022e05380a6014a02920504024015e02da03fc02280cc01c003c806f8191⟩, ⟨0x375797712703c41d60e1068030013c09804801fc052020,23,0x3440af807b017c010001d807000ee00dc0a38039006805140740112021a052c0880148021e045c0a700f2⟩, ⟨0x2aa0a003000fe04101a80a4040011,7,0x1c801f003f0048012c03800f2⟩, ⟨0x6a744b20eb070835c1a007f,54,0x6880b9020a02e800d009100fc004001d0035028e01dc0cc80060016003c0088173004400080cc00b0032e01780a000f201b8037c07000de008a064404b80e801940428089010d02960520087802b01ae044008a0117029c05300a50149028201200af016d⟩, ⟨0xd64e5d849c0eb06e03601ac0c005e027813009404801fc052020,45,0x13e0170036007780ba00340244049007e001a004001b803a006a051c0410077000c0664005800f002205cc011000201d00328085014b0290043c01580d70220045008b814e0298052802f00ee028003c8089010d⟩, ⟨0xd6489381d60e106c03581a00a104c02400fe029,29,0x3f0076064803b80b0006e051c0cc0039006805140cd80dc01be037806c804501d00448086814b022005200878117029c05300a5015c⟩, ⟨0x35920eb06002400fe07102080e0052020,11,0xf803d0192022e05380a6014a00e003c8089010d⟩, ⟨0xd64e79c49c0eb07083701b00d006002a414009003f8180052019,26,0x290067009200f0020803e016c01ec0c4009e0160067401b007000ee03c80740112021a052c0880117029c05300a50037⟩, ⟨0x1a9dcf383f01d60dc06801fc0fa07102080e0052020,28,0xa60220036006900e602ac02c005400a4019c02a803d009401bc084014b0220045c08c811c029c0530059804e029a04440a50149⟩, ⟨0x6a741d60e102600a4032009,4,0x205540048018⟩, ⟨0x1a9dcbb89641d60e106801fc098020,63,0x180088082003c00040438085018004ac09780a501e802d40b90031002c005c0d000880194042807c814b01ae044008a014e009c0534088802d00bc050003c819f0176050c058017003040678071019c02da058005401420298052801b8147028a05700cd0149009004480868141006805780a4010f⟩]
def os : List (Nat × Nat) := [(358,0xd4e89641d60e106082440e2041), (359,0x6b242020e106e83040d8035), (360,0xd6483f00fe07103601700ac035), (361,0x6a744b20eb0708304122071), (362,0x35920fc07583841a20c004881c409a029), (363,0xff07c83ac1c20d706802800fc060), (364,0x353a2590758384122071), (365,0x1a9d12c83ac1c2091), (366,0x6b241f80eb03f81f40f206802b0134070035), (367,0x6a744b20f807583841ba0d706802800fe070), (368,0x1e20eb07083701b00d006082a4140060), (369,0x353a25907c03ac1c20d706802800fe070), (370,0x35920fc07581fc0f20710340158070035), (371,0xcdd02601240900148048012005), (372,0x35920eb060024010007101c00a401a005), (373,0x1a9d12c83e01d60e106e035c1a00c005001fc0e8005), (374,0x35920eb07083701b00d7068030014009804801e40c0004), (375,0x6a744b20f807583841b80d7068030014007f), (376,0xd6483ac1c20d8068030414007f03c81d40e20680300158070035), (377,0x353a25907583841b80d4068021c0fe07903a81c408a034), (378,0x353a25907c03ac1c20dc06b834014008703f810402a005), (379,0xdeb83f818208003f81d80dc05e02d810402800c), (380,0x353a25907583841b80d0060828010e07f03c81d40e20560220050018005), (381,0x35920eb04802000fe04101c00c001a005), (382,0x1a9d12c83e01d60e106e035c1a00a004381fc0ea005), (383,0xd4e89641f00eb07083701ae0d005001fc0ea005), (384,0x6a744b20eb07083701a80d005002180e2005), (385,0x6b241d60e106e03601a80d0067828010e060), (386,0x1bab07583841b00d006082800f8060), (387,0x6b241f80eb03f81f40f207403881a00ac038), (388,0x353a25907c03ac1c20dc06b834014007f), (389,0x1a9d12c83e01d60e106b834014007f), (390,0xd4e89641d60e106e81fc0e2056), (391,0x1a9d12c83ac1c20dd06b834014007f), (392,0x3e41e20eb07083701b00d00548280120060), (393,0xe403e41b00d70680324152087), (394,0x6a744420eb06a034019004c), (395,0xb801fc0fa07103701a00a004d), (396,0x1bab07c83ac1c20d806802800f8060), (397,0xd6489641d607f03e81c40ac04d), (398,0x35920eb07083701b00d4068033c140060), (399,0x6a744b20eb07083701a80d005002180e204c), (400,0xd6489641f20eb07083701b00d005002400fe050), (401,0xd4e89641d60e106b834014007f), (402,0x6b241d60c004801c4062029), (403,0x6b2449c0eb070828412007f0388140052010), (404,0x364797712703ac18009803f81c40a0029), (405,0x6b2449c0eb070828413009003f81c40a0029), (406,0x6a772ec0eb07083701a80d004802300e2051), (407,0xd4e89641d60e106b83400fe071), (408,0x375797712703c41d60e1068030013c09804801fc052020), (409,0x2aa0a003000fe04101a80a4040011), (410,0x6a744b20eb070835c1a007f), (411,0xd64e5d849c0eb06e03601ac0c005e027813009404801fc052020), (412,0xd6489381d60e106c03581a00a104c02400fe029), (413,0x35920eb06002400fe07102080e0052020), (414,0xd64e79c49c0eb07083701b00d006002a414009003f8180052019), (415,0x1a9dcf383f01d60dc06801fc0fa07102080e0052020), (416,0x6a741d60e102600a4032009), (417,0x1a9dcbb89641d60e106801fc098020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 358 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x23291888c045f218102480e3b41d20e6c7243901c78da46c432a1940c8063830817d0bb85c42e116b0b4c5842c115a8ac454029d14e095449424511008604121b10c185c82d0121076833819a0b105502a011407903b81c40c605f01d80e006a02c01580a8052003 else (if page<2 then 0x412208902680f3f59f94fac7cf3e61f18f787b33cf9e5cf2277c3bc9ddcee67723b79db0ec87543a59c90e3e6be35e1accd4e6a23481a30d0867b33c99b0ca662f31618acc0c5e92ec16dcb4c5a22cf9674b1a5852bf95e4adc56c27513a09a64cc25992988e646d else 0x5c02de16e0b5e5a42cc9640b1e5792bb95d8ac6562ab05580abb55caacd4eca685322961486a39504a82140ea06500a7e93da9e14ee27653a09cb4dea6e93489984b7a56d2b09534a8a51527e93948a243d2128ff46e236d1908c345f22f515a854426a0a104e826)) else (if page<4 then 0x7fdbfe9fd6fe77ee3f45f82f9d7cb3d81ebef5e7aebd71e82f1577cbbb1dd2ee27623b01d78ea5745ba15ce4e717373999ca8e1e70b3851c0adf46cb35bdac6d526a2b4ada36d10687b4299e6cf2670b311962ca4641b1f5862c035feaee9766bac5d32e1970ab81 else (if page<5 then 0x92cc9624ad24c91fc8f647923b91d48e6471228912c892447222910c82240b204901c80a3f11f78f4479e3cd1e58f2473638f1a48ccc64230717c8b745822b7106880c39e1bd0ba856c2520f307683941c60dd06d83641ae0bb055821c10207f03e816c05202700f else 0x27b13d79eb4f567a53bd9c94e4270137d9afcd1666b331989cc3e6132ff97f4bf65f92fa95ecade5672b0955caaa54d29794aca5252727b93c49da4d926a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 15, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 335) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg335 : ∀ k : Fin 1, 4792 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4852 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (335+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 336) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg336 : ∀ k : Fin 9, 4852 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 4916 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (336+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 345) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg345 : ∀ k : Fin 3, 4916 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 4976 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (345+k.val)-4916) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 348) : 4916 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4916) := by
  have h := origin3Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4916 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4916) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4916+(i-4916)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4916) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg348 : ∀ k : Fin 4, 4976 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5030 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (348+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 352) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg352 : ∀ k : Fin 6, 5030 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5081 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (352+k.val)-5030) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 358) : 5030 ≤ seedRef (i) ∧ seedRef (i) < 5081 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5030) := by
  have h := origin5Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5030 ≤ i) (hi : i < 5081) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-5030) := by
  simpa only [show 5030+(i-5030)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-5030) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5081, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs345 : i < 345
  · by_cases hs335 : i < 335
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs336 : i < 336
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
  · by_cases hs348 : i < 348
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs352 : i < 352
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
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6]
  by_cases h : i<5081
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5081 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5081) hj
    change Sat f (wantedMask (i-5081))
    rw [q]
    exact outGood f good _ hj
