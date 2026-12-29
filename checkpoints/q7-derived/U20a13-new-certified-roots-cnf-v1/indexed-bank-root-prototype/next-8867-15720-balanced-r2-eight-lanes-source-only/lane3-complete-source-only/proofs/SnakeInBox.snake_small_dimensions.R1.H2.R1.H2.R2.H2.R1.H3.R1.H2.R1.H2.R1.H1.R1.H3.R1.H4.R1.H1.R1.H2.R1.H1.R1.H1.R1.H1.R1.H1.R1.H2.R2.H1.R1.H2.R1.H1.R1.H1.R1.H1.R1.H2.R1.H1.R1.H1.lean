import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0x6f5c08802400a0030010005, 0x22208003881940a003000a0030010005, 0x36460eb05400d406002900c8030010005, 0xd4e83ac1c20d005882400a00290100030010005, 0x36460eb05400e006a0300148030010005, 0x679849c11805402600ae0290100050010005, 0x12704600b00290100064010005, 0x34012005, 0xc8044012005, 0x33d00a804c0044012005, 0x1d60c804c0044012005, 0xcdd02601240900148048012005, 0x248064012005, 0x94012005, 0x8801c40a004100c8044018005, 0x4401a005, 0x35920eb04802000fe04101c00c001a005, 0x13401a005, 0x6a744420eb070834001a005, 0x4400e2050020804401c005, 0x19b808c015c07002000f8064022005, 0x26005, 0xcdc02a013006801c00d40600290100058028005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x4600f20490208080032005, 0x12805401a007003001680a4032005, 0x9402a00d003501800a4032005, 0xcdc046013005802080a4040005, 0x1a80a404a005, 0xa401a00b00500268124052005, 0x10a05f02980eb04001f40e205002680f0060005, 0x3591a6d066032008a005, 0x66e023009e04c01e4092005, 0x4400600200088038018008, 0x1bd7d916b1c0c203c018008003e01900a0044018008, 0x6f5c4e005801800a404001900a0044018008, 0x8800bc05202000f8044018008, 0x4400a00300100044018008, 0x4600b002000c8058028008, 0x4600f202000c8058028008, 0x37ae26704f017804001f00d0064028008, 0x8c01840ae02000f8064028008, 0x8c01e40c20290100064028008, 0x36fa0f807901c80b00350100064028008, 0x8c01e40c20410100064028008, 0x3370270132046013c0980148080028008, 0x46006e035010007c032008, 0x1c806402e009, 0x41806a01d00b805800a, 0x1d600b, 0x4400a0030010004401c00c, 0x8240b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x1bd6dd488240b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0x6f5c0d803c01800b404800c, 0x8f02780bc02000f806802c00e, 0x47813c05e01f007c02c00e, 0x8f02780bc03e010007c03400e, 0x17807c02200f, 0x93c02e00f, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x288134092011, 0x308144092011, 0x388144092011, 0x30814409a011, 0x38814409a011, 0x3881840a2011, 0x40a07202d01580a8012, 0x8f02780bc03e010007c034016, 0x2b807c032017, 0x2c80e4032017, 0x2f807c036017, 0xcdd65dc130018, 0x66e0130018, 0x1c80d4052019, 0x2080e4052019, 0x12700e4052019, 0x2080e406a019, 0x2080e406e019, 0x3c8104072019, 0x2c815c092019, 0x308164092019, 0x3c81840b2019, 0xec03e01b, 0x16c03e01b, 0x7a01b, 0x14c0a503300d806a02d013408801b, 0xcdd65dc13c01e, 0x66e013c01e, 0x3f80fc05e01f, 0x3f810407e01f, 0x1ac9cbb03ac13009002800c0052020, 0xa0020008203e01e00e0060020, 0x1ac903f81c40c205e02c01580a0020, 0xb002000c205e02e01600a0020, 0x19b804c0240114021, 0xeb04f0260120021, 0xcf466e4150028, 0x6798150028, 0x3c80e406a029, 0x36a5b2307581c40d2029, 0x35959e707580e805c02c, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0xd370aa81740ae056010407a02e, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x162031, 0xcf383ac168034, 0xd3703ac168034, 0x4ca034, 0x33d19770540260072035, 0x1f407a035, 0x4ce036, 0x19e612702a0130039, 0x1f408203d, 0x15509380fa03d, 0xbf03f810007f03b01b80bc03e, 0x4e2040, 0x4081fc0c2041, 0x4081fc0e2041, 0x4081fc0fa041, 0x6082e4162041, 0x6082f4162041, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x3881840a2049, 0x1e00eb04801840a2049, 0x1b2307581c40d2049, 0xe603b01b80d0066832811804c, 0x7301d80d0066832818804c, 0x353a1cc075834018804c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x3881840a204d, 0x3e81c40da04d, 0x7081840b2051, 0xd646a6f2ec19006082a414009204381c40c2051, 0xd6481680ac054, 0x1aa055, 0x1b2059, 0x1f40ba05b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x1bab08003ac1c20d806802800f8060, 0x1b22d6387802000de068033413e060, 0x2000fd07c83ac1c20d806802d4140060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1b22d6387802000de06e0340140060, 0x8802000f807883ac1c20dc06a8340182060, 0xd916b1c3c010006f03601a0060, 0x522060, 0x4081f40e2061, 0xa401c2061, 0x36a1b2107303900cc064, 0x1dc0d2067, 0x3f81c40de067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0xd9183e01d6078, 0x6f583f8100075838418207c, 0x37561fc08003ac1c207c, 0x6eac1f807c, 0x55a07c, 0xdeb07f82000eb070830413e07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x7381dc0d00678328112087, 0x126087, 0x7381d60e1068033c13e087, 0x67832418e087, 0xd6487381d60e106a034019e087, 0x39c0eb06f034019e087, 0x7e039010007c83601aa0d006482e0152088, 0x7201b00d00648318188088, 0x1d608b, 0x8c41b80bc050026812808c, 0x22d06602b012008d, 0x13608d, 0x17a08d, 0x7381dc0d0067832818c08e, 0x6c01e00b105702b0150090, 0x43a0da05d0278136092, 0x8841e40e106f835019e092, 0x35418a095, 0x49e09e, 0x70837c19e09f, 0xf004001c20de06c034019a0a0, 0x3841820a1, 0x6082e41620a9, 0x7883041620a9, 0x1d60ad, 0x1d60af, 0x30417a0b5, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0xe203d41900c5, 0x6a83341920c5, 0x7083641aa0c9, 0x7083641ae0c9, 0x3645ac707083681b20c9, 0x7c83841b20c9, 0x1d60cb, 0x3841ba0cd, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x7c83841b20d5, 0x3841ba0d5, 0xd6483841ba0d6, 0x3841ba0db, 0x3f41c20dd, 0xd4e89641d60e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x408111, 0x418111, 0x422111, 0x42a111, 0x37ae111, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x37ae11f, 0x422129, 0x428129, 0x37ae129, 0x428141, 0x37ae141, 0x41a149, 0x40a14b, 0x41214d, 0x37ae161, 0x428171, 0x41217d, 0x40a17f, 0x4401b1, 0x4421c5, 0x4401c9, 0x44a1c9, 0x4421cd, 0x4521cd, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4401e1, 0x4481e1, 0x4501e1, 0x4401f1, 0x4581f1, 0x4401f9, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x4581ff, 0x15509c04c824e, 0xa444e0264, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x3ac1c20d006702c4120087, 0x22107583841b80d606a033c134092, 0x3ac1c20d00588264120087, 0x3ac1c20d006002c4120087, 0x4041d60e106802c4120087, 0x33cc11107582a006a03000c8030010005, 0x11083e41d60e106f833c1780b805a82a0124034, 0x11083e01d60e106f834019e0bc05c02d41500a004f0248120034, 0x34dc111075838415009803c01a00820300100030010005, 0x1ac80e703c41d60e106802c4120087, 0x6b235361e008003841b00d005001c40a2011, 0x6a701e00eb070837c1b20cf01a80c004001900a0044018008, 0x1ac80e703ac1c20d0058824010e035, 0x1b2307c03ac0b00410100064028008, 0x35380f007583841be0d906782781300510208080022005, 0x1ac80e703ac1c20d0058824010e051]
def ts : List Step := [⟨0xd6407381d60e106802c4120087,61,0xa700f601bc05400a6000401f8057013900c002c40878111017204ec07f00fb01fe00a00a5807c025201d00a401450020002400c004100bc013c096012d01e204c009900eb01d803e007800b0027003d805900ef026604c409780f30178005800000710130038c06000cd00cc02f409e013e⟩, ⟨0x1ac9cdc84001d60e106e03541a00c805402800a20350180044010005,26,0x8e809d022e039404500b30104010c0220069000202100980005003e03c4033812d01e404d407a813b026e04d000c8010⟩, ⟨0x6b2439c10007583841a00cf054028013008701a80c0040011,42,0x1480560096024801b809901ca02cc0118044010803c4034000300bc013c0a680be019001000140024001403b806f80f2026a03d405e80e701c2030004980bf01fe041009d8137026800640080000⟩, ⟨0xd64e9bc2000eb07083701aa0d00500180098048,11,0x45808d808a013a036806d808c010804c009a80f5⟩, ⟨0x35939b812c09382000eb07083701b00d0066832014006002a013006a02000f8064022005,32,0x11a03e403e00d700a6031c06c80150110022404901160226048c01b811b0132027407680df01f003c000c8010014601dc0188104027604dc09a0009⟩, ⟨0xd6487382000eb070834019e0a004c021c0e205101a80c0040011,42,0x1700e50128054004600ea010602f806400400048002402f004f025a03c40a780450090011c07780ee01be02c8079813501ea033405e80e701c2030007a0093017e03fc09d8137026800640080000⟩, ⟨0x1ce07583841a00b1048021c06a011,27,0x32005f0040001600d40140151015a03480a7001001dc037c000007101a004fc0a00066017a04f009f00ff027604dc09a014c⟩, ⟨0x364797707883ac1c20d0058824010e035,29,0x11e01c8004c0550005003a0030033807501a403b407700bc002c0000038813f0280042009d8137009c04f809700f2026003c4096812c⟩, ⟨0x35939e707582780fe07d03881780a8035018009004001f00c805001c00c,17,0x3a00da01ac02f8059007800ec0258092006e01d809a80f5020a04ec09b8134⟩, ⟨0x6b273ce1ce08003ac1c20d8068033c140087038814406a030010007c032009,33,0xda0114023008b808e024a026405a81540080032005f0084001a003800400ee01be04d407a80bd0130024c05f80ba026e04d007180c00032000009800f1⟩, ⟨0x3593a6f08003ac1b80d806a83401700a905002200ae02000f8064028008,18,0x6080840242045402b00b3023800a4015009d009600b009a80f5020804ec09b8134⟩, ⟨0x3757b7dd3784001e00eb07083601aa0d005c02a414009004401f00a20350100064028008,14,0x60802e0108048408a8090010c049004c80b501de02c809a80f5⟩, ⟨0x1ac9cf387382000f007583841b00d006782e01520a0048021c0a2035018008003e019,36,0x18200b80420090010c0274090011b0228004c01b8157012405580aa80ef016404d407a80bb01be03b807380e1018003d004980bf027604dc00c8000026003c40568134⟩, ⟨0x36fba6f07583841b20d501a8080032005,11,0x34042002e01b6039404a00ef016404d407a8019⟩, ⟨0x39c0eb07083401620a9048021c0a2035,27,0x560068807101a004fc0a0005d02a60564078812d025801380210152018604b807900f4026802fc0a60066017a04f009f0000⟩, ⟨0x1b23cdc83ac15007101a80c0032005,9,0x1d00d4019c079013a01ee042009d8137⟩, ⟨0x35939e70e704001d60e1068033c14009004381c406a030010007c032009,50,0x6280c401b4033006101150194049c09301240244036005a80b6016e055002000c8017c0210006800e0010034c06b00f801e004d407a80bc017a02ec06f80ee0130038807380e1012602e809b80e3018000640ac80f101e804d005f8000⟩, ⟨0xd64e9bc2000eb07083601aa0d005c02a414008803f81f00e205e02b0140040019,15,0x30404200b300ae0160090811500c6049004c80b5026a03d409b8134⟩, ⟨0xe703ac1c20d0058824010e035,61,0xc1010802cc0900114010e02a40098070006e0574049015602b80568068815b02b202b40a9813001e204b402e804e025801080a90019018604d407a812e01e404e807b800000e2034009f81400176037c077009800cc02f409f00e701c203d004980bf027602e809b81340298038c060013c⟩, ⟨0x8841d60e106f834019e0bc05c02d41500a004f0248120034,2,0xa18142⟩, ⟨0x35921ce08003c41d60e1068033c1820bc05c02a013009004380d0060018,41,0xe5013a028408d815f0088021005f00c800800090030807201e200280080067025a0104027804e01dc037c09a80f5025c03c805e00160000034003300bd017e039c07080c001fe04ec09b8134⟩, ⟨0x1ac9cf366e049c10007583841b00d00540280130054028810404001f00a0030010005,14,0x1c807a013202480480006003c01a007c00f0020804ec09b8134⟩, ⟨0x35939b808003ac1c20df06c034019e0c805e02e01500a004f026012008702a0144068014,28,0x13a046c022015f010801c80788161026a03d403300e701c201f0094807401f003c0066805e00200028020812c002c02f00790000⟩, ⟨0x35939b80e704001d60e1068033c1780b8054028013009004380d0060019,35,0x524072809402c402f80640040005000900050010008204b007700df01e402f000b00c000cc024c05f80ff027604dc09a007c025201d007c00f0019a02f400c0000⟩, ⟨0xe703c41d60e106802c4120087,51,0x44002007d0120027408d809402be04c000d0052001801c80788067025a058c0b000d2025c03c805e0016000001c4068014000cc04f807380e10174038c0600104027604dc09a014c0100020403e012900e8057807c00f0019a02f409e013f⟩, ⟨0x6b273701ce08003ac1c20d0067828013009004381c4068030,60,0x1f203e804d80e500ee02cc02a005501d40188041806e00e602f80a780a3019001140240047007c0100007802400120040030004100bc013c09600d301a8035807700df01e602f000b000000cc02fc07380e101fe042809d807e00f804a403a00f801e0033405e80ba026e04d007180c0⟩, ⟨0xd64e9bc2000eb07083701aa0d005001c40a2011,4,0x29e01140240047⟩, ⟨0xd64e9bc39c10007583841a00cf050026010e07102080c0040011,19,0x2f8064000b008000a000a0166002003b806f8000017e039c07080c001fe04ec09b8134⟩, ⟨0x1a6f0e7050023c0eb068033c13c087040010407c030010007c032009,17,0x620064016c01e003d0080032005f0084001a03b806f813501ea000004c00c0⟩, ⟨0xd91e9bc4c81ce08003ac1c20d8068033c16a0a004381c40a202000f8068032008,36,0x1f2026c07d00b30146006c0428084017c0320020003d005603b806f813501ea02600820105027603a809800180000018003e012901f003c006680bd017404dc07180c0⟩, ⟨0xd64e6e44c81ce08003ac1c20d8068033c1700b5050021c0e2051018008003e019,37,0x6702ac0144049006200b4016c0b480f20176037c07700e701c2024c05f8018000005a003000f1025a01f805d00e3018001f009480f801e003340850105027604dc09a00bd⟩, ⟨0x36460eb07083641aa0410100064028008,3,0x5240728094⟩, ⟨0xd64e9bc2000eb07083701aa0d005c02a414009e04401fc0e205e028010406002000f8064010005,29,0x14f00c80048026008700720188025009500e001e802d015d0124055807c00f0019a024c082810a021c04ec09b807e00c005ac00c0134⟩, ⟨0x7381d60e106802c4120087,60,0x224057c064816c02d405ac0b4006000300174027004202ce01c8078812d02ca01f805681640102020003e012900e805780850105017404ec09b80e7017e04d00a60066019a038c0708098017602f406000d301a8030c07700df01f003c009700f201780000038813c027c034009f8140⟩, ⟨0x19e611087802000eb070834019e0a8050026010e06801a80c0040011,29,0xe601960270051009001280068081803f020e005c0120028003a01400a0800301de04c409780f3017800600080009009e04b40000068⟩, ⟨0x6b235361e008003841bc0d806802800a2011,4,0x1160118067809e⟩, ⟨0x35900f107583841a00b104f024010e051,76,0x140025804b80380066009c00e013701fa041805a013b020204000810104000e02500b7815f010001f0094807800bc0334056003401f003c0058013801ec02c80778131025e03cc091801800200024027806800e80354039816e0154039007680ee023e046806900410258005800000bc00ca04b406180f1023a046408c016d0280034009f013c00e204c0099013f⟩, ⟨0xd3707f83f810007583841820a804f82600d005802080c0040005,18,0x360062003801fc03c8109020c02e005a01030204041000f0051009e04b403400f1⟩, ⟨0x1ac807883ac1c20d0058824010e051,57,0xa0026e03a407c80a5027604ac095002600f805c404a016f019c05c007c00f0026204bc0798123025000600080009009e01a003a016e0154039007680ee023e046806900410258005800000bc00ca04b406180f1026004c808e8119023005b40a000d0027e04f809e0071⟩, ⟨0x69b82220eb07083401620a804f024010e068,40,0x13c00bc0af81440100025003e00070060033400c00100012013c034007401aa01cc0b700410258005800000bc00ca04b406180f1023a046408c016d0280034009f013c00e204fc08080fc⟩, ⟨0x34dc26408883ac1c20a804c01a00c20300100030010005,12,0xf80510095002d014a0060027812d00d003c408080fc⟩, ⟨0xd6403c41d60e106802c4120087,56,0x106037401000e80128022c05000a2013405d00670173026e042c09d80fc01fe00a00b9007402dc02a803400e401a403b40770131025e03cc038813c01a004fc0a00118023e046808e811902da019406180100012010409600160178013c09680f1026004c809f0000⟩, ⟨0x1ac811087802000f007583841b00d0067828013c09202880c004001900a0044018008,29,0x2500f4027005a813b01cc02c406580ab015a05bc0a300ef015802c807c00f0026c04cc098812f01e6048c066805e025a03c40980132⟩, ⟨0xd916b234da0e106e83640a2011,9,0x430106022c06e80e001d004c40978132⟩, ⟨0x6b203200f007583841b20c1054824010e06102880d4040019,27,0x37801700830156021804880ef015802c809b0133026204bc07980d000300024020812c025a03c40980132002c02f00000094⟩, ⟨0xd6403c01d60e106e83640a2011,7,0x11c056808b02ee038009780f3⟩, ⟨0x6b203c019008003c01d60e106c834019e0c1054824010e05101a80c0040019,17,0x9f02f0051c0680018002000240bc8041025804b407881300264005800000bc⟩, ⟨0x35902210f006402000f007583841a00cf06082a413c098048021c0a2030,41,0x13d018c037006d80880106022c0430046013e052803e012900e805e80bc8176019a03b406f80f801e004bc07980d0022c0194061801800200024020812c002c02f0027812d01e204c00990000⟩, ⟨0x1ac8110878032010007803ac1c20d00678304152098048021c0a2030,29,0x13d018c037006d80880106022c0430046013e05e40b780ce02f603b406f812f01e6034008b0041025804b407881300264005800000bc⟩, ⟨0xd9108843c010007583841b00d00678280124060,8,0x1cc032c04e00a201de04c409780f3⟩, ⟨0x1b22d640884428209102878023010007583841b00d0067828013c08703e81c40a00300100064018008,31,0x24c0658049019e01680458036004200b004b00a402fa03bc059012f01e602f000b001800000434088005e025a03c4098013200f4033407c00f0⟩, ⟨0xd916b2041214a07583841ba0d903e81c407802000f8050018005,15,0x170047802200b4022c06e803601c003a004b80ac026204bc079810d⟩, ⟨0xdd56a7044211807583841be0d90678278130087,20,0x4602bc04180e501ba032c07100ef016404e007b0131025e03cc05e0000025a03c40980137⟩, ⟨0x1baad64088442820910287802c011808003ac1c20d0067828013c09804381f40e20500180080018008,25,0x4d006c019004b00a4013e06000bf8029012805f803d005e019a03e00780018009e04b40788130026400000860137⟩]
def os : List (Nat × Nat) := [(332,0xd6407381d60e106802c4120087), (333,0x1ac9cdc84001d60e106e03541a00c805402800a20350180044010005), (334,0x6b2439c10007583841a00cf054028013008701a80c0040011), (335,0xd64e9bc2000eb07083701aa0d00500180098048), (336,0x35939b812c09382000eb07083701b00d0066832014006002a013006a02000f8064022005), (337,0xd6487382000eb070834019e0a004c021c0e205101a80c0040011), (338,0x1ce07583841a00b1048021c06a011), (339,0x364797707883ac1c20d0058824010e035), (340,0x35939e707582780fe07d03881780a8035018009004001f00c805001c00c), (341,0x6b273ce1ce08003ac1c20d8068033c140087038814406a030010007c032009), (342,0x3593a6f08003ac1b80d806a83401700a905002200ae02000f8064028008), (343,0x3757b7dd3784001e00eb07083601aa0d005c02a414009004401f00a20350100064028008), (344,0x1ac9cf387382000f007583841b00d006782e01520a0048021c0a2035018008003e019), (345,0x36fba6f07583841b20d501a8080032005), (346,0x39c0eb07083401620a9048021c0a2035), (347,0x1b23cdc83ac15007101a80c0032005), (348,0x35939e70e704001d60e1068033c14009004381c406a030010007c032009), (349,0xd64e9bc2000eb07083601aa0d005c02a414008803f81f00e205e02b0140040019), (350,0xe703ac1c20d0058824010e035), (351,0x8841d60e106f834019e0bc05c02d41500a004f0248120034), (352,0x35921ce08003c41d60e1068033c1820bc05c02a013009004380d0060018), (353,0x1ac9cf366e049c10007583841b00d00540280130054028810404001f00a0030010005), (354,0x35939b808003ac1c20df06c034019e0c805e02e01500a004f026012008702a0144068014), (355,0x35939b80e704001d60e1068033c1780b8054028013009004380d0060019), (356,0xe703c41d60e106802c4120087), (357,0x6b273701ce08003ac1c20d0067828013009004381c4068030), (358,0xd64e9bc2000eb07083701aa0d005001c40a2011), (359,0xd64e9bc39c10007583841a00cf050026010e07102080c0040011), (360,0x1a6f0e7050023c0eb068033c13c087040010407c030010007c032009), (361,0xd91e9bc4c81ce08003ac1c20d8068033c16a0a004381c40a202000f8068032008), (362,0xd64e6e44c81ce08003ac1c20d8068033c1700b5050021c0e2051018008003e019), (363,0x36460eb07083641aa0410100064028008), (364,0xd64e9bc2000eb07083701aa0d005c02a414009e04401fc0e205e028010406002000f8064010005), (365,0x7381d60e106802c4120087), (366,0x19e611087802000eb070834019e0a8050026010e06801a80c0040011), (367,0x6b235361e008003841bc0d806802800a2011), (368,0x35900f107583841a00b104f024010e051), (369,0xd3707f83f810007583841820a804f82600d005802080c0040005), (370,0x1ac807883ac1c20d0058824010e051), (371,0x69b82220eb07083401620a804f024010e068), (372,0x34dc26408883ac1c20a804c01a00c20300100030010005), (373,0xd6403c41d60e106802c4120087), (374,0x1ac811087802000f007583841b00d0067828013c09202880c004001900a0044018008), (375,0xd916b234da0e106e83640a2011), (376,0x6b203200f007583841b20c1054824010e06102880d4040019), (377,0xd6403c01d60e106e83640a2011), (378,0x6b203c019008003c01d60e106c834019e0c1054824010e05101a80c0040019), (379,0x35902210f006402000f007583841a00cf06082a413c098048021c0a2030), (380,0x1ac8110878032010007803ac1c20d00678304152098048021c0a2030), (381,0xd9108843c010007583841b00d00678280124060), (382,0x1b22d640884428209102878023010007583841b00d0067828013c08703e81c40a00300100064018008), (383,0xd916b2041214a07583841ba0d903e81c407802000f8050018005), (384,0xdd56a7044211807583841be0d90678278130087), (385,0x1baad64088442820910287802c011808003ac1c20d0067828013c09804381f40e20500180080018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 332 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1500a5850027d13d893847e23c11d08d046022c10c878035a1a90d2868834019b0cc06543281880c2060830017d08c845420a0f9073836819c0cd06583281860c105b02d4140094048824011c08b04201e40ee07403981c80de06e02d816409c04a02480f8070028 else (if page<2 then 0x423a1010748303f49f74fa07963a11be0dde6d83689b40d3e67533998ccc566112fd177cb7c5a72d29410a024c8263125091246022790ec87240c205900c8003eb1f10f807ba3db1ec8f547a63d11df0ef06ee3741b80d686202ff17d0be45ec2f51798b545802bc else 0x64131f18dcc4b60f2f29792bb75d02e79736b905aaacf966ab345992c91644af9572ab6d5aaac9563aa9d53ca8254029e14eaa7353929b94daa6c5332989478a2c50da82d3e89e94dea68130c97b49ea4b924c923491246d232908464a2cd1648a8453a20d0b0857)) else (if page<4 then 0x89e44ea27313889b44a624f123884441a20b10488144062010fd87e43ee1f50ec87243321770b084a4232113073836c1ae0d305d826c0e206f035819bff1ff4fd37e43ef5ef8f457973bdddeae9e74aba2dcf0df26db36b9aded41697349da40d0f67fb2b1954c83 else (if page<5 then 0x9fd4fa67b139f9a34d0a68334099fccf667533999bccd6669333998cc9a6493229854c265f32ef9754ba65d12e79734b965b72da965cb225652b19584a6e53529894a4a4a50f28693d49424192068f447463591a48cfc64231d1638b0c5822a11498a3c51a28b144 else 0xa13509684941fa0f5056825411a07d036815405))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4935 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4935 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4935 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4935 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 60, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4935 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 316) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg316 : ∀ k : Fin 1, 4988 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5050 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (316+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 317) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4988+(i-4988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg317 : ∀ k : Fin 2, 5050 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 5104 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (317+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 319) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg319 : ∀ k : Fin 13, 5104 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5159 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (319+k.val)-5104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 332) : 5104 ≤ seedRef (i) ∧ seedRef (i) < 5159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5104) := by
  have h := origin4Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5104 ≤ i) (hi : i < 5159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5104) := by
  simpa only [show 5104+(i-5104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5159, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs317 : i < 317
  · by_cases hs316 : i < 316
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs319 : i < 319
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<5159
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5159 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5159) hj
    change Sat f (wantedMask (i-5159))
    rw [q]
    exact outGood f good _ hj
