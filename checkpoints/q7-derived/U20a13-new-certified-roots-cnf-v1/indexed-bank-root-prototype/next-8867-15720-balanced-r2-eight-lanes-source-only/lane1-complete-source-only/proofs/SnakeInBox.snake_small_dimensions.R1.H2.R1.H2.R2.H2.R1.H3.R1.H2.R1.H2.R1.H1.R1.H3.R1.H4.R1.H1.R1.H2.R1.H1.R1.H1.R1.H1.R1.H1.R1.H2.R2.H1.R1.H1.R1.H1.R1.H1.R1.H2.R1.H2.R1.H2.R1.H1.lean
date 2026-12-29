import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0x148044012005, 0x54012005, 0x94012005, 0x114012005, 0x4401a005, 0x4400e2061018004401c005, 0x4400e2050020804401c005, 0x26005, 0xd402a005, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x490090044014009, 0x32ec0920480228092009, 0x112009, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb8aa80b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0x17807c02200f, 0x27807c02200f, 0x2f807c03600f, 0x11e00f, 0xcbb0240114010, 0x3880c4052011, 0x3880c405a011, 0x3880c405e011, 0x33cc1c0080030416a0a00388100062011, 0x388104062011, 0x388144062011, 0x388144092011, 0x38814409a011, 0x38814409e011, 0x3881840a2011, 0xcbb6524124012, 0x32ec013, 0x12e017, 0x66e013c01e, 0x2080fc06e01f, 0x3f810407e01f, 0xa0020008203e01e00e0060020, 0xb001f40f206102f01600a0020, 0x6f5c0e806c0340194088024, 0x14a025, 0xe806c02dc1600a904c822010e028, 0xd403a01700a90530290110028, 0x22905c02d01600ac0548298110028, 0xd403a01700b00548298110028, 0x13286a01d00b00548298110028, 0x194811086a01e40d806482e016e0b00548290132028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0x3c8104072029, 0x1a1405702b005c02c, 0x3e81c40da02d, 0xd370aa81740ae056010407a02e, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608104072031, 0x162031, 0xd3703ac168034, 0x4ca034, 0x3c80e406e035, 0x3c8104072035, 0x1f407a035, 0x3c81d40aa035, 0x3e81e40ea035, 0xd3703ac16c036, 0x4ce036, 0x3c8104072037, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0xd37690417403a, 0xaa82f810107f838410007d03c81b00b803c, 0x1f408203d, 0x2000c105e02d41600a004c8258110040, 0x1b230758300126040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x2000ff07d03d81dc0c105b82d4140040, 0xe004001820be05e02e0140040, 0xd3703ac180040, 0x4e2040, 0x808304162041, 0x6082fc172041, 0x808304172041, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x3595a9b067033009c04c, 0xe603b01b80cd065031011804c, 0xe603b01b80d0066832811804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xd656a7419c04e, 0x1a2051, 0xd6481680ac054, 0x3c81840b2055, 0x1f40ba055, 0x1aa055, 0x3c81840b2057, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x1b2059, 0x1b605b, 0x1f40c205d, 0x3e81d40da05d, 0x1be05f, 0x1bab08003ac1c20d806802800f8060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0360140060, 0x522060, 0x8083841a2061, 0x8083841b2061, 0x8083841be061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81c40de067, 0x1dc0de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x6dfb53a0e1068833c0fa06d, 0xd9183c01d6070, 0x1e2071, 0x1ee077, 0xd9183e01d6078, 0xfe04001fa0fa076037017807c, 0x6eac1f807c, 0x55a07c, 0xff04001fe0fa07b03b817c07e, 0x7f82000ff07b03ac1bc07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x9941fe07f, 0x6520114086, 0x548264112087, 0x648264112087, 0x31c112087, 0x7381dc0d00678328112087, 0x6601b00b80500264128087, 0x5b826412e087, 0x6b826412e087, 0x270132026412e087, 0x29c12e087, 0x31c12e087, 0x3300d805b82a4132087, 0x1c806c03541a00cf0668324132087, 0x31c14e087, 0x67832418e087, 0x39c0eb06f034019e087, 0xcc03041520a004c8258128088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x2ac15506601b00a9050026412c088, 0x6601b00b8050026412c088, 0x3300c105a826412c088, 0x6601b00b50548280132088, 0x6601ba0d806082a4132088, 0x7201b00d00648318188088, 0x1d608b, 0x12a08d, 0x13608d, 0x7381dc0d0067832818c08e, 0x7381dc0de067832818c08e, 0x21d07f83781a00cf06302e8158092, 0x6c93592093, 0x2d4132095, 0x354132095, 0x136095, 0x304142099, 0x384142099, 0x6082e4152099, 0x6082e416e099, 0x2701270304172099, 0x708364192099, 0xf004001c20de06c034019a099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x8741f40de06e036c19409a, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0xe004001820be05e02e01600a0, 0x1a407202d01580a5, 0x7a01f00e907303901900a8, 0x7883041620a9, 0x1d60ad, 0x1d60af, 0x7c01e20eb07083401820b0, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x30417a0b5, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x1d60bb, 0x3f41820bd, 0x4e20c0, 0x8083c41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c407203501900c5, 0x1c407203501980c5, 0x7a01f00f007483981c80c8, 0x70834419a0c9, 0x70834419e0c9, 0x7883841a20c9, 0x1d60cb, 0x3841ba0cd, 0x70837c1a20cf, 0x7883841a20cf, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x70837c1b20d1, 0xd6483681ac0d4, 0x3841ba0d5, 0x3841ba0db, 0x3f41c20dd, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x37ae11f, 0x37ae129, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x44a1a5, 0x44a1a9, 0x4521a9, 0x43a1bf, 0x4381c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x44a1c9, 0x4601c9, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x44a1e9, 0x4521e9, 0x4521f1, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x3591a9d, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x34d80eb, 0x4400a00410148080022005, 0x6eac3f8100075838418207c, 0x375629103f81f40e803b, 0xb0047813c08003081780b005001f008003e016, 0x7381dc0d0067832812e087, 0xdd587f01f40ec070836c18207c, 0x1ac907803ac1c20df06d83201820a9, 0x9c42020b1, 0xd9184041d60e106082000f207103401700b0035, 0x6c8c2020eb07083041000790340170070035, 0x24e0e004001820b50580280132040, 0x7041b00b8050026412808a, 0xbc02000fe07903a01a006e035, 0x6b242000dc06c03401700a004c825010e060, 0x1b2307c03ac13c021, 0x1b23cf383ac18009e04c82400f2020, 0x1b23075830013c09904801e4082020, 0x1a6f08803c41d60e1068807c022005, 0x8003fc1d60e106c034019e0c9050024810e060, 0x67984e024e0cc04a01b00b5050026410e07103400d4022005, 0x1b23d37e79849c0eb060026412409004081e404001f, 0xd6485801c008003c814004001f, 0x1ac907581e40d005a0280124010005, 0xdeb81f40b6035010007c02800c, 0x6eac3f80eb07081e40ea035, 0x1ac90f004001fe0e106c0340140060, 0xd9183e01d60d00600278132090, 0x1b2307f03e01d60d80600278132090, 0x6eac3f80ff075838416a07c, 0x1ac90fe07802000ff07e83ac1c20dc06c02d414007d, 0xbe03f010007d03a01c409a03c, 0x1acad3784401c20d1066807c022005]
def ts : List Step := [⟨0xd9183e01d60d80600278132090,59,0x520073004e029201900330042028e05180a18111023203f007d813e01e803e401f80ca023e034007780ec0124008c01200b60106021409e012801dc01880a5014000d004fc060812501ec05140000051003004800558026024204e80790129024e0498076812400ac04ec09c8088⟩, ⟨0x6c8c1f00eb0600278132090,37,0x141001a017403880ba017c052c0418085027805000340145027e0494000012400a2015809d8018004c0480090813a01560498076812801dc022007900f60252049c0608139⟩, ⟨0x6b272ec0eb04801e40e206802d0124022005,6,0xa0801f001a02ac05880ed⟩, ⟨0x12704001d60de0678304160099047022010e040,15,0x2bc085809c0206014009a80ea01b402d406580ca023e015c07780ec⟩, ⟨0x1babd64ea774dd9e612703ac1c20d9060826410007903881a00a002000f8044010005,56,0x8c018c09b8064008801e8047808a01e001f006980d2029c0048004804d007e04880988093023e019c01b80330068015c00a80170034006400d801d007a002800580c6018e033807780ec024c03c807c0129000a024801181200242002005880ed0156021805f00ba⟩, ⟨0xd9189c04b024e08083ac1c20d906082000f2071,24,0x8c018c09b8064008801e8047808a01e001f009980d301a403e00948127010604a00770070007e047c07780ec⟩, ⟨0x6c8c1d608003f81f40f207102c011006a024,14,0x15807f00fc0208037804401ce03a007c0129024e020c09400ee⟩, ⟨0x1fd07583781b80db06a033419004c,13,0x5f01a802b40850106017e046c08d011801ce03a407600da⟩, ⟨0x1b23d3707f02000eb070830416a0a004001e40e2058022010006a024,18,0x2a0045010e0100047806f009205440a1812c01d403b007c0129024e020c09400ee⟩, ⟨0x6c8f4dc25807c03ac1c20de06c830417009e04c822010e0800388110080024,32,0x122023406000cc01300154053810401f8047808b8102023a046808c015302a0032c065003f023e015c06380ce01d003bc0760088018202d403800bd⟩, ⟨0xfe83ac1bc0dc06d833c1700a004c8238110087,12,0x138028c05a00af01f802fc085811a023003a807600da⟩, ⟨0x6c8f4dc0eb04001f40f207103781b40b002e010007c02800c,23,0x48039804d00de0488040803700fc00e003f80c6018e033807380e801de03b007c0129024e020c09400ee⟩, ⟨0x1b23d64ea774dd9e607c03ac1c20d906082781320800388140022005,51,0x4c00ab015500ce005000a8017007400ec003801d02a804c405b8033006800100018002000200380a780e901d8049807900f70252049c0608139016a00140130092004604800908008016203b40558086010604a0077008800e002e807280be⟩, ⟨0x3647ac9cf303e01d60e106c827813209004001c4022005,38,0x3080d40212041408600a101be01880338020004201a00ab805c00ba053403880ba017c02f007380e901b404a8093014c0124008c0900121001002c407680ab010604a00770088⟩, ⟨0x1d60e106f03701b00d0067828010e060,4,0x216043c0508076⟩, ⟨0x93839e0e106e03601a00c104c825010e060,10,0x2b805a017201dc04b811201f8043808680b5⟩, ⟨0x24e0808304172099,3,0x15c02d00b9⟩, ⟨0xdd5eb2455829013809383f80eb07082000fe07d03c81a00a804c010007c018005,17,0x350068012c031806e008c01a409b81420286002401f811f01de03b007c0129⟩, ⟨0x3647ac9d4ee9bb3cc0f807583841b00c806082781320800388144022005,69,0x2d0066011401b0047005200a0027813200ae057004500f001a401dc06b0111022a046407e00fd01f6029004b012f02b402cc03600e3011e037806f80e002b2036c031007a00ce008000f0022004201a007380e801d4036809300f50252049c0608139016a00140130092004604800908008016203b40558086010604a00770088⟩, ⟨0x1ac907583a01b80d8068033c1820a904c825011c0880438180082028,14,0x18009f00b002b809c00ea01b4042c07d010101fa025c05a80b7⟩, ⟨0x1babd64ea741f00f007583841b00d506783201820a904c82381100870368180082028,18,0x69012c011402100af00d6022a046407e80fb012e039005980e701d003b805a80b7⟩, ⟨0x6eaf53a0eb07083601a20cf06082800da060,10,0x89811c00f204b007300d20114037004200ee⟩, ⟨0x1ac9070837c1a80cf,3,0x38c06f00df⟩, ⟨0x1babd64ea773cc0f807583841b00c8060826410007103401800a0041010007c022005,33,0xfc015204340ac80a102c205800af8067001c005400b80330074002c003812b003a049807900f7025202d40028092004604800908008016203b40558086⟩, ⟨0x1babd656a741c20dd04001d00e2035,8,0x840524045006201cc036c07c8129⟩, ⟨0x1babd64ea744e024e0fe07303880eb07083601a00c8060826410e08003c81c40d0060010007c018005,31,0x350036006102b801880a48042011e022807800d301a404e007380e901b403e409480b500f402e405900ca02c6050c01f811f01de03b009300ed⟩, ⟨0x33cc1be08803ac1d00e106c030413c09904381c40a0040010004401c00c,25,0xc001a600b40198052001c007000c803d0014004006380ce019604d805900ca023e03bc07600b900ae030405a80ab⟩, ⟨0x3647ac9d4ee7981f00eb07083601900c104f02641000710300140022005,62,0x188033013e025400c803d015e00e806e016000ce005400b816502c8035808a8101021604080848105023203f407d00fb027c032801f811f00ae058807380e801d4036807780ec024c03c807a00f70252049c0608139016a00140130092004604800908008016203b40558086010604a00770088⟩, ⟨0x7382020eb070833c10e061,3,0x28403d807d⟩, ⟨0x1ac903c81840b4059,3,0x1a4036806a⟩, ⟨0x3647ac9d4ee7981f00eb07083601900c104f02640e20610280100022005,54,0xb002a02d000440390042028404b00b38067002a059406b01150216040808c80fd01f403ec09f0009019400fc08f805701ce03a007780ec024c03c807a00f60252049c0608139016a00140130092004604800908008016203b40558086010604a00770088⟩, ⟨0x1b23d64ea774dd9e607c03ac1c20d8064030413c09904001c4022005,63,0xb8061809b01ac02a00530114020003fc07e011a0112039806780d2011405580b40013007202dc001000e002800cc01d000b0076001c095801d02d205980ae80c6018e033807380e801d203bc07600f201ee04a40938139016a00140130092004604800908008016203b40558086010604a00770088⟩, ⟨0x3757ac9cf309381d60e106c030413209003c81c40d0049010007c022005,28,0x1a400700450136028402c800480ca007e02e408f8057003a002c0a6801f001a02ac07780ec01e404a405a8005016203b40900121⟩, ⟨0xd91eb273cc0f807583841b00c806082781320800388120022005,6,0xb5005c00ba04a809300ed⟩, ⟨0x1b2307582000fe07d03881a00a0030,12,0xfc01fc040003a0076039c074012801dc03dc0948127⟩, ⟨0xdd5e9b849c0fc07582000fe07903881a0062011,28,0x8c018c0a48137025a0108022004d007e048808f80370068015c00d00190036007406300c7019c03bc07600f801f204a4078008a⟩, ⟨0x1ac9d4e84001d60e106c032414009904381c40a2011,15,0x41c04f011102c201dc0ac80db00c4019c0100022004201a009300ed⟩, ⟨0xd91ea742000eb0708360192099049021c10007d03881a00a0030010007c02200c,22,0x8780bb0160038005000d800c4019c0330015011e00e8008016d018c033809300ed01e403dc0948127⟩, ⟨0x24e08003ac1b00c104c81c4062011,13,0x136026a02c806500b9023e015c00e803d015603bc07600b5⟩, ⟨0x6c8f593a9d12704001d60e106c032418209904382000e2068010007c02200c,22,0x8580ae0140036008c00670258005400b8170002005c40b780ea01b404980790129024e02d405880ed⟩, ⟨0x1ac9d4e83ac1c20d806482e014009904381c40a2011,16,0x1fc042004b809e016605840ac80db00c4019c0100022004201a009300ed⟩, ⟨0x1b23d64ea773cc0eb07083601920c104f02641000790388080022005,75,0x5440b4002c00b601e801900610180035c0318101020404240290062008c03f407d00fb026c052409b813e0164032c0a1004200880024065003f023e00cc01a00570032007401e816d02e6023c04500f002b6034c0690172018e033807580e901b403bc076012601e803e007c8129024e030405a8005004c024801181200242002005880ed0156020c09400ee⟩, ⟨0x3757a6e12703ac1c20d8060826410007903881a0062011,5,0x8f02dc034c0690171⟩, ⟨0x6c8f59229013809383f8101075838418208003e81e40d004c010007c018005,20,0x68018c01a8046026804dc0358043007e057008f80ef01d803e009480f001a4023c0698127⟩, ⟨0x2ac14809382800fe04001fc0fa07902080c004001f,10,0x788034008c00fc01b0047008200a4014004f⟩, ⟨0x6c8f5939e612704041d60e106c030413208003e81e40e2030010007c022005,36,0x1f804f808d00ca007e05d808f805702ee01e8010002202da023c07800d301a403bc07600f401ea04a409380b5000a024801181200242002005880ed0156020c09400ee⟩, ⟨0xd64e7984e024e09404001d60e106c03041320710340144022005,34,0x6f007800bc038c08880db01c8039407e0138027c02c8065003f0172047c07780ec024c048c09500b50124008c0900121001002c407680ab00d000840110020⟩, ⟨0xd91eb274dd9e612703ac1c20d8060826411008003f81f40f2071010007c022005,48,0x1bc01e002f00e30222036c07200e501f804e005400b2006600f801b0041009800a4014004f00ae05e40100022004201a00b68126024604a807a00f5025202d404900230240048400400b101da02ac0bc0175010604a00770127⟩, ⟨0x37ae0eb070834419208003e81c40d0030010007c02200c,14,0x2f0066002a00e800800d701b001a009300ed024604a807900f7⟩, ⟨0x37af9e60e606601d60d80680338182099044021c10007d03881a00a0030010007c022005,23,0x2b00300097015202dc02f003300cc0054000803a0020002c07480da024c03b4091812a01e403dc05a8005⟩, ⟨0xdebeb273cc24e08003fc1f00eb07083601920c104c82000fc07d03881a00c0030010007c022005,46,0x4600cc0132016405c00a4012e02b003000db00ae01780bc8020004205f007e011e022e0424088810f0220051009e80e801d203a807600da024c048c09500f4016a025004900230240048400400b101da02ac0bd8005⟩, ⟨0xd91eb273cc0f807583841b00c9060827813208003e81c4022005,45,0x122009a00dc00900380004005001d000b000c01c8011017d011e05e80bc00c6018e033807780ec01e403dc0948005004c025004900230240048400400b101da02ac0ba812402e804e4041812801dc03040440127⟩, ⟨0xd64e9bb3cc2ac10e86602c011e08803ac1b80d8060827813208804001e40e20610180080022005,38,0x97002700e805a002b80bf00e2026807180b3016801140650099004a025c04e80a8014a02dc01980010016008806d00ef01d802d400280260124008c0900121001002c407680ab⟩, ⟨0x1b23d64e7981f00eb070827813209004001c4022005,71,0x200048007e019a0328032809d015001780198034002a000401d0010001600ec06b80d800d001d403d017f01f8046808c008901cc033c069008a011605f80ba812402e802500b6016b02b0020c07380e801d203b00930123025404a0077008801e403cc07b00f70252049c0608139016a053000280260124008c0900121001002c407680ab⟩, ⟨0x2200f107583841a2030010007c022005,15,0x19c02e00150018004000580d901ba01a0007812a024c03b40040005⟩, ⟨0x37560f807883ac1c20d006082640f8060,17,0xc40174031407080750190039c07400e901d402d408a011a022c046c09600d1⟩, ⟨0x1ac9d37087433017808003ac1c20dc06c83441820bf054827813208704001e40d0038,22,0x4700480180011404c00a20168021c05f804a01c402f803800c7019c03a807600da016a040808f0093⟩, ⟨0x1b23d6483e01e20eb070834418209e04c821c10007c034007c022005,46,0x17809b015002940c1812b007803080298093016e0310064803d0302036409e0068018c039c07400e901d403bc076008801e403e00948139016a022c06780e60114046007e01140234045808d8104023a04b009380d1⟩, ⟨0x3981c80e206601d60dc06c03401920b8050026410e04c,12,0x1540354030009c016602b0053009701ce03a406d0094⟩]
def os : List (Nat × Nat) := [(331,0xd9183e01d60d80600278132090), (332,0x6c8c1f00eb0600278132090), (333,0x6b272ec0eb04801e40e206802d0124022005), (334,0x12704001d60de0678304160099047022010e040), (335,0x1babd64ea774dd9e612703ac1c20d9060826410007903881a00a002000f8044010005), (336,0xd9189c04b024e08083ac1c20d906082000f2071), (337,0x6c8c1d608003f81f40f207102c011006a024), (338,0x1fd07583781b80db06a033419004c), (339,0x1b23d3707f02000eb070830416a0a004001e40e2058022010006a024), (340,0x6c8f4dc25807c03ac1c20de06c830417009e04c822010e0800388110080024), (341,0xfe83ac1bc0dc06d833c1700a004c8238110087), (342,0x6c8f4dc0eb04001f40f207103781b40b002e010007c02800c), (343,0x1b23d64ea774dd9e607c03ac1c20d906082781320800388140022005), (344,0x3647ac9cf303e01d60e106c827813209004001c4022005), (345,0x1d60e106f03701b00d0067828010e060), (346,0x93839e0e106e03601a00c104c825010e060), (347,0x24e0808304172099), (348,0xdd5eb2455829013809383f80eb07082000fe07d03c81a00a804c010007c018005), (349,0x3647ac9d4ee9bb3cc0f807583841b00c806082781320800388144022005), (350,0x1ac907583a01b80d8068033c1820a904c825011c0880438180082028), (351,0x1babd64ea741f00f007583841b00d506783201820a904c82381100870368180082028), (352,0x6eaf53a0eb07083601a20cf06082800da060), (353,0x1ac9070837c1a80cf), (354,0x1babd64ea773cc0f807583841b00c8060826410007103401800a0041010007c022005), (355,0x1babd656a741c20dd04001d00e2035), (356,0x1babd64ea744e024e0fe07303880eb07083601a00c8060826410e08003c81c40d0060010007c018005), (357,0x33cc1be08803ac1d00e106c030413c09904381c40a0040010004401c00c), (358,0x3647ac9d4ee7981f00eb07083601900c104f02641000710300140022005), (359,0x7382020eb070833c10e061), (360,0x1ac903c81840b4059), (361,0x3647ac9d4ee7981f00eb07083601900c104f02640e20610280100022005), (362,0x1b23d64ea774dd9e607c03ac1c20d8064030413c09904001c4022005), (363,0x3757ac9cf309381d60e106c030413209003c81c40d0049010007c022005), (364,0xd91eb273cc0f807583841b00c806082781320800388120022005), (365,0x1b2307582000fe07d03881a00a0030), (366,0xdd5e9b849c0fc07582000fe07903881a0062011), (367,0x1ac9d4e84001d60e106c032414009904381c40a2011), (368,0xd91ea742000eb0708360192099049021c10007d03881a00a0030010007c02200c), (369,0x24e08003ac1b00c104c81c4062011), (370,0x6c8f593a9d12704001d60e106c032418209904382000e2068010007c02200c), (371,0x1ac9d4e83ac1c20d806482e014009904381c40a2011), (372,0x1b23d64ea773cc0eb07083601920c104f02641000790388080022005), (373,0x3757a6e12703ac1c20d8060826410007903881a0062011), (374,0x6c8f59229013809383f8101075838418208003e81e40d004c010007c018005), (375,0x2ac14809382800fe04001fc0fa07902080c004001f), (376,0x6c8f5939e612704041d60e106c030413208003e81e40e2030010007c022005), (377,0xd64e7984e024e09404001d60e106c03041320710340144022005), (378,0xd91eb274dd9e612703ac1c20d8060826411008003f81f40f2071010007c022005), (379,0x37ae0eb070834419208003e81c40d0030010007c02200c), (380,0x37af9e60e606601d60d80680338182099044021c10007d03881a00a0030010007c022005), (381,0xdebeb273cc24e08003fc1f00eb07083601920c104c82000fc07d03881a00c0030010007c022005), (382,0xd91eb273cc0f807583841b00c9060827813208003e81c4022005), (383,0xd64e9bb3cc2ac10e86602c011e08803ac1b80d8060827813208804001e40e20610180080022005), (384,0x1b23d64e7981f00eb070827813209004001c4022005), (385,0x2200f107583841a2030010007c022005), (386,0x37560f807883ac1c20d006082640f8060), (387,0x1ac9d37087433017808003ac1c20dc06c83441820bf054827813208704001e40d0038), (388,0x1b23d6483e01e20eb070834418209e04c821c10007c034007c022005), (389,0x3981c80e206601d60dc06c03401920b8050026410e04c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 331 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2f09768b5458c2c2160ca9c54728f939c9c04ce266932498a4c325e12e494c46a22310587cc3b91d88e7860829b14809fc4fc27b13b89cc4e427113809b84d825f12488cc4482230e707343961c20e0066c334162093848410407803481a00c405a02b814c0a2028 else (if page<2 then 0x4a9a50926e934498a47522290e486242d1cc8dd46122f516689c443a2110f487243621990aa84f4109ffcffa7fc3f51f9cfc87d63e91ee0f0077f3ae1cd8e6a7333871c18e006fe37d9be8dec6f035c1ab8d1267f333198ccc464831b98ccc5a60630017e4bd05e3 else 0x649b219908c8264031f98f0c75637b1b18d6c2a614b09d822bf95c92e456f0b775aa2c19604b0157e2be55f0af2578abc15c2adb56bab3d59cac65622b05580abf55caa5952aa92548a9d14c0a4e526a92d494a49512a88d4289e44f026f936a9a14b725992c8962)) else (if page<4 then 0x83141660af05682ac15205d020806bfd1f66f867b9bd7de98f4a7a33cade50f217903c7de3cf107843b91db2eb87573a85d3ee9974bba55d26e9174539e9cbce5a72c3959c66e2770cb861c2ce156fcb7b1b7cdba6d7b6a5b0cd7d6bbb589a5ad20679b331966caa else (if page<5 then 0xa90d476a31516a8ad43ea0d4ffa72537292146fa33d07a7ff3d89decde26c134e99dca2a2d71678b2457a2b11568aa454228f14588e443a21b10c885c42a21310887b43b61b70da86b43561a90d386942f61790bb85d42de16b0ad855427a13b09b84b42420df06e else 0x5562aaf555aaa554ea9f54caa454daa63523))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 42, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 298) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin5Pg298 : ∀ k : Fin 1, 4736 ≤ seedRef (298+k.val) ∧ seedRef (298+k.val) < 4799 ∧ seedMask (298+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (298+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 298 ≤ i) (hi : i < 299) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg298 ⟨i-298,by omega⟩
  rw [show 298+(i-298)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin7Pg299 : ∀ k : Fin 2, 4854 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 4957 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (299+k.val)-4854) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 301) : 4854 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4854) := by
  have h := origin7Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4854 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4854) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4854+(i-4854)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4854) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg301 : ∀ k : Fin 4, 4957 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 5088 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (301+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 305) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4957) := by
  have h := origin8Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg305 : ∀ k : Fin 2, 5088 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 5166 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (305+k.val)-5088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 307) : 5088 ≤ seedRef (i) ∧ seedRef (i) < 5166 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5088) := by
  have h := origin9Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5088 ≤ i) (hi : i < 5166) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5088+(i-5088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg307 : ∀ k : Fin 2, 5166 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5245 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (307+k.val)-5166) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 5166 ≤ seedRef (i) ∧ seedRef (i) < 5245 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5166) := by
  have h := origin10Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5166 ≤ i) (hi : i < 5245) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5166) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5166+(i-5166)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5166) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg309 : ∀ k : Fin 1, 5245 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5299 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (309+k.val)-5245) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 5245 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5245) := by
  have h := origin11Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5245 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (i-5245) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 5245+(i-5245)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt11 (i-5245) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg310 : ∀ k : Fin 2, 5299 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 5349 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (310+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 312) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5349 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-5299) := by
  have h := origin12Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5349) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt12 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg312 : ∀ k : Fin 6, 5349 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 5402 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (312+k.val)-5349) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 318) : 5349 ≤ seedRef (i) ∧ seedRef (i) < 5402 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-5349) := by
  have h := origin13Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 5349 ≤ i) (hi : i < 5402) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) (i-5349) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 5349+(i-5349)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt13 (i-5349) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg318 : ∀ k : Fin 13, 5402 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 5465 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (318+k.val)-5402) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 331) : 5402 ≤ seedRef (i) ∧ seedRef (i) < 5465 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (i)-5402) := by
  have h := origin14Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 5402 ≤ i) (hi : i < 5465) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh14) (i-5402) := by
  simpa only [show 5402+(i-5402)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt14 (i-5402) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5465, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs307 : i < 307
  · by_cases hs299 : i < 299
    · by_cases hs298 : i < 298
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs301 : i < 301
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs305 : i < 305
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
  · by_cases hs310 : i < 310
    · by_cases hs309 : i < 309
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
    · by_cases hs312 : i < 312
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs318 : i < 318
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State15]
  by_cases h : i<5465
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5465 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5465) hj
    change Sat f (wantedMask (i-5465))
    rw [q]
    exact outGood f good _ hj
