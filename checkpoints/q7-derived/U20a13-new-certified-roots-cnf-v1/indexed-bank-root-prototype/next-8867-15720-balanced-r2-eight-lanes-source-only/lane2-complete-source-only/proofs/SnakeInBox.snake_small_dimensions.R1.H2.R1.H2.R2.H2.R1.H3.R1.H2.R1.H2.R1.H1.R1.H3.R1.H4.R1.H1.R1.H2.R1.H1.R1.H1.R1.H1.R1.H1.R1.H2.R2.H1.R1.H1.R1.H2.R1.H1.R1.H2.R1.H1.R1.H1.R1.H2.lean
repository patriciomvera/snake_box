import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x34012005, 0x148044012005, 0x33d00a804c0044012005, 0x54012005, 0x148064012005, 0x2480a4012005, 0x67a01500920480124012005, 0x82409204401a80a4018005, 0x4401a005, 0x9401a005, 0x13401a005, 0x26005, 0x6a734db9b808c03e41c20d901c0080028005, 0x6402a005, 0xcdc04600ae0410148080032005, 0x4600b00410148080032005, 0x12805401a007003001680a4032005, 0x9402a00d003501800a4032005, 0x1680a404a005, 0x1a80a404a005, 0x3280a404a005, 0x9402a00d003801800a404c005, 0x26812408a005, 0x32812408a005, 0x3591a6d066032008a005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xdd5e9bc2000eb07083641a00a004c82000fa07903a01a00c0005, 0x21c04e017007801e006, 0x22c05601b007802e006, 0x4400600200088038018008, 0x6f5c4e005801800a404001900a0044018008, 0x4400a00300100044018008, 0x46007002000c8058028008, 0x4600f202000c8058028008, 0xcdc04601300380100058028008, 0x6c8b58e11802d015009202000f8064028008, 0x8c01e40b00290100064028008, 0x8c01e40c20290100064028008, 0x8c01e40c20410100064028008, 0x3370270132046013c0980148080028008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xa4019c0a004f0248110052008, 0x5200d00580280124088008, 0xa401e40ce058028013c092008, 0x112009, 0x40a06a01d00b805800a, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x4200d, 0x11a00d, 0x28813c02200f, 0x93c02e00f, 0xbc04e00f, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x8403e011, 0x104042011, 0x184042011, 0x288134092011, 0x28813c092011, 0x308144092011, 0x28813c09a011, 0x30814409e011, 0x13201b00d0066012, 0x42015, 0x1640ae017, 0xcdd65dc130018, 0x66e0130018, 0x8403e019, 0x104042019, 0x2080e4052019, 0x3c80e4052019, 0x3c81640aa019, 0x3c81640ae019, 0x3645ac703c81680b2019, 0x8140f403e01e00ec06401a, 0x8240f403e01e00ec06401a, 0xec03e01b, 0x16c03e01b, 0xfc07601b, 0x16c07601b, 0x13601b, 0xcf02f814009f04d025811c01e, 0x49e01e, 0x2080fc07601f, 0x93813e01f, 0xa0020008203e01e00e0060020, 0xb002000c205e02e01600a0020, 0x1b23cf383ac18009e04c82400f2020, 0x337409804802280c2021, 0x19b804f0240114021, 0xeb04f0260120021, 0x142021, 0x14a025, 0x3380bc052027, 0x3380dc052027, 0x1dc0ce027, 0x14e027, 0xcf466e4150028, 0x6798150028, 0x1c80dc06a029, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xd370aa81740ae056010407a02e, 0x162031, 0xda02f01700b50590290128034, 0xda03d01780b805a8290128034, 0xd3709c03f810007c83ac1c2034, 0x4ca034, 0x3c80e406e035, 0x6eac3f80eb07081e40ea035, 0x99016a035, 0xdb03d817c0b805b829812c036, 0x34dc0c105f82b013e036, 0xcf383ac16c036, 0xd3703ac16c036, 0x4ce036, 0x3f81e40ee037, 0x36460f803e81d80e406a03401900b0038, 0x5e010007903b01d00d0038, 0x172039, 0xd37690417403a, 0xbe03f010007d03d01d00b803c, 0x1f408203d, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40c2041, 0x4081f40c2041, 0x4081f40f2041, 0x4081fc0fa041, 0x6082e4162041, 0x6082fc162041, 0x9c0182041, 0x18a045, 0x5600f006002c81580a8048, 0xd4e69b4190048, 0xd6569bc190048, 0x28813c09a049, 0x30814409e049, 0x3645ac703081680b2049, 0x3595a9b067033009c04c, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0xd656a7419804c, 0x3e81b40ca04d, 0xa4419a04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3f81840be04f, 0x7081840b2051, 0xd6481680ac054, 0x1740b2055, 0x1b22d6383740c0057, 0x7081840ba059, 0x1b2059, 0x1ec0ba05b, 0x1f40ba05b, 0x3f81f40f605b, 0x1f40c205d, 0x1ba05d, 0x37560f807883ac1c20d006082640f8060, 0x1bab07883ac1c20d806802800f8060, 0x1bd612c04001d60d806802800f8060, 0x10007903841a00c905c028013e099049022010e060, 0x6b242000dc06c03401700a004c825010e060, 0x33210007903841b00d0050027c124060, 0x45a10007903841b00d0050027c124060, 0x2000fd07c83ac1c20d806802d4140060, 0xf004001c20dc06c0340140060, 0x1b22d6387802000de06e0340140060, 0x522060, 0x4081f40f2061, 0xa401c2061, 0x20503901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1d2069, 0x1d606b, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0xd9183e01d6078, 0x6b241f0078, 0x1f2079, 0xdeb6ea41f807c, 0xdeb07f82000f907582f816e07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x648264112087, 0x10e832418c0b7053026411c087, 0x126087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x6601f20d805a8280132087, 0x6b832418e087, 0x7201b00d00648318188088, 0x7041b00b8050026412808a, 0x1d608b, 0x8841b80bc050026812808c, 0x22106602b012008d, 0x31c0ce057027812008f, 0x6c01800b105702b0150090, 0x6c01e00b105702b0150090, 0x11484001e20eb0680324180090, 0x8841e40e106f835013e092, 0x43a0f206d03581a8092, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x6601b00b705a8280132096, 0x384142099, 0x5c82dc16a099, 0x6082e416a099, 0x7c82e416a099, 0x708364192099, 0x7083641aa099, 0x7c83841b2099, 0x49e09e, 0x38414209f, 0x6082fc16e09f, 0x7f830417e09f, 0xf004001c20de06e03601a00a0, 0x3841820a1, 0xd203ac1500a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x8083c41d20b1, 0x9c42020b1, 0xd903ac16c0b3, 0x6082e416e0b5, 0x7c83041720b5, 0x30417a0b5, 0x1d60bb, 0x93c1be0bf, 0x4e20c0, 0x8083e41c20c1, 0x74832418e0c5, 0x6a83341920c5, 0x1c407203501980c5, 0x7c83c41d20c9, 0x1d60cb, 0x3841ba0cd, 0x3841ba0d5, 0x7c83dc1d20d9, 0x3841ba0db, 0x3f41c20dd, 0x8083f41f20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x42210f, 0x408111, 0x410111, 0x418111, 0x422111, 0x432111, 0x37ae111, 0x40a117, 0x420117, 0x41a119, 0x420119, 0x37ae119, 0x41a129, 0x37ae129, 0x40a133, 0x37ae141, 0x41a149, 0x37ae149, 0x41214d, 0x41a159, 0x430161, 0x41a179, 0x41217d, 0x44818f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x44819f, 0x4421a5, 0x4401b1, 0x4521b1, 0x4581b1, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x4421cd, 0x4481cd, 0x45a1cd, 0x4481e1, 0x45a1e1, 0x4601e1, 0x4401e9, 0x4521e9, 0x4421f5, 0x4421fd, 0x4481fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x52224f, 0xa444e0264, 0x1560aa84e0264, 0xa444e2265, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0x6f5f5922aa03e815807803b010007c02800c, 0x6c8f5920eb070836413208003e81e40d0038, 0x679c1f00f107583841a00c105c026412807c, 0x1fd08003e01e20eb07083401700a80500264128087, 0x1a6f12704001d60e106802e016a0a004c824810207d03c81a0022005, 0x6b243901c407203841ba0d80680324110087, 0x679c1f00f1075838418209e04c82400d0011, 0x3593a9dcbb07301d60e106801840a204f, 0xd6481f40ba056, 0x8841d60d4068033419004c, 0x37561fc08003ac1c207c, 0xcdd02601240900148048012005, 0x1bab07583841b00d006082800f8060, 0x6a744420eb06a034019004c, 0x1bab07c83ac1c20d806802800f8060, 0x353a22107583701a000d, 0x15509380fa03d, 0x3e80fc07c03d41c80c5, 0x35939b8075827813009002780c0052020, 0x19b804c0240114021, 0x6601c20c904c8258128087, 0x353a1cc075834018804c, 0x6a741d60e104801400520200088030010005, 0x359222508003ac1c20d00648304132087, 0x1b2307582a008a03801800a4048008, 0x6a772ee10007583841a00b1048021c0800290100030010005, 0x1b23cf389c03f810007583840f0034, 0x6c8f2ee0eb07083401800b1054024010e0410148080010005, 0x36460eb05400e006a0300148030010005, 0x6eaf2ee22408003c41d60e106802f8150080033810407003001600a4040008, 0xd4e83ac1c20d005882400a00290100030010005, 0xab03f810007e83ac1c20c1, 0xd6483e010007d03b01a0070035, 0x3e01e00eb07482c4150090, 0x3e01d60ce05402601200680180098040005]
def ts : List Step := [⟨0x4001d60e106c034019c0c005882a01300900438100040011,28,0x16a03b00bd016f02fc02880af0157028605700358158027004d8044808801b803d007a810e02c2044c0678073000c04440060000⟩, ⟨0xd656a7419c0300100044018008,9,0x390046008408f016602c40580051015e⟩, ⟨0xda86b234dc10007583841b00d006082f01700a804c01a00c005102781000700300138080022005,37,0x6700f8021c05e802b0280006003b8148005a005405b81240242041408d809d0042011401c80f4021604300af815d02b60448045000602220030078006b0022012c0ac0110⟩, ⟨0x6eab645a6e08003e01d60e106c03401820bc05c02a0130068030013c0800300138080022005,54,0x19003600cc016c05e81510156006003b8052002800b400a802802480484058811b0234046408f0023031a013c0b200c10186042c08600c00066045808780c202c60450062010e02be05740ad811201e602280030111001803c00358011009605600880160⟩, ⟨0x44009e0300100044018008,3,0xe40118021⟩, ⟨0xd9104001f00eb07083601a00ce06082f01700a804c01a00800300138080022005,28,0x520638060812102cc046c08f018f0142058008700c402c604500ad811200d600440258158022005700c6000c000c04440b08113⟩, ⟨0x2000f807583841b00d006702e016a0b105402601200870340100040011,33,0x151007401dc01080260308048c08f004f02cc03180b101900022012c0358158022005700c600fb031600300030111022c043c0b08113031401cc000008a⟩, ⟨0x32ee10007c03ac1c20d005882a013009004381a0080020,21,0x125005a05980278162001a031c0b0018102bc0570088000800d40560025015702b204440000073⟩, ⟨0x2220eb05401a00cc03801800a4010005,8,0x5a006009200bc0236046406000c4⟩, ⟨0x8003e01d60e106c034019c0b505882a013009004381a0080020,41,0x2030000600b300be02c40580050818f0326019c03f00f9010606440c5810b0218056c0890165022a0628035801100960560088015c031800300030111007a064800780cf00e605840898000⟩, ⟨0x4001f00eb070834019c0b505882a013009004381a0080020,37,0x11c031e0488050802802c003040b10166004402a40ca0011009601ac0ac011002b806300060006007a0648045010e022203100b1811402c2044c0ad8112019e003c0000073⟩, ⟨0x36440f8075833815006802080c004e02000c8044010005,58,0x550053006c017002b003200a40080023807200280054012801300240304033806602480484093011f02cc064c08d811a023204780c780a102c003d007a80fc018000cc08b010f0184058c08a00c4021c05740ad81120002003c0ac004e00d604400ae018c001805840898011⟩, ⟨0x1f00eb070834019c0a804c01a00820300138080022005,53,0xab006a05d002c00f0010803f80ad00a502a201c803880500152028401d003b0028009400980120054063c01081250246047803b8166030803180b1019600220138025806b02b004400ae018c0018001807a00f501f8044408b010f02c2044c0ad8112⟩, ⟨0xf807583a41c20d006702d41620a804c024010e020,57,0x5700e000d402f00660156023404300be014a02c000c000d00a201400548014005a004c0150127024a048c078016603060588063816002bc057008800080022013803501580094055c01f0197032a062807b018901b0042c0860161022605640888165022a000003980bf⟩, ⟨0x55426408083e41c20b1,4,0x22e055008500f7⟩, ⟨0x6c8b4dc111075838415009803c01a00820300100030010005,54,0x138093015402980540054006c017002a8047004001c8019006700cc005001301930032004c009004e01e803d407e00c00066045808780c202c60450062010e02ba056c0890001001e004408f011a023e049808c812102560054092011b00d6012c0ac0110⟩, ⟨0x36440f907583841a00ce05a82c41500980340080022005,46,0x7e8087017005000a38109029e053805d811701f403ec078007602a605440aa0089011406680cc8077002a049008d818f0142058008b010f02ba056c08900c800d6012c0ac011002b806300060006022201cc0b08113⟩, ⟨0x6c8f593a9c07c83ac1c20d005402600d005102701040600200078030010005,50,0x8c0120003e00800b4017601e0021003380fe02b402f80a8807200e2006001d003b014800500168026002000640098012009c03d007a80fc021604300890116021e059408a80010022048c03b8015024a05980b1006b00960560088015c⟩, ⟨0xf907583841a00ce05a82c41500980340080022005,39,0x2d805200a9022e03c00110154011202280ce019900ee028400a818f00460084092811e02cc05880cd8011009601ac0ac011002b8063000600060222045808781610226056c0890073⟩, ⟨0x32ee0f907583841a00b505882a0120087034008003200c,61,0xcc011c016c02f005500ae01fc038003500ce019808b8170010c02f805b01760172006002480f0014802a400a002d004800640c18013009c06180c0810b021805840898165022a03cc00880080246049c0cc8077002a04940b3016202c005780ae011002b001a80ab8111000001cc08b010f⟩, ⟨0x7583a41c20d006702d41620a804c024010e020,44,0x30405380450145009c0268082802d013c00340070038033c066403b8015024a05980b1016002bc0570088000800d405600250157007c0674064019801b004340820116021e058408981590222000003980bf⟩, ⟨0x679c1d60e9070834016a0a804f821c0c00300148084022008,45,0x10700f602d409d813f0278021c07f80ed01a6031803e806900da01b0041802c0308005c03b815101f6016c044008a007e010007a010e022c043c0b08113019e000005f8064006e04940b3016202c005780ae0110⟩, ⟨0x3ac1d20e1068033816a0b10540260120087,34,0xa8807700b6022800a804c009a012801f01a0024a05980b1016002bc05700b9811000d405600bd806100c6067c06c0116021e056408880cf001e000003980bf⟩, ⟨0x7c83ac1d20d806482d41620a80500264120087,7,0x4dc06e81330206035007a00f5⟩, ⟨0x33ce10007883ac1c20d00648300132094048021c0f2020,9,0x17c0266034406f006002c005780ae0110⟩, ⟨0xcf384001f00f107583841a00c906082c413e09904a022010e04f0208080028011,31,0x16801e005900ba00d001a8152008c02b405d8086016405a80478090021c033c03980e40018000008f016602c4058009a017f02bc057008800d1⟩, ⟨0x19e707583a41c20d006702d41620a8048021c040011,50,0xc4008000f001dc065807d02a603b807680ba0176021c0b5008a016404f807301a402dc05fc07d81a301ec031c0c481a201d002540b1000a000e00c40b0018c014405780ae0110021c04440b08113019e01cc05f80e401c406840060000⟩, ⟨0xdeb6b204b01e00a605202000eb07083601a00c805001800a004f02480a4010005,23,0x2f4017009f0038007404e80a7020a02b805880b7021604300af815d02b604480b101640186059808700c4⟩, ⟨0x6f585221fe0da06c82f816008003f01f20eb06082e016a0b105202500c20500278124082020,29,0x9800be02b005180850194031407c008c010c01d403a007a02aa0240048815d02b6044807d816202cc02b406480c202c60450062010e⟩, ⟨0x35902580ff07f03c01cc0da06c81f20eb07083601a00ce06403041700b505882901400940148080022005,36,0x138006800e0092001601d804501a7030e055805d81a6025804a0097012a023a046c08d011e0086063c050810d0208056c0ae009403180014006007302c2044c08900ff⟩, ⟨0xf907583a41c20d006702d41620a8048021c040011,49,0x105013202cc02100440046063c08f016602c405800d400ff01b803c40a3013702a0050c09d0139026a053004a0132026604c009881a201ce035007500f401ea056c08900f301c803880d0818c000a01ac0d2800c000001cc0b08113⟩, ⟨0x34dc11108003ac1b00d005a82c41500a004c824010e0790340104052008,34,0x58808d01160208062807501f6037009b813a026604c407280e301a401f800b806500ce01a00168193003201bc07a00f5000001cc07980e2023c04b4092011b⟩, ⟨0x8743901c407583841ba0d80680324110087,10,0x6b00d50204038008281060210042c08700cf⟩, ⟨0xd3704441f00eb07483841b00d005a82c4150099048021c052008,47,0x5c03b802d02a2059c07e80ef035603340790146029405080a08087026404cc098013101ae034007300fb011202280d500d80216043008b010f000001cc05f80e401c403d80c48124023603040b3011e021c03100b18114⟩, ⟨0xd4e03e01d60e9070834016a0b1054026412008702780a4040011,33,0x1b017a00bc0180043012803a005481ac02c80304061812802cc046c08f018f0216043008700c402c604500af815d02b6044803980bf00180014000015c⟩, ⟨0x6b274dc10007c03c41d60e907083601a00b5054026410e05101c00c0052008,37,0xb3014805b4066808101e405c80a50142028205ac099813101ca038c069007e00ce01a005f0018005a0064085810c018003100b28115000002fc07200e2024a05980b10160⟩, ⟨0x3593a6e08003e01e20eb07483841b00d005a82a013208702880c0052008,15,0x2ec05a015201d603400b38083035c043808b010f019e039007100c7⟩, ⟨0x7583a41c20d006702d41620a8048021c040011,34,0xb880990084052404a00f201d203a00d78023023c05980b10160014206b407b0189035205700c6000500d60694006010b02180584089815b0224000003981a1⟩, ⟨0x6a7444210007583841b00d006402e0132094043814409e049,7,0x4180ba80b3012c025c072015e⟩, ⟨0x69bc1f20eb07483841a00b505882a0132090043813c052020,27,0x4180ba8177001c06180d880ff01b8002809b8095026604c40d100e701a803a807a00f50222058408980cf00000390071015c⟩, ⟨0x33ce10007c03c41d60e9070834019c0b5054026412008701800a4040009,72,0x19c03e006d80e101be05e408081000136028006d00d900b201a401a801902f0059c0c3815202ac02b405d80ef016605b40a1014b028204e40998130026205a80680146028804bc0a680e601f605fc0d180e8012a00240038004006203d007a810b021c04340820116021e058408980cf000002fc07200e2024a05980b10160018e05780ae0110⟩, ⟨0x197708003e01e20eb07083401620a804c82501200870340104040008,33,0x13201a006140b480be011a006000b016a005a023c048006f0306042c0860165022a000003980e400d40444092816602c40580063815e02b804400ac0157⟩, ⟨0x3ac1d20e1068033816a0b1054024010e020,49,0x8701da04f4075807d02ee059c0370105005a0278006800e01cc03ec0c08088036806cc07b00c7031206c8092816602c40580051015e02b80440035015802ae00f80d800f401b0044408b010f02c2044c0000073017e039007101a1⟩, ⟨0x1d60c8054024010e009,14,0x1e800502ae01ac0ac0110012a002808881610226033c0078000⟩, ⟨0x66e033210007583841b00d0050024010e021,10,0x2080b4007a01880ab80d8021c033c0078000⟩, ⟨0x3e41d60e9070834019c0b505882a0120087,46,0xbe801a012400b805f0003025205980b10160036202880af009502b804400350158036e06d807f80dc026e050c09981310344039c06a00ea01e803d4085810c022205840898165022a000007200e2034200dc02401b5⟩, ⟨0x2000f807883ac1c20d005a82a013209004381a0050021,37,0x1b701a0007803c807702d805ac0a880af01cc058802d80880114031c0b0003f008001040af003d02b8055c088006a00d603d00888116021e058408980cf001e000007200e2⟩]
def os : List (Nat × Nat) := [(395,0x4001d60e106c034019c0c005882a01300900438100040011), (396,0xd656a7419c0300100044018008), (397,0xda86b234dc10007583841b00d006082f01700a804c01a00c005102781000700300138080022005), (398,0x6eab645a6e08003e01d60e106c03401820bc05c02a0130068030013c0800300138080022005), (399,0x44009e0300100044018008), (400,0xd9104001f00eb07083601a00ce06082f01700a804c01a00800300138080022005), (401,0x2000f807583841b00d006702e016a0b105402601200870340100040011), (402,0x32ee10007c03ac1c20d005882a013009004381a0080020), (403,0x2220eb05401a00cc03801800a4010005), (404,0x8003e01d60e106c034019c0b505882a013009004381a0080020), (405,0x4001f00eb070834019c0b505882a013009004381a0080020), (406,0x36440f8075833815006802080c004e02000c8044010005), (407,0x1f00eb070834019c0a804c01a00820300138080022005), (408,0xf807583a41c20d006702d41620a804c024010e020), (409,0x55426408083e41c20b1), (410,0x6c8b4dc111075838415009803c01a00820300100030010005), (411,0x36440f907583841a00ce05a82c41500980340080022005), (412,0x6c8f593a9c07c83ac1c20d005402600d005102701040600200078030010005), (413,0xf907583841a00ce05a82c41500980340080022005), (414,0x32ee0f907583841a00b505882a0120087034008003200c), (415,0x7583a41c20d006702d41620a804c024010e020), (416,0x679c1d60e9070834016a0a804f821c0c00300148084022008), (417,0x3ac1d20e1068033816a0b10540260120087), (418,0x7c83ac1d20d806482d41620a80500264120087), (419,0x33ce10007883ac1c20d00648300132094048021c0f2020), (420,0xcf384001f00f107583841a00c906082c413e09904a022010e04f0208080028011), (421,0x19e707583a41c20d006702d41620a8048021c040011), (422,0xdeb6b204b01e00a605202000eb07083601a00c805001800a004f02480a4010005), (423,0x6f585221fe0da06c82f816008003f01f20eb06082e016a0b105202500c20500278124082020), (424,0x35902580ff07f03c01cc0da06c81f20eb07083601a00ce06403041700b505882901400940148080022005), (425,0xf907583a41c20d006702d41620a8048021c040011), (426,0x34dc11108003ac1b00d005a82c41500a004c824010e0790340104052008), (427,0x8743901c407583841ba0d80680324110087), (428,0xd3704441f00eb07483841b00d005a82c4150099048021c052008), (429,0xd4e03e01d60e9070834016a0b1054026412008702780a4040011), (430,0x6b274dc10007c03c41d60e907083601a00b5054026410e05101c00c0052008), (431,0x3593a6e08003e01e20eb07483841b00d005a82a013208702880c0052008), (432,0x7583a41c20d006702d41620a8048021c040011), (433,0x6a7444210007583841b00d006402e0132094043814409e049), (434,0x69bc1f20eb07483841a00b505882a0132090043813c052020), (435,0x33ce10007c03c41d60e9070834019c0b5054026412008701800a4040009), (436,0x197708003e01e20eb07083401620a804c82501200870340104040008), (437,0x3ac1d20e1068033816a0b1054024010e020), (438,0x1d60c8054024010e009), (439,0x66e033210007583841b00d0050024010e021), (440,0x3e41d60e9070834019c0b505882a0120087), (441,0x2000f807883ac1c20d005a82a013209004381a0050021)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 395 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x15c0ac453a29914589f44f0255122886442e20d10487d03c81a50d006643281900c406102fe17d0bc05d82e81720b4058c2bc115088840c1fc0f807983c41a80ce066832c1680b305802bc1500a304f01ec0f007703a01a80ce06303101840be05d01d80e0058029 else (if page<2 then 0x3779ba0dce6e43701b44d7c68e3461a2ccf267632997c4b805b72c3960cb0057d2b595a4a4e5262899438a024d3266132898c4a524891808ae42b2058ff07c23d61ea8f4079a3bf1df0ee076c3b41d18e887363951c90e406c432016f8b545a22ce1668b3057a2bc else 0x53b290d484a3b51ca88d436a0e503a8093f49f94f6278d3ba9d94eba6e93549984c9a6493109794b5253d27e91a48523fd1fc8f646da30d1848be45ea2b511285f429a14109a84c421a0a100c7fe3fe1facfd07de3ee9f58f9e7cc3e49de4ee074839f1c90e38704)) else (if page<5 then (if page<4 then 0x7af3d71ea0f337793bbdddaee276dbb5dd78ea57333985c58e1670737f9bf4df46f83719b7edbb6d736b5b58da66b8357da98d30695b3c59d6cea6623265910c7d633b0b17fabed5f0af797babd75ea2edd754b5f5af2d45662af35772bb15c6ad55662b2d592a93 else 0x8f4479a3cb1e48e9473638f1c48e1c70635f1aa8d2c6923471a28c945de2d51418994476229110880c36e1a90d085d42de16d0b185742b61590aa854c2a214f0a484c42520f307783b41ce0e507183741b60d705d82ac10e05b02280d4001fa2fc17da3de9ee2f6a) else (if page<6 then 0xa48d1e68e5471a22d0f2851423a10cffe7fb3f59f34e4a5ff2fc97ccba25c92e3970cb825912c595ecade5672b2958cac25572aa9544a9a54b2a49514a7a52f295949ca124fd27b93d49ca4d525c92dc96a4b125791fc8a644f225912488a40d204901c7e63d71e9 else 0x52f69734b7a5b52b69554a4a51d28a93d49c))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 39, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 359) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg359 : ∀ k : Fin 8, 4792 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 4852 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (359+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 367) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg367 : ∀ k : Fin 3, 4852 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 4916 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (367+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 370) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg370 : ∀ k : Fin 1, 4976 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 5030 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (370+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 371) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg371 : ∀ k : Fin 4, 5081 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 5141 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (371+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 375) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5141 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5081) := by
  have h := origin6Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5141) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5081) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg375 : ∀ k : Fin 5, 5141 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 5190 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (375+k.val)-5141) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 380) : 5141 ≤ seedRef (i) ∧ seedRef (i) < 5190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5141) := by
  have h := origin7Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5141 ≤ i) (hi : i < 5190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-5141) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5141+(i-5141)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-5141) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg380 : ∀ k : Fin 2, 5190 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 5241 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (380+k.val)-5190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 382) : 5190 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5190) := by
  have h := origin8Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5190 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5190+(i-5190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg382 : ∀ k : Fin 13, 5241 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 5310 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (382+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 395) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5241) := by
  have h := origin9Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5241) := by
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5310, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs371 : i < 371
  · by_cases hs367 : i < 367
    · by_cases hs359 : i < 359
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
    · by_cases hs370 : i < 370
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs380 : i < 380
    · by_cases hs375 : i < 375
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
    · by_cases hs382 : i < 382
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10]
  by_cases h : i<5310
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5310 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5310) hj
    change Sat f (wantedMask (i-5310))
    rw [q]
    exact outGood f good _ hj
