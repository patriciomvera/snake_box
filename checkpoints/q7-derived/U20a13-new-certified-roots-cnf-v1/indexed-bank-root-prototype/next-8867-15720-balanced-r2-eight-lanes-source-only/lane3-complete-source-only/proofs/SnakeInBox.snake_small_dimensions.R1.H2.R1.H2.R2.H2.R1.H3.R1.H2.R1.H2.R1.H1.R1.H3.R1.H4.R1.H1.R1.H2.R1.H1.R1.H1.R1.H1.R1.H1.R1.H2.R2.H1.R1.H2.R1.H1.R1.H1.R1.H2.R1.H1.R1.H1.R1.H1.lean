import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdeb819409203500a0030010005, 0x1b2307581a00b00500278124010005, 0x148064012005, 0x248064012005, 0x94012005, 0x2480a4012005, 0x19b80cc03e41b00b505000a4012005, 0x13401a005, 0x26005, 0x6402a005, 0xd402a005, 0x4600b00410148080032005, 0x9382300580148080032005, 0x1a80a404a005, 0x1a80b404a005, 0x37ae04d02480d4052005, 0x66e023009802c0104052005, 0x1bd703881700a004d01e00c005a005, 0x26812408a005, 0xa603300e206c02e0134092005, 0xa603300e206502e014009a005, 0x10e831814c096047022010e006, 0x46007002000c8058028008, 0x4600f202000c8058028008, 0x8c01e40b00290100064028008, 0x4600b00380100064028008, 0x9402a00d003801800a4048008, 0x5200e20670278124088008, 0x21503d807803600a, 0x40a06a01d00b805800a, 0x1d600b, 0x8100b803c010006802800c, 0x8300b803c010006802800c, 0x8400b803c010006802800c, 0x8540b803c010006802800c, 0x6f5c0b803c010006802800c, 0x8440d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0xab4298081028013408800c, 0x8240fe07d03d81580a8012, 0x2f011803c81c40d00570208080032014, 0x1f807c036017, 0x4f80fc03e017, 0x12e017, 0x33d019805a828013c09604400a003c018, 0x19ba04f026003c018, 0x33d0091044821c050018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x104042019, 0x184042019, 0x1330990042019, 0x2080e406a019, 0x308164092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x132019, 0x4f80fc03e01b, 0xfc07601b, 0x1ec0b601b, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x4120fc07582000fa05a026810407e01f, 0x3f810407e01f, 0xcf387f82000f9075810407e01f, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0x1b2207583401800800278134082020, 0xb002000c205e02e01600a0020, 0x184082021, 0x7082040c2021, 0xeb0600278130021, 0x1b2307c03ac13c021, 0x11284001f20e806c03401920b5054821c06a028, 0x1f80e406a02000f907083401920b5054821c06a028, 0x6798150028, 0x2080e406a029, 0x3881a40ce029, 0x960152029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0xdd583f0100074038818407802d, 0x3881b409a02d, 0x3e81b409a02d, 0x3e81c40da02d, 0x3f810407e02f, 0xa0030010004101f00f0070030, 0x1b2307582000fa079038814009e030, 0x5c0100071036019c0a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0xd6503001740b405702b0080034, 0xd3703ac168034, 0x4ca034, 0x2080e406e035, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x5a81d4072035, 0x17c04001f40f40790388134078035, 0xd6483f00fe07103601700ac035, 0xbe03f010007d03881940b8035, 0x1a6e0db03d81d60be05c029812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x5e010007903b01a00b0038, 0x40810407e039, 0xd37690417403a, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01c409a03c, 0x1b7dd9183d416a08003c01b00b803c, 0x15509c008203d, 0x4081fc08203f, 0x17e03f, 0x35959e70758300158040, 0xd3703ac180040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4081f40e2041, 0x4081f40f2041, 0x4081fc0fa041, 0x7f01e00eb07082040fe041, 0x37540f807803ac102041, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x38814409a049, 0x6a741d60e1068024409c04c, 0x1a9d08003ac1c20d806802440c004c, 0xd4e84001d60e106c02440c004c, 0x6a742000eb07082440f804c, 0x6a743980eb070834012204c, 0x35901cc075838412204c, 0xd646a6c19804c, 0x38814409e04d, 0x1840ba04d, 0x1f40ba04d, 0x3e81c40da04d, 0x99019a04d, 0xa4419a04d, 0xd4e87381fe0eb070824410e04e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881bc0ce04f, 0xd4e83ac1c209104381c40c2051, 0x36440eb04881c40c2051, 0x7082040c2051, 0x1ac906b03500ac054, 0x1aa055, 0x1ae057, 0x7082040c2059, 0x1a9d08003ac1b00d005002440fa05d, 0x1ba05d, 0x1be05f, 0x1bd608003ac1b00d005882440f8060, 0x1bab08003ac1c20d806802800f8060, 0x6eac1fa0eb07083701a00be050027c0fc060, 0xd9104001fe0f907583841a00be050027c0fc060, 0x1d60e106f03701b00d0067828010e060, 0x33210007903841b00d0050027c124060, 0x45a10007903841b00d0050027c124060, 0x19108003c81c20d8068027c124060, 0x2000fd07c83ac1c20d806802d4140060, 0x1ac90f004001c20d8068033c140060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06c0340140060, 0x1ac90f004001fe0e106c0340140060, 0x522060, 0x4081f40e2061, 0x4081fc0e2061, 0x70837c1ba061, 0xa401c2061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1b2307c03c80f0066, 0x36a5b2307581e40e2069, 0x1d2069, 0x1baa07c03c01d6069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x375610007583841b00d005002040f2071, 0x4081fc0fa071, 0x35921e008003841b00d005002040fa071, 0xdeb6dec1ee0f205b81f80f0072, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0xdeb09601d60e106f02f80fc07c, 0x1ba907f03f00fc07c, 0x364610007c83ac1d00d805e02e016a07c, 0x7f02000fd07c83ac16a07c, 0x37561fc08003ac1c207c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0xdd587f82000f907582f816e07e, 0xdeb07f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b817c07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6b243901c407203841ba0d80680324110087, 0x4c8244112087, 0x548244112087, 0x648244112087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0xe407103200e406c03501a00c90538280122087, 0x7381d60d00678324122087, 0x126087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x31c12e087, 0x7381dc0d0067832812e087, 0x6601f20d805a8280132087, 0x31c14e087, 0x6b832418e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x6601b00a004c8258128088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x33412208d, 0x1ba08d, 0x7381dc0d0067832818c08e, 0x3300d805a82a4132091, 0x384142091, 0x7882c4152091, 0x8c01e80dc06c0354188094, 0x2d4132095, 0x5c82d4152099, 0x49e09e, 0x7f83841be09f, 0xf004001c20de06e03601a00a0, 0x6c01e00c005882b81580a8, 0x7a01f00e907303901900a8, 0x7a01f00f007483981c80a8, 0x7c82e416a0a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x3f417a0b5, 0x7c83d41aa0b5, 0x7e83d41aa0b5, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x4e20c0, 0x1c407203301900c5, 0x7c83c41d20c9, 0x1d60cb, 0x3841ba0cd, 0x70837c1ae0cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0x3841ba0d5, 0xd6483841ba0d6, 0x3ec0fe07c03dc1cc0d6, 0x7f83841be0d7, 0x3841ba0db, 0x3f41c20dd, 0xd4e89641d60e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x41a119, 0x37ae119, 0x41a129, 0x37ae129, 0x410141, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x37ae149, 0x41214d, 0x37ae14d, 0x37ae161, 0x422171, 0x37ae171, 0x41a179, 0x41217d, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x44a1a9, 0x4581a9, 0x4481b1, 0x4521b1, 0x4581b1, 0x4621b1, 0x43a1b7, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4381cd, 0x4481cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x44a1e9, 0x4581e9, 0x4521f1, 0x4581f1, 0x43a1f7, 0x44a1f9, 0x4581f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x4581ff, 0x15509c04c824e, 0x52224f, 0x522259, 0x15509c04ce264, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0xd9183ac0fa0710370184092030, 0x3645ac7070837c1a80cf, 0xcf309382300a804c0160040005, 0x1d60e106802c4120087, 0x19b807083601a00cf04c824410e01e, 0x6b201d60e1048823811004c, 0xd4e89381e00eb07083601a00c004c824410e04c, 0x353a0f007583841a00c0058823810e04c, 0xf807803ac0d2029, 0x2020eb0708340162087, 0x359027007583841b00d0048821c098018, 0x1ac807883ac1c20d80680300162087, 0x337014006c03401800a004c824410e08002080f0070030, 0x353a0eb07083601a009904a024410e04c, 0x4e026408003ac1c20d80680264122087, 0x1ac908003ac1c20d806802d414009904382040c0041, 0xf107583841b00d006002c4132087, 0xa0030010004101e00d4060019, 0xd6484001e20eb07083601a00c00540260122087040010406a030, 0x1b2308003c41d60e1068030015009802000d4060005, 0x6b242000f107583841b00d0058826012208102080d4050005]
def ts : List Step := [⟨0x359210007883ac1c20d806802d41500a0040818008203801800a4048005,27,0x4900b680890010001c00e0110017a04540ad014102ac055405980ce01ba020c04200a7024004840bb0128026005f00bc0175⟩, ⟨0x26507883ac1c20d80680300162087,42,0x7f802f01b2011c0b2015f00f605fc06700dd001a034c025816700fe02040510080009e02e00c9000f00aa06440c78190021001a00b701250000019407c818601f40600097017c02f005d40c4018d⟩, ⟨0x6eac1fa0eb070834016209f048818008201f,7,0x2a0023007b0096010407c811c⟩, ⟨0x7883ac1c20d80680300162087,76,0x1de005c04f80e5005a00e001c810b01c2006400d010d0204033401a800400160424057003100cc01500b6819000f806500a6014b02aa054c0aa01150162056c0ac8163023802b405600e20258010007f00b802d205ac0b3016a03260634097017c02f005d40c400fa020c041c086011e023e048809001210256048c0bb012801ce0004000006501f206000c3010e⟩, ⟨0x6c8b59019908003ac1c20d80680300140092040018009a041,19,0x264026017e0082045c01f80b2016002ac091017202e004980b6812402e205cc0aa8141⟩, ⟨0x1b22d6403ac1c20d806803001620a904c821c100041,55,0x42808c80fb016e01c0077010f0086044c0bf011401e003b007b80e60302038c04c807b0098012c04b804e0170065808f011f024204440b90170024c039c07c80fc030e00ec0b6812402e205cc07e8143029605000a5015202b804fc07c0108031604380c30180⟩, ⟨0xd6403ac1c20d806803001620a904c821c100041,40,0x21a042408e007600f001b00358189012a025009f013501a605f0060812702f0065c0b0014001f0048003280f9032a01a0084018b030c01e40958123030e00ec087018002da04900b88173⟩, ⟨0x6b201d60e106c03401800b104c821c100041,45,0x88000e03d000e012f01d60614099010301e403b40c48158029805040078055028c01500808198020c041c08f011f024c000003280f9032a037c03400fc0210062c0c3018000f20438095812302da04900b88173⟩, ⟨0xdd506642000f007583841b00d005a8280102041,27,0x45808d01170236034005900b001a401f804100c2010c03280bc00c902f204a4065812202e405c00930155028202140b00140⟩, ⟨0x6642000f007583841b00d005a8280102041,20,0x22c046808b811b018202c8058008201000374069819a010a05540b00141028005c80b80126⟩, ⟨0x35900eb07083601a00c0058826410e041,23,0x12c021804100e400fc07500e901e4066c0cc816d024805c40b980f9032a037c07e0108031604380c30180⟩, ⟨0xd6486642000eb07083601a00c00490244100071030010406a030,34,0x2d006002e201a8046809500bc01b8050812c01ba046008e00a401fc02cc05880ab0168048807c8079021c04ac091813502f805540a080d302c005000bc0175⟩, ⟨0x6641d60e106c03401800b104c821c100041,44,0x1ae01c802d01710306016c03b006900d8033803d80d600920120025816702d8013805c019d01a605900b0013f0280039c03280680210062c0c3018000f2043809581230182065409a813e02f805e00ba819c⟩, ⟨0x1d60e106c03401800b104c821c100041,23,0x14402500e901d003c8076819e01f2037c07e0108031606180c00079021c04ac091813502f805e00ba819c⟩, ⟨0xeb07083601a00c0058826410e041,13,0x7e0318067c0608175033803e40ca8108031604380c30180⟩, ⟨0x34de1c80e203ac1c20dd06c034011008703881b00b804d,14,0x44801501bc044808f01760250000009c017c02f005d40b98171⟩, ⟨0x34de19908003ac1c20d8068024411008704001c409a030,31,0x2e80310016012e027005c00b10342025405180d302aa05340a58160028205080a0011e023e05ec095000001f204e009d817c02f005d40b98171⟩, ⟨0xd37e7983300f007583601a00c005a82c4140099048821c09a035,27,0x3d0081808902b00530008814601d6015008080f201da03e00830107023c047c0bb01280000037c07e017c02f005d40b98171⟩, ⟨0x7583841b00d006002c4132087,31,0x314069815502c006880a08140034603040bc0175031405cc0b8807c00fa068007e010800d0062c06f810602ec04a003280f9030006180870195⟩, ⟨0x1ac808003ac1c20d806802440c004c,9,0x156016005400890090012205c009300f9⟩, ⟨0x5041f80eb04001f40e204d02080fc07801b,8,0x8a00f800f0077004004d009e8131⟩, ⟨0x6eab645ac807583841b00d006002d41620870400180082035,58,0x1480a001b801b4015017e0228031c05f00aa015c04700d30099004802500260009034a0298064817902e405c0093000a01f206180058000009600cc0c000c2019404880658195025204d409a013d026204b409e0132031c01e4087012b024600c40b6812402e205cc0d20065⟩, ⟨0x37adbaad6405e02000f0075838412208804382000c204c02080fc070019,29,0x3a00e602f806300cc01b0036c03900dc0086011801f816401c405380c100900242048c06481790252032c091016d024805c40b9807b⟩, ⟨0xdeb6d43645ac80b805301d60e10680300100071030814009a04101f80c0040005,29,0x114019e037002d005c012a018805c8099002c025c049804c023c047c06481790252032c091017402e405c0093017102e601ec0b400b8⟩, ⟨0x3755b22d6403ac1c20d8068030016a0b10438200082035,43,0x4040a480e002a206a004801a9013a069c09d013c026e04cc0990131026a00d80c70106020e0000032818600f204380958123009600cc018816d024805c40b981a4030005e806100ca0244032c0ca8129⟩, ⟨0x1baad916b201d60e106c03401800b5058821c100041,55,0x64003012d018e009800f80210046008800480ae012a02500220042007800b00d2812c01aa010007f00b802d605980b500680354030806501220180032c01001790252019407c8186032a01e4087012b0246002c000004b006600c40b6812402e205cc0d20180⟩, ⟨0x37560eb07083401800b10488200082019,18,0xca004001fc059805c006802d804b00c70032026a05f00328079021c04ac0918033⟩, ⟨0x35900eb07083601a00c0058821c100041,42,0x7f80da02ca037002300ac026a010007f00b8031c05980b50067021006ac0bc01ac00f6012c019803102da04900b88173024203240bc812901960488073806501f206000c301a400f204380958123⟩, ⟨0x1ac908003ac1c20d8068030016a0a004001c40c004d02080d4060020,16,0x15c01d8067006c0090012403c810e0256048c09a813e02f8029c0bc0175⟩, ⟨0x7583841b00d006002d41620870400180082035,56,0x124018404d00ce01cc014c0a60152011205540a98015016203d407b00f100ae0380080815e0290051405680ac01c401400d70106020e04880bb012801ce0000032813802f804740518095011805c4092016d006206b00d200c1032a029c0c3017802ea06b407c8180⟩, ⟨0x3ac1c20d8068030016a0b104382000c0041,15,0x650096004001fc05ac0b30068035e04ac0918180021c05e00ba81ad⟩, ⟨0x679c1f20f007583841a00c005a82c410e04c02080fc050018,17,0x47005c05040b200e201c8053c0a70184011e03e40c30171024800c00c00125⟩, ⟨0x1d60e106c03401800b5058821c100041,61,0x16402be035c069805f012a0160031003d0174009400b0013012e024c00481b100e20338006005500d201ac03d80680092012c0b5009c009c02e00d8011e023e05d8094017b02540000032818600f2043809581230182065409a8138027605f00b8812402da00c40d6017802ea06b40c001a4⟩, ⟨0xeb07083601a00c0058821c100041,17,0x1940258010007f00b802d605980b50108036405e00ba81ad0256048c0c0010e⟩, ⟨0xdd56c8b4dc10007803ac1c20d806802d4162091040818009a04101f80f006a005,32,0x4e004002e005902de01d40220042007e02a405300d0010402b8061008601940418083810c019205e409480cb0244019407c816d024801ec03d0009⟩, ⟨0x6eaf645a6e08003c01d60e106c0340140081030013408203f01e00c0032005,41,0x2700ba001802c801802de00ac0210075007e00f40548025019002fc04a0083010404b805380dd02f80418083810c02440300065817702e805c80b8012602da0490005803300f601d003d0009⟩, ⟨0x3645a6e13804001e00eb07083601a00b505882441020600268104032005,14,0xb5812c00d002b80da0086036a019407c80790256048c0258033⟩, ⟨0xd6409c02000f007583841b00d005a82c41220810300104032005,9,0x82014e03040bc01b6034a03e40b88173⟩, ⟨0x1ac813803c01d60e106c034016a0b104c021c102041,45,0x8800a600140ae814c028805fc00d801202c204b8069817c019401a006400bf02d4059c03f80a2010001f805c01b702440300065817702e805c80b80126030c002c0000074009600cc018816d024805c40b98180⟩, ⟨0x4e026407803ac1c20d00588244102041,22,0x5f80ca0104065009600d5008003f805c016b02cc05a809100c0019604ac091817702e805c80b80126⟩, ⟨0x7583841b00d006002c410e041,16,0x14e01f804100c102f005d40dc0108037206cc07c8180030c04380ca81a4⟩, ⟨0x69bc2000eb07083601a009104381c40c0051,14,0xa9015301cc02bc04d0089012402280bb012801f205cc0460171⟩, ⟨0x1a6f08003ac1c20d806802d412208704001c40c0030,30,0x34006f012c02b800b00bb017402f003100630376025405180a70118047808f812202f604a800000f9027004ec09f017c02f005d40b98171⟩, ⟨0x1d60e106c03401800b5058821c10007d,51,0x14802b00bd01120404032017d019c052404d806102a2053c045808f012a018805d006f01ac028c0830107023c047c0bb012802f604a807c813b027c05f00bc009c02d801a00b500b8037803040ba817302e2065403e81ba030c0600032810e⟩, ⟨0xeb07083601a00c005a82c410e080,54,0x298089019c00dc01d004d014a015c080010102ae051c0ae814c0288058c0b101610238024c06980d4011c06f4034016a013800d005c01bc020e019407c8180030c043808e803102da01f00830176025006900608195027205f00bc017502e605c403e81ba⟩, ⟨0x7583841b00d006002c410e080,37,0xba002c018804b0095014606ec04600d5017005ac0b50108037c047808f812b024605ec095000000ca03e40c00186021c03040ca8138027605f00bc017502e605c403e81ba⟩, ⟨0xd3789c03f01c80d404001f20eb07083601a00b5054828010e071030013c09a019,30,0x5d001d00040050002808900a601a00b5812c015c047808f812b024605d8094017b0254002c09b017c02f005d40b980090000015c08e8171⟩, ⟨0x7583841b00d006002c410e060,58,0x8280f30112021c00a8028012c05ac08401c001c0040404c014702ba05300a2015201ba05580aa81530188028c0628095001206ec053808c020e04ac0918000021c00c40b6807c020c05d809401a4027005f006700c3037e05e007c8180030c03040ba819502e605c403e81ba⟩, ⟨0x3ac1c20d80680300162087,56,0x6001404480bd00a60260068815d029805100a9010402c2057c084810800d0034c06a00dd02fe00380b50167016a02d8051009e009e02e00e080ce018606fc097017c018205e00ba803102e605b40b8807c00fa06e80d20195020c05d8094000001f206000c3010e⟩]
def os : List (Nat × Nat) := [(402,0x359210007883ac1c20d806802d41500a0040818008203801800a4048005), (403,0x26507883ac1c20d80680300162087), (404,0x6eac1fa0eb070834016209f048818008201f), (405,0x7883ac1c20d80680300162087), (406,0x6c8b59019908003ac1c20d80680300140092040018009a041), (407,0x1b22d6403ac1c20d806803001620a904c821c100041), (408,0xd6403ac1c20d806803001620a904c821c100041), (409,0x6b201d60e106c03401800b104c821c100041), (410,0xdd506642000f007583841b00d005a8280102041), (411,0x6642000f007583841b00d005a8280102041), (412,0x35900eb07083601a00c0058826410e041), (413,0xd6486642000eb07083601a00c00490244100071030010406a030), (414,0x6641d60e106c03401800b104c821c100041), (415,0x1d60e106c03401800b104c821c100041), (416,0xeb07083601a00c0058826410e041), (417,0x34de1c80e203ac1c20dd06c034011008703881b00b804d), (418,0x34de19908003ac1c20d8068024411008704001c409a030), (419,0xd37e7983300f007583601a00c005a82c4140099048821c09a035), (420,0x7583841b00d006002c4132087), (421,0x1ac808003ac1c20d806802440c004c), (422,0x5041f80eb04001f40e204d02080fc07801b), (423,0x6eab645ac807583841b00d006002d41620870400180082035), (424,0x37adbaad6405e02000f0075838412208804382000c204c02080fc070019), (425,0xdeb6d43645ac80b805301d60e10680300100071030814009a04101f80c0040005), (426,0x3755b22d6403ac1c20d8068030016a0b10438200082035), (427,0x1baad916b201d60e106c03401800b5058821c100041), (428,0x37560eb07083401800b10488200082019), (429,0x35900eb07083601a00c0058821c100041), (430,0x1ac908003ac1c20d8068030016a0a004001c40c004d02080d4060020), (431,0x7583841b00d006002d41620870400180082035), (432,0x3ac1c20d8068030016a0b104382000c0041), (433,0x679c1f20f007583841a00c005a82c410e04c02080fc050018), (434,0x1d60e106c03401800b5058821c100041), (435,0xeb07083601a00c0058821c100041), (436,0xdd56c8b4dc10007803ac1c20d806802d4162091040818009a04101f80f006a005), (437,0x6eaf645a6e08003c01d60e106c0340140081030013408203f01e00c0032005), (438,0x3645a6e13804001e00eb07083601a00b505882441020600268104032005), (439,0xd6409c02000f007583841b00d005a82c41220810300104032005), (440,0x1ac813803c01d60e106c034016a0b104c021c102041), (441,0x4e026407803ac1c20d00588244102041), (442,0x7583841b00d006002c410e041), (443,0x69bc2000eb07083601a009104381c40c0051), (444,0x1a6f08003ac1c20d806802d412208704001c40c0030), (445,0x1d60e106c03401800b5058821c10007d), (446,0xeb07083601a00c005a82c410e080), (447,0x7583841b00d006002c410e080), (448,0xd3789c03f01c80d404001f20eb07083601a00b5054828010e071030013c09a019), (449,0x7583841b00d006002c410e060), (450,0x3ac1c20d80680300162087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 402 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x21d90448104021f78fac7d03e61f10f6479e3cd1e60f0c77c39c1c98e4472037d1bb0cb462c257127092c47223711b08d446622c10b884c3821b60d2067832a19309e847022c10e07f83d81ea0e907383281920c306082d412007b03d01e40ee0760338100056028 else (if page<2 then 0x41c20d90528263ff9fbcfa67c53de1eecf427833bb9cece747343829c0cde26ec3739b98db66d83689ad4d3e67333919c0cd865c32418acc4e6263109844c065fa2fa176cb7a5a72b895c0a1650727d13a89904b1256129c92c49323191808be45b22c113889443d else 0x572ab715b6ad555faaa154ea9e54daa0d504a8053829b94daa6c53429994baa5b52ca93147ea3e51e28d1458a1b50d27813a29bd4d3262d3109854b725812be95c4aba55127a93a49c24a124491448923dd1e48f1471a2b51508a7441a14509284742220fd074839)) else (if page<5 then (if page<4 then 0x748b9e1c5cde56edb659b20d886a0b4d5a4acb1657b26190ec8363eb1d58cec6062f315d8acc50625b12588ac2d61630a582ec1660ab049794bc95e32f0d780bbd5de2ed1740b9e5cdae0d6fcb745b7ad5d6aab5159f2cd5668b335992cc565cb2d595ac91644af9 else 0x918c82e40d1f98f5479e3a31b18d6468e32118e8c6c6323171638afc52628b127891c42220d105882440a20310087ec3f21f70fa87643921990bb858426e12b09484642060e706d834c17609b0407fc3f99f90fbd7c1be09efaf767a2bcb9e1cefb7773ba9dcce96) else (if page<6 then 0xa2fcf967bd3469a14d0668133f99eccea67333799accd2667331996cc9a6493139854c26611305980cbe65df2eb974cba25cf2e6972cb765b72d3965cb2a5732b7959caca5632b0957ca5e52d294949ca4651128793d49864a9253929494649b24b91b48d2467232 else 0x2a27511a88543ea1d50ba8554169ff4fda70537e9b54b0a52524291d471))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4935 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 61, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 381) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg381 : ∀ k : Fin 2, 5050 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 5104 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (381+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 383) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg383 : ∀ k : Fin 4, 5213 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 5277 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (383+k.val)-5213) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 387) : 5213 ≤ seedRef (i) ∧ seedRef (i) < 5277 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5213) := by
  have h := origin6Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5213 ≤ i) (hi : i < 5277) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5213) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5213+(i-5213)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5213) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg387 : ∀ k : Fin 2, 5277 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 5329 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (387+k.val)-5277) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 389) : 5277 ≤ seedRef (i) ∧ seedRef (i) < 5329 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5277) := by
  have h := origin7Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5277 ≤ i) (hi : i < 5329) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5277) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5277+(i-5277)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5277) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg389 : ∀ k : Fin 13, 5329 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 5396 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (389+k.val)-5329) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 402) : 5329 ≤ seedRef (i) ∧ seedRef (i) < 5396 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5329) := by
  have h := origin8Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5329 ≤ i) (hi : i < 5396) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5329) := by
  simpa only [show 5329+(i-5329)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5329) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5396, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs383 : i < 383
  · by_cases hs381 : i < 381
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
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs389 : i < 389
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
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<5396
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5396 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5396) hj
    change Sat f (wantedMask (i-5396))
    rw [q]
    exact outGood f good _ hj
