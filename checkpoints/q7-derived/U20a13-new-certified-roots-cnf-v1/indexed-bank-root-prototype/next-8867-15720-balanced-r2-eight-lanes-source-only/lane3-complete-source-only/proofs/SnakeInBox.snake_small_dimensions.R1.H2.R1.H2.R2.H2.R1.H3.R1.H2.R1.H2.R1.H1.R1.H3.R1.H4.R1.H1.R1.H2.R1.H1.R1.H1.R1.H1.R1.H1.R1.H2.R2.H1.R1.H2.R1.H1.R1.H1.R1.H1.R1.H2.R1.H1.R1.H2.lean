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
def ws : List Nat := [0x10e004, 0x3901a80b0050024811006a02900a0030010005, 0x22208003881940a003000a0030010005, 0xd4e83ac1c20d005882400a00290100030010005, 0xc8044012005, 0x33d00a804c0044012005, 0x1d60c804c0044012005, 0xcdd02601240900148048012005, 0x54012005, 0x248064012005, 0x2480a4012005, 0x82409204401a80a4018005, 0x4401a005, 0xb401a005, 0x13401a005, 0x6a744420eb070834001a005, 0x26005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x4600f20490208080032005, 0x9402a00d003501800a4032005, 0x1a80a404a005, 0x1a80b404a005, 0x37ae04d02480d4052005, 0x1bd703881700a004d01e00c005a005, 0xdeb81f40a004d01e00c005a005, 0x26812408a005, 0x32813408a005, 0x3591a6d066032008a005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xa603300e206502e014009a005, 0x4400a00300100044018008, 0x220050018004401c008, 0x9402a00d003801800a4048008, 0x5200d00580280124088008, 0x490090044014009, 0x42206a01d00b805800a, 0x1d600b, 0x6f5c0b803c010006802800c, 0x8240d803c01800b404800c, 0xa603300d805c028013408800c, 0x11e00f, 0x19760490240024010, 0x5400e00600288130090010, 0xcbb0240114010, 0x8403e011, 0x308144092011, 0x388144092011, 0x30814409a011, 0x38814409a011, 0x3881840a2011, 0x122011, 0x359027007583701b00d0048821c098018, 0xcdd65dc130018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x6eab4dc2700a004041d60e106000c0040019, 0x1a6e0a004041f20eb07082c4040019, 0x104042019, 0x2080e406a019, 0x3c8104072019, 0x308164092019, 0x3c81840b2019, 0x132019, 0x13601b, 0x1b00d005f028013e099048822010e01e, 0xd806802f814009f04c824410e01e, 0xe106f034019209f04c824410e01e, 0x19b80cf037819e0a004d026410e01e, 0xcf037814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0x1b2207583401800800278134082020, 0x33cc2ac15505001e20b10488200082020, 0x184082021, 0xba021, 0x337409804802280c2021, 0x19b804c0240114021, 0xeb04f0260120021, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x364617007e03c01d60800280134060029, 0x2080e406a029, 0x1b5007581e40d2029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3881b409a02d, 0x3e81c40da02d, 0xa0030010004101f00f0070030, 0x5f02e00fc04001f40e206502e0140078030, 0x5c0100071036019c0a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0x162031, 0x4ca034, 0x3c8104072035, 0x1f00eb0540104072035, 0xd3703ac16c036, 0x4ce036, 0x5f82dc166037, 0x5f82e416e037, 0x2aa138099c082039, 0x9940ea039, 0xd37690417403a, 0x375629013809984b024e0be03f81f808003a01700a203c, 0x15509c008203d, 0x15509380fa03d, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0xd3703ac180040, 0x18a045, 0x6a734da0e806c0340132094048823010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x28813c09a049, 0x38814409a049, 0x3881840a2049, 0x3c81a40b2049, 0x3881a40ce049, 0x1b2307581c40d2049, 0x3ac1c20cd048823811004c, 0x35901cc075838412204c, 0x353a1cc075834018804c, 0x8841d60d4068033419004c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x30814409e04d, 0x38814409e04d, 0x3881840a204d, 0x1840ba04d, 0x3e81c40da04d, 0x6c034019a09f04c824410e04d, 0xa4419a04d, 0xd646a6c19c04e, 0x3f81c40de04f, 0x7081840b2051, 0x36440eb04881c40c2051, 0x3f81dc0ce057, 0x1b2059, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x1d60e106f03701b00d0067828010e060, 0x1ac90f004001c20d8068033c140060, 0xf003841bc0dc06c0340140060, 0xf004001c20de06e0340140060, 0x522060, 0x4081f40e2061, 0x7382020eb070833c10e061, 0x7083741b2061, 0x70837c1b2061, 0x8083841ba061, 0x8083841be061, 0xa401c2061, 0x20503901a80cc064, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x1baa07c03c01d6069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x4081fc0fa071, 0x35921e008003841b00d005002040fa071, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0xd9183e01d6078, 0xdeb09601d60e106f02f80fc07c, 0x375210107c83840fc07c, 0x6f583f80f4075837017807c, 0x6f583f8100075838418207c, 0x37561fc08003ac1c207c, 0xdeb6ea41f807c, 0x55a07c, 0x8083f41ea07d, 0xdeb07f82000eb070830413e07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x2640cc036015209904b0250110087, 0x4c8244112087, 0x548244112087, 0x6c034013e09904a0244118087, 0x4f824411e087, 0x67824411e087, 0xab055429013809603200d004c825c122087, 0x3601a009f04d8264122087, 0x7381d60d00678324122087, 0x1d60dd0678324122087, 0x126087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x270132026412e087, 0x6b832418e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0xe406c035018a09904b024411a088, 0x19f06c034014009904b024411c088, 0x6601b00a004c8258128088, 0x6601b00b8050026412c088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x8741dc0eb068033c124089, 0x1d608b, 0x9903980eb06e034019a08c, 0x33412208d, 0x12a08d, 0x13608d, 0x17a08d, 0x1ba08d, 0x6c01e00b105702b0150090, 0x3300d805a82a4132091, 0x384142091, 0x7882c4152091, 0x11083ac1bc0dc06b0350134092, 0x8841e40e106f835013e092, 0x8841e40e106f835019e092, 0x4420f206d03581a8092, 0x4420f407202f01700b505902b0150094, 0x8c01e80dc06c0354188094, 0x2d4132095, 0x1ba095, 0x3641ae097, 0x5c82dc16a099, 0x8a01f40de06e036c19409a, 0x36c13e09b, 0x1ba09b, 0x7781fc0df06d035819c09e, 0x49e09e, 0xf004001c20de06c034019a09f, 0x70837c19e09f, 0xf004001c20de06c034019a0a0, 0x3841820a1, 0x6c01e00c005882b81580a8, 0x7a01f00e907303901900a8, 0x7a01d60e907083641aa0a8, 0x4b20a8, 0x7883041620a9, 0x1d60ad, 0x6f81fc0c005f82e816c0ae, 0x1d60af, 0x8083c41d20b1, 0x9c42020b1, 0x4ca0b4, 0x7e83d41aa0b5, 0x4ce0b6, 0x1d60bb, 0x8083fc1be0bf, 0xab03f810007e83ac1c20c1, 0x6a83341920c5, 0x3641aa0c5, 0x3d41aa0c5, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3841ba0cd, 0x1ac9070837c1a80cf, 0x7c02000f107703b01d00d0, 0x1b60d5, 0xd6483841ba0d6, 0x7c83841b20d7, 0x8083841be0dd, 0x3f41c20dd, 0x8083fc1c20df, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x408111, 0x410111, 0x418111, 0x42a111, 0x432111, 0x37ae111, 0x41a119, 0x37ae119, 0x410129, 0x41a129, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x37ae149, 0x41214d, 0x422151, 0x430161, 0x408171, 0x410171, 0x422171, 0x428171, 0x37ae171, 0x37ae17d, 0x40a17f, 0x440191, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x46219f, 0x4401b1, 0x4521b1, 0x4621b1, 0x43a1bf, 0x4521c9, 0x4381cd, 0x4421cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x43a1df, 0x4401e1, 0x4481e1, 0x4501e1, 0x44a1e9, 0x4581f1, 0x4421fd, 0x4581ff, 0x15509c04c824e, 0x52224f, 0x522259, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x3ac1c20d006702c4120087, 0x22107583841b80d606a033c134092, 0x3ac1c20d00588264120087, 0x3ac1c20d006002c4120087, 0x4041d60e106802c4120087, 0x7381d60e106802c4120087, 0xd6403c41d60e106802c4120087, 0x1ac8110878032010007803ac1c20d00678304152098048021c0a2030, 0x1baad64088442820910287802c011808003ac1c20d0067828013c09804381f40e20500180080018008]
def ts : List Step := [⟨0x6b201d60e106802c4120087,72,0x22403e403e0089010402b0047806700cc02ac05400020162030807d0188016002dc0a10146026e02f40bf8135026804cc0990131026c00800c380e6030c00100060011005600dc02c016f02e004a40ba01760204041006f8127015c04b405c017302560340008000000d206000c100fc030606100b3815c029805540b0016802be05900af0185⟩, ⟨0x1ac9d37878039810007583841b00d00678280098048,9,0x11601f60434043008a00fa05d00bc812c⟩, ⟨0xcf309382300a804c0160040005,4,0x2600dc02d8170⟩, ⟨0x1ac9d37878039810007583841b00d006782800a2011,4,0x31400bc018809c⟩, ⟨0x6b243c01cc08003ac1c20d8068033c1500a004c02400a2005,20,0x26016801b016f005a0630094818b012804e00bf817b02f0015c06f8171025405a8053009c⟩, ⟨0x19e808802a01300500180080022005,3,0x80002800c⟩, ⟨0x7583841b00d005882a0120087,35,0xc0078174000e04a402d017002de00b40c7018d00ae027006f817102540340008000000d206000c100fc030606100ac815c02c805780c2813602fe05ec0bc0189⟩, ⟨0x7a01d60e907083641ae0a8,5,0xfe023404440918124⟩, ⟨0x3c41d60e106802c4120087,70,0x180310114016801580e0006e00d8035001100100048013800f02e804a40c5807601f0026002b80f501c6010404f00f4023203b40c8011601fe025c0c781170202037c0938125024c044c097812802f204b00b8812a01a000400000180030403f00c1815902ca05740b3015f02c8057805f018402ce05700c2813802fe05ec0bc0189⟩, ⟨0x1ac90f007302000eb07083601a00cf05002400e2051,10,0xb8016f025200b40c50033011a020006f809c⟩, ⟨0x1ac90f007302000eb07083601a00cf05002600a004c0180080022005,14,0x948170031400dc0120004004000300130010026c05fc0bd8178⟩, ⟨0xd6487f03c01cc08003ac1c20d8068033c18209804801c4060005,45,0x7a004600f80418009010c06280ba012902e000d80b7802d0326023c03300aa00ca064803b010c02d405b804c0057014c02c804e00df02460490097812802e204a80bf012e01f802f809f8147029005fc0bd8178⟩, ⟨0x6b241d60e106e8364098048,8,0xf804440450119022a04ac0bc812c⟩, ⟨0x6b244421e008003ac1c20d9068033c14009203881800a2011,12,0xf80218088010e01d802780ca80300064049c0958159⟩, ⟨0x35921e008003841b20d00678324140060,5,0x9e023204580888110⟩, ⟨0x6b244421e008003ac1c20d9068033c14009204801c40c0051,16,0x21c0220043007f00fa065c0ba012902e005bc016819601be05e40960159⟩, ⟨0x6b244421e008003ac1c20d9068033c140098048021c0e2051,38,0x2080ea004e0444088000f00fa05d0094801102e000d80b78076005a05a80198080013002880518057014c066006f812f025005e4096017102540340000017f017c05ec0bc0167⟩, ⟨0x1ac90f006782000eb07083641a00cf050026012006002800c0022005,18,0x790046023203d804f00fa00540164017002100400018006013602fe05ec0bc0197⟩, ⟨0x35921e00e606782000eb07083641a00cf05002601200710300140060005,25,0x86003601e80118083001201f40ba012902e000d80b7802d0334065c06f8179025805c4095013f02fe05ec0bc0097⟩, ⟨0x6f5c4420eb07083781b80d904c021c0b805001e00c0040011,12,0x1d401040888110004e00180040020001803400000136⟩, ⟨0x1d60e106802c4120087,70,0x888181010e01040870027010c02280078174025200440b8003602de00b40ce008f00cc02a80328076021805a80b70098014002880518057014c066c0cc8194015e06440a40147017c05fc0bd8178031205900a9015902ce05780b0015c030a061007e01830304060006f8123024804bc0940179025805c4095017e025c03400000069⟩, ⟨0x1560aa852027012c06601b00cc0500264110087,10,0x8a00f80212034807980da01a203c0083816d⟩, ⟨0xd370ab01e20eb0680300162091040013c09a020,9,0x17f02f604f80298054025e04a00948079⟩, ⟨0x35382210f004041e20eb07083601a00ce06002c4132087030013c09a048,55,0x3b8037807000dc040c08a0042009201280cf80f70230043c06c00d501b803740660157029605840ab0150029a067804e80e101ca039003d80f0020e05b40980100020a047c09000e9020404100850123025e04a007400c5020c01e40ba009f018e067403e012b⟩, ⟨0x6b204421e008083ac1c20d806803381800b104c821c0c0051,56,0x24201d005a805c00e201ac02f007200c801a80858078008805a40a4013e00840120024817f0094015805b8053015a02bc0d0007c00fc02300428159024e02b805c017a02ee05d403480e8018a05c0094807500f205d00bb0106025e04a004901730256027c063819d⟩, ⟨0x2aa148066032010107883841b00d00588264122087,12,0x1e0036808380cc02da04c0080011f01d203a008300c7⟩, ⟨0x35901e008083ac1c20d806803381800b104c821c0c0051,24,0x1ae038806500da01f003500b4810701ce03f40d10153029c05280d080c702040410097812801d00674083009f⟩, ⟨0x34dc10107883ac1c20d006002c4122060028813c032005,28,0x2800b005a0141026e05fc09e813c027c067c01c0130023e04780598127017005f009680690068031403a8106025e04a001d8079⟩, ⟨0x1e00eb06803001000510278134082020,3,0x2bc029808c⟩, ⟨0x1ac80f004041d60e106c034019c0c0058821c0c0051,44,0x7204f806200c3009c01200650084019003f408e8155013a056808a8085011206940d20052007600dc0d18102020802d80be012d0170049c000006901d00674062810600f205c0094817402ec02480b9812b⟩, ⟨0x6b204421e008083c41d60e106c034019c0c0058826410e060,43,0x8804081390168002c000817f0036006000501a0001c02140ac8127015c02e00be012d00d202480b9812b034c0048036011e00f20058035016d0260047c083012f0250016c074819d025205d00bb0000⟩, ⟨0x35901e008083c41d60e106c034019c0c0058826410e060,8,0x34405380a501a7025e04a00ce809f⟩, ⟨0x1ac80f004041e20eb07083601a00ce06002c410e060,37,0x5f02fa005405a00b7027405fc09e013e007000ec01b81a800d405b4098005b023e04780748127017005f0096800000d206740628170025201d403c817402ec04180978128⟩, ⟨0x1b2314809c04cc0f007583841ba0d80680264122087040014009a030,15,0x17008a00f800ba04c0064811c022a0394078812f0250051c0bf817b⟩, ⟨0x1a6e0f004041e00eb07083601a00c0058826410e060028013c09a020,28,0x84012002700c4023a02740d5007100a004f80bf817b00f0014c029006901d003140b8012900ea01e4083012f0250027c063819d⟩, ⟨0x33010007103701b00b8050026811006000c,4,0x28005100148068⟩, ⟨0xdeb07f01d60dc06a82f016a07c,8,0x21002f005f80b602f804b405c0127⟩, ⟨0xdeb6c883f80fe07803ac1b80d506602f016a08002f01700a004f02680f8060005,28,0x12c007803b8140014e052400e0144028606b0034008f035a024c05800b7018605fc05700b602f804b405c012702ea05cc095800e⟩, ⟨0x52027012708c02020fe07803ac1c20dc06c035419809402e014009e04d02080e406000c,27,0x6b0047809300f4031005800ef016802d406081210260030008a005c00d601780388127017005f009680c500d405a40978128⟩, ⟨0xd6408843c010107803ac1c20d8068030016209904381800a004f,52,0x2f606b80bf813e00c806bc0a880e401b40324075811b013403c003c0046008e036408380900086034806500cd02d20120024804a00ac06ac007008502b2059c09380d0000001a407400c502e004a403a807902e805d8083012f0250027c063819d⟩, ⟨0x6b203c010107803ac1c20d8068030016209904381800a004f,22,0x6b80e20194031807c00d402d2041c07380fd02a605380a501b0018e0408082012f025003a00ce8106⟩, ⟨0xd91e9b82020eb0708300162019,15,0x2e401e803a00a004f80bf817b00d2031403a8106025e04a001d8079⟩, ⟨0xd6407802020eb07083601a00ce06002c410e060,45,0x39027c0310061804e0090032804200c801fa04740aa809d02b40454042808900a606c8029003b006e06c40d481a60204041005b017c025a02e0093806901d00674062810600f205c0094817402ec02480b9812b⟩, ⟨0x2900d8066032010107583841b00d006002c4132087,19,0x35c06500e201f0031806a0169020e039c07e81a2018e0408082012f025003a00ce8106⟩, ⟨0x6b202020eb07083601a00ce06002c410e060,25,0x53036400ec01b81b4010a05500a5814f02b205900b181620366027c0ce80c500f205c0094817402ec02480b9812b⟩, ⟨0xd3704041d60e10680300162091030813c09a005,27,0x48805c80c4009e018409f001902fe02bc0bd819f00a602380458069018a01d4097812802dc014802a807900d405b00530106⟩, ⟨0x1baacf304602020f107583841620910308080032005,12,0x7e02d00c5811e01d2049c05c017c025a05a80530040⟩, ⟨0x359010107583841b00d00670300162087,64,0x50018c00b800d004a02e8025804e009a01200650084019002c007e81b7016e04dc0bf8155027a04f009d813e02b400e00428035011206d803c006a00a405b00b5816e00aa029405200a6036a02480810104024e02b809680b8004c05cc095800000d206740628170025201d403c817402ec04180978128⟩, ⟨0x67985580fe07883ac1b00d005882801320910438200082020,17,0x4200900138061813e00f00150029012f025002d80be012d0170049c0b800c7⟩, ⟨0x19b807083601a00cf04c824410e01e,9,0xd9008a034807d00cd009003a006580c7⟩, ⟨0xcf304041e20eb07083601a00b104c821c082020,7,0x4c00dc811f024003a00ce80c5⟩, ⟨0x6b201d60e1048823811004c,4,0x10802240b9812b⟩, ⟨0x6f5b53810107803ac1c20d8068033c12208703f01800a204d,16,0xf8033c03f809b0160047405b80c302fe04ac05b017c025a02e009380e8⟩, ⟨0x353810107583841b00d006782c4132087030014409a041,41,0xad016e01fc062007c023a033806b015b029a036c028813e037a049c05700b802f405dc0ba8173025603a00628075020c04bc09400c7009c034c036804c00a406ec02501ba02e006740948174⟩, ⟨0x7583841bc0d8068033c14009904b022010e060,6,0x6d014f01e2057404d80d6⟩, ⟨0x6b202020eb07083601a00c0058826410e060,53,0x6b016801a805d805002d2006809f00f80188030c07d011d037e06f80de006002e4034c039806d00960138026804c00a401280dd00c70204041008500b602f804b405c0127000001a407400c502e004a403a807902e805d8083012f0250032c0dc019d⟩, ⟨0x33cc10107883ac1c20b10488104032005,27,0x17c0be8015016802dc09d017f027804f8035005402da04c002d811f023c03a409380b8025e04a00be012d00d20314083003b⟩, ⟨0x1ac807583841a00cf049024411c04c,5,0xde02b006f00428126⟩, ⟨0xdeb6a702020f007583841b00d0067824410e060028813408203f,19,0x26c07d00cf009001f0027007f037a04ac0740170025205d005800b702fe049c05c012d⟩, ⟨0xdeb6b202980eb070837419e09104381c40a004d,16,0x11e00a405f801d019e047008a8099025602d80be012d0170049c0070000⟩, ⟨0x1bd6d6409c02020f007583841b00d0067830012208703000fc060019,29,0x4e0090030c07d011d013607100e18140027602c001c80b702fe02d80be012d0170049c07401700252070806580d0007601e40ba0176⟩, ⟨0x359010107583841b00d006002c410e060,32,0x1f403e004d8169023801a8098003c0070014009f01c50382014801d80370380000003480e8033a03140b8012900ea01e40ba0176020c04bc09401b8⟩, ⟨0x359010107583841b00d006002c4132087,22,0x7e80e703760408082019d0252015403c817402ec041c0b600a6020c053c0ae815502c002840e301b8⟩, ⟨0x1ac808083ac1c20d80680300162087,58,0x3080ba00c4023c03300a9003e0254058017d016e05140a0017f027a04ec09f0038038206c801b81c700f00148048816b02dc015405280a6011c07180e100cb037001d40b80079025205d00bb01230248049c09680b8025e04a00bb817502e604ac068000000d206740628106⟩]
def os : List (Nat × Nat) := [(393,0x6b201d60e106802c4120087), (394,0x1ac9d37878039810007583841b00d00678280098048), (395,0xcf309382300a804c0160040005), (396,0x1ac9d37878039810007583841b00d006782800a2011), (397,0x6b243c01cc08003ac1c20d8068033c1500a004c02400a2005), (398,0x19e808802a01300500180080022005), (399,0x7583841b00d005882a0120087), (400,0x7a01d60e907083641ae0a8), (401,0x3c41d60e106802c4120087), (402,0x1ac90f007302000eb07083601a00cf05002400e2051), (403,0x1ac90f007302000eb07083601a00cf05002600a004c0180080022005), (404,0xd6487f03c01cc08003ac1c20d8068033c18209804801c4060005), (405,0x6b241d60e106e8364098048), (406,0x6b244421e008003ac1c20d9068033c14009203881800a2011), (407,0x35921e008003841b20d00678324140060), (408,0x6b244421e008003ac1c20d9068033c14009204801c40c0051), (409,0x6b244421e008003ac1c20d9068033c140098048021c0e2051), (410,0x1ac90f006782000eb07083641a00cf050026012006002800c0022005), (411,0x35921e00e606782000eb07083641a00cf05002601200710300140060005), (412,0x6f5c4420eb07083781b80d904c021c0b805001e00c0040011), (413,0x1d60e106802c4120087), (414,0x1560aa852027012c06601b00cc0500264110087), (415,0xd370ab01e20eb0680300162091040013c09a020), (416,0x35382210f004041e20eb07083601a00ce06002c4132087030013c09a048), (417,0x6b204421e008083ac1c20d806803381800b104c821c0c0051), (418,0x2aa148066032010107883841b00d00588264122087), (419,0x35901e008083ac1c20d806803381800b104c821c0c0051), (420,0x34dc10107883ac1c20d006002c4122060028813c032005), (421,0x1e00eb06803001000510278134082020), (422,0x1ac80f004041d60e106c034019c0c0058821c0c0051), (423,0x6b204421e008083c41d60e106c034019c0c0058826410e060), (424,0x35901e008083c41d60e106c034019c0c0058826410e060), (425,0x1ac80f004041e20eb07083601a00ce06002c410e060), (426,0x1b2314809c04cc0f007583841ba0d80680264122087040014009a030), (427,0x1a6e0f004041e00eb07083601a00c0058826410e060028013c09a020), (428,0x33010007103701b00b8050026811006000c), (429,0xdeb07f01d60dc06a82f016a07c), (430,0xdeb6c883f80fe07803ac1b80d506602f016a08002f01700a004f02680f8060005), (431,0x52027012708c02020fe07803ac1c20dc06c035419809402e014009e04d02080e406000c), (432,0xd6408843c010107803ac1c20d8068030016209904381800a004f), (433,0x6b203c010107803ac1c20d8068030016209904381800a004f), (434,0xd91e9b82020eb0708300162019), (435,0xd6407802020eb07083601a00ce06002c410e060), (436,0x2900d8066032010107583841b00d006002c4132087), (437,0x6b202020eb07083601a00ce06002c410e060), (438,0xd3704041d60e10680300162091030813c09a005), (439,0x1baacf304602020f107583841620910308080032005), (440,0x359010107583841b00d00670300162087), (441,0x67985580fe07883ac1b00d005882801320910438200082020), (442,0x19b807083601a00cf04c824410e01e), (443,0xcf304041e20eb07083601a00b104c821c082020), (444,0x6b201d60e1048823811004c), (445,0x6f5b53810107803ac1c20d8068033c12208703f01800a204d), (446,0x353810107583841b00d006782c4132087030014409a041), (447,0x7583841bc0d8068033c14009904b022010e060), (448,0x6b202020eb07083601a00c0058826410e060), (449,0x33cc10107883ac1c20b10488104032005), (450,0x1ac807583841a00cf049024411c04c), (451,0xdeb6a702020f007583841b00d0067824410e060028813408203f), (452,0xdeb6b202980eb070837419e09104381c40a004d), (453,0x1bd6d6409c02020f007583841b00d0067830012208703000fc060019), (454,0x359010107583841b00d006002c410e060), (455,0x359010107583841b00d006002c4132087), (456,0x1ac808083ac1c20d80680300162087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 393 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1f58f887ba3d91e60f2878a3c31df0ef075e30317f8be85f22f617a8b705aa2cd1600af04aa24911c88b04341cb0e186d831618808e046c22a11208704001fe0f5074839c19c0cb065030c1820b5048824011a08b04401e80ee07503a01cc0e406f02500f8072028 else (if page<2 then 0x456a2ad1508a7452a20d0527ff3f49f74fa67bd3d09e50f127643b11d08e766e83739b60d3e67733999c0cc265c3159898c226032f116f4b5e5a82d39694a0850127e13e09d44b525892b094e49624991808b6458227112887a43b21810bc854427213108c8283ef else 0x5ceae6d720b875b8adbd6aab3e59aacd1666b32597acb965ab245912be55caadc564aaa154eaa45502a7953aa9c54caa6151ca8254029c94d6a6852628b1436a0b4f4a73931097b4b8257d2ae94049ea4e125c928493a48d24491f48ea46d2288fe464a31517e8b2)) else (if page<5 then (if page<4 then 0x776bba9dcce9e74aba2dd10e7873a39b5cc6e5b719b871beade56edb749b70db66d936b5b2cd906c435bda6ad2e693b499a4ad1967fb305962caf64fb26191ac8b643b20d8fac5962bb1598a0c4b625312587ac3b61630a5840c1660ab0317cabca5e4aedd764ba0 else 0x8d1c64231b18c8c5c57e2bd1498a2c4f227713a89c44de26d127891c42220d10588144062010fd87e43ee1f50ec872434e1a50cf86743361870bb85d426212908b839c1a20bb055826c0e206b0338064029ff8fe77ecbef5f18f837bb3d95ec2f45799bcb9deeeef) else (if page<6 then 0x9a34d0a68334099fccf667533999bccd6669333998ccb664d3249914c4e615309982cc065f32ef9734b2e56f2b2958cac255329c94dca6a53329894bca5a52529194449b64a925292848f246d234919c8ca46322a914489a41920b8f547a23cf1e58f247423791ac else 0x145ca2bd1428914059fd4fa67b139f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 384) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg384 : ∀ k : Fin 1, 4988 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5050 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (384+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 385) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4988+(i-4988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg385 : ∀ k : Fin 2, 5050 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 5104 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (385+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 387) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg387 : ∀ k : Fin 2, 5104 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 5159 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (387+k.val)-5104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 389) : 5104 ≤ seedRef (i) ∧ seedRef (i) < 5159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5104) := by
  have h := origin4Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5104 ≤ i) (hi : i < 5159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5104+(i-5104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg389 : ∀ k : Fin 4, 5159 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 5213 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (389+k.val)-5159) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 393) : 5159 ≤ seedRef (i) ∧ seedRef (i) < 5213 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-5159) := by
  have h := origin5Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5159 ≤ i) (hi : i < 5213) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-5159) := by
  simpa only [show 5159+(i-5159)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-5159) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5213, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs385 : i < 385
  · by_cases hs384 : i < 384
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
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs389 : i < 389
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
theorem osLen : os.length = 64 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<64) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<64) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<5213
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5213 < 64 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5213) hj
    change Sat f (wantedMask (i-5213))
    rw [q]
    exact outGood f good _ hj
