import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x150068022010406a0300148030010005, 0x148044012005, 0x4401a005, 0x9401a005, 0x26005, 0xd402a005, 0x32ec0900090040014006, 0x1d600b, 0x8240b803c010006802800c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x6f5c0b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0x2880c402200d, 0xc405a00d, 0x353a22107583701a000d, 0xcbb0240114010, 0xca483ac120010, 0xdebe79849c0eb0600264100079020808003e011, 0x353811007583a01b00d006782e011008702400c0040011, 0x2080c4052011, 0x2080c405a011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x9a02d00e803c01c00d4048014, 0xd4032015, 0x5a81d406a015, 0x12a015, 0x19e605c82d4050018, 0xca483ac130018, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x16c03e01b, 0xcf02f814009f04d025811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0xa0030010004101e00e006e01f, 0x2080fc07601f, 0x3f810407e01f, 0xa0030010004101e00e005e020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0070020, 0x5001720b10400104078020, 0x2aa127050018008003c810407c020, 0x3e01d60a8048810407c020, 0x1d60b1048810407c020, 0xaa8280101058810407c020, 0x33cc2ac15505001e20b10488200082020, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x2080c405a029, 0x388104062029, 0x1a140758104062029, 0x2080e406a029, 0x3c8104072029, 0x19e707580e805c02c, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x162031, 0x3001740b405702b0080034, 0xda03d01780b805a82c8128034, 0x34dc0ba05a02b8158034, 0xd3706d03480f40758374164034, 0xcf383ac168034, 0x4ca034, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x1f00eb0540104072035, 0x1babd6483f01c008003c816c076035, 0x3e81e40ea035, 0x99016a035, 0xdb03d817c0b805b82c812c036, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x4ce036, 0x2080fc076037, 0x3c81dc0b2039, 0x172039, 0xd37690417403a, 0x1ec07e03b, 0x15509c008203d, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x18a045, 0x7201d60e806c024011008703881840a2048, 0x3539a6d0e403a01b00d0067822010e048, 0x3081640a2049, 0x197608003c41d60d8068033c19a0c905c028013209604a024010c04c, 0x1ac807583541a00cf064826410e04c, 0xe603b01b80d0066832811804c, 0x7e83ac1a00bc050024c12204c, 0x7301d60dc066832412204c, 0x6a743980eb06e034012204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x6a7419804c, 0x30814409e04d, 0x3881840a204d, 0x99019a04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x3881840a204f, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0x1d60b0054828012409104301c40c2051, 0x1a2051, 0x194907581680ac054, 0x1ac906b03500ac054, 0x3c81840b2055, 0x3c81840b2057, 0x3645ac703c81840b4059, 0x1ac903c81840b4059, 0x1b2059, 0x3f81f40f605b, 0x1af6d6383581a805b, 0x37560fc04001e80e8061, 0x1d2069, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0x1d6073, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x6b241f0078, 0x55a07c, 0x8083f41ea07d, 0xdd587f82000f907582f816e07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x1108248114086, 0x1128248114086, 0x1148248114086, 0x1168248114086, 0x6520114086, 0x34c0e605702a014e086, 0x38c0e606b033818e086, 0x648264112087, 0x4f824411e087, 0x31c11e087, 0x7c83c41d60c90580264122087, 0x126087, 0x4f826412e087, 0x6b826412e087, 0x270132026412e087, 0x31c12e087, 0x6601f20d805a8280132087, 0x2000f907883ac1b00d006482e0132087, 0x7381d60cf066832413e087, 0x7381d60d0067832413e087, 0x67832418e087, 0x6b832418e087, 0x6401a00a00488238118088, 0x7883ac1920b0054824411c088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x9903300d805a826412c088, 0xd6486601b40d805c027c132088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x648264122089, 0x6482a4122089, 0x6482a4132089, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0x12a08d, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x6c8c1f00eb0600278132090, 0x6c01800b105702b0150090, 0x11484001e20eb0680324180090, 0x11484001f20f10758340180090, 0x7f42000f10758340180090, 0x3300f906482d4132091, 0x7882c4152091, 0x21d07703781a00cf06302e8158092, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x3592093, 0x6601b00b8050026412c094, 0x2d4132095, 0x354132095, 0x13306d817c0b805b82c814c096, 0x5c82dc132097, 0x6601b00b705a828013e099, 0x5c82dc16a099, 0x7c82e416a099, 0x7c82e416e099, 0x49e09e, 0x6f836c19e09f, 0x7f837c19e09f, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x7c82e416e0b5, 0x3f417a0b5, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0x27013204041fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x6a83341920c5, 0x1c407203501980c5, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x1d60cb, 0x3f41ba0cd, 0x7f837c1ae0cf, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x8083fc1f20f7, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae135, 0x410141, 0x37ae141, 0x37ae17f, 0x438191, 0x448191, 0x452191, 0x438199, 0x440199, 0x450199, 0x462199, 0x43a19f, 0x4421a5, 0x43a1a7, 0x4521b1, 0x4581b1, 0x4421b5, 0x43a1b7, 0x4421c5, 0x43a1c7, 0x44a1c9, 0x4521c9, 0x4421cd, 0x4481cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4601cf, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4421fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x37adbab, 0x6df364414007583601920c0054828013208003800c4040011, 0x1babd91e79c1f20eb064830012208002080c4052020, 0x7203881b00c803e41d60d806a03401920c60600280122088, 0x1b23ca483ac180040, 0x3ac1c00a003081640a0020, 0x1fa0eb067028012208e04401c40c2051, 0x26407e83ac1a00cd050024411c088, 0x1bd7d3703ac180080030816c06a02000c805002200c, 0xd4e88801fa0f9075832418009f048021c0c2051, 0xeb070032414009804381840b2020, 0x4ca0eb070032414009104381840b2020, 0x1d60d8068033c1920a004c8258122087, 0x3591a9b06703300c2051]
def ts : List Step := [⟨0x6f5c4c807d03c816c08203c01a808003e005,8,0xa0070006004c009e001c0280100⟩, ⟨0x3593a6e13203c41d60d0060026412c09104702201000790308164040005,30,0x20003b0062030c02200aa020c04240570047027c01f803f808d024600ac0910102026004b809600f400b4017407000db01b403f407900e3⟩, ⟨0x6b274dc26407883ac1a00c9060026412208704001840b2020,27,0x28c01980f90138023009f805a00ba036806d80e000fe000004c80a001fc048c04d00d5024403f407900e3020404c0097012c⟩, ⟨0xeb070032414009104381840b2020,31,0x1b8036807202520500042012c027a04d809e01370134035407f01220140048c09d80f801fa03c809400f601c6039003f807800ec04d404c813a⟩, ⟨0x364426507583501a00cf064830014009904382000f206102e0164040011,51,0xd0080802e0014024001380150054035407580a50188046008380ac013e020403e80f00110022409780f701e204a809400f600fe027404c80070094033406e812d024a03d002d005d025204ac09600e001b6036807e80f201c6001000000a6⟩, ⟨0x1d60d806783341920a004f8264128087,6,0x85011b0158029004f0099⟩, ⟨0x1a140a003ac18008002080e0040011,10,0x210018005e00c406d00db00b403f407900e3⟩, ⟨0xd9103e01d60d8068033c1920c0050026410e08003c01c00b804801a808003e011,30,0xb013101b0013402b8144024e0160006810201fe04c00428086010e03c4044812f01ee0264003805d025204ac09600e001b603680020000⟩, ⟨0x1b2213283ac1920c0050026412008703081640a2020,52,0x4000c00b803b01b2020c02f80b300d6045408b0109021002880a2802a0286050803200a600d801c400200190034006c0098124024a017407a0129025604b006d00db01c002e007780e9025003d803f807800ec018803a00000132012806680dd⟩, ⟨0x6c8f5900eb06c03241800b505002641200870308144098048,25,0x11500c2042407400a2017a050c03880840034006c0098124024a03d0094806c025602e007c012801ec01e004c80cd⟩, ⟨0x37afac9d3703ac18008003c81840b2035010005002200c,11,0x49c02c0144001e013003f010200ba038006d80da⟩, ⟨0x69b84ca0eb07003241400870308164098020,56,0x56012c0170031006e011006e009101fc047807d00f90212028c07400a201a602300a400840008006c009812400b4049402e80f401b4036c07000b801de03c007c00fd01e403b0071807800ec001c0250000020404c00970147028c03740a0813a00c404d403f80e4⟩, ⟨0x9941f00eb07003241400870308164098020,70,0x900ea001e0138020803c0074036001780b30060013002d00a700bc01e809280e5024801ac0420008022a0458039801a0212042003900ac0286027803f007b00f802f404600da01de03a407a800901f003f407900e300f001d800080060132001c0250000019a0408098012e028e051806e81410274018809a807f01c801b40948149⟩, ⟨0xdbf6c8f53a1c807c836019208804381840a2011,8,0x166029807400720108006800d8078⟩, ⟨0x1babcbb88a433c0f907883ac1b00d0064830014009a048022010e020,27,0xa0014805c005c00dc04d80a10122037005980fa01d0030007780f001fa03c809300f5020404c008a811e00bc049409200da⟩, ⟨0x4ca0eb07003241400870308164098020,51,0xc401f803d0074036403000840298016802f0125024800200a58069022a042c08b0109020e0420051014a00da04a40a480da01ea002407c00fd01e4038c03f807800ec018800080060000026402500dd020404c00970146028204e809a80e4⟩, ⟨0x1d60d8068033c1920a004f8264128087,6,0x85011b0158029404f0099⟩, ⟨0x26507583801920a004381840b2020,34,0x8a80b3021203a005100bd029c0298039012901e80494092000801080064037806e029a051806680dd001203e0072007f00f004d400080060000026409d0141⟩, ⟨0xd6403f41d60d8064828013e099048021c0c2051,23,0x4580328119017403a8052814e00d801c400c801a0026049009280f4025204ac05c00ef01d204a007b0078⟩, ⟨0x35920fd07883ac1a00c90600280132096048022010007d03c81840bc059020808003e00c,23,0x158019005b010000b804880fb017e0424056001f001c01f803f8102020604c0097012c00b403f407900e3⟩, ⟨0x1ac9d3703f41d60c90600280132096048021c0fa06102c814404001f,35,0x14801600d400ae028c07c808c02a20210002001b0026049002d012500ba03d006d00db01c002e007c00fd01e4038c03f807800ec01d40000099020404c0097012c⟩, ⟨0x1fa0eb064830014009f04c825812008703e81e40c2059028808003e011,28,0x8a0030066801f029c054403900840008006800d80da01b6038007c007800ec01d40000099026004b8096012902a401f80a8007f⟩, ⟨0x4c80eb06e03241800a004c824010e07903081640a2020,45,0x8402a201cc00900720210053805700cd009204f802d005e024a0490004015300fc036800480f800f001d803a8001000c000004c8130025c04b0094815202a0035403f802b024403f8046812301fa03c805000e3⟩, ⟨0x26407583241800a004c824010e06102c8144098020,45,0x14c01080020039801a021601c80848107029c02b005d006500d2045809c808c02a803a803680ef01d2002407c0078000200180000099025c04b0094815202a0035403f802b024403f8046812301fa03c805000e3⟩, ⟨0x7583801920a004381840b2020,36,0x162039808a01120234046406700a5029c0298039007000dc0554094815202a000ac06a80fe011a04880500123029e050404c813a01da03f407900e301c801fc03c0135⟩, ⟨0x69bb29221d07c83ac1800b504000fc07001f,30,0x7e0051011e03780488052005c00b006d00db01c0016809a00fd01e4038c0810130025c03cc02e00c6019002dc092012501e802e00888121⟩, ⟨0x34dc0f9075836019a0c906002d41600a0048822010c080030814407e038,33,0x8401d001cc0598071013002f0014002a02ae0450089810b020a041005580ee01f004a007b007801e6017006380c60194032c05b8124024a03d004b00b8⟩, ⟨0x3647a6e07c83ac1a00c902080fc062029,25,0x8f0242014808e00fa00aa0370048805801d0010c0938084007800f801e80da01b6038007780f001f004b8022005c⟩, ⟨0xd3703e41d60d8064830016a0a0048821810006102880fc070031,31,0x55c015011c01780370054808400de04f4036015801b202d401c8159019602dc092012501e803bc07800f8025003d803c013401e6025805c0044⟩, ⟨0x13283ac1920c0050024410c06102c8144040019,40,0x1b8021006c8077007204c80928124023e02dc04a80cb025604a40ad00440064022c0110023004c03bc07800f800fe01e003b005a026803f407900e3020404c009700f3012c02e002500dd⟩, ⟨0x69b84ca0eb06c03241800a004c824410c08003c81840a2020,63,0x33c069005200a8025c01600d8010800a8059006f0178039809e806c015402ac02e0044006400c002600da01b6038007680ee01f004a007b007800b404d007e80f201c60408098012e01e6012806400c901960448084010d0222041c0830115021202b006300b70248049407a0096017002d006680dd⟩, ⟨0x1ac80e606402800eb070034019e0c90500244110080026010406a020,20,0x96035407f0031017803a802200a800ce02ac05c806c025003d8076005a01fa03c807180e4⟩, ⟨0x34dc26507583801b00c9050026412208604001840a2020,51,0x3f801c00f901b8039c074008400de057404c01330116057008f0115021c041808981160224042408381080158032c06500c9018c02dc092012501e803b807780f001f003f40790078026803900810130025c03cc04b00b80094033406e80b4⟩, ⟨0x26507583801920a004881840b2020,47,0x1540208053007800bc01800d00074013401a808c024a02b405800ac0184049008480b70128032c095812902bc02d0066802102b603d403f8076026a016809a00fd01e4038c0720102026004b8079809602ac02e002500dd⟩, ⟨0x34dc0eb064830016a0a004802180f206102c814406a020,55,0x20800f00fb00b2003c031809100b0008002181270020005c00c0032028801e40108030009801ec03e002601c001fc03c007600b404d007e80f201c60408098012e0108006c07980f8018c0314038801a00d8032c05b8124024a03d000c8014012c02e009400f6⟩, ⟨0x69bb2920eb06001840b205101a8080032011,17,0x138002001e4011001d0048009403b005a026803f407900e3020404c009700f3⟩, ⟨0x1a6e13283ac1c00c905001840b2020,61,0x2b009600b801880370088037004880fe023c03e807c810900c60330069802102c203a0045816000d801c406580c5018c02dc092012501e803bc078012801ec03b003f807800ec016809a00fd01e4038c0720102026004b802500dd00340064042001b0028057c09a80f3012c055805c00f8⟩, ⟨0xd9187c01e20eb06483000c2059028810406a019,17,0xdc01d001100458022004c03bc078007800ec016807e80f201c60408098012e⟩, ⟨0x35939490cc03e01d60d806002d4140099048020006a020,26,0x2a804100a60060017803201a200c002600bd0118016809a00fd01e4038c0810130025c03cc00a0125024802dc06580b8⟩, ⟨0x13283ac1c00c905001840b2020,40,0x16c02f805680dc01a603a00b200cd0042058c084811f021e025004a80cb025604a40b10084003600500af80dd0094036806d80ef01e003e003f807800ec04d409a00f3012c055805c00e4⟩, ⟨0xdebe9b81d60c00400170082035010007c034019,19,0x49c02c0042005a0044017803200160088011801d01b4036c070005a01fa03c80718102⟩, ⟨0xd3765244c80eb064830014009104001e00c205c0288080034019,39,0x12007081100218048008e80e701f2021003780660114037c0238166019002dc092012501e8036806d80e0017003bc07c0078026804c009700fe024600ac09100fd01e4038c04580f3⟩, ⟨0x6a743980fd075834012204c,3,0x3a8034006d⟩, ⟨0x13203ac1920c0050024410c06102c8144040019,33,0xe701f202100378168022e047c0498095019604ac0948167004e01e40458024004a009807c007800ec01d00798096017003f8091802b024403f407900e3⟩, ⟨0xe603f41d60d0050024c12204c,6,0x35006c00cc04a007b00cb⟩, ⟨0x6eac1fa0eb06c028013e0990498244110061028810404001f,25,0x2e012200d806b80aa017602f0038806e02d4041808c01160212041c08400ac0196031406300f001d204a007b0078⟩, ⟨0x9901d60c9060028012208603081640a2020,46,0x57803301ac02a805d80bc00e401b80b4012b025203d009281240212045c082811a016e0250049816b016800840b480f001d201fc03c007600b404d00810130025c03cc04b00b801fc048c06a802b024403f407900e3⟩, ⟨0x9901d60c9060024010c06102c8144040019,38,0x45004701c2058403500ea025201b009580cb0124045808e80c101ce03e4045802601b4036c07000ef025003d803c00fe0246038c07e80f20032021000d801401e6025805c00f8⟩, ⟨0x34dc140075830010004101c008003e011,10,0x2c002d024e00c80a200e000b403f407900e3⟩, ⟨0x1a6e0da03d01d60bc05c02c8128034,5,0x46008e036806d80e0⟩, ⟨0xd3709901e20eb06c03401920c005002641200860400138098020,40,0x116013007c816f02200238071010800c6033002b816e00d801c406580c8018a031805b8124024a03d009400f602680408098012e01e6023407f01230056048807e80f201c6005004b00b8⟩]
def os : List (Nat × Nat) := [(318,0x6f5c4c807d03c816c08203c01a808003e005), (319,0x3593a6e13203c41d60d0060026412c09104702201000790308164040005), (320,0x6b274dc26407883ac1a00c9060026412208704001840b2020), (321,0xeb070032414009104381840b2020), (322,0x364426507583501a00cf064830014009904382000f206102e0164040011), (323,0x1d60d806783341920a004f8264128087), (324,0x1a140a003ac18008002080e0040011), (325,0xd9103e01d60d8068033c1920c0050026410e08003c01c00b804801a808003e011), (326,0x1b2213283ac1920c0050026412008703081640a2020), (327,0x6c8f5900eb06c03241800b505002641200870308144098048), (328,0x37afac9d3703ac18008003c81840b2035010005002200c), (329,0x69b84ca0eb07003241400870308164098020), (330,0x9941f00eb07003241400870308164098020), (331,0xdbf6c8f53a1c807c836019208804381840a2011), (332,0x1babcbb88a433c0f907883ac1b00d0064830014009a048022010e020), (333,0x4ca0eb07003241400870308164098020), (334,0x1d60d8068033c1920a004f8264128087), (335,0x26507583801920a004381840b2020), (336,0xd6403f41d60d8064828013e099048021c0c2051), (337,0x35920fd07883ac1a00c90600280132096048022010007d03c81840bc059020808003e00c), (338,0x1ac9d3703f41d60c90600280132096048021c0fa06102c814404001f), (339,0x1fa0eb064830014009f04c825812008703e81e40c2059028808003e011), (340,0x4c80eb06e03241800a004c824010e07903081640a2020), (341,0x26407583241800a004c824010e06102c8144098020), (342,0x7583801920a004381840b2020), (343,0x69bb29221d07c83ac1800b504000fc07001f), (344,0x34dc0f9075836019a0c906002d41600a0048822010c080030814407e038), (345,0x3647a6e07c83ac1a00c902080fc062029), (346,0xd3703e41d60d8064830016a0a0048821810006102880fc070031), (347,0x13283ac1920c0050024410c06102c8144040019), (348,0x69b84ca0eb06c03241800a004c824410c08003c81840a2020), (349,0x1ac80e606402800eb070034019e0c90500244110080026010406a020), (350,0x34dc26507583801b00c9050026412208604001840a2020), (351,0x26507583801920a004881840b2020), (352,0x34dc0eb064830016a0a004802180f206102c814406a020), (353,0x69bb2920eb06001840b205101a8080032011), (354,0x1a6e13283ac1c00c905001840b2020), (355,0xd9187c01e20eb06483000c2059028810406a019), (356,0x35939490cc03e01d60d806002d4140099048020006a020), (357,0x13283ac1c00c905001840b2020), (358,0xdebe9b81d60c00400170082035010007c034019), (359,0xd3765244c80eb064830014009104001e00c205c0288080034019), (360,0x6a743980fd075834012204c), (361,0x13203ac1920c0050024410c06102c8144040019), (362,0xe603f41d60d0050024c12204c), (363,0x6eac1fa0eb06c028013e0990498244110061028810404001f), (364,0x9901d60c9060028012208603081640a2020), (365,0x9901d60c9060024010c06102c8144040019), (366,0x34dc140075830010004101c008003e011), (367,0x1a6e0da03d01d60bc05c02c8128034), (368,0xd3709901e20eb06c03401920c005002641200860400138098020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 318 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3341988cc26563299944ca053e29a94d0a6653129794a8a2e51228793809b84d725c92dc96a4aa23d91848ba45b226912c86241d1e70f1c7743aa1b80db86d63591ab8d2c68e3421a00b7059a2c614d0a505262901470a2450016306a832c13a09c03f0138052026 else 0x571ab2158eab9552aa65522a8e53aa9a54d0a67528a931496a3f50a282d40ea064fda7e53e69ef4f727ad3c89d54e5a60d2ee96b4a5a3a11ce8b344fa2250ba859427a11500c7fd3fb1fd4fe47df3e51eb4f4a7a43d19e50f1a78c3c49e0cece75135f9ac4d50672) else (if page<3 then 0x7513a61d2ae74738b941c9ee2970937d1bd0de56edb761baadcf6e7372db84dc16ddb6d9b68dad6d1b689b1cd8d6c33605ae4d6d6b635a9ac0d546a53501a54d0c68333e59eecf667ab3d199ecce660b2d5948c5b62d3165888c3a61cb0e1856c2a5f02e2d5f4af4 else (if page<4 then 0x93dc99a4c525f929c94a4a3247922c90a48324091f48f647923b91d48b244920b8d6467a31b1808b74512277125892443e2070f985cc2d216508783f419e08d0457e0befdf5af6d7b53da1eb8f3f7973c61e2ceff77e3bd5de8ef3778bbc1ddeee37623ad9d48ea3 else 0x2b795bbadd56b6b5559baccd652b13530a9353ba9b5484a3f51f28f3477a39d1ca8e346fa35d1968c7461a24d0e2855425a05502680f4069edcf627af3d69e94f4678f3c69df4ee674139b9c94e4670537d9bb4dd66e73719b84d9e6cd3649a8cb3e5952b5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 49, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 305) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg305 : ∀ k : Fin 1, 5299 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 5342 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (305+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 306) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg306 : ∀ k : Fin 1, 5342 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 5405 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (306+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg307 : ∀ k : Fin 2, 5405 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5462 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (307+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg309 : ∀ k : Fin 1, 5462 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5516 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (309+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg310 : ∀ k : Fin 8, 5516 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 5565 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (310+k.val)-5516) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 318) : 5516 ≤ seedRef (i) ∧ seedRef (i) < 5565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5516) := by
  have h := origin6Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5516 ≤ i) (hi : i < 5565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5516) := by
  simpa only [show 5516+(i-5516)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5516) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5565, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs307 : i < 307
  · by_cases hs305 : i < 305
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs306 : i < 306
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs309 : i < 309
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs310 : i < 310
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
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7]
  by_cases h : i<5565
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5565 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5565) hj
    change Sat f (wantedMask (i-5565))
    rw [q]
    exact outGood f good _ hj
