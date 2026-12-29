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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0xdeb819409203500a0030010005, 0x36460eb05400d406002900c8030010005, 0x6f5c4e0058028011004001900a0044010005, 0x44009e0300100044010005, 0x12805401a008203501800a4010005, 0x5200e406a03201600aa0500270124010005, 0x3ac1c006803001680b00500278124010005, 0x1b2307581a00b00500278124010005, 0xc8044012005, 0x148044012005, 0x8801c40a004100c8044018005, 0x337011004c02401140500180044018005, 0x4401a005, 0x19b808c015c07002000f8064022005, 0x1bd713801600a00290100064022005, 0x6f5f6fa27007c03ac0b00300100064022005, 0x4400e20500148080022005, 0x19b808c02600f205701a8080022005, 0x22005002080a4022005, 0x6402a005, 0x9382300580148080032005, 0xcdc04601300790248104040005, 0x1680a404a005, 0x1a80a404a005, 0x26812408a005, 0x3591a6d066032008a005, 0xa603300e206502e014009a005, 0x23008a03c812405202000c8028010006, 0x21d06302dc15209f047022010e006, 0x4400600200088038018008, 0x4400a00200088038018008, 0x6f5c4e005801800a404001900a0044018008, 0xaa84e011806082e415202000c805001e008, 0x4600b002000c8058028008, 0xcdc04601300380100058028008, 0x36fa0f807901c80b00350100064028008, 0x4600ae0470100064028008, 0x46006e035010007c032008, 0x9402a00d00380148098048008, 0x5200d00500248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x1d600b, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0x17807c02200f, 0x27807c02200f, 0x1f807c02e00f, 0xc405e00f, 0x11e00f, 0xcbb0240114010, 0x1880b4052011, 0x2080c4052011, 0x3880c4052011, 0x2080c405a011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0x388144062011, 0x288134092011, 0x28813c092011, 0x388144092011, 0x38814409a011, 0x38814409e011, 0x1b807c032017, 0x2b807c032017, 0x12e017, 0x66e0130018, 0x1c80d4052019, 0x2080e4052019, 0x1c80dc06a019, 0x2080e406e019, 0x3c8104072019, 0x2c8154092019, 0x2c815c092019, 0x3c8164092019, 0x3c81640aa019, 0xfc07601b, 0x16c07601b, 0x13601b, 0xcf02f814009f04d025811c01e, 0xcf037814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0xa0020008203e01e00e0060020, 0x3538110075832013c092048014009e020, 0x19b804c0240114021, 0x5480c4052025, 0x5a80e406a025, 0x14a025, 0x1bc0ce027, 0xd403a01700b0054829010e028, 0x22507583a01700b405802a410e028, 0x7042000f907583601920b805802a410e028, 0x33cc22507883601a00c905a82c010e028, 0xd403a01600a90530290110028, 0xd403a01700a90530290110028, 0xd403a01700b00548298110028, 0x13286a01d00b00548298110028, 0x6798150028, 0x4b2028, 0x5480e4062029, 0x1b2307581a4092029, 0x1a1405702b005c02c, 0x608104072031, 0x60810407a031, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3f81dc0ce037, 0x172039, 0xd37690417403a, 0x7a03b, 0x1f408203d, 0x15509380fa03d, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0x3e41e20eb06082a4140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02e0140040, 0x4e2040, 0x4081f40e2041, 0x6082fc172041, 0x2c812408e045, 0x2c8144092045, 0x1640aa045, 0x18a045, 0x5380dc05e028013c094046, 0x18e047, 0xd4e69b4190048, 0x1b2307581c40d2049, 0x1740b604b, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0xeb068817409e04d, 0x1740b604d, 0x1f40ba04d, 0xd646a6c19c04e, 0x19e04f, 0x1a2051, 0x1d60e003001680ac054, 0x1f40ba055, 0x1b2059, 0x17c0ba05b, 0x1f40ba05b, 0x1bab13809900f805b, 0x1ba05d, 0x1be05f, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x1d2069, 0x1d606b, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x4081fc0fa071, 0x1e2071, 0x1d6073, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0xdd587f02000f907582f016a07c, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac3f810007d03b01aa07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0x6eac1fc07e, 0x6520114086, 0xeb068033c18c0a604b0238110087, 0x6482a4112087, 0x7381dc0d00678328112087, 0x6b827c12e087, 0x7381dc0d0067832812e087, 0x5b82a414e087, 0x31c14e087, 0x7201f20d70680324152087, 0x67832418e087, 0x3300c105a826412c088, 0x7201d00d80648318188088, 0x7201d00d8068032418c088, 0xcbb652412408a, 0x1d608b, 0x7381dc0d0067832818c08e, 0x7381dc0de067832818c08e, 0x7401e00e00688330190090, 0x7401e00e00688338198090, 0x4500f206d03581a8092, 0x2d4132095, 0x8a01ec0de06c035c18c096, 0x6082e416a099, 0xfa077036c1a00cf066831813e09a, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x6f835c19e09f, 0x6f836c19e09f, 0x7f837c19e09f, 0x1ba0a1, 0x1a407202d01580a5, 0x7883041620a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x132893c38010006082f01700b0, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x3ec0fe07c03dc1cc0b6, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0x15509c01820bd, 0x6a83341920c5, 0x1c407203501980c5, 0x3641aa0c5, 0x3d41aa0c5, 0x68833c19a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x7883a41a20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x78834419e0cd, 0x3bc0fe070037c1aa0ce, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae17f, 0x440199, 0x43a19f, 0x46219f, 0x4421a5, 0x44a1a9, 0x4621a9, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x44a1c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4601cf, 0x4521d1, 0x43a1df, 0x4381f1, 0x4401f1, 0x4481f1, 0x4601f1, 0x44a1f7, 0x44a1f9, 0x4421fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x358e0e006d03581a8060, 0x4600b00380100064010005, 0x6f5c0880350148030010005, 0x1bd70758380182061, 0x10007883ac1d00c105c02c0140040, 0x364610007583401820b805802800e0040, 0xd91eb202900f1075834419006802c0140010005, 0xdeb84001d60e00608264120050, 0xdeb84001d60e006082a4132090, 0xcdc07382200eb068033c19209004380c0018008, 0x1bd7d91eb202000eb0648304150099048021c0a2005, 0x1ac811084001fa0eb068032017804c, 0x1bd7d91eb202000eb068033c1900c105402641240700260100018008, 0x6b204420eb06803201780b80540250098034]
def ts : List Step := [⟨0x6f5c2000eb0700304132090,49,0xc1017802e808e010d0280033406580e600e2002001c813f012a01b002000420082022409e800d00d204ec04b813a020e037c07000e901f603cc0508130025c03fc05b80c4002000dc000012b025803f80978131014403140500136⟩, ⟨0x37561fc08003ac0ba04d,5,0xb20128027807d00fd⟩, ⟨0x37ae1c108003ac1c00cf066031815208e04401c40c005001d808002800c,57,0x7b00ea029005480b1016c04cc03980d501a8034c01000a300b0014800f0030005e050804f80c7023604a008981140214043006f80e001d203e007c80fa01f603f4079810201f804c805081300002000005b80c4025604b007f012f0262028006280780120028809700ff⟩, ⟨0x6f5c2000eb070034419e0c906082a4120071,61,0xf400e802d4014809400e400c00948058019e034003f01430120030007780f7025c03fc05c80b7018801c001b006a00740090040003e002e040c07e810600ee04b4036803c01c0037c01a80220018012002e000f012e004001b8000025603140500141020a04b007f012f0262028809b00e9⟩, ⟨0x1a6e132870423010007c83ac1920b805802a410e0280100064010005,15,0x12c0398134017a0268034006301ba037c07000e9017201c80888115⟩, ⟨0x37ae10007583801a20c906082a4120071,73,0x2f0138014c04c0051002a009c0568145015e03240900128022c045003f007201a004a402c0059006602540a2007800ee04b4012006d010000f001f003a0154041806f80e001d203f0055810301fa04c808000a1026004b807f80b70188005c038003500440030024005c001e025c0080037000004ac06280a00282041409600fe025e04c40510136⟩, ⟨0x4602000f107583a01820b0054828008002000c805001e008,5,0x24026e020008180fd⟩, ⟨0x1bd708003ac1c00d10648304152090,74,0x5f00c200ce03b004100f600aa015c02b0054008e02680178026026801bc0370016028e034002c01190222048408701180066024809201220246025404800e301e203c007900a8028c00d80380022001e025c082810601f003e807d8101014204c009700ff002001700060037002e01200a08000017202dc062012b025803f809781310144028009b00c5⟩, ⟨0x7381d60d0067832411c087,4,0x18c030007d80f3⟩, ⟨0x37ae2700e084001d60e006803241700b005482600c003b014008002200f,50,0x59009c013c00bc029809800a2005401380ad028a01c80948059006602540a4811b0250044c08a010601f803e8055810301fa04c808000a1026004b807f80b701880040006001700900000095812c01fc04bc09880a2018a028001b0078⟩, ⟨0xdeb84001d60e006483041700a904801c40a0040,56,0x12002340a1011a025004700a48095006000cc02c00d000fc052803b812d00da00d801e803c00e00050011000f020a037c07000e9020603f409900a1026004b807f80b70188004002e000c006e005c0240141000004ac09600fe025e04c405100c5014004d80a40080⟩, ⟨0x1a6e13804601d60d0067831815209e04c02381100870128080028008,20,0x170011c05e802600e6017801480e400e404a402c00cf01be0380074810301fa012009600fe⟩, ⟨0x6f5c2000eb07003241820b805482400e2040,74,0x66009a01ce004c05d80d3017e032806880d2019c053000100eb010c01fc047008c011a045c09301190234047808f811d023805240600036012a02400108044008600fc0a58105020c03e407e00fa01f603cc08000a1026004b807f801000b8003001b80170090050400000b9016e0310095812c01fc04bc09880a2014004d8062814801d4020008180fd⟩, ⟨0x4400e20200088038018008,3,0xfc0108022⟩, ⟨0x37ae10007583801920c105482400e2040,25,0x24029a0200083010301fa005c0a7000c009001700a080100000028001b812b025803f80978131014404d80628105⟩, ⟨0x6f5f37019e050026813008002080f0070030010005001e008,10,0x2c0055006801f0023805a004c04180840036⟩, ⟨0x1bd708003ac1c00c906082a4120071,68,0xec019805e80dd00e602b4026004d0094054002f8002010c020403c808e01180234057810f02220468094011f023a04700a4809501200110021803e001c053c01b014e020a037c07000e901f403cc09900a1026004b807f801000b8003001b80170090050400000b9016e0310095812c01fc04bc09880a2014004d80628148⟩, ⟨0x1ac808c04001e20eb06803241820a9043810004001900a004401e008,20,0x66016004a80d00292051c01b012e01fe04b007f012f0262037008d812201c4036007d00fb⟩, ⟨0x37ae10007583801920c105c02a4120040,66,0x4c00850022006009a806b00ce02f4039802900e400c403d012900b0033c05800d001ac04dc06f80e001d2040c07e813201720370088812401c4036007d00fb010000840a900a802a20284098012e01fe04040a40017016e0310083005c001801200a08105002000dc000012b025803f80978131014403140500136⟩, ⟨0x1bd708003ac1c00c906082a4120040,33,0x59025201140720073004c036406d007602a6020008300df01c003a408180fd00b8003001b801700900504000012b025803f80978131014403140500136⟩, ⟨0xd6407382200eb06803241200870180080010005,13,0x950278001c09700ff002000dc095812c01fc04bc09880c5⟩, ⟨0xdeb84001d60e00648304152090,53,0x65017c035c0618064013404d0037003902aa055008c81110236044009201220246038806e00d8015005440a400b9020a041806f80f801f403ec08080a1026004b807f80b7018801700060048028200000500037025604b007f012f0262028809b00c5⟩, ⟨0xdeb83ac1c007d030012407602000f8064018008,19,0x94023004f013002640180031020c005c000012b025803f80978131014403140500078⟩, ⟨0x6f5c0fa05b01d808002800c,4,0x5e02700298078⟩, ⟨0x3ac1c006002d0164092019,3,0x260027804e⟩, ⟨0x6f5c4e00eb07001f40d0060028013809203b0100064018008,27,0x2600140009005a05640ac000400e404a402c8157020c042405300ab020603f400b8000025604b007f012f0262028806280a0⟩, ⟨0x1bd715607002000eb07003041700900388140092040,57,0x1590058024c00e009100e800a4018005801a0038403f00f7020c042400b80ea00e002280508130025c03fc035001400ee04b4036803c01c0037c01a800f0044003002400100000028001b812b020a01700a080c5025803f80978131014404d807480720254020008180fd⟩, ⟨0xdeb84001d60e006883201820b804801f00e2040,19,0x32005781200250045808a015b016a04c80508130025c022409880a2026c03fc04b80aa⟩, ⟨0x6f5c2000eb07003441900c105c02400e2040,41,0x159001405680ac015c00ee04b4036803c0114037c07000e9014204c00970017011203fc0400035001e008804b800c0090004000000a0006e04ac082805c0282031409600fe025e04c40510136⟩, ⟨0x1bd7d9189c02000f107582e015208702801240880310100064022005,17,0x112024a018407180de015a017402f80500004001807d00fb0020003000b8070⟩, ⟨0x1bd708003ac1c00d106082a4120040,51,0x14009c80ad014a01f40a380d000b6025407a801d02bc02a00ae802400e000880078097020a04180848101020603f40508130025c02dc062001000b8003001b801700900504000012b025803f809780c5014002240ab0131014404d807f8080⟩, ⟨0xdeb84001d60e0068033c1900c105c02400e2040,56,0x11000ac063001c023604f8089811402b602d005a815a012c042407d80f3026403a8040010301fa02280508130025c00d803b812d00da00f007000df006a003c021008901fe0538006004800b805040080000014000dc095812c01fc0314082812f0262028809b00e9⟩, ⟨0x1bd708003ac1c00c105482400e2040,62,0x9400ae01c804500ac00ad025201f80ac805000b20340005803300b602540b00077025a01b401e003500e00090007814e01140108082810601be03800748132014204c0097001000b8003001b801700900504000012b025803f809780c5014002240ab0131014404d807f80ea0100040c07e815f⟩, ⟨0xdebec8f59010007583401900c105482601200870380140080005,35,0x23400e801c027005780120022001e0414083010301fa004002e000c006e04ac0628017009004b007f012f011204c407f80800234048c07100d80150040407d00fb⟩, ⟨0xdeb84001d60e006082a4120040,44,0x1c8036409501380208023409f00900080058808d012301c40360054016102be03a804000fa01f6040408180fd014204c00970000016e03100500037025604b007f012f018a050404481560262028809b00ff⟩, ⟨0xdeb84001d60e006082a4120050,61,0xb30158018809401580248048c03b80e3025a056406f006d026802a001d806e006a01c000b000e0044003c08280df01c003a407d00fb020204c805b80c40020003001b80170090036c056801902c602240ab005c02820418000012b025803f809781310144031405000a1026c04c009700ff⟩, ⟨0x6f5c2000eb0700304152090,46,0x7400ed01dc0238093808f0234049009180de01c4036004800a80080010804b816401b602b400c81630112055808300fa01f603cc08080a1026004b807f8000014000dc095805c0282031409600fe025e04c40510136⟩, ⟨0x1bd707583801a20a804c02400c0049,68,0x10e025403000f50054020c0480049003604d404d808b012601c8017809d00a6056003c007702b204b4009006d0150020001c003500280058011000f012e0414083810b01be038007481010264017003600a30006004003480170018012000000a0006e04ac09600fe025e04c405100c501f2040807e00f8014204c009700ff⟩, ⟨0x4400e20490148080022005,2,0xa0042⟩, ⟨0x1bd713804001d60e006802f01300900300140092029,47,0x390057009d02b001dc094012d024601b40538159007000d403800120044003c06f80e001d204c80080017015a007c0008106001800b802400a1026004b807f816700b800dc000012b025803f80978131014403140500105⟩, ⟨0x6c8c2000eb06803341820b805801c0098040,5,0x11a011a048c09c00a7⟩, ⟨0xdeb89c01d60e005401800a20490180080032011,40,0x25a01b403b803202b0016400d009d025200080390159010800140118021020a037c07000e9020603f409900a1026004b807f80100018005c000012b02580314050006901fc04bc09880a2⟩, ⟨0xdeb84001d60e00640304120040,47,0x4a808200e4027c03940918169014e01c00b50090008005a00750080020603f4056801f00020418006002e00900284098012e02cc059c04480ff00d2059402e0141006e0000095812c01fc04bc09880a2018a028009b0105⟩]
def os : List (Nat × Nat) := [(321,0x6f5c2000eb0700304132090), (322,0x37561fc08003ac0ba04d), (323,0x37ae1c108003ac1c00cf066031815208e04401c40c005001d808002800c), (324,0x6f5c2000eb070034419e0c906082a4120071), (325,0x1a6e132870423010007c83ac1920b805802a410e0280100064010005), (326,0x37ae10007583801a20c906082a4120071), (327,0x4602000f107583a01820b0054828008002000c805001e008), (328,0x1bd708003ac1c00d10648304152090), (329,0x7381d60d0067832411c087), (330,0x37ae2700e084001d60e006803241700b005482600c003b014008002200f), (331,0xdeb84001d60e006483041700a904801c40a0040), (332,0x1a6e13804601d60d0067831815209e04c02381100870128080028008), (333,0x6f5c2000eb07003241820b805482400e2040), (334,0x4400e20200088038018008), (335,0x37ae10007583801920c105482400e2040), (336,0x6f5f37019e050026813008002080f0070030010005001e008), (337,0x1bd708003ac1c00c906082a4120071), (338,0x1ac808c04001e20eb06803241820a9043810004001900a004401e008), (339,0x37ae10007583801920c105c02a4120040), (340,0x1bd708003ac1c00c906082a4120040), (341,0xd6407382200eb06803241200870180080010005), (342,0xdeb84001d60e00648304152090), (343,0xdeb83ac1c007d030012407602000f8064018008), (344,0x6f5c0fa05b01d808002800c), (345,0x3ac1c006002d0164092019), (346,0x6f5c4e00eb07001f40d0060028013809203b0100064018008), (347,0x1bd715607002000eb07003041700900388140092040), (348,0xdeb84001d60e006883201820b804801f00e2040), (349,0x6f5c2000eb07003441900c105c02400e2040), (350,0x1bd7d9189c02000f107582e015208702801240880310100064022005), (351,0x1bd708003ac1c00d106082a4120040), (352,0xdeb84001d60e0068033c1900c105c02400e2040), (353,0x1bd708003ac1c00c105482400e2040), (354,0xdebec8f59010007583401900c105482601200870380140080005), (355,0xdeb84001d60e006082a4120040), (356,0xdeb84001d60e006082a4120050), (357,0x6f5c2000eb0700304152090), (358,0x1bd707583801a20a804c02400c0049), (359,0x4400e20490148080022005), (360,0x1bd713804001d60e006802f01300900300140092029), (361,0x6c8c2000eb06803341820b805801c0098040), (362,0xdeb89c01d60e005401800a20490180080032011), (363,0xdeb84001d60e00640304120040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 321 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x19f8cf867433819b8cd866a3321900c185f02e61700b7c4fc27c13c09a83fc1fb0fb07ac3cc1df0ec87343941c30da86c83621750a9852427e13807e03e81e20d306302e016c0b0054029c14c09304602280ec07503681b00d606602d015408a03e01c80d4052027 else (if page<2 then 0x45e22dd16289243e21c50c883841b20b0fd67d73e79da4ebc72c38b9c34d0c657318189cc4c61d30d9844c20609303180cc045cd2d39678b1c56c29493cc92c494244922090e46922f117487243621990c885e42d21510948464121f20f1078634b1a40d10684341 else 0x6abb549a9ad3969a33e19eccd966232698dec6d635b1958bec5e62eb131844c206062ff57f6bf25f7af19752b975bbad11686b2357b2b8557eab6559aaad4e2a55529a88541a9e74f227593a69cf4e627153809be4c0a5bd29c93a491a48923890d483a3e91b28c9)) else (if page<4 then 0x8fbc7d63e51f18f847be3c31d98e0455e29914a8a1449e24712188fc4061ff0fa878c2fa15f09083ec1b60d506782040fe06d03480ec009ff8ffb7fa3fc1fd0fe47d4be49eeef757ba3dc5edaf667b1bce9e3eeee766ba89cc4e60712388dbc2dca6c9b641b06d5c else (if page<5 then 0xb64db22d8d6c1b5fdadad5f6a5b4859c6c8b5ceabcd0d2853428a13d096843418a0b4ffa7db3da9e7cf267813bd9de4eee73b3949c84e3a71b38c9c5ce1a6f736e9b64daa6d33689b3cd0a67f3329984cae64d3069564a9652f28492bc8f646121b90bc82a3f91f9 else 0x16ca))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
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
theorem origin5Pg307 : ∀ k : Fin 1, 5424 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5567 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (307+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 308) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg308 : ∀ k : Fin 1, 5567 ≤ seedRef (308+k.val) ∧ seedRef (308+k.val) < 5629 ∧ seedMask (308+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (308+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 308 ≤ i) (hi : i < 309) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg308 ⟨i-308,by omega⟩
  rw [show 308+(i-308)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5567+(i-5567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-5567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg309 : ∀ k : Fin 1, 5683 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5737 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (309+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg310 : ∀ k : Fin 2, 5737 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 5791 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (310+k.val)-5737) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 312) : 5737 ≤ seedRef (i) ∧ seedRef (i) < 5791 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5737) := by
  have h := origin9Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5737 ≤ i) (hi : i < 5791) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-5737) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5737+(i-5737)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-5737) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg312 : ∀ k : Fin 9, 5791 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 5835 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (312+k.val)-5791) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 321) : 5791 ≤ seedRef (i) ∧ seedRef (i) < 5835 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5791) := by
  have h := origin10Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5791 ≤ i) (hi : i < 5835) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-5791) := by
  simpa only [show 5791+(i-5791)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-5791) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5835, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs309 : i < 309
  · by_cases hs307 : i < 307
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs308 : i < 308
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
  · by_cases hs310 : i < 310
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs312 : i < 312
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State11]
  by_cases h : i<5835
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5835 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5835) hj
    change Sat f (wantedMask (i-5835))
    rw [q]
    exact outGood f good _ hj
