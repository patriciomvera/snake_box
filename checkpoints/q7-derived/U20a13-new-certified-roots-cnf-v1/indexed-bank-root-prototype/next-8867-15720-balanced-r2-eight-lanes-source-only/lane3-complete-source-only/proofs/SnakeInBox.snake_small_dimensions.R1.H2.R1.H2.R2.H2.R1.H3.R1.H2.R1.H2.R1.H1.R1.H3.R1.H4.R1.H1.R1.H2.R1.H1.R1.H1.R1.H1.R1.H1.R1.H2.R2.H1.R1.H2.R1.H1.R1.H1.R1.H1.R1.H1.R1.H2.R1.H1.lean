import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x108819409203500a0030010005, 0xdeb819409203500a0030010005, 0x6b204121cc07583400ca03500a0030010005, 0x4440e406a02c014009204400a0030010005, 0x36460eb05400e006a0300148030010005, 0xc8044012005, 0x148044012005, 0x4401a005, 0x19b808c015c07002000f8064022005, 0x26005, 0x6402a005, 0xd402a005, 0x4600f20490208080032005, 0x1a80a404a005, 0x26812408a005, 0x66e023009e04c01e4092005, 0x4400600200088038018008, 0x4400a00300100044018008, 0xcdc04601300380100058028008, 0x8c01e40b00350100064028008, 0x46006e035010007c032008, 0x9402a00d003801800a4048008, 0xd64e5dc2000f907583841b80d006082d01500990438104060008, 0x5200d00580280124088008, 0x1d60c8054024010e009, 0x8240b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x11a00d, 0xf806c02e00f, 0x11e00f, 0x19760490240024010, 0x104042011, 0x288134092011, 0x308144092011, 0x388144092011, 0x66e813c0920480104042012, 0x19ba04f026003c018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x2080e406a019, 0x16c03e01b, 0x66e013c01e, 0x3f810407e01f, 0xa0030010004101e00e0060020, 0x155050018008002080f8060020, 0x3ac1820b104f0184050021, 0x184082021, 0x69b82000eb07083601a00b504c824010e021, 0x19b804f0240114021, 0xeb0600260120021, 0x1b2307c03ac13c021, 0x6798150028, 0x2080e406a029, 0x960152029, 0x5f02e00fc04001f40e206502e0140078030, 0xb801f40e206e0340184092030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x162031, 0xda03d01780b805a8290128034, 0xda03d01780b805a82c8128034, 0xda03e41aa0bc05c02d4148034, 0xcf383ac168034, 0xd3703ac168034, 0x4ca034, 0xd3706642f00f007583a017c0b805a82c4132096048021c10007903a01a006c035, 0x3c80e406e035, 0xbc02000fe07903a01a006e035, 0x10407a035, 0x1f407a035, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0xdd58aa81f808003881940c2035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x99016a035, 0xdb03d817c0b805b829812c036, 0xcf383ac16c036, 0x4ce036, 0x3c8104072037, 0x99816e037, 0x6c8f5920eb070836413208003e81e40d0038, 0xbe03f010007d03a01c409a03c, 0x1f408203d, 0x15509c008203d, 0xbf03f810007f03b01b80bc03e, 0xbf03f810007f03d01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081c40c2041, 0x4081e40e2041, 0x35921fc07582040e2041, 0x6082e4162041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x9c0182041, 0x18a045, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x1e00eb04801840a2049, 0x3645ac703c81680b2049, 0x3881a40ce049, 0x3c81a40ce049, 0x21407581c40d2049, 0x1b2307581c40d2049, 0x7301d80d0066832818804c, 0x353a1cc075834018804c, 0x6b204420eb06a034019004c, 0xd6407301d60dc06a834019204c, 0x375626612c09382020fe07c83841be04c, 0x1560aa8520270133096049c04c, 0x4480c5056024011a04d, 0xa4419a04d, 0xd6481680ac054, 0x1aa055, 0xd7a6b1c1ac056, 0x3f81dc0ce057, 0x5e010007903b01d00d0058, 0x3645a6d06401840b4059, 0x1b2059, 0xd916bd41b405a, 0x1ec0ba05b, 0x3f81f40f605b, 0x1f40c205d, 0x1be05f, 0x10007903841a00c905c028013e099049022010e060, 0x6b242000dc06c03401700a004c825010e060, 0x1ac90f004001c20d8068033c140060, 0xf004001c20dc06c0340140060, 0x522060, 0x4081e40e2061, 0x4081f40e2061, 0x7382020eb070833c10e061, 0x7083741b2061, 0x70837c1b2061, 0x70837c1ba061, 0xa401c2061, 0x20503901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81c40de067, 0x1bd60ff04001d60e105f01c40de067, 0x1dc0de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0xd9189c04b024e08083ac1c20d906082000f2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0xdd587f01f40ec070836c18207c, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0x6eac3f810007d03b01b807c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x35939e607c03ac1c209e04c824010e080, 0x202081, 0xfe83ac1bc0dc06d833c1700a004c8238110087, 0x8743901c407583841ba0d80680324110087, 0x548264112087, 0x648264112087, 0x6482a4112087, 0x25c11e087, 0x6601b00b8050026411e087, 0x67827c11e087, 0x126087, 0x1fd08003e01e20eb07083401700a80500264128087, 0x27012706601b00a90500264128087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x31c12e087, 0x7381dc0d0067832812e087, 0x359222508003ac1c20d00648304132087, 0x1c806c03541a00cf0668324132087, 0x7381d60e1068033c13e087, 0x31c14e087, 0x67832418e087, 0x6b833c18e087, 0xd6487381d60e106a034019e087, 0x39c0eb06f034019e087, 0xcc03041520a004c8258128088, 0x6601f20e105c0264128088, 0x2aa12706601b00a9050026412c088, 0x3300c105a826412c088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x8741dc0eb068033c124089, 0x7041b00b8050026412808a, 0x1d608b, 0x4420dc06d02f01740a004f025012408c, 0x4420df06e02f01740a004f025012408c, 0x22106602b012008d, 0xcf037817c0a004f826812c08e, 0x7381dc0d0067832818c08e, 0x6c01800b105702b0150090, 0x6c01e00b105702b0150090, 0x6c01e00c005882b8158090, 0xf883ac1a00cf06082d4132092, 0x11083ac1bc0dc06b0350134092, 0x21d07703781a00cf06302e8158092, 0x8841e40e106f835019e092, 0x43a0f206d03581a8092, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x354132095, 0x136095, 0x1ba095, 0x13306d817c0b805b82c814c096, 0x384142099, 0x6082e416a099, 0x708364192099, 0xf004001c20de06e03601a0099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x7c83841b2099, 0x8841f40de06e036c19409a, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0x70837c19e09f, 0x5882a414e0a5, 0xd203ac1500a5, 0x7482c41520a5, 0x7a01f00e907303901900a8, 0x7883041620a9, 0x7883a41620a9, 0x1d60ad, 0x1d60af, 0x80830417e0b1, 0x8083c41820b1, 0xd902e81680b3, 0xd903ac16c0b3, 0x7b82fc16e0b3, 0x4ca0b4, 0x30417a0b5, 0x7c83d41aa0b5, 0x3ec0fe07b83981ac0b6, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x4e20c0, 0xab03f810007e83ac1c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0xe203d41900c5, 0x3e80fc07c03d41c80c5, 0x7a01f00f007483981c80c8, 0x7c83c41d20c9, 0x1d60cb, 0x1ac9070837c1a80cf, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0x3841ba0d5, 0xd6483841ba0d6, 0x3ec0fe07c03dc1cc0d6, 0x8083e41c20d9, 0x8083fc1c20df, 0xd4e89641d60e1, 0x8083e41e20e1, 0x8083f41e20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x408111, 0x410111, 0x418111, 0x422111, 0x42a111, 0x37ae111, 0x41a119, 0x37ae119, 0x428129, 0x408141, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x41a149, 0x428171, 0x37ae171, 0x41a179, 0x37ae179, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x46219f, 0x4421a5, 0x4621b1, 0x4421b3, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4581c1, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4481e1, 0x4501e1, 0x4381e9, 0x4401e9, 0x4521e9, 0x4381f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x43a1f7, 0x4581f9, 0x4381fd, 0x4421fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0xa444e2265, 0x522267, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x26408003ac1c20d806802e0140099048022010e021, 0x55426408083841820b1, 0x3ac1c20d006702c4120087, 0x1d60e1068033c1920b804c825011c087, 0xd883ac1c20d00678264128087, 0x13809901d60e1068033c132087, 0xeb070834019e0b5054827c132087, 0x7583841a00c00588264120087, 0x2000f907583841a00cf05a826410e060, 0x4001d60e1068032417009904a022010e060, 0x35380eb0640248120009, 0x4001d60e1068033c1820b5054826410e060, 0x35900eb070834019e0bc05c0278132094048022010e009, 0x6a702200eb070834019e0b804c82501200870388184060009]
def ts : List Step := [⟨0x1ac908003ac1c20d006783241820b50548264120087,22,0x6c00d7018c023c0aa00cb019805200a30158017c031407580fb021002ec07480e4020603a80c2818a⟩, ⟨0x6b243300eb070833c1820b5054827813209004381c40c2041,27,0x14c02880a901660264027808d011c03bc05880a80170030406880ce01a0048c093017d025803a407200ea016a05e80bb805f⟩, ⟨0x3ac1c20d005a82c4152099048021c082009,64,0x2360418027005201ea03dc080003d007c0438039007801b0035c08b0114011e023806600c402cc05940ab014f02aa05480a7014d029205140a3018e031a063009a017e013a05e80bb818b01f604200910124022402ec01e00e901c8040c0750064016a03e40c2816d009a05b0048018a00ca06040330186⟩, ⟨0x35900eb070834019e0c905e02e013c09904a0240110087,23,0x1dc03a00d701a4038405a015401c005540a90147029005140a300be019203ac07d8108024a049005d80e9⟩, ⟨0xd6406602900eb070834019e0c806082d415209904381a00a0008,17,0xf00e600600ab80ed00fe031006880d00248044800000e9016a01a40ba8129⟩, ⟨0x359010007803ac1c20d0067830417c0b5054826412008702080c0040008,51,0x24804a0096015605a40b40145028c064401d003900de017c04f017c014804f809e817e026604c409a0012004401a40c80008003e05bc0b8012702e605d40908122024a04ac052817602e805c809480bb00140000072010301d402d40c2818a⟩, ⟨0x3ac1c20d005a82c4152099048021c082020,61,0x11b020c013802900f501ee040001e803e021c01c403c00d801ae045808a008f011c0330062016602ca05580a7815502a405380a68149028a05180c7009d031a05dc0c9018f009a05b00b680900314061407c80fb021004880918124022402ec01e018101d2039008180ea00ca01980320186⟩, ⟨0xd6403ac1c20d006783241780b804c8250120087,4,0x17406400c100b6⟩, ⟨0x1d60e907083641a00cf06402a0132087,12,0x1980558070815e02be03e007680f00242048809280bb⟩, ⟨0x4e210007583a41c20d006783201780b805a82a0132087,24,0x2d80134048003f030e038407c00cc01ec05800ab014e029605200a28146017c06540908122024a02ec07480e4⟩, ⟨0x1d60e106802d4162099048021c082020,42,0x87803d01a403d8026810a02a805900a7014b02d805b80a401460178024005f01110310032405b00eb032c045c06e019300cc019407d80fc0242048c09200e9020603a806f01860176060c0720181⟩, ⟨0xd6409c03300eb070834019e0c805a82a41320870180080022008,27,0x480020021001e01cc0ab80c401da01fc05f80bd0248044804e00a501d203900060042030803cc0c2806902ea04a40040000⟩, ⟨0xfe03f81f80f807803ac1c2080038012406a02000f8030010005,29,0x7d013001b80360092003600080a0804c016002b80bf00a20148026c04f809d02420488092809c014a04b00bc817602e805c8094800c⟩, ⟨0xd6404041d60e106802d41620a904c824010e020,66,0x218045009602840378140015a02bc0bf0133026204d0009002303320440062016002ac05a00a40145028c0660004001f005405bc0b8012700d205cc0c5819402ea04840910124022404a4051817b0256029409280bb0014000001e00e4020603a8021018400bc065c05a80f9030a0604059010b0218043407e8186⟩, ⟨0x4041d60e106802d41620a904c824010e020,48,0x1180558044814500ec02f802800a0008a015008f004b008e05080a08173016002b80bf0099024e02740bd00a8016205dc0cd012e021a043008580b2025a04980be812c01d203900750042030801780cb80f9030c03cc0c28181⟩, ⟨0xd6409c02000f007583841a00cf06082d4152099048021c060020,54,0x4a8038015e01b404f011601220290066013e000602ac0bf015602aa05a00998130025e04d00a2814600240660004001f02de05c0035812700d205cc0c5819402ea027009480a302f604ac052812501760028072010301d400300210184000002d40c2818a⟩, ⟨0xd6489c03300eb070833c1820b5054827813209004381c40c2035,28,0x9e011005880530132022805480b3015002e0060808d011c03bc06700bf017a048c093017d025803a407200ea016a03cc0bd0177⟩, ⟨0x1d60e106802d41620a904c824010e020,54,0x3c807c0104015c02c0095012602c0024805a00f40458042008b0106016c06580cc015404280a8815602d005240a28146033a05100a1017e013a05e80bb819c02dc02400c5019b030a03e4090812202fa04b001e00e9020603a80c30042030801780cb8181⟩, ⟨0x10007583a41c20d006783201820b5054026410e040,34,0x8080e301e4041c082011601c203e006380cc02cc05800ab015000b605240a40145028c035005f019501f603f008400d50242048809280bb01d2039008180ea⟩, ⟨0xeb070834016a0b104c824010e020,39,0x36006b00c6011e04540aa00cb019805200a30158017402f806281940310060805b00eb033e045c07f00dc033c065c07d80fc0210048c09200e9020603a806f01860176060c0720181⟩, ⟨0xeb070834016a0b10548264120087,17,0x187021600b8019803602ee04780ba8173024e05c0018818501aa06040c301a0⟩, ⟨0x6b202000eb07483841a00cf05e02e016a0a804c824010e021,6,0x18019502e606500ba80e4⟩, ⟨0x8003c81c20d006482e014009f04c824810e060,2,0x5b0085⟩, ⟨0x2000eb07483841a00cf06082d4150099048021c082021,14,0xd18196004800bc033012502e204a005d800a000003a408180ea⟩, ⟨0x7583841a00b50588264120087,25,0x33017404440c1019f034805dc0d1011701fc03700d081a003060378075010301c803ec07e0123024802ec0c08186⟩, ⟨0x9383300eb07083701b00d4068033c18c0b80548268132087,15,0x38406f81570184036806780b9024a0490089012d024c02ec07480b5⟩, ⟨0x1ac812703ac1c20d006783241780b80548264120087,16,0x1c003840a28146034c039407380e60328032407580fb0210049409200bb⟩, ⟨0x359019807583841a00cf06403041700a904c825010e0300100050022008,22,0x900040042003c0398157018803b403f80cd017c0490089009c014a03a405a8008000001a40ba8129⟩, ⟨0xd6404001e00eb070834019e0c105e02e015209e04c825012008701e00c0040014,56,0x52006803f008302f40010055817e00ce04c009a0071002401e0035809001b0022006b00ed0232045407080cc02b805580aa8168028e05140a301a801f6042009281230224027005280e90010007c0b7800a000000a80b8012702e6062405d8069034e03cc0ba8129⟩, ⟨0x49c19807583841b80d806a034019e0b80548268132087,7,0x30c06781a6025a049807480b5⟩, ⟨0x22107583841b80d606a033c134092,3,0x37c0708125⟩, ⟨0x2000f007583841b80d606a034019e09a0438124060011,22,0x1d8023016002b00b38070013a05e80710118022c0454066015703560494091812602e805c809480bb⟩, ⟨0x6b202000f007583841a00cf06082f01700a904f026412008701e00c0040014,27,0x51407001aa0194045007701ac01ca039c07301a900d2069c07980fb02100490094801f02de05c0093817302ea002800000bb⟩, ⟨0x1d60e1068033c1820be054827c132087,13,0xe601b203340a5014702b6056006000f40174031c07480b5⟩, ⟨0x1ac808003c01d60e1068033c1820bc05c02d015209e04c824010e030,15,0x6b4023000c008205cc0ba802401760028000005e030804080b88128⟩, ⟨0xd6486601d60e106783041700b40548278132094048021c0e2041,28,0x8002c40240060013202a4059811a022602a005c00ef01dc03b403f80ce019a02f8091812602fa04b007480b5028205f80bd0177⟩, ⟨0xd9183ac0fa0710370184092030,5,0x3800e004fc0bf017a⟩, ⟨0x35921f808003f81e80eb07083601900b804f026412008704001f40e206e0308178082030,17,0x57014c00ac083802a016205c0093806a036205e0095014402fc02c00bd0177⟩, ⟨0x10007803ac1c20d006783041780b805a02a413c09904a024010e030,65,0x6a00d6010401b804a012602540d9010e021401c40b700c600f0020c04800d8010c02c006b00ed0232045808a808400aa032c0660061015405980aa015602aa05480b40149029005140a301b001f60420090812202460448096812602f004a80be812c017603a402f01840204027409f814202fc05e80bb81af⟩, ⟨0x7583841a00b10548264120087,30,0xd500ef028e03c40ac01570196044c07280e701cc06cc0d780f3035c03e4089003c030004b4093006400c4018c02f0184020406940c08186⟩, ⟨0xd9104001e20eb07083641a00cf06402a0132087,14,0xab00cc02c2045408b8118032a03b80768123024805d00b90129⟩, ⟨0x1ac807583841a00b104c8250120087,61,0x120266008809b8088002c046404d00e1022e03300ae016202ac051c0a40145028c02f80da806901b806500c180fb01f804940918124025203a40c0012d024c01880318186001c00800028007007800d402f01840204060402081a50010007c0b78170001402ec0000034024e05cc0ba81b4⟩, ⟨0x2000eb07083781b80d8068033c132087,4,0x2ba056407600cc⟩, ⟨0x3645ac7070837c1a80cf,3,0x46008a0115⟩, ⟨0xd6403ac1c20d00588264120087,39,0x6ac0770157036e03300dc00e501ce03980db0005000e002000f803502de00d00b80041024e05cc0ba817402e404a405d800a000000f00c00186025a049802f0184020406940c081b4⟩, ⟨0x6b242000f107583841b00d0067830417c0bc05c02d015009904a024010e030,68,0x1b4032000f00e80022041400f8107002e043807c001900e2031803c00d8003805b406b00900232045808a0115010e045c0bf80cb018e033006200ff02b805980b1016002a8034c0b28156029e05540a9014d028e05240a40145028c02f807d8108024204880918124022402ec005000001d201780c20102026805f80bd0177⟩, ⟨0x7583841a00b104c8250120087,29,0x16302b4045c065819501da03ac0dd00dc030603ec07e0123024800f00c0012d024c0190031006300bc061008101a5030206180da01b9⟩, ⟨0x3ac1c20d00588264120087,19,0x6ac0770157036e032c08980e501ce03980dd81b9030004080d28186025a049805d8181⟩, ⟨0xd4e073c2020eb07083601a00c005882a4120087,41,0xb700d001a400680a1026a05f809d013c004e04b8090011f01f403740a6015302b6056007d80fc024a0294094817b0256000001e0181006402c802b005d021204b4093002602e0049c0b981bc⟩, ⟨0x1a9c0e704041d60e1068033c18009804380c0040011,70,0x490001012e01a402c80580192020406d00800034007803d801d02f800440048013005602900bd0132026a050c057817e027604e809c8138027800b0014004202d400a80798114022a047404200c70198048409101240224028c0bd812b014a04940bb017402e404a4059005600ba04240968126001600180130170024e05cc0040000⟩, ⟨0x6ea823010107583841b20350100064028008,8,0x142005008e007f024a02940bd812b⟩, ⟨0x1a9c08083ac1c20d006002c4120087,39,0x6f406d81bf026a05f8021013a027805ac013812e024003740a6015b037c0018005801f004c05bc02b017000ba049c0b980fb01f804b409300bb0014000001e0181021200c80de00b2⟩, ⟨0x2800eb060027813008003f8104060020,14,0x12802b005000b4016005602e204a0021016a01e604b40930109⟩, ⟨0x1b2312c07382020eb070834019e0c004c024010e030,47,0x1d40538021002001a806480da003c0140009001100100054003001f005400980b7817000b801740e0804202d402c0079811d018e033007d8124022404b40930178025402ec0050000021200c80590134026c04f00bf017a⟩]
def os : List (Nat × Nat) := [(397,0x1ac908003ac1c20d006783241820b50548264120087), (398,0x6b243300eb070833c1820b5054827813209004381c40c2041), (399,0x3ac1c20d005a82c4152099048021c082009), (400,0x35900eb070834019e0c905e02e013c09904a0240110087), (401,0xd6406602900eb070834019e0c806082d415209904381a00a0008), (402,0x359010007803ac1c20d0067830417c0b5054826412008702080c0040008), (403,0x3ac1c20d005a82c4152099048021c082020), (404,0xd6403ac1c20d006783241780b804c8250120087), (405,0x1d60e907083641a00cf06402a0132087), (406,0x4e210007583a41c20d006783201780b805a82a0132087), (407,0x1d60e106802d4162099048021c082020), (408,0xd6409c03300eb070834019e0c805a82a41320870180080022008), (409,0xfe03f81f80f807803ac1c2080038012406a02000f8030010005), (410,0xd6404041d60e106802d41620a904c824010e020), (411,0x4041d60e106802d41620a904c824010e020), (412,0xd6409c02000f007583841a00cf06082d4152099048021c060020), (413,0xd6489c03300eb070833c1820b5054827813209004381c40c2035), (414,0x1d60e106802d41620a904c824010e020), (415,0x10007583a41c20d006783201820b5054026410e040), (416,0xeb070834016a0b104c824010e020), (417,0xeb070834016a0b10548264120087), (418,0x6b202000eb07483841a00cf05e02e016a0a804c824010e021), (419,0x8003c81c20d006482e014009f04c824810e060), (420,0x2000eb07483841a00cf06082d4150099048021c082021), (421,0x7583841a00b50588264120087), (422,0x9383300eb07083701b00d4068033c18c0b80548268132087), (423,0x1ac812703ac1c20d006783241780b80548264120087), (424,0x359019807583841a00cf06403041700a904c825010e0300100050022008), (425,0xd6404001e00eb070834019e0c105e02e015209e04c825012008701e00c0040014), (426,0x49c19807583841b80d806a034019e0b80548268132087), (427,0x22107583841b80d606a033c134092), (428,0x2000f007583841b80d606a034019e09a0438124060011), (429,0x6b202000f007583841a00cf06082f01700a904f026412008701e00c0040014), (430,0x1d60e1068033c1820be054827c132087), (431,0x1ac808003c01d60e1068033c1820bc05c02d015209e04c824010e030), (432,0xd6486601d60e106783041700b40548278132094048021c0e2041), (433,0xd9183ac0fa0710370184092030), (434,0x35921f808003f81e80eb07083601900b804f026412008704001f40e206e0308178082030), (435,0x10007803ac1c20d006783041780b805a02a413c09904a024010e030), (436,0x7583841a00b10548264120087), (437,0xd9104001e20eb07083641a00cf06402a0132087), (438,0x1ac807583841a00b104c8250120087), (439,0x2000eb07083781b80d8068033c132087), (440,0x3645ac7070837c1a80cf), (441,0xd6403ac1c20d00588264120087), (442,0x6b242000f107583841b00d0067830417c0bc05c02d015009904a024010e030), (443,0x7583841a00b104c8250120087), (444,0x3ac1c20d00588264120087), (445,0xd4e073c2020eb07083601a00c005882a4120087), (446,0x1a9c0e704041d60e1068033c18009804380c0040011), (447,0x6ea823010107583841b20350100064028008), (448,0x1a9c08083ac1c20d006002c4120087), (449,0x2800eb060027813008003f8104060020), (450,0x1b2312c07382020eb070834019e0c004c024010e030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 397 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3649b1cd8a69f33a99ccce466833097d0b7a5a72859414a04500275137493849623010ec8063d91e18ef872630417b0bd45e62e31600af053827711d08d040c1c30de06d835a1a30cb86202fa119087039c1960c306082d414008b03801bc09c042020810007e028 else (if page<2 then 0x4f4a75d3a49ce4e0a6f53409574a0a49924a921490246d2328c9464231918a8bc459a2a114e8a4441a1850b485942c215d08683e41b20c10528264119ffcfd87eb3f49f4cfa07bb3bd9d9ce8e74239d1cc8e467103871c20e0a6fa37c1bd8dbc6dc36c9b60da26d0 else 0x628b14189cc4d625b0c185cc2d60e3069832c13604af957c4bca5e4ae7973ab985c82e3d71ab575aaad4567cb3559a2ccd664b29592ac91644af9572ab6d5aaacd565ab29592aba5542a9d540a9e54daa65530a8e5412a05500a6c534292d484a2c505a7e53e69ef)) else (if page<5 then (if page<4 then 0x7b3bd61eaef457973be1deeeea75c3ad1d5ce8b73c39bdcb2e4e725b925c8ee46721b8d1c5adfc6fab7a1bcede56e936ddb6cdb36d6b6a9ae4d6f6b73505a6ed1d684b4219fece9660b2b194eca264eb26d92cc8364131fd8f8c7563731ad8d4c6062f31618aec56 else 0x8f547a233f1908c6c63231718a8b0c52628b13c89d44e627113789b449e247108883441620510188043f61f90fb87d43b21c90ce866c3321870a684ac252119081839c1b60d70698344136081029806bfe9fd6fea7f4bf9dfccfbd7d0be79f12f827be3dd9edcf6c) else (if page<6 then 0x9ae4d1a6853419a04cfe67b33a99cccde66b334999ccc664d3249914c4e61f30d9854be65d72e6972cb765a72ce965cb2a58f2b895b4ad65652b194e4a6e53529994c4a5e525288943c9ea4ef26d930c9724ad25491f48f246b234919c8ca463212906482e3fb1f9 else 0x13b99dc4ede76b3b49d9ceca7633b09d74e9e73f37a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 63, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 383) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg383 : ∀ k : Fin 2, 4935 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 4988 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (383+k.val)-4935) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 385) : 4935 ≤ seedRef (i) ∧ seedRef (i) < 4988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4935) := by
  have h := origin1Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4935 ≤ i) (hi : i < 4988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4935) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4935+(i-4935)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4935) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg385 : ∀ k : Fin 12, 4988 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 5050 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (385+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 397) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  simpa only [show 4988+(i-4988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5050, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs383 : i < 383
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs385 : i < 385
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<5050
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5050 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5050) hj
    change Sat f (wantedMask (i-5050))
    rw [q]
    exact outGood f good _ hj
