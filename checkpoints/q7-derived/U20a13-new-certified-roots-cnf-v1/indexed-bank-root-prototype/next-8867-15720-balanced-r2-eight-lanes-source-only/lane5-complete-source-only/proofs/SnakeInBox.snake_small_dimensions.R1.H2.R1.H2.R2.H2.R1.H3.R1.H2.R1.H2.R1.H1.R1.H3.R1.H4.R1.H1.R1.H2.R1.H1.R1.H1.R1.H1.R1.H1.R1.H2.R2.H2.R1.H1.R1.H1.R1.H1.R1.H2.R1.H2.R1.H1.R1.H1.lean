import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x9002800c004, 0xcbb002800c004, 0x6c9358e0ba05702b011405a02b0150024004, 0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x3901a80b0050024811006a02900a0030010005, 0x5200e406a03201600aa0500270124010005, 0x34012005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x6f5c0be05c02c00f007002000f8064028005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0x9382300580148080032005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0x6b241d60e006c82640c20500248104052005, 0xd6483ac0b40580280124052005, 0x6b274de19807c83ac1700b5050026412208802c0140052005, 0x2a812408a005, 0x148064012007, 0x2480a4012007, 0x9c01e007, 0xf806402e007, 0xa401a00b00500278124052007, 0x27812408e007, 0x46007002000c8058028008, 0x4600b002000c8058028008, 0x4600b00380100064028008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x5200d00580280124088008, 0x112009, 0x1d600b, 0xba00d, 0x5380bc050027812808c00e, 0x32ec013, 0x6c93592013, 0xd4032015, 0xba015, 0x4f817c03e017, 0x19ba04f026003c018, 0xca483ac130018, 0x66e0130018, 0x1c80dc06a019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x33700eb06f03701b60a004c824410e01e, 0xcf03fc14009f04d025811c01e, 0xcf037817c0a004f825811c01e, 0x66e013c01e, 0x49e01e, 0x16007001840b8058028013c04001f, 0x6c8b58e16007002000c205a02c014004001f, 0xd6485801c008002c014004001f, 0x30817c0ae01f, 0x30817c0b601f, 0xa0020008203e01a80c0052020, 0x3e01d60a8048810407c020, 0xb0038010006102d814009e020, 0x6b241c008002c01580a0020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0x36fa0f807903800fa07203081600a0020, 0xdd583f01c008003081600a0020, 0x359216008003ac1c00be04001600a0020, 0xb0038010006102f01700a0020, 0xcf466e4150028, 0x6798150028, 0x388104062029, 0x1c80dc06a029, 0xd9183f01d60710280134082029, 0x1ac907c03ac1c006102c0140082029, 0x348194092029, 0x1b2307581a4092029, 0x36a5b2307581c40d2029, 0xf807803ac0d2029, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608204082031, 0x162031, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0x1f407a035, 0x7a82e416a035, 0xcf383ac16c036, 0x4ce036, 0x608204082039, 0x172039, 0x60820408203d, 0x15509380fa03d, 0x60820408203f, 0x17e03f, 0xe004001820bc05c02c0140040, 0x4e2040, 0x4081f40c2041, 0x4081fc0c2041, 0x1d60c10588244102041, 0x1ac907e0380102041, 0x6082fc162041, 0x6082fc172041, 0x6082fc17a041, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x3081640aa049, 0x3081640ae049, 0x1ac903081680b2049, 0x3c81840b2049, 0x2d813c09a04b, 0x6a742000eb06802440f804c, 0xeb06e033c19a0a0048822010e04c, 0xe603b01b80cd065031011804c, 0xfd075834019a0b0050024812204c, 0x7e83ac1a00bc050024c12204c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x1840ba04d, 0x3881b40ca04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x30817c0ae04f, 0x5801c008003081780b0050, 0x1b22d6381680ac054, 0x3c81840b2055, 0x1840ba055, 0x17c0b2057, 0x1ae057, 0x4081840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x1f40c205d, 0x6eaf59010007582f014009a04a02440c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x4081fc0c205f, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x1d2069, 0x1d606b, 0xd9184001d60d0058024810c070, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1d6073, 0x7e82040fa075, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x1f2079, 0x6eac4b0100075833c1920a0048822010e07c, 0x10007e83c41d60d0058024411007c, 0xdd587f02000f907582f016a07c, 0x7f02000fd07c83ac16a07c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0x6eac2000eb06f03041780b805b82c014007e, 0x6eac2000eb06f030417c0bc05c02c014007e, 0xab052024e07c830417207e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x38c0e606b033818e086, 0x4c8244112087, 0xff06d830417009f04c8250122087, 0x4001fe0db06082f01700b004f8264122087, 0x3ac19e0c90580280122087, 0x4f826412e087, 0x6601b00a004c8258128088, 0x648264122089, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x6401a00b0050024411c08c, 0x33412208d, 0x1ba08d, 0x12706781bc09f04d025812208e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x304142091, 0x788304162091, 0x68833c192091, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6c93592093, 0x6601b00b8050026412c094, 0xda03d01780b805a82c8148094, 0x8841fa0f907202f01700b505902b0150094, 0x2d4132095, 0x7c8304172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x1ac907c83681b2099, 0x7781c00df06d035819c09e, 0x49e09e, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x2700e003fc1fa0c105f02f01700a0, 0xd203ac1500a5, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x6082fc17a0b1, 0xd903ac16c0b3, 0x4ca0b4, 0x7c83041720b5, 0x7e83e41ea0b5, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x7f83dc1be0bf, 0x7201d00d8068032418c0c4, 0x1c407203501980c5, 0x7c83c41d20c9, 0x1d60cb, 0x3741b60cd, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0x7c83dc1d20d9, 0x3f41ba0db, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x7c83dc1ea0e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14f, 0x37ae161, 0x37ae171, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x45019f, 0x46219f, 0x44a1a5, 0x43a1b3, 0x44a1b5, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x44a1c9, 0x4521cd, 0x4521cf, 0x43a1df, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x43a1ff, 0x4601ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x1acb, 0x3755b23, 0x1b25, 0x36f5b4f, 0x1ac913808743801b408003f41f20f407583781b80c105c02d414807e, 0x2ac1550a404e025807f83301820bf, 0x6eac2000eb06f030417c0bc05c02c00fc040, 0x9c04b01fe0b004001fe0f6075838018207e03081600a0020, 0xd6483ac1820b005002040e2061, 0x15507002000c105c02c0140040, 0x6eaf37021d08003ac17c0a004d02580c205f, 0x37ae0eb0700304152061, 0x37561fc08003ac0c205d, 0x6eac4e010007f83ac1bc0c105c02c014009f, 0xeb05a026002a005, 0xca483ac150028, 0x6df44e00eb070030417209903081600a0020, 0x1ac913807f02c0100075838017807103081600a0020, 0x1ac903f81840be054, 0x6f5c1d60e006082400c2050, 0x37ae2aa13809900be05c01a808002800c, 0x6eac3fc17008003ac1820b104882000e206802f8140082020, 0x1ac912c04001f20eb0700360182099048821c102061, 0xdd587f02000f907582040e2061, 0x37afac908003e41d60e006c03041320910408184052005, 0xd648a402000eb06c03041500a004081e00e2061, 0xdd58aa838010007c83041600a004081840b2040, 0x2000eb06c03041700b004c824410e040, 0x1b7dd3704d02000eb06c03041600990488100052005, 0xdd5eb202000eb06482440c205d, 0xd91e6e04e010007583041600a0030817c0b6059, 0xdd5edf75919490b004001e20eb070030415009904882000c205f02c8140082020, 0x6eaf59010007583601920c105c028013208e044021c0c205f, 0x37afa6e07803ac1820b905882a013205f02e00a4040005, 0x6eac52027012c07f02000eb06082fc0fc07c, 0x1bd7d370a402000eb06c0304150099048821c1020780388184052005, 0x1bd7dd5e9b852010007c83ac1b00c906082e01620a804c824410e0810308140052005, 0x375610007c83ac1820b005002040e2061, 0x64019a0c90580280122088, 0x37ae100075838018206102c8140040005, 0x6f5f592100075838018208003081640a0020, 0xd91eb2052027012c03ac1920c105f82f012609104001f40e206d03401840a0030]
def ts : List Step := [⟨0x1bd708003ac1c00c906082c413208003081640a0020,56,0x12c01f404b807902e202a00bc006401da05900ac8143027e04800908047017c05b005f810302380410082814a021c03a0064808902a0034406800cf000a051c0a4010c029605340bb805300a40140089810902bc056804e00ca02c4042c00301760184044802a811d⟩, ⟨0xdeb84001d60e006082c413208003081640a0020,47,0x32006300370070049401e8092024001f802380d70080022806d8002014401bc038007200da05e408e00e901d403d80a6014a021c03240b100890216001801400d101a0033c0028147029004300a5814d02ee03080bb0151⟩, ⟨0x359016008003ac1c00a004882000c20590280080032004,42,0x9a8126018e00d406400b3006e032c045803d012401f8023804002d800080368033006400c407480ea01ec042007e814c029404380a8010b000c00a006880d0000a051c0a4010c029605340610151⟩, ⟨0x19b80e004001d60c1058028013206102f8164080004,22,0x4180a20004036c0b6815800c803a407500f6022804280a6014a021c042c00300c20050051c0428151⟩, ⟨0x6f5c2000eb070032418208003081640a0020,59,0x15806c803e0098012804e003f00d601a80b7017c00f205d4031012f023c056409201230240048402380be02d802fc08c80e901d403d8082011202940438044815e02b40540087810b000c034406800cf01a400140a380c202f400bc0bd81760192058808e01480218052c0a68177⟩, ⟨0x37ae100075838018208003081640a0020,49,0xc8018c00dc01c0125007a0248090007e008e035c020008a01b60008051006f00e001c8036817d005e05ec06780d001a200140140147029004300a5814d02ee047007480ea01ec05300a5010e01920588044810b000c05d80610151⟩, ⟨0x1bd7d648a402000eb06082a012208103081640a0004,54,0xd0027004401cc00e801900e201fc03d006e00ba015004c00ce019a03300b480ec01d6032809c012c0296027005b0003000005a006b0029022e046c07480ea01ec041c08400250224045008500c9011200100af0150010e0288044010b000c03080a78151⟩, ⟨0xd9184001d60c105902c415009404882040f0061,22,0x6c00f00142039c077812a025005180a000ad01f0059804a00640138019c0650112022804280a800a2⟩, ⟨0xd9184001f20eb07003681b00d606082c013209604a0244102061,35,0x38807200b201ca033808300f701d8026c05500ab016604e80a18136027e01940330123024004840ac00c101ae036c061010702100450085009c02e805400648112⟩, ⟨0x1bd708003ac1c00c103081640a0020,82,0xd8037003c032005c002a018603e802b00c501f6029c05480a80156017403281690260047c0998132026204fc09e013b027204dc09c00ec019803f00368018006200bc0c0809c02e8060006a00d301a4033c06800d5000200140a381480218052c0a6817f014402200bf015002bc042c003000402ec0224081811601d203a807b00c2020804140838108004a04380890114021405680648162⟩, ⟨0x1ac912c05802000eb070030416208003081600a0020,18,0x79808e01e801900598069007005400b08046007605380818114021402040420043⟩, ⟨0x1b23d6405202000f007582440c205d02c0140052005,24,0xd801d8011800c026801b40a0805002d8056c04e0150020e03f408901130212023c0a680c400f201f00a5010e⟩, ⟨0x6f5c2000eb07003041620800308140040005,36,0xea02e403f0011010000e005b80820074042c0c200490218052c03c814d0306032808b011a018405300a5010e01d0056806481620102023c045008400f8010c08e0182⟩, ⟨0x6f5f59210007583801820800308140040005,54,0x6c00a101b400b405800a301de004007900b40090039c05900ee01e600dc0950128028604f409480f401c8050009f00f70166056c0228086007005400b08041008c00ec0a70103022c0414084010a02920434074015a0124020404200ad0118010c08e0182⟩, ⟨0x1b23d6405202000eb070030416009104001840ba05802800a4040005,12,0xee01e007b80cd008a06100a800c900f201f00a5010e⟩, ⟨0x37ae10007583801820800308140040005,35,0x1d405c807e0022020001c00b7010400e80858187009204300a58079029a06180c28116023403080a6014a021c056806481620102023c045008400f8010c08e0182⟩, ⟨0x1bd708003ac1c00c104001840a0020,21,0x8d01ac033c06880b5027c03dc0ad804502a0042c00300040310010c08e00c2019205880c10151⟩, ⟨0x359216008003ac1c00c105882a012208103081600a0020,39,0x3fc0a9815401f20398073815601e00284098012a0250050c0778142028004f80a30160014402cc05580ad01f0024c04a809400c8027003380ca0206044808a010a01d003240a8014e⟩, ⟨0x6f5f593a6e08003ac1c00c104c81840be05002000a4040005,42,0x80804401d805580b8813a028604fc097012b02580554031815f01f005ac0320103023004240838108013e045008500e8021e02700ab818a0304056808e00c902c4044804900b3012006240a8014e⟩, ⟨0x37afac9d3704001d60e006082640c205c02800a4040005,43,0xe403f803700da033805d8014014a03dc07080de01b6059c0340065009a062c0598090008404380a8009c02ae06280c1015a02380624064814e022402e405b80c0028e052008600d6018405880a78151⟩, ⟨0x1bd7d64e9b82000eb070030413206102800a4040005,34,0x3d006d019a033005280ab002a01f0046008a031802e405b80c0028e052008600c2021c03580a8009c02ae06280c1015a023806240648162029c04480a78151⟩, ⟨0x6b274de25808003ac1c00de06082c013209103f01840b005002000a4040005,31,0x5802200ef017205c40a28122016c04fc071812d025805700aa806302be03e003201030184042404f81140214032406b010f016605400a70151⟩, ⟨0x1bd7d6484001d60e006082640c205002080a4040005,10,0x37001401bc059c0268162030406240c6814f⟩, ⟨0xdebeb242000eb070030413206102800a4040005,26,0xc70090012401080ad813f0258018c0af80f800c8063c0c68114021403a00648150021e05380c50189030405880ad011c⟩, ⟨0x6eaf6fa25808003c41d60e006f0304160099048821c0fc06102c0140080020,26,0x80804401d802c80b8813a028604fc097012b025802bc0b5006302be03e003201030212041c084009f0228042806480b3⟩, ⟨0x3593a9dcdc05802000eb0700304150099048821c10206102e01600a0020,27,0xe403f8034020403380708165014a00fc034006100ca06440480092008403a00a8010f0138055c0c500c9029c044805c814f⟩, ⟨0x6f5f59210007583801820990308140040005,27,0x33403d007400f802300c9014b016e04300af004800920640061010d0138055c0c5018202b404700c480c902c40538089014f⟩, ⟨0x19e608c02a013005f02c00a4040005,9,0x1f0058003c005003801c600bc0088148⟩, ⟨0x4600be0580148080032005,7,0xb001c00e3003e003c008000a⟩, ⟨0xdd5ea742c010007f83c41d60e006082e016009804881840b80580280100040018,21,0xce00fe03ac01c813a005a04b80ae0063020e04200a4810d0192024802100f800c80450085014f⟩, ⟨0xdd5e79c4e013407f83ac16809804080e0052005,11,0x280007011500b202b00a3015d00ae03bc08a010a⟩, ⟨0x1bd7d6484001d60e006081840b805002000a4040005,51,0x3340aa00eb016204e80a18141027c02a802d0058015802b402200f0032e01780cb00640206046008481070210027c08a010a01d0043c04e0157031403240b10112012402cc048018902a005380a5810c0328064c0ad0195008404700c10116⟩, ⟨0x1ac9d3785801d60e0058028012208703081700b0050014808003e005,9,0x6e0178005403f803d007201080a5814f⟩, ⟨0xdebeb242000eb07003040c205c02800a4040005,36,0x15e0390058002d0070066407b80ad016e01a0032804d005c06600ca810c032802cc04800920084040c08b00c2029204340648150029c06280c4818202c4056808e0193⟩, ⟨0x6f5f592100075838018206102800a4040005,28,0xf401b406680cc01d604e80a0801502b601f0045019a020e042008701500138055c0c5018202b404700c480c902c40538089014f⟩, ⟨0x6f5f7579e7cdc09c02000eb06082e01600a003f01f40be05c02c0080032005,16,0x6001600068060028a016c01b80e3015c05700078092016603e008a010a⟩, ⟨0x1bd7cf389c01f20eb06082e40be05c02c0080032005,11,0x58c004805701de0080078005e022c0450085000f⟩, ⟨0xdebeeaf3cf9b814809602000eb06082e01600a003f017c0b80580200080032005,11,0x4fc0b8812c033802bc031809201f0019008a010a⟩, ⟨0xdebeb242000eb07003040c205c0280100040005,41,0xcc00dc0294055800b00480110010019d00bc06780320103022c042404f80e802a0043c04e0157031403240b1014e02240430024800f005e01200cd810d02b4064c0480042030404700c4814f⟩, ⟨0x6f5f592100075838018206102e0140040005,35,0x2bc07200b0006e00e007b800d015a00fc034005d00be0184032819f016602400490042020603240a8014e031406240c101620238003c0178048033604340ad0193⟩, ⟨0x37afac908003ac1c00c10308140040005,22,0x66807a00e801f004601a002960430024819b0138055c0c5018202b404700c480c902c40538089014f⟩, ⟨0x1bd7d6484001d60e006081840a0020,35,0x70027807f00dc0338066014b02bc02680018000000c00100d0809c02ae062806b0029029c046808e00e901d403d80610025022405680648162030406240a78151⟩, ⟨0x6f5f757a6e14804001f20eb06483041700b1054026412208704081840a0005,4,0x2e60378024810c⟩, ⟨0x1bd7d9103ac1c006102e01600a0049014808003e005,17,0x4e0046002000b8082007a00f001c811a0132027c0a6014a021c010808e000c⟩, ⟨0x1bd7dd584001d60e006082c40fa06102e0140040005,45,0x127028800d805880bd01c800dc0d2006d0346024405b80440216027404e0094020603080848110013e04480a5010e019205200490170032804580650162009204300a5814d0344056805980900084060808e0189⟩, ⟨0xdd584001f20eb06f02f01700b505402500fc07c,17,0xee01b003d407380b2025404a00a18129028004f807880a60210042805980ab⟩, ⟨0x36460f807803ac102061,4,0x126028804e0112⟩, ⟨0x1babd916b204b016008003fc1d60e0064830417009904a02440f806102e01600a0020,23,0x2e801b81000072037006e807e02de02900a600c901220520086014b029a01080a5010e017202dc08580c2⟩, ⟨0xdebeeac2000eb070030416206102e0140040005,48,0xb8012c03d80380042004c0d2000c00da06a00d38051034c036800900ef00b002b005681a50166040c08b810e01d0015407c006400ce04500850092012006240b80194022c03280b1004203040470024810c029605340d1015a⟩, ⟨0x6f5c2000eb070030416206102e0140040005,53,0xfe00f200d000981a400b00400036814601be038006f009e015a05c80498094016e0274085811102a006a40ca00920084040c08b011c0184042404f811402140548088014c02940438064818202900124086014b029a06880ad00ca00c8019c0b10189⟩, ⟨0xdd5eb202000eb04881840ba05802800d4052005,22,0x360076000e04d0006014100da056c0b6010701fa026404f814d011e009801580c400f201f00a5010e⟩]
def os : List (Nat × Nat) := [(377,0x1bd708003ac1c00c906082c413208003081640a0020), (378,0xdeb84001d60e006082c413208003081640a0020), (379,0x359016008003ac1c00a004882000c20590280080032004), (380,0x19b80e004001d60c1058028013206102f8164080004), (381,0x6f5c2000eb070032418208003081640a0020), (382,0x37ae100075838018208003081640a0020), (383,0x1bd7d648a402000eb06082a012208103081640a0004), (384,0xd9184001d60c105902c415009404882040f0061), (385,0xd9184001f20eb07003681b00d606082c013209604a0244102061), (386,0x1bd708003ac1c00c103081640a0020), (387,0x1ac912c05802000eb070030416208003081600a0020), (388,0x1b23d6405202000f007582440c205d02c0140052005), (389,0x6f5c2000eb07003041620800308140040005), (390,0x6f5f59210007583801820800308140040005), (391,0x1b23d6405202000eb070030416009104001840ba05802800a4040005), (392,0x37ae10007583801820800308140040005), (393,0x1bd708003ac1c00c104001840a0020), (394,0x359216008003ac1c00c105882a012208103081600a0020), (395,0x6f5f593a6e08003ac1c00c104c81840be05002000a4040005), (396,0x37afac9d3704001d60e006082640c205c02800a4040005), (397,0x1bd7d64e9b82000eb070030413206102800a4040005), (398,0x6b274de25808003ac1c00de06082c013209103f01840b005002000a4040005), (399,0x1bd7d6484001d60e006082640c205002080a4040005), (400,0xdebeb242000eb070030413206102800a4040005), (401,0x6eaf6fa25808003c41d60e006f0304160099048821c0fc06102c0140080020), (402,0x3593a9dcdc05802000eb0700304150099048821c10206102e01600a0020), (403,0x6f5f59210007583801820990308140040005), (404,0x19e608c02a013005f02c00a4040005), (405,0x4600be0580148080032005), (406,0xdd5ea742c010007f83c41d60e006082e016009804881840b80580280100040018), (407,0xdd5e79c4e013407f83ac16809804080e0052005), (408,0x1bd7d6484001d60e006081840b805002000a4040005), (409,0x1ac9d3785801d60e0058028012208703081700b0050014808003e005), (410,0xdebeb242000eb07003040c205c02800a4040005), (411,0x6f5f592100075838018206102800a4040005), (412,0x6f5f7579e7cdc09c02000eb06082e01600a003f01f40be05c02c0080032005), (413,0x1bd7cf389c01f20eb06082e40be05c02c0080032005), (414,0xdebeeaf3cf9b814809602000eb06082e01600a003f017c0b80580200080032005), (415,0xdebeb242000eb07003040c205c0280100040005), (416,0x6f5f592100075838018206102e0140040005), (417,0x37afac908003ac1c00c10308140040005), (418,0x1bd7d6484001d60e006081840a0020), (419,0x6f5f757a6e14804001f20eb06483041700b1054026412208704081840a0005), (420,0x1bd7d9103ac1c006102e01600a0049014808003e005), (421,0x1bd7dd584001d60e006082c40fa06102e0140040005), (422,0xdd584001f20eb06f02f01700b505402500fc07c), (423,0x36460f807803ac102061), (424,0x1babd916b204b016008003fc1d60e0064830417009904a02440f806102e01600a0020), (425,0xdebeeac2000eb070030416206102e0140040005), (426,0x6f5c2000eb070030416206102e0140040005), (427,0xdd5eb202000eb04881840ba05802800d4052005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 377 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x27e13409784b8246122c91448324091dc8ec46b21410988444171ff0fec7a63bc1c98e046b835b1620aac4ae22d0f487843ba1ca0dd06e43341990c506102f4177096843421410208003bc1d20cb06082f817207d03d01e40e206801c00a805202800a804c00a003 else (if page<2 then 0x4f927c53989c94dba6d136699e4ce26493049804b1a5392969484a324dd26c90c47323911c28d6468a2f917a8b4450a1fd0e085e42920610107c33de1e8cef07583a89d34e3670d3779bb8ca264d32118f8c7063430e9860c146082941490a4652028f1470a32513 else 0x6b335119f4ce8671337997ecaa64b3245920c6e636b1ad8c6c6162db169880c3f61f30f186cc2e611307982ec155fd2fd17e4bea5ef2f4978abc45e0aeed732b7c5b52d29644b215902b35586abf55d2ab9556aa9549aa4150ea7a53aa9a14b8a4c52428d940a9fa)) else (if page<4 then 0x88cc45e2110fb86042b612508584241da0a504b822c10608103181740920170078033fedfc8fa37b43d21e8cf39795bc99dfeefd77dbbdddeaef47763a55d06e8073f39edceae74739b9c9ce0e6f7373959ca8e50727392dc7adf56f93785bc0dd06d7b6a9b28d93 else (if page<5 then 0x9cfce7a7193859c24e0e7053819c04d8a6a734d9a04ce26673319984cbe65d32d9964c5a61d2f897acbce5e12ee976cbb25d72ea9714b8654728a938c97249322f90e480a3c11dc8e7c7063811bf8df46f23771ba8dc46de36d1b58da46c634d19e8c2c5b22c513d else 0x16c9b645b12d6d6b4b53da8ed45697b4b5a46d1b68bb425a0aceb671b3859becdd65db29d8b6c0b5daaebd73eb2f576ab5d57e9fd4ada14d07a829413a064ff27f53f99f9cfca7dd3ed9f64faa7bf3dd9edcf0e7653a99d24e8e7433a0))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5123 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5123 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5123 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5123 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5123 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 19, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5123 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 339) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg339 : ∀ k : Fin 5, 5123 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5179 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (339+k.val)-5123) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 344) : 5123 ≤ seedRef (i) ∧ seedRef (i) < 5179 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-5123) := by
  have h := origin1Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5123 ≤ i) (hi : i < 5179) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-5123) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5123+(i-5123)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-5123) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg344 : ∀ k : Fin 1, 5240 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5301 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (344+k.val)-5240) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 5240 ≤ seedRef (i) ∧ seedRef (i) < 5301 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-5240) := by
  have h := origin3Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5240 ≤ i) (hi : i < 5301) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-5240) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5240+(i-5240)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-5240) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg345 : ∀ k : Fin 1, 5357 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 5415 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (345+k.val)-5357) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 346) : 5357 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-5357) := by
  have h := origin5Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5357 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-5357) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 5357+(i-5357)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-5357) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg346 : ∀ k : Fin 4, 5468 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 5533 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (346+k.val)-5468) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 350) : 5468 ≤ seedRef (i) ∧ seedRef (i) < 5533 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5468) := by
  have h := origin7Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5468 ≤ i) (hi : i < 5533) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-5468) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5468+(i-5468)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-5468) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg350 : ∀ k : Fin 1, 5533 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 5586 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (350+k.val)-5533) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 351) : 5533 ≤ seedRef (i) ∧ seedRef (i) < 5586 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-5533) := by
  have h := origin8Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5533 ≤ i) (hi : i < 5586) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-5533) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5533+(i-5533)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-5533) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg351 : ∀ k : Fin 3, 5586 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5646 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (351+k.val)-5586) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 354) : 5586 ≤ seedRef (i) ∧ seedRef (i) < 5646 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5586) := by
  have h := origin9Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5586 ≤ i) (hi : i < 5646) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (i-5586) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5586+(i-5586)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt9 (i-5586) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg354 : ∀ k : Fin 1, 5646 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 5706 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (354+k.val)-5646) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 5646 ≤ seedRef (i) ∧ seedRef (i) < 5706 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5646) := by
  have h := origin10Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5646 ≤ i) (hi : i < 5706) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-5646) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5646+(i-5646)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-5646) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg355 : ∀ k : Fin 9, 5706 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5769 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (355+k.val)-5706) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 364) : 5706 ≤ seedRef (i) ∧ seedRef (i) < 5769 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5706) := by
  have h := origin11Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5706 ≤ i) (hi : i < 5769) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-5706) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 5706+(i-5706)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-5706) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg364 : ∀ k : Fin 13, 5769 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 5834 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (364+k.val)-5769) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 377) : 5769 ≤ seedRef (i) ∧ seedRef (i) < 5834 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-5769) := by
  have h := origin12Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5769 ≤ i) (hi : i < 5834) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-5769) := by
  simpa only [show 5769+(i-5769)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-5769) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5834, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs350 : i < 350
  · by_cases hs344 : i < 344
    · by_cases hs339 : i < 339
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
    · by_cases hs345 : i < 345
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs346 : i < 346
        · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin5Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs354 : i < 354
    · by_cases hs351 : i < 351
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
    · by_cases hs355 : i < 355
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs364 : i < 364
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State13]
  by_cases h : i<5834
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5834 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5834) hj
    change Sat f (wantedMask (i-5834))
    rw [q]
    exact outGood f good _ hj
