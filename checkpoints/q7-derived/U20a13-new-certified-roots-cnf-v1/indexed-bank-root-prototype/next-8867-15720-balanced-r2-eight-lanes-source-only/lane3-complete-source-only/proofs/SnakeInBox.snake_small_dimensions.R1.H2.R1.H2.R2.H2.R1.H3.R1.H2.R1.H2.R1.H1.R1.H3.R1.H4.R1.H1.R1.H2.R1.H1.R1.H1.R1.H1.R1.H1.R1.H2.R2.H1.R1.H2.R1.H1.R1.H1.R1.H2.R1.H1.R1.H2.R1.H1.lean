import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x82408802400a0030010005, 0x6f5c08802400a0030010005, 0x6502c014009202900a0030010005, 0xdeb819409202900a0030010005, 0xd9183ac15008003c81a00b003801800a4010005, 0x6d4b5920e607201a00b40580280124010005, 0x34012005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x9401a005, 0xb401a005, 0x13401a005, 0x26005, 0xcdc02a013006801c00d40600290100058028005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0xcdc04600ae0410148080032005, 0x12805401a007003001680a4032005, 0x9402a00d003501800a4032005, 0xcdc04601300790248104040005, 0x1680a404a005, 0x1a80a404a005, 0x9402a00d003801800a404c005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0x37ae04d02480d4052005, 0x1bd703881700a004d01e00c005a005, 0x2a813408a005, 0x32813408a005, 0x3591a6d066032008a005, 0xa603300e206c02e0134092005, 0xa603300e206502e014009a005, 0xcdc04601300380100058028008, 0x8c01e40c20410100064028008, 0x9402a00700300148098048008, 0x9402a00d003801800a4048008, 0x5200ce0580280124088008, 0x6f5c0b803c010006802800c, 0xdeb8aa80b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0x6f5c0d803c01800b404800c, 0x1b22075834010004f0268104040010, 0x122011, 0x13201d00d8066012, 0x9a02d007803801a80c8048014, 0x1f807c036017, 0x1f80dc066017, 0x66e0130018, 0x6b243c010007b83841b80d806a034014008003e8140040019, 0x104042019, 0x2080e4052019, 0x308164092019, 0x3c81840b2019, 0x132019, 0xfc07601b, 0xdd583ac1c20d006082f814009f04701f80c001e, 0xd806802f814009f04c824410e01e, 0x66e013c01e, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0xcf387f82000f9075810407e01f, 0x1d60b1048810407c020, 0xb001f40f206102f01600a0020, 0x184082021, 0x608204082021, 0xd9183ac18009e04081e40e2021, 0x1b40ca025, 0xfc05e027, 0x1a40ce027, 0x1bc0ce027, 0xcf466e4150028, 0x6798150028, 0x6f5f53a10007803ac17c04d02080c005a029, 0x2080e406a029, 0xd9183f01d60710280134082029, 0xb802000e206e0340134082029, 0x36a5b2307581c40d2029, 0x1b5007581c40d2029, 0x35959e707580e805c02c, 0x342d9e705702b005c02c, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3e81b409a02d, 0x3e81c40da02d, 0xd4e85c02000f007583841b00d005f028010006c034013406002f, 0x2080fc06e02f, 0x3f810407e02f, 0x1bc07e02f, 0x36460fc07581f40f2071030813c078030, 0x5f02e00fc04001f40e206502e0140078030, 0x1b2307582000fa079038814009e030, 0x5c0100071036019c0a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0xfc076033, 0x166033, 0x7f41d60c105e02d4150099049024410e034, 0xda02f01700b50590290128034, 0xda03d01780b805a8290128034, 0xda03e41aa0bc05c02d4148034, 0xcf383ac168034, 0xd3703ac168034, 0x4ca034, 0x10407a035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x99016a035, 0x1a6e0db03d81d60be05c029812c036, 0x4001f20f607a036017c0b805b82c812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x99816e037, 0x60810407e039, 0xd37690417403a, 0xd65690c17403a, 0xbe03f010007d03a01c409a03c, 0x60810407e03d, 0x1f408203d, 0x60820408203f, 0x35959e70758300158040, 0xd3703ac180040, 0x6082e4162041, 0x6082f4162041, 0x6082fc162041, 0x9c0182041, 0x5600f006002c81580a8048, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x38814409a049, 0x38814409e049, 0x1b2307581c40d2049, 0x192049, 0x6a741d60e1068024409c04c, 0x1a9d08003ac1c20d806802440c004c, 0xd4e84001d60e106c02440c004c, 0x6a742000eb07082440f804c, 0xd4e83ac1c20d0064824411c04c, 0x6a743980eb070834012204c, 0x35901cc075838412204c, 0xd646a6c19804c, 0xd656a7419804c, 0x30814409e04d, 0x3881840a204d, 0x1840ba04d, 0x1f40ba04d, 0x3e81c40da04d, 0x9c419a04d, 0xd646a6c19c04e, 0x3881bc0ce04f, 0x7081840b2051, 0xd4e83ac1c209104381c40c2051, 0x36440eb04881c40c2051, 0xd6481f40ba056, 0x1ac903c81840b4059, 0x1b2059, 0x1b605b, 0x6a741d60e106082440c205d, 0x1a9d08003ac1b00d005002440fa05d, 0x1be05f, 0x1bd608003ac1b00d005882440f8060, 0x1babd6484001fe0eb06802640f8060, 0x1bab08003ac1c20d806802800f8060, 0x1d60e106f03701b00d0067828010e060, 0xf004001c20dc06b8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x1ac90f004001fe0e106c0340140060, 0xf004001c20de06e0340140060, 0x4081e40e2061, 0xa401c2061, 0x20503901a80cc064, 0x20903901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1d40d2065, 0x36a5b2307581e40e2069, 0x1d2069, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x4081f40f2071, 0x4081fc0f2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0xd9183e01d6078, 0x6b241f0078, 0x1f2079, 0x1ba907f03f00fc07c, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0x37561fc08003ac1c207c, 0x6eac1f807c, 0x1bab13809901fe07c, 0xab01fa07d, 0xdd587f82000f907582f816e07e, 0xdeb07f82000f907582f816e07e, 0x6eac1fc07e, 0x8743901c407583841ba0d80680324110087, 0x4c8244112087, 0x648244112087, 0x3ac1b00d006783241700a004c825011c087, 0x4f824411e087, 0x67824411e087, 0x6601b00b8050026411e087, 0x31c11e087, 0x7381d60d00678324122087, 0x1d60dd0678324122087, 0x126087, 0x6601b00b80500264128087, 0x5b826412e087, 0x359222508003ac1c20d00648304132087, 0x31c14e087, 0x6b833c18e087, 0x39c0eb06f034019e087, 0x7201d00d8068032418c088, 0xfc83601700a004c825012208a, 0x1d608b, 0x7381dc0d0067832818c08e, 0x384142091, 0x6082c4152091, 0x788304162091, 0x8841e40e106f835019e092, 0x43a0f206d03581a8092, 0x45a0f206d03581a8092, 0x2d4132095, 0x354132095, 0x7c83841b2099, 0x70837c1ae09f, 0x70837c1b609f, 0x7f83841be09f, 0xf004001c20de06c034019a0a0, 0xf004001c20de06e03601a00a0, 0xd203ac1500a5, 0x7a01e00e907303901900a8, 0x7a01f00f007483981c80a8, 0x1d60ad, 0x1d60af, 0xd903ac16c0b3, 0x7f83e41ee0b7, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x4e20c0, 0xab03f810007e83ac1c20c1, 0x7c83841b20c9, 0x1d60cb, 0x3841ba0cd, 0x7f83841be0cf, 0x1b22d6383681ac0d4, 0xd6483681ac0d4, 0x3e80fc07c03d41c80d4, 0x7c83841b20d5, 0x3841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x7c83841b20d7, 0x3dc1be0d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x1d60e5, 0x1d60e7, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x408119, 0x420119, 0x42a119, 0x432119, 0x37ae119, 0x410127, 0x408129, 0x410129, 0x428129, 0x37ae129, 0x40a133, 0x412135, 0x37ae135, 0x37ae141, 0x422149, 0x41214d, 0x37ae14d, 0x42a159, 0x430161, 0x410171, 0x37ae171, 0x41217d, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x4421a5, 0x44a1a5, 0x4421b3, 0x4421b5, 0x44a1b5, 0x43a1b7, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4381cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4481e1, 0x4501e1, 0x45a1e1, 0x44a1e9, 0x4521e9, 0x4421f5, 0x43a1f7, 0x44a1f9, 0x4381fd, 0x4581fd, 0x43a1ff, 0x52224f, 0xa444e2265, 0xab44e2265, 0x522267, 0x55a291, 0x33cd9b9, 0x3481a15, 0x3485a17, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x8003c81c20d006482e014009f04c824810e060, 0xd9183ac0fa0710370184092030, 0x2000eb07083781b80d8068033c132087, 0x11083e41d60e106f833c1780b805a82a0124034, 0x1b2307c03ac0b00410100064028008, 0x36fba6f07583841b20d501a8080032005, 0xcf309382300a804c0160040005, 0x1d60e106802c4120087, 0x6b201d60e1048823811004c, 0xf807803ac0d2029, 0x2020eb0708340162087, 0x4a024c0a801f80e006a030014806402e005, 0x1a9d0a003ac1c20d806802c4132087040013008203c, 0x1b2307582000f206802c00e006a027, 0x1ac808003ac1c20d806802440c004c, 0x69bc2000eb07083601a009104381c40c0051, 0x3ac1c20d80680300162087, 0xa8034013409203801a80c0052005, 0x3ac1c20d006002c410e080, 0x6b201d60e10680300162087, 0x67982300a804c0160082005, 0xd6489c02000eb07083641a00b10488204082005, 0xd6484001e20eb07083641a00c00588244102005]
def ts : List Step := [⟨0x6b274df9b807c83ac1c20d906802440e2005,23,0x2300448088000c028c045000902060218018810501fc0420076810d021c057c08b0163023002880af015a⟩, ⟨0x1d60e10680300162087,44,0x2d4011807500f0021602ac0578148006201b00a7810c0150032c06480ca019e02f005800bd018805f005d017b02ac01f403f017a022a05800af017802ee05d407e00f60220057c08b00da000003940b6016f⟩, ⟨0x6c8b59010007583841b00d006482e013209104382000c0041,24,0x1d003b0055014301a6036406c00d5013600ac01e003b02ca04400ac811401b400b00728156022405680ae0173⟩, ⟨0x3755ac808003c01d60e106c03401700a8048821c100078030010406a030,36,0x106004c0bc801d023804ac0008122024200540040033006205f8042817600a402ec0b100c002c0044008b80c102280558009004e00300130089015a02b800340b98000⟩, ⟨0x37afac807583841b00d0058826410e08003e8180082035,48,0xaa055c02e002a00ee0108028009900a200a001e00ba007605f80b280f601ee03ec08801190222058c08c00da00c60394073807f02ac00480368018001a04b804c008500360130089015a01cc05f4000017302de05b00ae0114⟩, ⟨0xd6403ac1c20d806802c410e08003c0180082035,40,0x166047c00f004902e00008012002200840054004003300620600091811e015205900bf800d02e602e4060806301ca05bc073807f02ac00480270018009804480ad015c01cc05f40b60000⟩, ⟨0x1ac807583841b00b804c824410e04c,7,0x4cc06b013f02da024807280d1⟩, ⟨0x4001d60e106c034019e0c905c0264122087,11,0x3a007601670286034c06c80d80220036807280d5⟩, ⟨0x3645ac808003ac1c20d806802e0150099048821c10006802080d4060020,15,0x2140bb0183013600ac0c1015902280000016004e009804480ad015c⟩, ⟨0x6eab59010007803ac1c20d806802e01680a8048821c10004101f80d4060020,31,0xc00168064005c049409201210240005400780310308014805d8162018005800880117018200380ab001200da013800c004c022405680ae0000⟩, ⟨0x6f5f59027108003c01d60e106c03401700a804c824410e080030810406a030,30,0x5a8021003402e804a802b0136060c042801b012e02680c1010d021c056408a016302300000016004e009804480ad015c0088048c095012e⟩, ⟨0x6b201d60e106c034016208704001e0082035,43,0x2cc08f804902e002d80120022002a0020018818600200498091811e02c80614038004202a40110058818101720304031816f01ce020803f8156002401b40270018009804480ad015c01cc05f40b60000⟩, ⟨0x1d60c10588244102041,3,0x10803e0045⟩, ⟨0x6b201d60e106c03401620990438180082035,27,0x600054816402c005f8072816f010a05d80c1007f009c05b806281870310039c026011202b403980be816c00c600000ae0114⟩, ⟨0x35900eb07083601a00b104c821c082035,22,0xb0016403080618022018900c605bc041007f02dc03140c38188009804480ad015c01cc039c0be816c⟩, ⟨0x1ac807583841b00d0058821c082035,46,0x3c806f0198054c053817300e002ec0118185018004700978164024404840918042002a00200198031031405b8062818700da0048088011701820000031816f01ce020803f818802ac0130089015a02b803980be816c⟩, ⟨0x10e87e03e81e80f0072038810007a83c01d60e106c03401700a8050022010e060,15,0x3e808480f4020803a4068010c020c042805680ac021a043808800da⟩, ⟨0x34dc2210fb073836c0eb070834019e0be05e02e0150096048821c06c034,14,0x83807102d0040406f80de01c0039006a810e021e03fc06d006b⟩, ⟨0x359010007803ac1c20d8068030417c0bc05c02a01320910438200082034,50,0x2780ba012a00ac04d818d00ea03f40aa0155008802c40c600dc01f001a003380f3028c052809e814c028404e80a5813b027004dc09a8133026804c409900db01c40198075818201a2038c0ac811401b400b0072804c022401ac0ad015c⟩, ⟨0x3e41d60e106c034019e0c905e02e016a0a8048821c0c0034,7,0x5a0055014301b2036006d00e5⟩, ⟨0xcc04001f40e20680268124060005,7,0x4a4096802000c2026404c0088⟩, ⟨0x6eab5900f907583841b00d0058821c0c0041,56,0x9402d00280019000804b809180a7032002140c78052013602ec0b1002b01800580086810e0220045c060815d02b6056408a0063005801ac008803300680020018818e03160620040007f0102039c0ab004c022405680ae00e6001a000004d017302de05b0041017d⟩, ⟨0x3757a6e08003ac1c20d8068030417c098048821c0c004d02080fc060029,25,0x570054005c02b003901a800ec01780270044026008f00a902c803940088033006800200188156022401e80068000⟩, ⟨0x2000eb07083601a00cf064824410e060,6,0xa380ac028a036406c00e5⟩, ⟨0x1ac807583841b00d0058821c0c0041,46,0x53811e032000580428193013605b805f00bb005606440600160032402680b981100182058408b815902280000031802c010401300210033006206380c58188010001fc04080e701cc05f40b78156022405680ae016c⟩, ⟨0x34dc1fe08003e41d60be05401a008203f018007c032005,17,0x1402460154067015700e801dc01f003f007a010007b00f701f600d00260112⟩, ⟨0x3645ac7070837c1a809f,3,0x40807780ee⟩, ⟨0x69b83fc1f808003f01f20f0075836017c0b8054010407e03c018007c032005,31,0x16006300bb0054005c00600f90180015407d00cd019c055c05c007400ee065401f003f007a010007b00f701f602fc0b08117018204400260112⟩, ⟨0x35902ac08003e41e00eb07083601a00c105f02f01700a8048821c09804101f80d0060019,33,0xe901de03b801d819701e203f403480f3028e053c0a68139026c05400a00141027e04f804900930220056408a00da000003940ab011200d605680ae007a⟩, ⟨0x4001f20eb07083601a00cf06482f01700b5054024410e034,9,0xf2028e05a00a2814301b2036006d00e5⟩, ⟨0x6b2049c0eb06603201500980308134040005,23,0x2c80130003010e04a008d811a02d600d400f80850172030408a0011001000c40ab004c022405680ae000d⟩, ⟨0x1ac808003e41e00eb07083601a00c105f02f01700a8048821c10006102080fc068030,39,0x2d4010801a025c04a809181640174058004a802b013606640cd009701340660086810e02b204500b18118000000b0041006b006600d0018818e02ac0130089015a02b805540a880b1⟩, ⟨0x35900eb07403841b00d0064824410e04c,7,0x35c0b680e101a404f009f8092⟩, ⟨0x6b202000f807803ac1c20d80680304150098048821c10006102600e0060020,46,0x2809f008602ec05f00c0025803200b2011d023c05ac01a80850338029807880f5028e053c0a48140028204fc0490093021a043808800c102c2045c0ac811401ca0020018815600000544058816e009804480ad015c⟩, ⟨0x6a701f00f007583601a00cf06482a0122087,11,0x3d404201490278051006c010d021c045004580d2⟩, ⟨0xd6403ac1c20d806802c410e041,41,0x36018605a4015809b033c066804d019d0336054405881940084002001a0033002200c40c7018b00980558089015a02b8056408a000000c600b00b780e601ce0208040807f010006200be816c⟩, ⟨0x3593a9c08003ac1c20d806803041700a8050021c0e206002080fc06a030,29,0xcf015c01000a3003b01ba0594042800a0062009400a801800a201300ab011202b4044008a016302300368000012302c805800af0076⟩, ⟨0x6c8c1d60cc04001c40d805c0280134060005,11,0x2d40300021021a04380b18118025404b80b20160⟩, ⟨0x1d60e106c0340162087030010406a020,45,0x5900aa01440268157009801dc0890174034200e0013809901340034052808d0340010807b00f701f6058c08c006301cc0208040807f031002e8073817d025c0590009000000da02a40b7816002bc067c072816c⟩, ⟨0x19b806c034017c0a0048821c03c018,3,0xe8018803b⟩, ⟨0xeb07083601a00b10438180082035,32,0x1320184046817402b40144089004b02ac068c019803c034402a408981630230018c072816f01cc02040c400ba01ce05f40b6012e02c805800af019f⟩, ⟨0x3e41d60e106c03401620990438130082035,44,0xe4037007c806500e8033c061002e007c01000080018034601300ab011202b405c401b80e502de0398040807f03100498093816402c005780cf8012000001b403801520162020803b0042008806900b6017d⟩, ⟨0x1b23cf303ac15009803880d4060005,10,0xa8051006201300ab01630230048c0b20160⟩, ⟨0x1f20eb07083601a00b10438130082035,52,0x1a8024001d80860096059800d009c008202d40a8006e027c03300460091011e0278052015a022406980d2810d021c044c0af811602c60460000006302de03980c400ba01ce048c097013002c805800af019f02aa02c403b0042008806900b6017d⟩, ⟨0xf907583841b00d0058821c082035,57,0x73019a016802d815000a805380260158018e006803c0099016a00e00d0801c0042009c04b0097013400340d380f601ee03ec086810e02be04580b1811800c605bc07300820102062005d00e7024604a8097016402c005780cf8012000001b403b0042008806900b6017d⟩, ⟨0x1d60e106c03401620990438130082035,41,0x290142001c0b90025003200600d1804c02ac04480ad0171006e018c07280e601020620091812702c80580009000000da01d80210044034802dc06201a802c6046005d015e033e039c0be816c⟩, ⟨0xeb07083601a00b10438130082035,22,0x2f808c011e02780ad0112034c06a4000006302de03980c400ba02bc039c0be816c034803100d4019f⟩, ⟨0x7583841b00d0058821c082035,46,0x2600530034017005a803800c400700108027012c025c04d000d035402dc06201a800ec010802201a400da0048086810e02be04580b181180000018c0730082031002e8073817d02d8048c095012e02c805800af019f⟩, ⟨0x1ac9d3703ac15007d034010407e0380180080032005,26,0x1c0077004e055c00580550140009400a00130010004407b00f701f6047803d8156009000640260112024605900b0015e⟩, ⟨0x34dc0eb07083601a00b10438180082020,35,0x5180570133019e036c02000eb034600c40d6007600840000031808100fe02a40b7816001ca01ac0d5815600a2013008900e602c6046005d00e702fa05b00af019f⟩, ⟨0xeb07083601a00b10438180098041,13,0x1a3006600f00d681560224056804700e502d805bc040817d⟩, ⟨0xdd5e9b82000eb07083601a00c105f02f0150099048821c0e204101f80d006002e,24,0xb000a800b800c00aa055c03b803f0192068c033003701ec03dc07d80da000003940b2007a00d605580260112⟩, ⟨0xd91e9b82000f007583841b00d006082f81780a8048821c10006102080fc068030,28,0x16a011c012801a00c2002004e803102f206bc024001900a201300ab0112021a04380b18118000002e808f0123025c05900b00076⟩, ⟨0x7583841b00d0058821c098041,69,0x3201f401a405c003100d40188025804c0138006807980b50188051c0a68139026c017802e8100028004fc066017101180250048808f013c02900ad01b000ec01e80210155008802c40d7010d021c044c0af811602c60460000006301ca05bc073008100fe02000c400ba01ce05f40b60123024e04b8098016402c005780cf81ab⟩, ⟨0x7583841b00d0058821c0c0041,27,0x68c019803c02ac06b408901740342026004c80a90000018c072816f010206200b000ba02bc067c073816c013406c4041017d⟩]
def os : List (Nat × Nat) := [(380,0x6b274df9b807c83ac1c20d906802440e2005), (381,0x1d60e10680300162087), (382,0x6c8b59010007583841b00d006482e013209104382000c0041), (383,0x3755ac808003c01d60e106c03401700a8048821c100078030010406a030), (384,0x37afac807583841b00d0058826410e08003e8180082035), (385,0xd6403ac1c20d806802c410e08003c0180082035), (386,0x1ac807583841b00b804c824410e04c), (387,0x4001d60e106c034019e0c905c0264122087), (388,0x3645ac808003ac1c20d806802e0150099048821c10006802080d4060020), (389,0x6eab59010007803ac1c20d806802e01680a8048821c10004101f80d4060020), (390,0x6f5f59027108003c01d60e106c03401700a804c824410e080030810406a030), (391,0x6b201d60e106c034016208704001e0082035), (392,0x1d60c10588244102041), (393,0x6b201d60e106c03401620990438180082035), (394,0x35900eb07083601a00b104c821c082035), (395,0x1ac807583841b00d0058821c082035), (396,0x10e87e03e81e80f0072038810007a83c01d60e106c03401700a8050022010e060), (397,0x34dc2210fb073836c0eb070834019e0be05e02e0150096048821c06c034), (398,0x359010007803ac1c20d8068030417c0bc05c02a01320910438200082034), (399,0x3e41d60e106c034019e0c905e02e016a0a8048821c0c0034), (400,0xcc04001f40e20680268124060005), (401,0x6eab5900f907583841b00d0058821c0c0041), (402,0x3757a6e08003ac1c20d8068030417c098048821c0c004d02080fc060029), (403,0x2000eb07083601a00cf064824410e060), (404,0x1ac807583841b00d0058821c0c0041), (405,0x34dc1fe08003e41d60be05401a008203f018007c032005), (406,0x3645ac7070837c1a809f), (407,0x69b83fc1f808003f01f20f0075836017c0b8054010407e03c018007c032005), (408,0x35902ac08003e41e00eb07083601a00c105f02f01700a8048821c09804101f80d0060019), (409,0x4001f20eb07083601a00cf06482f01700b5054024410e034), (410,0x6b2049c0eb06603201500980308134040005), (411,0x1ac808003e41e00eb07083601a00c105f02f01700a8048821c10006102080fc068030), (412,0x35900eb07403841b00d0064824410e04c), (413,0x6b202000f807803ac1c20d80680304150098048821c10006102600e0060020), (414,0x6a701f00f007583601a00cf06482a0122087), (415,0xd6403ac1c20d806802c410e041), (416,0x3593a9c08003ac1c20d806803041700a8050021c0e206002080fc06a030), (417,0x6c8c1d60cc04001c40d805c0280134060005), (418,0x1d60e106c0340162087030010406a020), (419,0x19b806c034017c0a0048821c03c018), (420,0xeb07083601a00b10438180082035), (421,0x3e41d60e106c03401620990438130082035), (422,0x1b23cf303ac15009803880d4060005), (423,0x1f20eb07083601a00b10438130082035), (424,0xf907583841b00d0058821c082035), (425,0x1d60e106c03401620990438130082035), (426,0xeb07083601a00b10438130082035), (427,0x7583841b00d0058821c082035), (428,0x1ac9d3703ac15007d034010407e0380180080032005), (429,0x34dc0eb07083601a00b10438180082020), (430,0xeb07083601a00b10438180098041), (431,0xdd5e9b82000eb07083601a00c105f02f0150099048821c0e204101f80d006002e), (432,0xd91e9b82000f007583841b00d006082f81780a8048821c10006102080fc068030), (433,0x7583841b00d0058821c098041), (434,0x7583841b00d0058821c0c0041)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 380 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22d916089c44a21d909883e4081f78fac7c43d31e60f2077c3831bb0cc8614303162893847c23d11c870836c1b00d2865c23811608a84482220ff07a83c41dc0e7072837c19c0cd064030c1820bd05b02d412008d04601e80ee07603701a40c403b01d00e0066028 else (if page<2 then 0x42ba0a504c7f03e81f38f767a23d09e10ece73b39d1cd4e687233871c14dec6d83689b40d926c53611afcd606ad34f99ccce46703361984cc06493241914c7e62b3139844c066012fd1780bbe5ce2e616f4b525a72d29580abe55329c93f89d64ea26612b08c6460 else 0x59a2cc9650b275922c895f2adb56aaae1550aa7550aa8153ca8153929c14dca6c5352931478a3651a28b1434a0e50027a53ac9bf4c426152f696e4afa55927a93a49c24b924e923491245122490b47ba3c91e28e3466a32515e8ad45622a114e8a444f21850b2858)) else (if page<4 then 0x826c0e1fcefe67debe7df32f6c7a2bcb9ddcee975a3a59d2ae91747ba35c9cde76f2b6edb6edb66ceb655b20d4167fb391962c8363fb1d58d4c57628312d894c49619b0b9858c29613b05d82ac135e52ef5778bb45cfae79736b905c7add16b8b575aaad3167cb35 else (if page<5 then 0x949ca4651128793d49864bb25c92b48fe47d234919c8ca46320b90347aa3cb1d08e1c6c63591a08c845da2e316a8b1c5862bd15d8ac45262911478a3450e2471088834416209102880c4021fb0fc87dc3b21c90bb859c2c213909884ac23211308684142060db05d else 0xac0d602af757aab75522a8953da93d41a9fd4f6a6fd36a921471a2fd0d284940d9f24f7a7a13469a14d0668133f99d4ce666f33599a4cce66332e996cc9262730f9874c366032eb974cb965b72d39674ae256f2b39594ac653529994c4a5e52b294))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 37, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 357) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin3Pg357 : ∀ k : Fin 3, 5050 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 5104 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (357+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 360) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg360 : ∀ k : Fin 2, 5104 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 5159 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (360+k.val)-5104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 362) : 5104 ≤ seedRef (i) ∧ seedRef (i) < 5159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5104) := by
  have h := origin4Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5104 ≤ i) (hi : i < 5159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5104+(i-5104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg362 : ∀ k : Fin 1, 5159 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 5213 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (362+k.val)-5159) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 363) : 5159 ≤ seedRef (i) ∧ seedRef (i) < 5213 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-5159) := by
  have h := origin5Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5159 ≤ i) (hi : i < 5213) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-5159) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 5159+(i-5159)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-5159) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg363 : ∀ k : Fin 3, 5213 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 5277 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (363+k.val)-5213) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 366) : 5213 ≤ seedRef (i) ∧ seedRef (i) < 5277 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5213) := by
  have h := origin6Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5213 ≤ i) (hi : i < 5277) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5213) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5213+(i-5213)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5213) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg366 : ∀ k : Fin 5, 5329 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 5396 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (366+k.val)-5329) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 371) : 5329 ≤ seedRef (i) ∧ seedRef (i) < 5396 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5329) := by
  have h := origin8Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5329 ≤ i) (hi : i < 5396) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5329) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5329+(i-5329)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5329) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg371 : ∀ k : Fin 3, 5396 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 5445 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (371+k.val)-5396) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 374) : 5396 ≤ seedRef (i) ∧ seedRef (i) < 5445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5396) := by
  have h := origin9Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5396 ≤ i) (hi : i < 5445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5396) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5396+(i-5396)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5396) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg374 : ∀ k : Fin 6, 5445 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 5506 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (374+k.val)-5445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 380) : 5445 ≤ seedRef (i) ∧ seedRef (i) < 5506 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-5445) := by
  have h := origin10Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5445 ≤ i) (hi : i < 5506) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-5445) := by
  simpa only [show 5445+(i-5445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-5445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5506, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs363 : i < 363
  · by_cases hs360 : i < 360
    · by_cases hs357 : i < 357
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
    · by_cases hs362 : i < 362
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
  · by_cases hs371 : i < 371
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs374 : i < 374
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
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<55) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<55) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<5506
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5506 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5506) hj
    change Sat f (wantedMask (i-5506))
    rw [q]
    exact outGood f good _ hj
