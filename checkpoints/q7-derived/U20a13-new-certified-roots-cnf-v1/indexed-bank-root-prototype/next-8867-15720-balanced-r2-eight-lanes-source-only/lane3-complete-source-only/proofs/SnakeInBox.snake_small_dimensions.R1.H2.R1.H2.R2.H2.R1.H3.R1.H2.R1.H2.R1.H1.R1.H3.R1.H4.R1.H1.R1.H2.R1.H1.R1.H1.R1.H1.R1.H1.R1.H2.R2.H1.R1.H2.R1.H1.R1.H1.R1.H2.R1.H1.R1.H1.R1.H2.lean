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
def ws : List Nat := [0x10e004, 0x36460eb05400e006a0300148030010005, 0x6d4b5920e607201a00b40580280124010005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x3ac0b005002481100700350100064018005, 0x82409204401a80a4018005, 0xb401a005, 0x13401a005, 0x26005, 0x6a734db9b808c03e41c20d901c0080028005, 0x6402a005, 0xd402a005, 0x9402a00d003501800a4032005, 0x19b808c03841b20c902080a4040005, 0xcdc04601300790248104040005, 0x6a734da12807c83c41d203801800a4048005, 0x1680a404a005, 0x1a80a404a005, 0x1a80b404a005, 0x9402a00d003801800a404c005, 0x37ae04d02480d4052005, 0x66e023009802c0104052005, 0x26812408a005, 0x8c01e40b00290100064028008, 0x36fa0f807901c80b00350100064028008, 0x4600b00380100064028008, 0x9402a00d003801800a4048008, 0x8c82a010007903901a80d005801a80a4048008, 0x8540b803c010006802800c, 0x6f5c0b803c010006802800c, 0x8300d803c01800b404800c, 0x8500d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0x4200d, 0x13201d00d8066012, 0x9a01d007803801a80c8048014, 0x9a02d00e803c01a80c8048014, 0x19ba04f026003c018, 0xcf3066016a0a004b021c050018, 0x67983300b504f821c050018, 0x66e0130018, 0x104042019, 0x1330990042019, 0x2080e406a019, 0x3c80e406a019, 0x132019, 0x2f80fc03e01b, 0x4f80fc03e01b, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0xcf387f82000f9075810407e01f, 0x1a6e0a003ac18008001c00d4060020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0x1d60b1048810407c020, 0x1b2207583401800800278134082020, 0x33cc2ac15505001e20b10488200082020, 0xb002000c205e02e01600a0020, 0x184082021, 0x7082040c2021, 0xeb0600278130021, 0x1b2307c03ac13c021, 0x1f80dc066027, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080e406a029, 0x3c80e406a029, 0x3c80e406e029, 0x3c81a4092029, 0x1b2307581e40d2029, 0x1b5007581e40d2029, 0x1a1405702b005c02c, 0x3e81b409a02d, 0x3e81c40da02d, 0xa0030010004101f00f0070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0xfc076033, 0xd6503001740b405702b0080034, 0xcf383ac168034, 0xd3703ac168034, 0x4ca034, 0x3c8104072035, 0x1f00eb0540104072035, 0x5e00fa0790340160082035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0xeb06002d8080036, 0xd3703ac16c036, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x6c8f5920eb070836413208003e81e40d0038, 0x40810407e039, 0x172039, 0xd37690417403a, 0x15509c008203d, 0x4081fc08203f, 0x17e03f, 0x35959e70758300158040, 0xd3703ac180040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x35921fc07582040e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x1f00f007582040fe041, 0x37540f807803ac102041, 0x5200d0058028012408c044, 0x1bc0ce047, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x38814409a049, 0x38814409e049, 0x3ac1b209903881a40c0049, 0x3c81a40ca049, 0x3c81a40ce049, 0x1b2307581c40d2049, 0x1b2307581e40d2049, 0x6a741d60e1068024409c04c, 0x10007583841bc0cd05002440c004c, 0x6c883fa0eb06e02440c004c, 0x6a742000eb07082440f804c, 0x6a743980eb070834012204c, 0x35901cc075838412204c, 0x6a744420eb06a034019004c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x1840ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x1b2059, 0x1b605b, 0x7e81f40ea05d, 0x37ac10007f83e41d60d005882440f8060, 0x6eac1fa0eb07083701a00be050027c0fc060, 0xd9104001fe0f907583841a00be050027c0fc060, 0xff07c83ac1c20d706802800fc060, 0x10007903841b20d005c027c13209604a0248110060, 0xd6487f42000f807883ac1c20dc0500264122060, 0x6b2439a10007e83ac1c20d005e028013e060, 0x1ac90f004001f20e106e034013e060, 0xf004001c20de06e0340140060, 0x522060, 0x7083741b2061, 0x70837c1b2061, 0xa401c2061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x36a5b2307581e40e2069, 0x1d2069, 0x1baa07c03c01d6069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x7e82040fa075, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0xdeb09601d60e106f02f80fc07c, 0x9602000fd075833c1920a0048822010e07c, 0x375610007d03c41dc0ec07403701a007c, 0x7f02000fd07d03b01b807c, 0x9603f810007e83ac1c207c, 0x37561fc08003ac1c207c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0xdeb07f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b817c07e, 0x7f82000ff07b03ac1bc07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0xfe83ac1bc0dc06d833c1700a004c8238110087, 0x4c8244112087, 0x548244112087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0xab055429013809603200d004c825c122087, 0x126087, 0x66016a0a9050026412c087, 0x270132026412e087, 0x7381d60e1068033c13e087, 0x384142091, 0x7882c4152091, 0x43a0f206d03581a8092, 0x2d4132095, 0x5c82d4152099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x3645ac707083741b2099, 0x7c83841b2099, 0x8741f40de06e036c19409a, 0x36c13e09b, 0xff06f82000ff075837818009e, 0x49e09e, 0x7f82fc16e09f, 0x70837c19e09f, 0x70837c1b609f, 0x7f83841be09f, 0x6c01e00c005882b81580a8, 0x7a01f00e907303901900a8, 0x7a01d60e907083641aa0a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x3f417a0b5, 0x7e83e41ea0b5, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0xfe04001fa0fa07a03b01b80bc, 0x4e20c0, 0x7083641aa0c9, 0x7083641ae0c9, 0x3645ac707083681b20c9, 0x7c83841b20c9, 0x1d60cb, 0x70837c1b60cf, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0xd6483681ac0d4, 0x7c83841b20d5, 0x3d41b20d5, 0xd6483841ba0d6, 0x37c1b20d7, 0x7c83841b20d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x410119, 0x41a119, 0x420119, 0x37ae119, 0x410129, 0x41a129, 0x422129, 0x37ae129, 0x40a133, 0x41a133, 0x412135, 0x41a135, 0x418141, 0x432141, 0x37ae141, 0x37ae149, 0x37ae161, 0x422171, 0x37ae171, 0x408179, 0x410179, 0x41a179, 0x420179, 0x430179, 0x37ae179, 0x452191, 0x440199, 0x44a199, 0x4401b1, 0x4621b1, 0x43a1bf, 0x4381cd, 0x4481cd, 0x45a1cd, 0x4601cd, 0x4521cf, 0x45a1cf, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4401e9, 0x44a1e9, 0x4401f1, 0x4581f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x4581ff, 0x15509c04c824e, 0x522259, 0x15509c04ce264, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0xd9183ac0fa079038813c092030, 0x2800eb060027813008003f8104060020, 0x11907f03ac18004101c00c004001f, 0x7a01d60e907083641ae0a8, 0x1d60e106802c4120087, 0x6b201d60e1048823811004c, 0x353a0f007583841a00c0058823810e04c, 0x33700eb06f03701b60a004c824410e01e, 0x1ac913803ac1ac0d404001e40d005801c0080032014, 0xd4e89c01f00eb07083781b80d9068032410e0800388134060019, 0x2020eb0708340162087, 0x1b2307582000f206802c00e006a027, 0xa0030010004101e00d4060019, 0x1b2308003c41d60e1068030015009802000d4060005, 0x6eac1fa0eb070834016209f048818008201f, 0x37560eb07083401800b10488200082019, 0x4e026407803ac1c20d00588244102041, 0x3ac1c20d80680300162087]
def ts : List Step := [⟨0x6c8b59010007883ac1c20d906803001620910400180098035,40,0x18e048401c003a007a00d0019010301ca03ec07480fa027e04f4080013402660220046008f020e04200588159021e02cc084815202a0043402a80d4029a0124036804701aa042c0a88153⟩, ⟨0x6a734db9b807c83841b204d02080d4052005,9,0x70030044c03e801701ee037804a8009⟩, ⟨0xc005402000fa079034016008203c01a80c0052005,20,0x4801580228052002a00940900119023a046c0950129024e049802e805e001400340248013⟩, ⟨0xa8034013409203801a80c0052005,7,0x45c00e0007000a00600098009⟩, ⟨0x6eab59010007883ac1c20d90680300162091040018006a005,31,0x7400180170054036403e8172009c02bc0b8016f02b402c80ac0109015602cc0868159021e015404a814d009201b4009804701aa042c0a88153⟩, ⟨0x359010007883ac1c20d90680300162091040018006a005,27,0x5bc0008016000a01f401180d9007800a8090816c02b805cc024810d00aa0534034806d01e60444085004701aa042c0a88153⟩, ⟨0xd916b202000fd07583841b20bc04f82440c004c,15,0x3f807d80f201ca04000448088011e041c085015202a0043406a0104⟩, ⟨0x6b201e20eb07083401800b5058821c100060,59,0x5180620137018e039006980220128014001f017500240020027814f00d000dc01c003500d6056001e80ee02d600d008900c1006603880a5814700b405d002380d501d603b0078010802a004340588159021e02cc084800000aa05840b3816e021601a4036815102a603cc088810a⟩, ⟨0x1baad6403c01d60e1068030016a0b10438200098035,56,0xc802d405780a9018a04a006100c700c2047c0908036007001ac0168169007a00a8021803201a2033006701620196039c098012e028a04d40998132011803ac07601080162056408780b30212015406a016102ce02540b7014d021601a4036815102a603cc088810a⟩, ⟨0x35380f907583841b2071026810406a005,15,0x1800c0080005a00ac03e802a01ee03780868095029a042c0a88009⟩, ⟨0x2000fa07903881a00b0050026810406a030,5,0x12400a604a4049805d⟩, ⟨0x1b22d6404001d60e106e036c1a00c005c026412208804382000f807902680d4060020,25,0xbc019202fc07c80cd0242025001d803e020e054008680b102b2043c059810901a801a4036815102a603cc088810a⟩, ⟨0xd916b202000eb07083641a00c005a82a413209104382000f2071034013406a030,25,0xe502c800c801a017a02f2020007d807d01b0037406d80da01b205480a8010d01a80254036814d021605440a980cb⟩, ⟨0x6c8b59010007583841b20d006002d415209104382000f2071034013406a030,37,0xba017e01f4024005d0020005c09401140128047c090803e02d200ac015017b0196054008680b102b2043c05981090000035004a814d021601a4036815102a603cc088810a⟩, ⟨0xdd56b201e00eb07083401800b5058821c100035,45,0x116002e02fc06c80bd00fa05040b88172025e011c07380ea02f8016c05780a902f005dc05680b202b003ac076010d0162056408780b30212000002a816102ce02540b7014d021601a4036815102a603cc088810a⟩, ⟨0x6b201e00eb07083401800b5058826410e04c,15,0x39c068812f025a0338047016201d603b006a00ca02c2036406d016e⟩, ⟨0x2f00f807803ac0fa07002c0124082035,18,0x5280840106017405800aa015c04140830109015602cc088015702a805480a8010d⟩, ⟨0x5e02e00f807803ac1b209904001f40c004d024810406a030,6,0x298093010002080bf8095⟩, ⟨0x6b201d60e1068030016a0b104382000c0035,38,0x678028025804b80a18142017c03040c00048002c05f803e80de01b200a8095812502d805700be810d02220428000005501a805840b380f302dc0284036814d021605440a98176⟩, ⟨0x35900eb07083401800b5058821c100060,32,0x274028009b00e401a6025001f017502b003b8082016b0068044801980e20296051c02d018100da05440a981110214054008680d402c2059c079816e⟩, ⟨0x1b23d4e03ac1c20d906002a010004101a80c0030005,20,0x20014011807d00780364024802a008e05340858151021a04840ae015800d203cc088810a⟩, ⟨0x1ac9d4e84001e20eb07083641a00c00540244100060026010406a030,32,0x2bc032002180de0206039405b80fc00ba03a405400fa020004fc09e8088026804cc048008b0114041c0840156021c035004a8121025605700ac0155⟩, ⟨0xd6484001e20eb07083641800a804c824410e080030010406a030,28,0x8c059002680e500c6011001a005f0076027402e00b701fe037806e00db0218035004a8121025605700ac015500d203cc088810a⟩, ⟨0xd6483c41d60e106803001620870400180082035,30,0xa8168009a02dc07b807e002c01240858046029a00a80c28184030603540860156021c000002a8167012a05b808d015c02d805600aa8161⟩, ⟨0xd6484001d60e106c8300132080038810406a030,27,0x37c0a000e001ca02f8022005d0076029c05b80ff01bc037006d80f802b6044004a8121025605700ac015500d203cc088810a⟩, ⟨0xd6483c01d60e106803001620870400130082035,32,0x16e00e401d803d004e010c0a280cc0264058c045814e021804840ae006901e604440850151021605340150187015805b80b3805502d805600aa8161⟩, ⟨0x1b2307582000e20580268124060005,17,0xa600f8024803d805400a602140400018020a04180ad8110024404940ae0158⟩, ⟨0x6b241d60e106803001620870400180082035,45,0xdf0280038007280be0086017401d80a7016e03fc07e00f701ea03d003f01890310042c0a6802a030e02b00c300f802ac04380ad8110000001540b3809502dc0484095815c00d203cc088810a02d805600aa8161⟩, ⟨0x35920eb07083401800b104382000c0041,14,0xb58112006603880a5814700b40628088810a02c203cc0ac0155⟩, ⟨0x1ac908003c41d60e106c83401800b1048810006a005,22,0xe004a010c001405b807e0026037806c804702d4035402a811a02b805600aa806d00d803ac0ab010e⟩, ⟨0x1ac9d37e6e01f20eb07083641a009104001c4060005,23,0x2040438002012c0624042800401f801f801500fd01ee040406f0105020c0558087015b022002540aa8151⟩, ⟨0x3647a9d08003ac1c20d004882000f207102c0124060005,4,0x2ba021c0450189⟩, ⟨0x35920eb07083401800b10438200080035,42,0xb3008a01ca0178021806302ca00b807f80fc005403d407a00d900fc063805380b7031a02b00c6000d02b60440000005502c2059c079809502dc04ac0ae015802aa0544036814d00d803ac0ab010e⟩, ⟨0x6b244e026408003e41e20eb070834016a060,14,0xa080f1027203bc04f810701c4051c08200ee0224052c088810a⟩, ⟨0xd6489c04c810007583841b20d005a826412208704001e40d0060,15,0x19c04e006501a4035c065010901a0055407101470182052c088810a⟩, ⟨0x1e20eb07083401800b5058821c100060,33,0x19000600b0006002a0322013405b8190008e0354000016102ce02540b7011602b805600aa814d00d803ac0ab010e029201680c7818b0304044408500f3⟩, ⟨0xeb07083401800b5058821c100060,42,0x72816601f800a807a80f401b201f80c4818d01580648045809e01dc041008900e20296051c02d018f029a0544036006d031605540c100eb022204280ab010e0000015406a016102ce03cc04a816e⟩, ⟨0x1ac808003ac1c20d906803001680b104882000c0005,48,0x4c025c012001e02380478010802000a20050004004f029e01a001b8036006a00c4056803d016405d0006803402d601a402c806d02a2054c07580ec01e0042408780b3001401540710033028e0304089014b01da03cc088810a⟩, ⟨0x7583841a00c0058821c100060,14,0x2b818f031606500c980eb01d803c00ab010e000005840b3816e⟩, ⟨0x1a9c15603c41d60e106c82c412208002080d4040005,31,0x70002804e00fa0568057800f0164002c08c011402b8004c024811f0242011c01f80d5021202cc0868111021405640878055001a05340858151⟩, ⟨0xd6403ac1c20d006002c410e080,52,0x600590020001f01f601fc0488009016c01f40bf00de01b6036806c803b0054048c090816c02b805f40cb003d008201a40a6806d021605440a98111021405480a8010d00aa03500b08095014602880b7014c01da003402d014a014806540798000⟩, ⟨0x3ac1c20d006002c410e080,39,0x624056018800fc03540858046029a00a807b80de016e012401d803c024205b00ae004100d205600c78155032e01680a500a4032a0430088810a02ac0438000005502c203cc04a816e⟩, ⟨0x1ac808003e41e20eb07083641a004101a80c0052005,21,0x1101f4046409f0115011c005c0b800fd01ee03780838108021a02540a6810b02a2054c0248013⟩, ⟨0x11004001f00f107583401900a8,8,0x1f403a009f013c020a04180838108⟩, ⟨0x359010007c03c41d60e106c834015009901c00d4060005,19,0x2bc026015c02e40058047019a00fa036806c8109016604340ac810f008e042c0a88153⟩, ⟨0xd6404001e20eb07083641a00b1048810406a005,29,0x4e001c02bc0ad011902b8006808a8116000600ac00b802a03360664024804701aa04240598159021e015404a814d021605440a9800d⟩, ⟨0x6a702000f907803ac1c20d906802c4122081030010406a005,24,0x15a01cc059009802b8031c08b006a001600f4016802b0054037808680b102b2043c0598109029a042c0a8800d⟩, ⟨0x10007c03c01d60e106c834014009904081e00c0041,22,0xa08139017c02800398103015a03ec06e80b0016c042408780b302a4054008680c800f401e406d00db⟩, ⟨0x35900eb07083401800b104c821c0c0035,43,0xa40708103025c051409880fb0284050005600be00e401d80cf001600fa05f806d80da01b200bc0a90150021a035008580ed02da03cc0ae00c800f401e40ce819c00da05440a9816e02ce05840000198⟩, ⟨0x6b202000ff07583841ac0d404902440c004c,10,0x6b010302640220046008f0212054008680d4⟩, ⟨0x375610007583841b60d005f02800fc060,7,0x51409c00c30140040c08100c8⟩, ⟨0x1ac807583841a00c0058821c0c0035,36,0xe402b005b00f6034201f40358004007a006c016802b0054067c08b015c00f401e40ce819c001a05480a8010d000003500b08167012a05b80cc006d029a042c0a88153⟩, ⟨0xd6403ac1c20d006002c410e060,44,0x2be005c04d00de00cc01ac057803d02b0011c03b0078006805ac06a8112018200cc071016d0296051c02d01a2021202cc088810a02b2043c000005501a805840b380f3012a05b80cc006d029a042c0a88153⟩, ⟨0x6b201d60e10680300162087,40,0x1602c008b00aa01720670006806600d6016801e814a029001c4038006f00dc028c02100a403460534036810b02a2054c08480ab0166055c0aa015202a00434000016102ce03cc0b70198⟩, ⟨0x67982300a804c0160082005,3,0x5c023814d⟩, ⟨0x4600b004902080d4032005,5,0x4003600b4015800d⟩, ⟨0x1bd708003e41e20eb07083641a00a802080d4060005,27,0x3e809f00a8011a0070002801600260124023002a034c01f80a8810b034a03f407b80de020e04200860156021c025408b011a⟩, ⟨0xd6484001e20eb07083641a00a805002040f2041,22,0x8180fc01400580074813b027a02ec0a201420208032005f00c000ee01d80378107021004280ac0155⟩, ⟨0x1ac913804001e20eb07083641a00b10488204082005,18,0x5201900294016002d01a5034e037805b81a801aa015406a0095022c05700ac0155⟩, ⟨0xd6489c02000eb07083641a00b10488204082005,21,0x10301f8028008200fd013604ec06000b701900510037007300e401d003a80ac035203500ac0155⟩, ⟨0xd6484001e20eb07083641a00c00588244102005,46,0x5a80c600c40514025813800c0028007180e60132032002680b8016e02d008201900224030407100a40296051c0a5005700b4011c0c600d501d803c0088810a01a80254095815c02b0055403601aa01e603ac0ab010e⟩]
def os : List (Nat × Nat) := [(367,0x6c8b59010007883ac1c20d906803001620910400180098035), (368,0x6a734db9b807c83841b204d02080d4052005), (369,0xc005402000fa079034016008203c01a80c0052005), (370,0xa8034013409203801a80c0052005), (371,0x6eab59010007883ac1c20d90680300162091040018006a005), (372,0x359010007883ac1c20d90680300162091040018006a005), (373,0xd916b202000fd07583841b20bc04f82440c004c), (374,0x6b201e20eb07083401800b5058821c100060), (375,0x1baad6403c01d60e1068030016a0b10438200098035), (376,0x35380f907583841b2071026810406a005), (377,0x2000fa07903881a00b0050026810406a030), (378,0x1b22d6404001d60e106e036c1a00c005c026412208804382000f807902680d4060020), (379,0xd916b202000eb07083641a00c005a82a413209104382000f2071034013406a030), (380,0x6c8b59010007583841b20d006002d415209104382000f2071034013406a030), (381,0xdd56b201e00eb07083401800b5058821c100035), (382,0x6b201e00eb07083401800b5058826410e04c), (383,0x2f00f807803ac0fa07002c0124082035), (384,0x5e02e00f807803ac1b209904001f40c004d024810406a030), (385,0x6b201d60e1068030016a0b104382000c0035), (386,0x35900eb07083401800b5058821c100060), (387,0x1b23d4e03ac1c20d906002a010004101a80c0030005), (388,0x1ac9d4e84001e20eb07083641a00c00540244100060026010406a030), (389,0xd6484001e20eb07083641800a804c824410e080030010406a030), (390,0xd6483c41d60e106803001620870400180082035), (391,0xd6484001d60e106c8300132080038810406a030), (392,0xd6483c01d60e106803001620870400130082035), (393,0x1b2307582000e20580268124060005), (394,0x6b241d60e106803001620870400180082035), (395,0x35920eb07083401800b104382000c0041), (396,0x1ac908003c41d60e106c83401800b1048810006a005), (397,0x1ac9d37e6e01f20eb07083641a009104001c4060005), (398,0x3647a9d08003ac1c20d004882000f207102c0124060005), (399,0x35920eb07083401800b10438200080035), (400,0x6b244e026408003e41e20eb070834016a060), (401,0xd6489c04c810007583841b20d005a826412208704001e40d0060), (402,0x1e20eb07083401800b5058821c100060), (403,0xeb07083401800b5058821c100060), (404,0x1ac808003ac1c20d906803001680b104882000c0005), (405,0x7583841a00c0058821c100060), (406,0x1a9c15603c41d60e106c82c412208002080d4040005), (407,0xd6403ac1c20d006002c410e080), (408,0x3ac1c20d006002c410e080), (409,0x1ac808003e41e20eb07083641a004101a80c0052005), (410,0x11004001f00f107583401900a8), (411,0x359010007c03c41d60e106c834015009901c00d4060005), (412,0xd6404001e20eb07083641a00b1048810406a005), (413,0x6a702000f907803ac1c20d906802c4122081030010406a005), (414,0x10007c03c01d60e106c834014009904081e00c0041), (415,0x35900eb07083401800b104c821c0c0035), (416,0x6b202000ff07583841ac0d404902440c004c), (417,0x375610007583841b60d005f02800fc060), (418,0x1ac807583841a00c0058821c0c0035), (419,0xd6403ac1c20d006002c410e060), (420,0x6b201d60e10680300162087), (421,0x67982300a804c0160082005), (422,0x4600b004902080d4032005), (423,0x1bd708003e41e20eb07083641a00a802080d4060005), (424,0xd6484001e20eb07083641a00a805002040f2041), (425,0x1ac913804001e20eb07083641a00b10488204082005), (426,0xd6489c02000eb07083641a00b10488204082005), (427,0xd6484001e20eb07083641a00c00588244102005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25a92c495849624992488c646022d916089c44a21e90ec8044011f78f687b23cf1e60ef874039d1c98cd066230a133893849824a11c88dc3701b60d2068833c10e07b03d41dc0e907383941c40df06e03381860c105d02d412008d04402180f407703b01a409c028 else (if page<2 then 0x45622a114e8994312145094847422a11108684041fa0f907483941c20d90528263ff9fbcfa67a13cb9e0cef67773bb1dd4e767253881c38df46e83739b60da26d035a9ab4d3e6733391970c566273019788bc25d42e096f8b7a5a82d39694aac50b28393e89d44c8 else 0x5ceae6d734b975c92ddd6deb5b5abad556a2b4b59f2cd5668b335992c95648b2257cab955b8adb56aaaa154ea9e54caa61500a72531a9814aea4f52028fd47ca3550b28013d295f49ea4ed270923491248123e91448923dd1e68f0471a3291928c6462230115e8ad)) else (if page<4 then 0x84a422a113082840c1ce0d704d81c40de06b0337f33f21f8efbd7c3bdf5eecf457973bbdddaeea7733a45d1ee8b741b9e1ce4e6372c3939c9ae4b724b91dc86e2e6f2b6ddb2cd9063731658a2c4b61db0b5858c2960b3055812bca5e4af1d78cbc35e02ef5740b9e else (if page<5 then 0x965cb2256f2b6959caca5612af94dca6a52d295949ca464db25492848ce4652288fec7f23f51f98fc47de3d51e78e8c68e32118f8c645ca2e316c8b5458e2c115f8af452628d1458a2449e247108883441620510188043f61f90fb87d43b21c90bb859c2c2131097 else 0x5512a7752ea8b5446a1f506a6fd3529a54c5a5852428e34649facfba71b3469a14d0668133f99eccea67333799accd2667331996cc9a6493139854c2661130597ccbbe5d72e99744b9e5cd2e5))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 29, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 349) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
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
theorem origin2Pg349 : ∀ k : Fin 1, 4988 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 5050 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (349+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 350) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4988+(i-4988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg350 : ∀ k : Fin 1, 5050 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 5104 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (350+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 351) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg351 : ∀ k : Fin 1, 5104 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5159 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (351+k.val)-5104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 352) : 5104 ≤ seedRef (i) ∧ seedRef (i) < 5159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5104) := by
  have h := origin4Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5104 ≤ i) (hi : i < 5159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5104+(i-5104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg352 : ∀ k : Fin 3, 5213 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5277 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (352+k.val)-5213) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 355) : 5213 ≤ seedRef (i) ∧ seedRef (i) < 5277 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5213) := by
  have h := origin6Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5213 ≤ i) (hi : i < 5277) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5213) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5213+(i-5213)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5213) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg355 : ∀ k : Fin 2, 5277 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5329 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (355+k.val)-5277) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 357) : 5277 ≤ seedRef (i) ∧ seedRef (i) < 5329 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5277) := by
  have h := origin7Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5277 ≤ i) (hi : i < 5329) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5277) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5277+(i-5277)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5277) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg357 : ∀ k : Fin 6, 5329 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 5396 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (357+k.val)-5329) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 363) : 5329 ≤ seedRef (i) ∧ seedRef (i) < 5396 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5329) := by
  have h := origin8Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5329 ≤ i) (hi : i < 5396) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5329) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5329+(i-5329)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5329) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg363 : ∀ k : Fin 4, 5396 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 5445 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (363+k.val)-5396) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 367) : 5396 ≤ seedRef (i) ∧ seedRef (i) < 5445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5396) := by
  have h := origin9Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5396 ≤ i) (hi : i < 5445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5396) := by
  simpa only [show 5396+(i-5396)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5396) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5445, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs352 : i < 352
  · by_cases hs350 : i < 350
    · by_cases hs349 : i < 349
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
    · by_cases hs351 : i < 351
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
  · by_cases hs357 : i < 357
    · by_cases hs355 : i < 355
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
    · by_cases hs363 : i < 363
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
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<5445
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5445 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5445) hj
    change Sat f (wantedMask (i-5445))
    rw [q]
    exact outGood f good _ hj
