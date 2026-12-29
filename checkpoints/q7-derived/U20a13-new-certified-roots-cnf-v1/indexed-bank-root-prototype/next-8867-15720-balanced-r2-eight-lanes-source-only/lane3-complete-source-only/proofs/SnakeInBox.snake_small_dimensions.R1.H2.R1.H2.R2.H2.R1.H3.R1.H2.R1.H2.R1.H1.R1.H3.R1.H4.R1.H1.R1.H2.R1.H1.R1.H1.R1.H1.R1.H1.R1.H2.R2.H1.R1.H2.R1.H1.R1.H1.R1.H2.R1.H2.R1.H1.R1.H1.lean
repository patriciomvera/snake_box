import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0x6f5c08802400a0030010005, 0x3901a80b0050024811006a02900a0030010005, 0x6b204121cc07583400ca03500a0030010005, 0x1b2307581a00b00500278124010005, 0x148064012005, 0x2480a4012005, 0x114012005, 0x13401a005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x9402a00d003501800a4032005, 0x34dc2ac09403ac1620910340100032005, 0xdeb81f40e80680328134048005, 0x1a80a404a005, 0x3280d404a005, 0x9402a00d003801800a404c005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0xdeb81f40a004d01e00c005a005, 0xd91e6e41d60a804001f40f207103400d4060005, 0x26812408a005, 0xa603300e206c02e0134092005, 0xa603300e206502e014009a005, 0x8c01e40b00290100064028008, 0x4600b00380100064028008, 0x9402a00d003801800a4048008, 0xdeb8aa80b803b010007c02800c, 0xa603300d805c028013408800c, 0x1acad4e853019806c02e014008800c, 0x5380dc05e027813408c00e, 0x5380dc05e028013c08c00e, 0x2780bc03e00f, 0x11e00f, 0x66e0130018, 0x184042019, 0x1330990042019, 0x1c80d4052019, 0x1c80dc052019, 0x12700e4052019, 0x3c80e406a019, 0x308164092019, 0x19b80cf037814009a04c823810e01e, 0xe106f034019209f04c824410e01e, 0x66e013c01e, 0x18404201f, 0x7081840a2021, 0x7081840b2021, 0x7082040c2021, 0xcdc0278130021, 0x3380dc052027, 0x1bc0ce027, 0x1dc0ce027, 0xcf466e4150028, 0x6798150028, 0x36f817c0b803f01e00eb04001f40b805002780f0060029, 0x1c80dc06a029, 0x3c80e406a029, 0x3881a4092029, 0xf807581c40d2029, 0x36a5b2307581c40d2029, 0x1b5007581c40d2029, 0x1a1405702b005c02c, 0x3f010007d03a01c40d806802e0140078030, 0xb802000f2071037013c092030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x162031, 0xd3703ac168034, 0xd3709c03f810007c83ac1c2034, 0x4ca034, 0x5a81d4072035, 0xdd58aa81f808003881940c2035, 0x3e81d40ca035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0xd3703ac16c036, 0x5e010007903a01a00b0038, 0x9940ea039, 0x19e612702a0130039, 0x172039, 0xd37690417403a, 0xbe03f010007d03a01c409a03c, 0x15509380fa03d, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0xe004001820be05e02e0140040, 0x4e2040, 0x18a045, 0x1a40ce047, 0x1dc0ce047, 0xd4e69b4190048, 0xd6569bc190048, 0x38814409a049, 0x38814409e049, 0x1b2307581c40d2049, 0x6a741d60e1068024409c04c, 0x3595a9b067033009c04c, 0x10007583841bc0cd05002440c004c, 0x1a9d08003ac1c20d806802440c004c, 0x6a742000eb07082440f804c, 0xeb06e033c19a0a0048822010e04c, 0xd4e83ac1c20d0064824411c04c, 0x7301d60dc066832412204c, 0x6a743980eb070834012204c, 0x35901cc075838412204c, 0xd646a6c19804c, 0xd656a7419804c, 0x30814409e04d, 0x3881840a204d, 0x1840ba04d, 0x1f40ba04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x99019a04d, 0xa4419a04d, 0xd4e87381fe0eb070824410e04e, 0xd646a6c19c04e, 0x3881840a204f, 0x3881bc0ce04f, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x75838419009104381c40c2051, 0xd4e83ac1c209104381c40c2051, 0x36440eb04881c40c2051, 0x7082040c2059, 0x1b2059, 0x1f40c205d, 0x6a741d60e106082440c205d, 0x1be05f, 0xd6483ac1c20d806082440e0060, 0x1babd6484001fe0eb06802640f8060, 0x1bab08003ac1c20d806802800f8060, 0x10007903841b20d005c027c13209604a0248110060, 0x6b2439a10007e83ac1c20d005e028013e060, 0x1ac90f004001f20e106e034013e060, 0x1b22d6387802000de06e0340140060, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x1bab07f03f0102061, 0xa401c2061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbf6d441e0070, 0x4081f40f2071, 0x4081fc0f2071, 0x375610007583841b00d005002040f2071, 0x4081fc0fa071, 0x35921e008003841b00d005002040fa071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x1ba907f03f00fc07c, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0x37561fc08003ac1c207c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0xdeb07f82000eb070830413e07e, 0x6eac1fc07e, 0x6b243901c407203841ba0d80680324110087, 0x8743901c407583841ba0d80680324110087, 0x4c8244112087, 0x648244112087, 0x6c034013e09904a0244118087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0x31c11e087, 0x3601a009f04d8264122087, 0x7381d60d00678324122087, 0x126087, 0x6601b00b80500264128087, 0x4f826412e087, 0x270132026412e087, 0x7381d60e1068033c13e087, 0x6401a00a00488238118088, 0x19f06c034014009904b024411c088, 0x3300c105a826412c088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0xfc83601700a004c825012208a, 0x7041b00b8050026412808a, 0x1d608b, 0x33412208d, 0x1ba08d, 0x384142091, 0x6082c4152091, 0x788304162091, 0x8841e40e106f835013e092, 0x43a0f206d03581a8092, 0xda03d01780b805a82c8148094, 0x2d4132095, 0x6082e416a099, 0x2701270304172099, 0x708364192099, 0x7c83841b2099, 0x8741f40de06e036c19409a, 0x36c13e09b, 0x49e09e, 0x6082fc16e09f, 0x7f830417e09f, 0x2700e003fc1fa0c105f02f01700a0, 0xf004001c20de06e03601a00a0, 0xd203ac1500a5, 0x1d60ad, 0x1d60af, 0xd903ac16c0b3, 0x4ca0b4, 0x7c83041720b5, 0x7c83d41aa0b5, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x7f83dc1be0bf, 0xab03f810007e83ac1c20c1, 0x1c407203501980c5, 0x3d41aa0c5, 0x7083641aa0c9, 0x3645ac707083681b20c9, 0x7c83841b20c9, 0x1d60cb, 0x3841ba0cd, 0x7c83841b20d5, 0x7f83841be0d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x1d60e5, 0x1d60e7, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x42a119, 0x37ae119, 0x410129, 0x428129, 0x432129, 0x37ae129, 0x41a149, 0x41214d, 0x41814d, 0x37ae14d, 0x37ae14f, 0x410171, 0x430171, 0x37ae171, 0x37ae179, 0x41217d, 0x37ae17d, 0x37ae17f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x4421a5, 0x4421b3, 0x4421b5, 0x4621c1, 0x4421c5, 0x4401c9, 0x44a1c9, 0x4521c9, 0x45a1c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4381e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x44a1f9, 0x4581f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x52224f, 0x15509c04ce264, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0xd9183ac0fa079038813c092030, 0xd9183ac0fa0710370184092030, 0xcf309382300a804c0160040005, 0x1d60e106802c4120087, 0xdeb6c883f80fe07803ac1b80d506602f016a08002f01700a004f02680f8060005, 0x19b807083601a00cf04c824410e01e, 0x6b201d60e1048823811004c, 0x1ac807583841a00cf049024411c04c, 0xf807803ac0d2029, 0x2020eb0708340162087, 0x359027007583841b00d0048821c098018, 0x1b2307582000f206802c00e006a027, 0x69bc2000eb07083601a009104381c40c0051, 0xd916b202000fd07583841b20bc04f82440c004c, 0x6b274df9b807c83ac1c20d906802440e2005, 0x1d60e10680300162087, 0x4001d60e106c034019e0c905c0264122087, 0x3645ac7070837c1a809f, 0x6b2049c0eb06603201500980308134040005, 0x35900eb07403841b00d0064824410e04c, 0x6c8c1d60cc04001c40d805c0280134060005, 0x19b806c034017c0a0048821c03c018, 0x1b23cf303ac15009803880d4060005, 0xd3784001d60e106c834013209104001c4060005, 0x1d60e106802c410e041, 0x15509c01820bd, 0x34dc27007803ac1820b905402600e006002680c0040005, 0x3c01d60a8038013407003501800a4032005, 0xd3703ac1c20d806802c410e060, 0x35921e008003ac1c20d806802800e20600280134060005]
def ts : List Step := [⟨0x69bc39019007583601a00a0048821c0e206c03481700a000c,19,0x32800f80c200b802e806280c6016a01800318096028803f8086014a028c050c0a0813f⟩, ⟨0x3ac1c20d806802c410e060,45,0xe0020013402500760032024c03d80780162010c0230169022a0480094012b025404a40b4007500e6044008600880294055c0a30008010c050c0338141027e059c07b80f8029204000000047019805380aa015a⟩, ⟨0x4e00f007583841b00d0054024410e0700308130060029,33,0x15e00be0258015801c003604200820025005200140a501550282028c0a18097013203e404c00a4028a05080a0013e01fa04dc005000f009404e40488000⟩, ⟨0x1bd6d3703ac1c20d806802c410e04c,48,0x2a402e003c803900ae020c047010f022402ac0750107020a04cc0068127007e055403681480100050c0518146029403e4052010101f404f807e80bd0000055009d8137012205ac01c00fb02d4016c0b180ce019a05680a70047⟩, ⟨0x1baad3703ac1c20d806802c410e04c,25,0xd007e05540a401430146051807c80a4000004ec048816b007003ec0b5005b02c60338066815a029c011c084016c⟩, ⟨0x3591a6e07583841b00d0058821c098020,24,0x2bc017c04b002b001a002c0aa814101fa000002d8163027604dc048816a007003ec066815a029c0410084016c⟩, ⟨0x1ac90e6072038810007583841b00d005c026412208703881840a204c,12,0xca01ac059015b00f401f807b814401fc04f807e80b4⟩, ⟨0x6eaf593a6e0b804a02000f007583841b00d006082a01220870308130080030,48,0xa0039401d00b1002401180b780930098027c05600ea02540484092011e0260046008c811700b402f806400d201a800f80b08143019203dc07c0149020000000660164020203e809d81370094038809c809102d600e007d805b⟩, ⟨0xd3703ac1c20d806802c410e04c,17,0x2502dc05540b8016d022004200b6004702a80334067015a029c016c0b1816a⟩, ⟨0x6eaf6a1a6e07e03ac1980c105f82a00fa06803081780a004d01c00c0048005,29,0x58016202400728050006c00d401a009200e800780038011003803dc07c0142028004f807e803801f600200390108021804500a50059⟩, ⟨0x1babda869b81f80eb066030417e0b505401f40d006102f013c09a03501800b0040005,43,0x88010004000bc04f402c007c00aa02c4048001d01ca00b80490050009e003801d004b02e4037c07000e801ee03e008080fa0284050009f00fd001404f0007803801f60020039010d022805280380059⟩, ⟨0x34dc10007803ac1c20d80680304150099048821c0e00610268100060020,67,0x3ac07600c501cc054c04b0173010a005406e8057016602b0075012a0242047809800700230046408b011700b401e405f00c8018e056c06900d4019203dc0660164020203e809d813701c401dc04d0100016a017c009814a0146025c0a28142028004f804c00f90148012809c809100b6000001c00fb0282050c04c80fd⟩, ⟨0x679849c0f007582a013007002680d4060005,5,0x1660048014c09e0038⟩, ⟨0xd3704001e00eb07083601a00c1054024410e0700308134080030,67,0x3900a980d102e4038401d00de015803a804280da009e033c08e011b023404c0016802e022e01680178030017c03200ba00d201a805d402f8013029405040518143012e026804c80df019203e404c00a4020005140a10140027c03f405e80cc02c8040407d013b026e038809e000f007003ec025013900b6000003b8091⟩, ⟨0x6f584ca1fc08003ac1c20c105401c40d006102680c0052005,26,0x3801e0038041c0850052021e0438020804400ae01d404700ab01d4040407d013b026e003c025000800ee02440390071⟩, ⟨0x27012706601b00c105a8280132087,3,0x2f806900d4⟩, ⟨0x3755a6e0fe83ac1c20d806802c410e020,63,0x114040807b029a02480878103000601e40838106020a02f0006800502ba00900bc0126023004a00990131025e03dc07c0142028004f807e80cc027604dc071000a009404e402d813c0010000003b809100e2050c0a3003f0290028c07c80a402ec05c40b50163019c0550023803801f603340ad014e⟩, ⟨0x1baad3703ac1c20d806802c410e020,91,0x39007380d001e603a407a80a001520234047807501ba011402180b300f604a8090811e00b401e408c0119022c045c06400c702b605e006900d4016a0248012005f003200340098110021804200bb80ea02f200fc0a081480286028c0a300c901ee03e0051014701fe029007c8142028004f807e80bd000003300b2010101f404ec09b804a01c404e402d813c007003ec03b809100e401c40bb0163019c03340ad0154029c011c0b50171⟩, ⟨0x6eac4e010007583841b00c104c824410e0710308134060029,30,0x73003d012c0294022005600ae01d404700ac01d404c008b80c702f0034806a00c9020203e8066013b026e038809c809100e20440089814a⟩, ⟨0xd3703ac1c20d806802c410e020,58,0x52805600ae039805600ea025c04c0091011f018a038c02e00b5007a0258000815d010200340028143029a00900b0817b02260420082014a02f4040407d013b026e0388005013c001e00e007d804a0272016c004000000ee02440bb017102d4058c06700cd02b405500a70047⟩, ⟨0x69b81d60e106c0340162087,83,0x28002880e4014a0444068814f007e01e407080de019e02140a401430238046c08d01300074032c01600c30146051808b80da01b6013c05b00bf016e02ec02c817b02f0034806a00b402a000b80b00024006400bc018802502f801c40bb007200ee05c401c013c01f6037c07c80a4028e03fc09f00fd017a000002380cc02a80334067014e02c8056808080fa026e01280710139012205a802d8163⟩, ⟨0x1a6f08003ac1c20d806802440e2061028013006a030,39,0x8c010806a00ba0180022814c00f6021404980dd025601300788126015e0238032006f00d801a007b80f8020203e80a200fe02920400066013b01220434088014a028c050c0a0813f⟩, ⟨0x6c8c1d60cc03e81c40c205c0280134060005,3,0x57c03a808e⟩, ⟨0x1a9d0e703ac1c209104381c40de067,7,0x2c403c009400f605180a18141⟩, ⟨0x1ac913804001d60e106c03401820a004081f00e2061,27,0x3a406e00e701c602c405300a8011e02740b2010101f4038809c8091025a04c408e813401ba03d8056812c026602a80a30143⟩, ⟨0x1d60e106c0340162087,48,0x1cc038c05300a8012a02580228181030004b40940131025e02a80bf8093003201dc0bf0110021801fc0a50099028c050c0420141027e05f4071004a027202440b500f701f005240800000008e03300aa00ce02b4053802d8163⟩, ⟨0x6c884e026408003ac1c20d905e02440c004c,8,0x2b0040806c813a026c040407d0143⟩, ⟨0x1ac807583841820b504c824410e04c,7,0x2e40a880c401680460092806d⟩, ⟨0x67984e010007803ac1c20d906082a01220870380180098030,39,0x570079003302a6006c0060027000a00900c2000a01c401280c18108020801980a5006e0146050c04b809901f2026005201450284050009f00fd000003300b2010101f4020809e0038⟩, ⟨0x1b22d6466e03fc1fc0e704a42000eb070837c1b20d0060826010e07101c00c0028008,30,0x21005f014001f404f00ed01e401e4058015c018200cc00d810f020602ac0a50107020c042007c80a4028e03fc0a0013e01fa02080a08024⟩, ⟨0x6a701d60e106c81c40d2029,5,0x5f01de00f001e80fd⟩, ⟨0x3645ac8cdc09c02000eb07083641a00c1054024410e0710300130060029,27,0x6180060027000a00900c2000a01c401280c1800002c8040407d006600dc04f807e80cc025004d40918133024e01b40c38141⟩, ⟨0xd91eb201d60e106c826412208703e81c4098030,14,0xa58079014e017c03480d601aa02d0066014101e201b809f00fd⟩, ⟨0xd6469b84e010007583841b20d006082a01220870388180098030,26,0xd0026014e04e0002800900920128012016103120410056014a028c0620099812700da040407d0000010404f001c00fb⟩, ⟨0x1b23cf304001d60e106c82a012207102600d4060005,22,0x34009b00be05580030011003800ec05380d601aa058400780fd010400f80a48100007004200a50146⟩, ⟨0x4e026408003c81c20d9068030416a09f04c824410e060,6,0x4480d201a6030005a00bd⟩, ⟨0x69b84e010007803ac1c20d906803041500910438180098030,34,0x96013301160124054001a004c00140048024031803d808100d9027004e809b00480094062c082014a028c050c0c50185007004f007d80f9020203e80000082⟩, ⟨0xd3784001d60e106c834013209103e81c4060005,7,0x26c053816201ac050c0a0813f⟩, ⟨0xd37e6e01d60e106c834013009103e81c406a005,17,0x51009c026c0150095014e00900ac814902000208088814a028c050c0a0813f⟩, ⟨0xd9183ac0e20580278124052005,6,0x20062000c00f80a48100⟩, ⟨0x6c8f3720eb05401f40f207103400d4060005,2,0x4d8016⟩, ⟨0x34de0eb07083641a00a804c02440fa07102780d4060005,17,0x191014e03bc0300190007c00dc0c780fc028803f80a481000104050c0a0813f⟩, ⟨0x4e010007803ac1c20d906803041500910438180098030,21,0x8a0204036409d0136009406480c70099028601900360068028204fc0c680000198059008080fa⟩, ⟨0x7803ac1c20c105a82a012208703801840b004c,25,0x24004a04f00a680fb020804fc0a501840282028c0a18097013203e404c00a4028a05080a0013e01fa000009b8091⟩, ⟨0x6b201d60e106802c410e04c,31,0x40c083014d001a00940c38024007004f007d813f03080504000013b026e065007101390122064c02d816302a8011c0410182019c03340ad014e⟩, ⟨0x1d60e106802c410e04c,26,0xc9018e00c801a009f80fb0316050c0ca819401c4012809c8091032600000238154019a03380ad014e00b6058c0410182⟩, ⟨0x6f5f53827008003ac1c20d90680304132091043818009a029,14,0x6c818c026c0120025001300be035407c80fd020203e8000013f⟩, ⟨0xf007582a00e004d01a80c0032005,8,0x2cc009c01c00fb027e05040a18099⟩, ⟨0x4001e00eb07083641a00c1054024410e0700300134080030,47,0x47409a005a0092013c050802802ca006800d802601b204e009b004a033000140048024032e037c00000cc02c8016c08080fa010404100a500a3012e05140a10140027c03f404c00f9014804f001c00fb027e05040a18099⟩, ⟨0x2000f007583841b20d006082a01220870380134080030,28,0xbe03540098175009404e409b8091033200e007d813f029405040518143012e026407c8098014805140a10140027c03f4000005b⟩, ⟨0x1a6e13804001d60e106c8340182099048821c0c0034,8,0x1b2063009b0048009403e408080fa⟩, ⟨0x7581c40b004d02480d4052005,8,0x40184003001701300290004000a⟩, ⟨0x1a6e13804001e00eb07083641a00c10540264122087038818009a030,24,0x10e02c404d809c02ac0044084014a0076051805401430282017c0ce019b02a6035806a80fd0000020801c00fb⟩, ⟨0x67982000eb07083641a00a805002600e206002680d4060005,31,0x4a406b808c01b00570019801b020603d008300ee01da003002f81870282050c0138161033803e80780140027c03f40410009000a009009e0038⟩, ⟨0x6c882000eb07083701b20d0064828013e060,12,0x252035c04600d802b803b807680fa01e0050009f00fd⟩, ⟨0x1b2208003ac1c20dc06c83401980a004f81c40d806002e0134052005,12,0x212042c00a001800c2017c0cf81870282050c07e8082⟩, ⟨0x69b82000f007583841b20d006082a01220870300134080030,43,0x47409a005a0092013c053802800a8006800d8104029405180d000f600ea01cc0130102015c036403b0138027404d8025019e000a0024012019d007004f007d80df000003300b2005b020203e8041019a⟩, ⟨0xd3784001d60e106c83401320910388180060005,11,0x2c404e0087014e06380b100d6028c050c0a0813f⟩]
def os : List (Nat × Nat) := [(361,0x69bc39019007583601a00a0048821c0e206c03481700a000c), (362,0x3ac1c20d806802c410e060), (363,0x4e00f007583841b00d0054024410e0700308130060029), (364,0x1bd6d3703ac1c20d806802c410e04c), (365,0x1baad3703ac1c20d806802c410e04c), (366,0x3591a6e07583841b00d0058821c098020), (367,0x1ac90e6072038810007583841b00d005c026412208703881840a204c), (368,0x6eaf593a6e0b804a02000f007583841b00d006082a01220870308130080030), (369,0xd3703ac1c20d806802c410e04c), (370,0x6eaf6a1a6e07e03ac1980c105f82a00fa06803081780a004d01c00c0048005), (371,0x1babda869b81f80eb066030417e0b505401f40d006102f013c09a03501800b0040005), (372,0x34dc10007803ac1c20d80680304150099048821c0e00610268100060020), (373,0x679849c0f007582a013007002680d4060005), (374,0xd3704001e00eb07083601a00c1054024410e0700308134080030), (375,0x6f584ca1fc08003ac1c20c105401c40d006102680c0052005), (376,0x27012706601b00c105a8280132087), (377,0x3755a6e0fe83ac1c20d806802c410e020), (378,0x1baad3703ac1c20d806802c410e020), (379,0x6eac4e010007583841b00c104c824410e0710308134060029), (380,0xd3703ac1c20d806802c410e020), (381,0x69b81d60e106c0340162087), (382,0x1a6f08003ac1c20d806802440e2061028013006a030), (383,0x6c8c1d60cc03e81c40c205c0280134060005), (384,0x1a9d0e703ac1c209104381c40de067), (385,0x1ac913804001d60e106c03401820a004081f00e2061), (386,0x1d60e106c0340162087), (387,0x6c884e026408003ac1c20d905e02440c004c), (388,0x1ac807583841820b504c824410e04c), (389,0x67984e010007803ac1c20d906082a01220870380180098030), (390,0x1b22d6466e03fc1fc0e704a42000eb070837c1b20d0060826010e07101c00c0028008), (391,0x6a701d60e106c81c40d2029), (392,0x3645ac8cdc09c02000eb07083641a00c1054024410e0710300130060029), (393,0xd91eb201d60e106c826412208703e81c4098030), (394,0xd6469b84e010007583841b20d006082a01220870388180098030), (395,0x1b23cf304001d60e106c82a012207102600d4060005), (396,0x4e026408003c81c20d9068030416a09f04c824410e060), (397,0x69b84e010007803ac1c20d906803041500910438180098030), (398,0xd3784001d60e106c834013209103e81c4060005), (399,0xd37e6e01d60e106c834013009103e81c406a005), (400,0xd9183ac0e20580278124052005), (401,0x6c8f3720eb05401f40f207103400d4060005), (402,0x34de0eb07083641a00a804c02440fa07102780d4060005), (403,0x4e010007803ac1c20d906803041500910438180098030), (404,0x7803ac1c20c105a82a012208703801840b004c), (405,0x6b201d60e106802c410e04c), (406,0x1d60e106802c410e04c), (407,0x6f5f53827008003ac1c20d90680304132091043818009a029), (408,0xf007582a00e004d01a80c0032005), (409,0x4001e00eb07083641a00c1054024410e0700300134080030), (410,0x2000f007583841b20d006082a01220870380134080030), (411,0x1a6e13804001d60e106c8340182099048821c0c0034), (412,0x7581c40b004d02480d4052005), (413,0x1a6e13804001e00eb07083641a00c10540264122087038818009a030), (414,0x67982000eb07083641a00a805002600e206002680d4060005), (415,0x6c882000eb07083701b20d0064828013e060), (416,0x1b2208003ac1c20dc06c83401980a004f81c40d806002e0134052005), (417,0x69b82000f007583841b20d006082a01220870300134080030), (418,0xd3784001d60e106c83401320910388180060005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 361 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2f0177cbbc5d32df16ecb5c5a72d29584ac054e28493e89ee4f422610ec84e4251f10f687aa3d21e88f3c79a3be15e0aa452429112c095447a1b60d2067823811608704102000f907a83c41dc0ec073839019e0ce065030c18209003e01e80ec06702080e4070028 else (if page<2 then 0x4c2a6112e096f4b725912be95c4aba55127a93c49d24e125c927491a489228912488242d1f28f7478a3c11ca8e3464a2bd15a8a8453a269130883418208cffe7e93ee9eecf427973cb1e50eec73b39b9c38e147083761b60dae6d134f99d4ce6672338999ccc4603 else 0x62b3141896c4961eb0cd85ac2c614b08182ec15609b049794bb75da2e8173cb9b5c82e3d6e8b575aaad4d698b3e59aacd1666b325972cb5656b28593ac95644af9572ab6d5aaac95542a9d53ca8d541aa09502a73531a98149ea3c51b28bd458a0e505a7a53c0988)) else (if page<4 then 0x883441620510188043f61f90ec87242ee1670b084dc2260bb04d81c40de06700c802bf9dfaefbd7d0be79f24f827bcbdd9ed8f457973ad1d2ce947433a09cf0e6372c3939c86e3b71a3795ba0db76d93675b2ad9069ab4959fece967232c595eca2646b21d8dcc59 else (if page<5 then 0x999ccc665b324989cc2a613308980cbe65d72ea974cba25cf2e6972cb765b72b39594ac655f29794aca52527292948ca2651128794349ea4f125c92b48fa46923391948c6451212905c81a3fb1ea8f4c7963711b18d6c6b233f1638b145862bd1498a3c49e247108 else 0x15eeaf6d7aebbb5daaea56f6b595a9ad3d68ab4159cac4d60eb0554ba9ed41a9c14dfa6d525a92148ea4151c68bf3de9c6cd1a6853419a04cfe67b33a99cccde66b334))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 11, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 331) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin2Pg331 : ∀ k : Fin 1, 4988 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 5050 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (331+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 332) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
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
theorem origin3Pg332 : ∀ k : Fin 1, 5050 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 5104 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (332+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 333) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin6Pg333 : ∀ k : Fin 6, 5213 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 5277 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (333+k.val)-5213) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 339) : 5213 ≤ seedRef (i) ∧ seedRef (i) < 5277 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5213) := by
  have h := origin6Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5213 ≤ i) (hi : i < 5277) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5213) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5213+(i-5213)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5213) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg339 : ∀ k : Fin 4, 5329 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5396 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (339+k.val)-5329) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 343) : 5329 ≤ seedRef (i) ∧ seedRef (i) < 5396 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5329) := by
  have h := origin8Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5329 ≤ i) (hi : i < 5396) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5329) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5329+(i-5329)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5329) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg343 : ∀ k : Fin 1, 5396 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5445 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (343+k.val)-5396) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 344) : 5396 ≤ seedRef (i) ∧ seedRef (i) < 5445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5396) := by
  have h := origin9Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5396 ≤ i) (hi : i < 5445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5396) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5396+(i-5396)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5396) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg344 : ∀ k : Fin 1, 5445 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5506 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (344+k.val)-5445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 5445 ≤ seedRef (i) ∧ seedRef (i) < 5506 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-5445) := by
  have h := origin10Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5445 ≤ i) (hi : i < 5506) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-5445) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5445+(i-5445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-5445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg345 : ∀ k : Fin 9, 5506 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 5561 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (345+k.val)-5506) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 354) : 5506 ≤ seedRef (i) ∧ seedRef (i) < 5561 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-5506) := by
  have h := origin11Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5506 ≤ i) (hi : i < 5561) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-5506) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 5506+(i-5506)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-5506) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg354 : ∀ k : Fin 7, 5561 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 5615 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (354+k.val)-5561) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 361) : 5561 ≤ seedRef (i) ∧ seedRef (i) < 5615 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-5561) := by
  have h := origin12Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5561 ≤ i) (hi : i < 5615) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-5561) := by
  simpa only [show 5561+(i-5561)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-5561) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5615, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs339 : i < 339
  · by_cases hs332 : i < 332
    · by_cases hs331 : i < 331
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
    · by_cases hs333 : i < 333
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs344 : i < 344
    · by_cases hs343 : i < 343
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
    · by_cases hs345 : i < 345
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs354 : i < 354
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
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13]
  by_cases h : i<5615
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5615 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5615) hj
    change Sat f (wantedMask (i-5615))
    rw [q]
    exact outGood f good _ hj
