import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x4440e406a02c014009204400a0030010005, 0x11103281600a004900a0030010005, 0x36460eb05400e006a0300148030010005, 0x36460eb054010406a0300148030010005, 0x44009e0300100044010005, 0xd6407382200eb06803241200870180080010005, 0xc8044012005, 0x148044012005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x114012005, 0x337011004c02401140500180044018005, 0xdebeb203980eb06e02300920350148050018005, 0x4401a005, 0x13401a005, 0x4400a00300148080022005, 0xd402a005, 0x9402a00d003501800a4032005, 0x11404a005, 0x37ae04d02480d4052005, 0x66e023009802c0104052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0xd6483ac0b40580280124052005, 0x67982300a804c0160082005, 0x26812408a005, 0x4400a00300100044018008, 0xd916b1c0c205a02680e006002000c8050022008, 0x46007002000c8058028008, 0x46006e035010007c032008, 0x9402a00d003801800a4048008, 0x35380eb0640248120009, 0x8140d404101f80dc05800a, 0x1d600b, 0x4400a0030010004401c00c, 0x88013c09a030010007c02200c, 0x6f5c0b803c010006802800c, 0xeb07001800b4050024811003200c, 0x8240d803c01800b404800c, 0x35381100758320180090043814006000c, 0xa603300b8050026812808800c, 0x156853010207d027813408800c, 0xab4298081028013408800c, 0x4f80fc03e00f, 0x2f813c09600f, 0x11e00f, 0xcbb0240114010, 0x104042011, 0x288134092011, 0x32ec013, 0x66e04ca1f808c04001fa0f906482a40f0058020808002c014, 0x1f80dc03e017, 0x12e017, 0xcdc028403c018, 0x67985582aa14809c03300a00438130050018, 0x67983300b504f821c050018, 0xeb05082440c0018, 0xcdc06601f20d805a824410e018, 0x66e0130018, 0x104042019, 0x2080e406a019, 0x132019, 0x13601b, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0xa0030008203701a80c004001f, 0x10404201f, 0xa0030008203e01e00e0060020, 0x155050018004101f00e0060020, 0x1d60b1048810407c020, 0x1b23075830013c09904801e4082020, 0xb003800c205e02e01600a0020, 0x184082021, 0xeb070030013c021, 0x6798150028, 0x4b2028, 0x1b2307581a4092029, 0x1b2307581e40d2029, 0x5882a414a029, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x2080e406e035, 0x7a82d412a035, 0x7a82e416a035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x4ce036, 0x4081e4082039, 0x19e612702a0130039, 0x172039, 0x15509c008203d, 0x17e03f, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1b230fe04001d60bc05a82040c2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x1e00eb070024c102041, 0x1f00f00758380102041, 0x1ac907e0380102041, 0x18a045, 0xd4e69b4190048, 0x69bc190048, 0x2d807c03801b40c804c, 0xdd584001d60d006682300f804c, 0xd646a6c19804c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0xeb068817409e04d, 0x1740b604d, 0x1840ba04d, 0x96419a04d, 0x99019a04d, 0xab419a04d, 0xd646a6c19c04e, 0x1a2051, 0x1b2059, 0x1840ba05b, 0x1af6d6383581a805b, 0x1550a404e026612c09380c205d, 0x1be05f, 0x758380126060, 0x6b1c1fe0e006f835019e060, 0x358e0e006d03581a8060, 0xd916b1c1c0060, 0x6b241c0060, 0x1d606b, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x1f2079, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0x7f02000fd07c83ac16a07c, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac3f810007d03b01aa07c, 0x6eac3f810007d03b01b607c, 0x7f02000fd07d03b01b807c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b817c07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x6520114086, 0xcc03601700a004f8264110087, 0x1560aa852027012c06601b00cc0500264110087, 0x648244112087, 0x4f824411e087, 0xab055429013809603200d004c825c122087, 0x7381d60d00678324122087, 0x6601b00b80500264128087, 0x4f826412e087, 0x2000f907883ac1b00d006482e0132087, 0x7201f20d70680324152087, 0x7201d00d80680324188087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x5882a4122089, 0x6482a4132089, 0xcbb652412408a, 0x1d608b, 0xe603b01b80d0066832818808c, 0x9903980eb06e034019a08c, 0x33412208d, 0x13608d, 0x1ba08d, 0x6882c412208f, 0x6c01800b105702b0150090, 0x6c01e00c005882b8158090, 0x11484001f20eb0680300162090, 0x73c2000eb0680300162090, 0x7f42000eb0680300162090, 0x11484001e20eb0680324180090, 0x3300f906482d4132091, 0x28413e091, 0x6882c4142091, 0x7882c4152091, 0x788344162091, 0x688334192091, 0x4500f206d03581a8092, 0x6d01e80bc05c02d4148093, 0x6c8b58e093, 0x3592093, 0x2d4132095, 0x28413e099, 0x7c82e4152099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x49e09e, 0x7f837c19e09f, 0x1ba0a1, 0x1a407202b01500a5, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x7c82e416a0a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7883a41a20b1, 0x4ca0b4, 0x7c82e416e0b5, 0x3f417a0b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x4ce0b6, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x7c83dc1d20b9, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x6a83341920c5, 0x7483641920c5, 0x78834419a0c9, 0x78834419e0c9, 0x7c02000f907883ac1a00c9, 0x7c83641aa0c9, 0x7c83c41d20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3f41ba0cd, 0x7c02000f107703b01d00d0, 0x7f83e41ee0d7, 0x5220e0, 0x1d60e5, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x408111, 0x410111, 0x42a111, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x428141, 0x37ae141, 0x37ae14d, 0x37ae161, 0x41216d, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x44a1a5, 0x4401b1, 0x4521b1, 0x44a1b5, 0x4421c5, 0x44a1c9, 0x4521cd, 0x43a1cf, 0x45a1cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x44a1f9, 0x4501f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x4501ff, 0x4581ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x37adbab, 0x1c407a83901980c5, 0x6f584e01fc08003e41d607c, 0xdd5eb202000f107582440f804c, 0xeb07002800c2059, 0x37afa9c075838019c0b104f02400c2005, 0x1b23075838016209e0488204098041, 0x45a0ff07e83ac1b609f, 0xdd587f82000f907582dc13e07e, 0xd6484001fe0eb06b035013e07c, 0x197608801840920300100044014005, 0xeb07002c4102040, 0x6b241d60e00588244102061, 0x1baa08003c41d60d006482d4132078, 0x3ac1c00b104882040c2005]
def ts : List Step := [⟨0x1d60e00588244102061,52,0x1a603cc08180e0014c04c40940125027404e009b813501ec026005400a1019e03400490093028e01b808580020006055c09f8140021805080a2015500c4012c07300bf020c041c08400a900ca019c02700e9027c028c033015401ee03e0088010a⟩, ⟨0x1babd3703c41d60e005882040c2004,67,0x21402680a5010801880230049008e016002d80ee00a203bc02a008101e4034c04b00e3018c03a00400127026604a009d00ca027004dc09a80680124024c08580020006039807380f4017e041402a80a900c20194027005701d204f807b80f802b004fc0a0010c0150019c08d011c029203d805081100214028c0330154⟩, ⟨0x37afa9c08003f41f20f107583801920b104801f00c2005,35,0x2ec05e80d701b60358071814e0020031807e0080024e04880650138026e026007300e700aa03a409f00a301ee03e0088010a022a0048019013f028004300a100bf⟩, ⟨0xdebeb235380f107583801a20b10480184040005,32,0x600134016014d00f6003c06b807600fe0538013001e002003ec07e00800282046c08e001200e4054c01900bf022a04fc0a0010c02840154012810d⟩, ⟨0xdd5ea701e20eb07002c4102061,57,0xda016400f806f805900b4002806901230136027004e809f0012032c06500c902b602ac08580d4012602500ad007202a6056408a80a102920424083802502860504086805501520194027005701d204f8051806602a803dc07c0110021400c809f8140021805080ac00bf⟩, ⟨0x1baad4e04001e20eb068030016209003e01e00c2020,42,0x5003e001205580390153022a052c06500c9004a0154074813e014603dc088010a006402380848091029004380a2800001a8050c0a0810d01cc00d409f81400218039c07a01420156042c0a380bf⟩, ⟨0xd916a6f3700f907883641ac0d106481840700300100050022005,11,0x2800f803e010601d806d80fe01f6050c0a30145⟩, ⟨0x6a701e20eb07002c4102061,86,0x15002400e8012400e80170232047400200050228044c089002b004601c80af005800b6020408200ef01e003c807180c6024e04cc09c013701da052c05000a702b603a0040015d002400540558000021603500a2808e028e057007300e701e8022c012808f01220520087010902860504086805501520184032806400ce013802b80e9027c028c033015401ee03e0088010a006a00c809f8140021805080ac00bf⟩, ⟨0x1e00eb07002c4102061,25,0x98014204d8048012600de023406380e601ce0424087009101520190074813e014601980aa00f701f004400850158⟩, ⟨0x1ac9cdc04001fe0f907583641ac0c005b02400f80610280104060005,29,0x47008a016c0a9007301b8036c008001202a600c809f80e601ce03d005f8025009c015c09f00a301ee04400850115023405240a38145⟩, ⟨0xeb07002c4102061,74,0x39801b01f6014403b8084010401ec0268085014a01880230049008e016002e010c028005840770081020803bc07800f201c6031800080e80100049c09980aa0274047008d00ca027004dc09a80a8029202600490147012801c006a81450288057c0b0015801d2015c09f00a3009c019c033006501cc039c05f810500aa02a403081540220042807b80f8⟩, ⟨0x6c8f53810007c83ac1800b1048021c0f8005,38,0x7800db01c603a00158010018c031c04001270266032809c01370124025c07480f6027c028405180e601ce044008500f700aa04540a48147002400c809f81400218050805f8095⟩, ⟨0x3757ac807c83c41d60e0068824010e08103f0104060005,47,0x4e80a8812001dc02b00808039008a0118017002700ec01fc06d80fb01f8003c05e80d800820144015801e002000500318080022004280a0810d020a03dc07c00a9022a046c0a48033002400c809f8140021805080a200bf⟩, ⟨0x10007c83c41d60d006482e0132087,2,0x6d80b4⟩, ⟨0x35901ce08804001f20f1075834019209004380c0040005,14,0xb280d8007c0140005000b001200c809f8140021805080a200bf⟩, ⟨0x1f20eb07002c4120081,68,0xbe012806e00e500c403c407900a401de03a802d80ec008e03a402b813d008a037406f0087016e01fc004002302cc04ec09a00c80192059004600a800d201b40b180e601ce03d00878110021403dc07c00550152045408d0149028e02240a18141021a000805580be010c00cc019013f028004300a101440114058805f8154⟩, ⟨0x35381100758320180090043813406000c,10,0x1a002b00e40434019013f028004300a100bf⟩, ⟨0x3647ac808003c41d60d006002c412008703e01e4082005,34,0x26003b007c048c005000b019600240b40076013203280648141021a015408a8149028e00cc0090032027e05000860142028802fc074813e014603dc088010a⟩, ⟨0xeb07002c4120081,66,0x2100430050049003c812000ec01fc017803b01ae02cc07d80fc00620130020802b004c004000a008002d20054074805700c404f802480a300bc01ac049806f02ce0048019803200aa02a403081540220042807b80f8022a04680a481470112050c0a0810d000402ac05f013f028004300a10144011402180b100bf⟩, ⟨0x375619908003ac1a00a0048823811007c,9,0xc40170027808f013602460484083810a⟩, ⟨0x4b010007f83ac1c00d0066032414009f04c82440f8060,39,0x4e40a8009f0110016806c80da017202b40b580b3015e041405700ab017c04fc0a0010c028405100450086017e02840a3808902860504086805701ac03a409f00a301ee03e0088010a⟩, ⟨0x3e01d60e00660324162081,50,0x23804f00ba040402280dd02d800f001f001600ae04f802980a801460140071006c00d6033c068009300de0440085010501ee03e002a80a902a8045c08d0149028e02240a18141021a000809f8140021805080a2008a017e02180b1016a⟩, ⟨0x3647a6e0fe04001d607c03c0104052005,6,0xd009f014204600a48147⟩, ⟨0xcf304601f20d906482a0082005,3,0x7006d8081⟩, ⟨0x1b23d6409c01f20f107583401980c9058824410e0810268104018005,45,0xc007a0018074805700c004f8078002d029401c405b016f02dc01fc0588133025404880960129026c04c0097012f00a003f407f80cf020c04400850141021a01540548116023605240a38140021805080a20095⟩, ⟨0x3c01d60e00660324162081,68,0x8c0404028803700b603b800c803601de020402580f2012c00fc07180e4007c038406601270266048809c01370130024800a80e900ae03d805100a1014602a0034806a0118039807380f4021e0440085010501ee03e00548154022c05240a38089028605040868002027e050008601420288022805f808602c405a804a816d⟩, ⟨0x7583801980c9058820409a00c,24,0x2e003400b8816d01ee03e00aa0089028605040868002015602f809f8140021805080a2008a010c058805f816a⟩, ⟨0xd91e7982000f907883ac1a00c905a82c412208702080d4018005,14,0x1e800c0244001c098016f00a003f40678055022c05240a38140⟩, ⟨0x7c83ac1c00c9058820409a00c,78,0x1b804500b600d80a800ef0102012c04400f2012c00fc07c80e3016a039001f00c001c203300958127026604a80910139027004dc08100f60124026405080a800d201a80460173012a039807380f4020e04000878110021403e00548154022c05240a380890286050408680ab017c01f806100d102d403a400a805700fa05c8001013f028004300a10144011402fc0430162⟩, ⟨0x3ac1c00c9058820409a00c,63,0x3e805d00b001ac030001e003e02560478091009a001804e009b8102000c0264050805000bc01ac067809300de05d0074805701a2030803e007e00fa05c8083810802000440085010501ee03e002a80a902a8051c04481430282043400100ae02d402ac05f013f028004300a10144011402180b100bf⟩, ⟨0x1d60e006482c410204c,36,0x1fa0230049813200d201ac08f80750170034406100af019a01d80a7810f015205500a380890286050408680ae02d402ac05f013f028004300a10144011402180b100bf⟩, ⟨0xeb0700324162081,13,0x175002605d8001013f028004300a10144011402fc0430162⟩, ⟨0x3757ac813809901d60d0058824410e081026811008200c,24,0x27802940968062016e012c06f00a8009001fc036804601ba00b4051813d027c04400850141021a02a408d8149⟩, ⟨0x1babd3707f833c1980c804001f20eb06802d413e091044021c0fc04902080d4050005,22,0x2200210070030c02d8020001a010001f80b802a200ec05780cd01cc039c07a01160292043000a80a8⟩, ⟨0x7c83ac1c00d0058820409a00c,59,0x29002d8062008e012c022804f02f20478091013a024804e009b813501300284034806a011802f00678050003003a402b817801cc039c07a010f01ee03e002a80a902a804680a481470112050c0a080ab017c05a800e807202ee0434001013f028004300a10144011402fc0430162⟩, ⟨0x1fe07c83ac1c00b104f02040fc035,28,0x148016c03100470096011402780e601ce03d007c00550152055008d0149028e02240a18141021a05000860142028802280b1016a⟩, ⟨0x3e41d60e0058820409a00c,72,0x8401100140021007001e802d8020001a00a4020003f02a200ec0bd81220274049009b81350130006000a80a1015003a402b806900d404f8046002e019c0340062808002f4039807380f4021e02a403081540220042807b80f8022c046c0a481470112050c0a080ab017c05a800e807202ee0434001013f028004300a10144011402fc0430162⟩, ⟨0x1d60e0058820409a00c,33,0x1800ae01400bc00cf01a001bc0be001d01ee03e00aa0149028e02240a18141000402ac05f013f028004300a10086017e05a80390177028802280b1010d⟩, ⟨0x1b23d6403e01d60e00488204098041,6,0x35814c012601bc0548147⟩, ⟨0x36479e607582a009204101a80c0018005,3,0x380038050⟩, ⟨0x1d60e0058820406a00c,66,0x238046007e01e001d005100b603b800881510256048809d0138026e04d408100990142028c034806a0118033c0bf801501cc039c07a010f0220042808280f701f00154054811a0292051c00100ab017c04fc0a0010c0284021805f807202ee0510066814f018401d80bf017d02d402280448162028605040868154⟩, ⟨0xeb07002c410200c,39,0x4ac060813801a003d4046010201da03ac0348111014604f802b0057030005f8061007602fa039807380f4020e043c088010a01ee03e00aa0089028605040868142028802280b1016a⟩, ⟨0x1b23cf303ac15004901c00c0048008,6,0x11005200a0045c0a48147⟩]
def os : List (Nat × Nat) := [(344,0x1d60e00588244102061), (345,0x1babd3703c41d60e005882040c2004), (346,0x37afa9c08003f41f20f107583801920b104801f00c2005), (347,0xdebeb235380f107583801a20b10480184040005), (348,0xdd5ea701e20eb07002c4102061), (349,0x1baad4e04001e20eb068030016209003e01e00c2020), (350,0xd916a6f3700f907883641ac0d106481840700300100050022005), (351,0x6a701e20eb07002c4102061), (352,0x1e00eb07002c4102061), (353,0x1ac9cdc04001fe0f907583641ac0c005b02400f80610280104060005), (354,0xeb07002c4102061), (355,0x6c8f53810007c83ac1800b1048021c0f8005), (356,0x3757ac807c83c41d60e0068824010e08103f0104060005), (357,0x10007c83c41d60d006482e0132087), (358,0x35901ce08804001f20f1075834019209004380c0040005), (359,0x1f20eb07002c4120081), (360,0x35381100758320180090043813406000c), (361,0x3647ac808003c41d60d006002c412008703e01e4082005), (362,0xeb07002c4120081), (363,0x375619908003ac1a00a0048823811007c), (364,0x4b010007f83ac1c00d0066032414009f04c82440f8060), (365,0x3e01d60e00660324162081), (366,0x3647a6e0fe04001d607c03c0104052005), (367,0xcf304601f20d906482a0082005), (368,0x1b23d6409c01f20f107583401980c9058824410e0810268104018005), (369,0x3c01d60e00660324162081), (370,0x7583801980c9058820409a00c), (371,0xd91e7982000f907883ac1a00c905a82c412208702080d4018005), (372,0x7c83ac1c00c9058820409a00c), (373,0x3ac1c00c9058820409a00c), (374,0x1d60e006482c410204c), (375,0xeb0700324162081), (376,0x3757ac813809901d60d0058824410e081026811008200c), (377,0x1babd3707f833c1980c804001f20eb06802d413e091044021c0fc04902080d4050005), (378,0x7c83ac1c00d0058820409a00c), (379,0x1fe07c83ac1c00b104f02040fc035), (380,0x3e41d60e0058820409a00c), (381,0x1d60e0058820409a00c), (382,0x1b23d6403e01d60e00488204098041), (383,0x36479e607582a009204101a80c0018005), (384,0x1d60e0058820406a00c), (385,0xeb07002c410200c), (386,0x1b23cf303ac15004901c00c0048008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22010d085c42b20c104c81c4061f80e6872c3651a88d0064831d1888ae856a2b11570a8c53c28e1428a1050027012b08103f41dc0ea071c284141090847423611708603981aa0b70500270128093044822010a08403f01f40d205f0280134084040014009c04c013 else (if page<2 then 0x525a91147ea3e50f287541aa0a503a8193909c64bda5e9296914489a44121a90a484a40d2048fe47e23ed1f48f847b22cd11284f42720f4ffa7f63fa9f74fa67963ca1e24ea26993471a08ca86532ce9600aaa53c29a1468a2c4ca25e12e496e4ac25512308ca44d else 0x714b849be8de76e13705b80dad6d4b685b38d866b53591abad4c6a0349da34d1767cb3cd9d4ccf667332d98acc1652328d944ca16503269932c9664a324d924c85640b2018c0c5b62d3161888c3b61d30e1856c2a5feaded6f4b775ba2d6565ab0c57d2bb15c6a8e)) else (if page<4 then 0x8c045d22dd16d8b5c50227712589244422070f9875437e1bb0da86ac3221870be85cc2d216509583f419e099046819c09a03afe97ee3f05f5af7d7bcbdddeecf667aebc59df8efb7793badd9aecc7623af1d74eb67513a81d3ee9e74e3a61ceee5f728b93dc86e42 else (if page<5 then 0xa30d12687142ea16d0aa851427a13509684941ba0d502a813408a03d01a7b53d69e9cf1a77339c9c8ce3e6fd3769b9cdca6e33709b44d9e6313109784b3e59b2b59514a224f727993b49d64cd262923c91648524091f48f647923b91d48924171e08dac67a32b18d else 0xb26d92ec83640b1cd8b6c51626b0dd852c0b4e7a5dd27290947ea3e51e68ef473a3951c68df463))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 10, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 330) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg330 : ∀ k : Fin 1, 5253 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5299 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (330+k.val)-5253) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 331) : 5253 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5253) := by
  have h := origin1Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5253 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5253) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5253+(i-5253)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5253) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg331 : ∀ k : Fin 1, 5299 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 5342 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (331+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 332) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg332 : ∀ k : Fin 1, 5342 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 5405 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (332+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 333) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg333 : ∀ k : Fin 2, 5616 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 5658 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (333+k.val)-5616) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 335) : 5616 ≤ seedRef (i) ∧ seedRef (i) < 5658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5616) := by
  have h := origin8Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5616 ≤ i) (hi : i < 5658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-5616) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5616+(i-5616)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-5616) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg335 : ∀ k : Fin 9, 5658 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 5710 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (335+k.val)-5658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 344) : 5658 ≤ seedRef (i) ∧ seedRef (i) < 5710 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-5658) := by
  have h := origin9Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5658 ≤ i) (hi : i < 5710) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-5658) := by
  simpa only [show 5658+(i-5658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-5658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5710, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs332 : i < 332
  · by_cases hs330 : i < 330
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs331 : i < 331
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
  · by_cases hs333 : i < 333
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs335 : i < 335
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10]
  by_cases h : i<5710
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5710 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5710) hj
    change Sat f (wantedMask (i-5710))
    rw [q]
    exact outGood f good _ hj
