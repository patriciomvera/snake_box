import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6520114004, 0xe005, 0x54012005, 0x94012005, 0x337011004c02401140500180044018005, 0x4401a005, 0xb401a005, 0x4400e2061018004401c005, 0x33740a100f0060020005, 0x4400a00300148080022005, 0xcdc04600ae0410148080032005, 0x9402a00d003801800a404c005, 0x1bd703881700a004d01e00c005a005, 0x36460eb06601f40e20500268104060005, 0x1b2307582000e20580268124060005, 0x1a6e08803ac1800900280124060005, 0xdeb81e40e2068032813406a005, 0x53019807d0388134092005, 0xdebeb235362ac1550a404e02661270330092005, 0xa603300e206502e014009a005, 0x21c04e017007801e006, 0x21d06302dc15209f047022010e006, 0x4400600200088038018008, 0x4400a00300100044018008, 0x42005a01d007803600a, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x6f5c0d803c01800b404800c, 0xba00d, 0x353a22107583701a000d, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x27807c02200f, 0x2f80fc03e00f, 0x4f80fc03e00f, 0xfc05e00f, 0x11e00f, 0xcbb0240114010, 0x104042011, 0x30814409e011, 0x2c80e4032015, 0x5a80e406a015, 0x19b806c034017c0a0048821c03c018, 0x19ba04f026003c018, 0xcdc028403c018, 0x3fe0f907b03ac1800b805b82d41520a604c825811003601a80c0050018, 0x33d0091044821c050018, 0xcf3066016a0a004b021c050018, 0x67983300b504f821c050018, 0x359027007583701b00d0048821c098018, 0x8003e41e80e806c02e014009904a0244114018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0x2080e4052019, 0x2080e406a019, 0x3c8104072019, 0x132019, 0x2f80fc03e01b, 0x4f80fc03e01b, 0xfc07601b, 0x17c0b601b, 0x19b80cf02f814009a04b024410e01e, 0x66e013c01e, 0x49e01e, 0x3645ac70b0038010006102c014004001f, 0xd6485801c008002c014004001f, 0x10404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0xcf387f82000f9075810407e01f, 0x4f817c07e01f, 0x30817c09e01f, 0x6f827c12e01f, 0x6f828413e01f, 0x93813e01f, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0x2800eb060027813008003f8104060020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0x6b241c008002c01580a0020, 0xb0038010006102e01600a0020, 0xdd583f01c008003081600a0020, 0x359216008003ac1c00be04001600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x1ac80b003ac1c00dd068024411008704001840b0020, 0x2080fc072021, 0x184082021, 0xba021, 0xeb070030013c021, 0x142021, 0x5a80e406a025, 0x1b2307582000f206802c00e006a027, 0xd403a01700a90530290110028, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080e406a029, 0x2080e406e029, 0x3c8104072029, 0x1b2307581e40d2029, 0x960152029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3e81b409a02d, 0x1bc07e02f, 0xa0030010004101f00f0070030, 0x1b2307581f40e2068028013c082030, 0xb802000f2071033814009e030, 0x1b2307582000fa071034014009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0x3485a1305b02d006c034, 0xda03d01780b50590290128034, 0x4ca034, 0x2080e406e035, 0x3c8104072035, 0x3c81d40aa035, 0x5a82cc14a035, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b829812c036, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0xd21685416c036, 0x4ce036, 0x2080fc076037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2aa138099c082039, 0x9940ea039, 0x172039, 0xd37690417403a, 0x690c17403a, 0xbe03f010007d03a01c409a03c, 0x15509c008203d, 0x17e03f, 0xd4e69b4190048, 0x69bc190048, 0x3081640a2049, 0x3881840a2049, 0x1b2307581c40d2049, 0xeb06e034019a0a0048823811004c, 0xd646a6c3980eb06e031011804c, 0x6a743980eb06e034012204c, 0x3980eb068033413604c, 0x353a1cc075834018804c, 0xd646a6c19804c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0x1840ba04d, 0x3881b40ca04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x3881840a204f, 0x30817c0ae04f, 0x3f81840be04f, 0x3881bc0ce04f, 0x5801c008003081780b0050, 0x69bf2900eb04881c40c2051, 0x36440eb04881c40c2051, 0x1d60e006703200e2051, 0x1a2051, 0x1d60e003001680ac054, 0x1b22d6381680ac054, 0x1840ba055, 0x3c81dc0ce057, 0x1b2059, 0x1840ba05b, 0x35edac706c832413205b, 0x1f40c205d, 0x1550a404e026612c09380c205d, 0x7e81f40da05d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x758380126060, 0x1ac707e83741ac060, 0xd916b1c1c0060, 0x6b241c0060, 0x6bdc1c0060, 0x36a5b2307303900cc064, 0x36a5b2307581e40e2069, 0x1d2069, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0xdeb6dec1ee0f205b81f80f0072, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1b2307e83d416a078, 0xd9183e01d6078, 0xdd587f02000f907582f016a07c, 0xfe03f41f40f4076037017807c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0xdd587f82000f907582f816e07e, 0xff03fc1f40f6077037817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b817c07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x1108248114086, 0x1128248114086, 0x1148248114086, 0x1188248114086, 0x6520114086, 0x4c8244112087, 0x548244112087, 0xeb068033c1920a604f826411c087, 0x4f824411e087, 0x67824411e087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x7381d60cf066832413e087, 0x5b82a414e087, 0x67832418e087, 0x6401a00a00488238118088, 0x6601700a004c8258128088, 0x6601b00b80500264128088, 0x3300d805c026412c088, 0x5882a4122089, 0x6482a4132089, 0xcbb652412408a, 0x1d608b, 0x6882c412208d, 0x33412208d, 0x67827c12208f, 0x6c8c1f00eb0600278132090, 0x6c01800b105702b0150090, 0x6c01e00c005882b8158090, 0x11484001f20eb0680300162090, 0x73c2000eb0680300162090, 0x7f42000eb0680300162090, 0x6601700b5054826412c091, 0x284132091, 0x3300f906482d4132091, 0x28413e091, 0x6882c4142091, 0x7882c4152091, 0x788344162091, 0x688334192091, 0x68833c192091, 0x68833c19a091, 0x12a093, 0x12e093, 0x3592093, 0x2d4132095, 0x5b827c132097, 0x28413e099, 0x7c82e416a099, 0x7c8364192099, 0xff06f82000ff075837818009e, 0x49e09e, 0x1ba0a1, 0x1a407202b01500a5, 0x4b20a8, 0x7c83a41920a9, 0x684815c0ac, 0x1d60ad, 0x1d60af, 0xd903ac16c0b3, 0x4ca0b4, 0x3f417a0b5, 0x7c83dc1ae0b7, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x1c407203501900c5, 0xe203d41900c5, 0x3641aa0c5, 0x38c0e606b03381900c7, 0x68833c19a0c9, 0x78834419e0c9, 0x1560aa8520270133096049c0cc, 0x3f41ba0cd, 0x7f83e41ee0d7, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x8083e41ee0e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x36a60f2, 0x8083fc1f20f7, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x42210f, 0x37ae111, 0x41a119, 0x40a11f, 0x37ae11f, 0x37ae129, 0x408141, 0x418141, 0x428141, 0x37ae141, 0x37ae14d, 0x42a161, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17d, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x4421a5, 0x4521a9, 0x4381b1, 0x4401b1, 0x4481b1, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4501bf, 0x4421c5, 0x4601c5, 0x43a1c7, 0x4381cd, 0x4421cd, 0x4481cd, 0x4421fd, 0x43a1ff, 0x4501ff, 0x15509c04c824e, 0xab44ca24f, 0x9c04c8259, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x37adbab, 0xd9103ac1c00a003081640a0020, 0x2800c004001f80b404101e00d406002e010007803600a, 0x1a6f06401840b4059, 0x19b81550300150098040010407e03801800a4040005, 0xcf466e42800f106002c412208002080f006a020, 0x26407e83ac1a00cd050024411c088, 0x1ac903081680b2019, 0xd4e88801fa0f9075832418009f048021c0c2051, 0xd91e9b81f20eb06c03401920c005a8280132091043820006a020, 0x34dc26507583801b00c9050026412208604001840a2020, 0x9901d60c9060024010c06102c8144040019, 0xeb07002800c2059, 0x6c8b3700eb06c8340140091044021c09801e, 0x27013203ac1a00cd0500244110087, 0xd9169b81e00eb07002000c205802800e006a01f, 0xab055429012705001800800260104060020, 0x1bd7d91ea701d60e004f024010e06102680c002800c, 0x1bd7d9169b81d60e0058827812204c, 0x1bd7d3703ac1c00b104f024410004c, 0x69bc2000eb06002c413e09004381840a2011, 0xdebeb235380f107583801a20b10480184040005, 0x36479e607582a009204101a80c0018005, 0x758380162081, 0x32ee0eb04f010407e02c, 0x75833c19a0a0049024410e04c, 0x1d60e0058824408200d, 0x160075838014008003081780b8020, 0x6f5f3700eb07002c412206102e0104052020, 0x3c01d60e0030013407803a01a80c005c00c, 0x3ac1c00b10488134082020, 0x36440f007583801620910308170082020, 0x36440f00758380162091030810404001e, 0x1b2207803ac1c00dc04f82440a204c]
def ts : List Step := [⟨0x36440f0075838016209f0488184082020,64,0x1a800bc09c00e6006e0310062803000d003540668172007401f8035008c028e0604022019302fc039007e012b026003180640171026404b00b6816b026201e40c480910320036c09700ef02d004bc05b807c022a059806780b40322046c08e0139025a012804180480324015808c016c02dc05bc0890113⟩, ⟨0x1b2207803ac1c00b10488184082020,51,0x1100b980fa015400dc061800b028c04f40638069028605080b900b5030406100860194010c01200c900cf015c02bc05a00b2032204b009900c8027204b40b6816b0262049808d811c00f2062402b0190000204b80778168025e05b00b7016f⟩, ⟨0xcdc0aa81800a804c020008203f01800a4040005,3,0xe40bb0037⟩, ⟨0xd9103ac1c00b10488184082020,47,0x840bf80b801be0098019809700ba051809f014302820148035007c030005f806e00fa00780658034010f01fc03fc0ca8168025e05b006d8001013805b8097016f01de05ac09880790312024009c812d0236047002b0190⟩, ⟨0x19b807583801620910308104052020,18,0xb300cf00f802d0035018e00a405100b90170032e06240480139025a046c08e0079⟩, ⟨0x66e01d60e005882a012208f0308160082020,25,0x21009a028c02100e001be05b006d812f00cc01a00cc00ef027204b408d811c031204fc0a3817202e0065c0878026⟩, ⟨0x2640b003ac1c00a0040018407e020,12,0x31a013005a00430218033c0b18166027204b408d811c⟩, ⟨0x1a00b805b82d41400990488238118087,7,0x52c074014f01d2038c06e0106⟩, ⟨0xf107583801620a00488184082020,39,0xdc01d019b01e202740b600db025e0664042006600d005dc03e806a022a01f00cd017e01de04c002b0190028e014803c8055028805c80b801970312024009c812d0236047007f80fe⟩, ⟨0x7883ac1c00b10488184082020,22,0x1b8177007401f00b1810c01f803e80ce013000a405100b90170032e06240480139025a046c08e0079⟩, ⟨0xd9183ac1c00b10508244082020,40,0x9604e00b40161019400b401b815d00a200e804c813a00f805b00c1016301ac0614086005401f803f407d010d02d204c00930056032001480a2017202e006240480139025a046c08e0079⟩, ⟨0xd37e5202c00eb07002801220800388184098020,13,0xa5014602a002b818b0152036c077817e013a04140b7016c⟩, ⟨0x1ac90b00380100071030816009e020,4,0x14a02a002b80a4⟩, ⟨0xcdc85801f20eb07002e016a0b105002440e206102600a0040018,31,0x47c08e80fb01d4026c0a7815b02be036406d00d80204062c05181a0020c00d40cf8105013a05b80b600ec025e019c0b400ef024e04c00c4817e⟩, ⟨0xd4ee5d82c00eb07002801220800388184098020,10,0xc580db014603b80d00105013a05b8077817e⟩, ⟨0x3593a9ccbb088443a1a80b003e41d60e006782f81700b504f825811c08804001c40c205801b00d4050020,25,0x5a0252025403280920100039c0410081002c039800100d700000414077813101060460089011300d004bc0b60158⟩, ⟨0x32ec22110e86a032016007c83ac1c00cf05f02e016a0a004f825812208804001c40c204c01b00d4050020,10,0x74010201e202700d180f202d604c40bf01a2⟩, ⟨0x6c8c3f80eb07002d410007803081600a0020,12,0x198032408b00b4016e016402c012a025a051c0b90170⟩, ⟨0x3ac1c00b10488184082020,58,0xbd817c021402ac05601a5034805480a58160029e05300a680f901d8041c0340083030a04bc0b601a2006e059c0d080ca00fa014401d006a022a01f00cd017e033c03080ce805500a4051c0a2017202e0065c0890113023004cc03c8189012004e4096811b0238024402b0190⟩, ⟨0x3647a6e13283ac19c0cd06002f81700a004f824410e08002080c0040006,40,0x240045c080008202b805600cd8107002c03980a60083019400dc0180068006401f4028803a00d4045403e011202260460094013001e201480a2017202e0024009c812d023605a009780df⟩, ⟨0xcf30aa8180091044821c10004101f80c0040005,5,0x68032c037406e0168⟩, ⟨0x1d60e00588244082020,51,0x25803a00920184040007f80ac02f006a009d00cf02cc069c05100df0316000806d800001dc059c0b40055030a04bc0a2016c02e402700b7019e02e002e805e80bc034c0640048805601de04cc0b6816b026201e40c48090027204b408d811c⟩, ⟨0x6c8f5900eb068833416a0a004c825812208c04382000e204101a80c0018005,40,0x23c026005080cc02bc05680b000bf024804680a680a7019c033c070807700f001d80c40096014402480810100024e04a00950136025804e4096816b026205200b90170025e05b00b700ac⟩, ⟨0x7583801a20b1048812408203f,55,0x63c0438072010c01e00098096024c02400a4017202e0033c007009c015806a807800e200c2036c077000002ce03bc05d003702d004bc0b6016e0070045403e01630086011809c812d0236047005e80620318062403c80c201fe04cc05e005f035205b40b58131⟩, ⟨0x3ac1c00d1058824408203f,73,0xc10068042809c010900f0032406500a700ea02880808092035603580670070017e00380068014013806a806100ff01e002b00938128026604d80960079031202400c6006200c001f00a2814802e405c005e016d02d604c40000106022a058c0218046027204b408d80e201b603b80b380ba01de018408e003702d004bc0b6016e017a017c01c01a9⟩, ⟨0x1d60e006c82c41320710300134070035,37,0xb0015a02fc03f80110112022006000ca01660428049000f024e04a009b012c00f2062405f014902e405c005e016d02d604c4000016702d004bc0b6016e017a03bc05d00b1⟩, ⟨0x1b23d4e03ac1b20a804c820008203801a80c0018005,15,0x30032006d01940428049018800d004c40a0017202e004bc0b600b1⟩, ⟨0x1d60e0058824408203f,51,0x10404d009c02a005780d6814c029a030807080fe035c00b00d6005e012204cc03c81890318018805e016d02d604c403e011502c6010c0230139025a046c00000e201b603b80b380ba01de018408e003702d004bc0b6016e017a017c01c01a9⟩, ⟨0xd91eb204cc25812703ac1c00d005c02dc14c0a004f82641220870388104060005,25,0xa201bc027c049000e0024033c091809c01e2066c0b58131024c05b808a8163027204b408d811c028a05c80b800df⟩, ⟨0xeb07002c4122041,63,0x33c0070123013806a807800ac0360030807300fe010601a0034807d00d402280460073035e038806d800001dc00dc0b38168025e051008a807c02d805c80b1816e02e0010c05d00bd017800e0023006100be01880d4818c0224044c08c00ef026605b40b58131024c01e40c48090027204b408d811c⟩, ⟨0x6c8f4dc0eb06483001700a004c821c10004101800a004001e,38,0x40008100ca0398088015202b0020c065014f029801f40288031022a01f007101630084010c0890113023005a0029003c01da01a0097809100a6024009c812d023605100b90170⟩, ⟨0x6c8f591a9c07583801a20c9048021c08203f018007c02800c,32,0x306063c03e009c02c60488090810c01440090024802202d604c40480139025a046c08e0025003604f00b90170015800a0013816702d004bc0b600ef⟩, ⟨0x3647ac8d4e03ac1c00d106482c413208702080a002800c,24,0x36400b80d9805300f20154014002702ce05a0097816c036203bc0c4814402e405c00480139025a046c08e003c⟩, ⟨0x1b23d646a701d60e006882c4082005,48,0x1e6042808400eb01d205380aa80f5030e02e8081810401dc036c0da0112022601540c48144012004e4096811b01da00140490010023804c4034000a0006006009e017202e000180560028004e059c0b4012f02d806c40778079⟩, ⟨0x66e055427013309602c00e0050826410006102800fc04000f,8,0xb602d4011810c005c0420093003c⟩, ⟨0xd91ea701d60e006882c4082005,42,0x22817e036406d806d80ee017a04140da808a00d2015402900530036001400500060050009c0b3809202d00040097816c01de04c403c8189012004e4096811b023806c409e0144028e05c80b800ac⟩, ⟨0x35921600758380140080028010407e039,20,0x19e0278034804301680280035004500b001f00bf019a024c017c05e808a0236047009c812d⟩, ⟨0x6f5c4b00eb07002c4142061028010403c005,39,0x54053013b02e80064020003f004a007000d8006001200ac01d005b022a01f005a8163008600680b48130024c000809e014700a60228029005f0288062404800790236047009c812d⟩, ⟨0x37ae25812703ac1c009004001840a004101f80e403e005,23,0x6280138007000c007001e802b00b6045403e00b500a0058c07781260120051c02f808a0236047009c812d⟩, ⟨0x1bd7d6489601d60e00588140082005,33,0x36004e05e400d80b2003e016c0260024021004300dd0045037203bc0b48130036204f00dc005200a6017c05e8079012004e4096811b028804700a38189⟩, ⟨0x6c8c1d60e006882c4082005,21,0x7c00d4059403481bb00a4017c05e816e036e02b003c8189012004e4096811b023805100b90170⟩, ⟨0x1b23075830016209002080fc072029,45,0x10600f6032408b0037022801e80b400d10096043809c016102ae05580a880d6011c054c0aa004a009203d0021813a00dc058c0b30165019401f001c806c00d601a808c0127022204480898139025a046c0b80091⟩, ⟨0x37afa6e07e83ac12007d01e00e806002e010006801c005,19,0x2d800e001e0006001000b8007004e01bc0b3816a02d00234097811202260460077813c⟩, ⟨0x6c8f4de0ff07e83ac1800b104f8260120061028806001c005,16,0x26a03080c30008004e036c01b003501de04cc0b4813000f204f00b90170⟩, ⟨0xd9189901d60e00588104040005,50,0x10017a003803280be802a007606fc049809400b8042008680b4033406ec05e816e02d806f806b004a008e012401f004c0048010c086013a019e058c0b30147037801a40de805200a601e40c48090027204b408d814402e405c00d8811c⟩, ⟨0x1b2315689941d60e006802f816209003f01e004001f,33,0xbb031a049405c80d4021602dc086816202b2046407b00f800a004e0064811602c804e8095012b025a05b40b58131023806240a38172022a032806b0170⟩, ⟨0x6eac5580ff07e83e41d60d006002d4162090,5,0xf8019604e008b00d0⟩, ⟨0x1b2308003ac1c00b1020808003e005,74,0x72810c01b6028c04e809e02ea017005a00ee005201c400e81bb017a0414013801e000e05b80b3806f02d805a005c80850106012c06980d102c403d807b8112022603bc0958126028e022803481bd005601f40318052008e02380248118019c07080e0809101ac012802980ca00a201f00c48079028805c80480139025a046c08a81c0037806c408e0170⟩, ⟨0x160075838014008003e81840bc020,3,0x5f802e00b4⟩, ⟨0xd9183ac1c00b1020808003e005,63,0x4bc018816c01ae05b805d00bd0388013c02700b90218034804f014e02c2023c0aa815302a8030807a8134026e070c06701c2038203580250112022603bc0958133024c051c0a501bc0122022803481bd00a606c408a808b00740148065005100f807000c48079028805c80b80090027204b408d811c⟩]
def os : List (Nat × Nat) := [(404,0x36440f0075838016209f0488184082020), (405,0x1b2207803ac1c00b10488184082020), (406,0xcdc0aa81800a804c020008203f01800a4040005), (407,0xd9103ac1c00b10488184082020), (408,0x19b807583801620910308104052020), (409,0x66e01d60e005882a012208f0308160082020), (410,0x2640b003ac1c00a0040018407e020), (411,0x1a00b805b82d41400990488238118087), (412,0xf107583801620a00488184082020), (413,0x7883ac1c00b10488184082020), (414,0xd9183ac1c00b10508244082020), (415,0xd37e5202c00eb07002801220800388184098020), (416,0x1ac90b00380100071030816009e020), (417,0xcdc85801f20eb07002e016a0b105002440e206102600a0040018), (418,0xd4ee5d82c00eb07002801220800388184098020), (419,0x3593a9ccbb088443a1a80b003e41d60e006782f81700b504f825811c08804001c40c205801b00d4050020), (420,0x32ec22110e86a032016007c83ac1c00cf05f02e016a0a004f825812208804001c40c204c01b00d4050020), (421,0x6c8c3f80eb07002d410007803081600a0020), (422,0x3ac1c00b10488184082020), (423,0x3647a6e13283ac19c0cd06002f81700a004f824410e08002080c0040006), (424,0xcf30aa8180091044821c10004101f80c0040005), (425,0x1d60e00588244082020), (426,0x6c8f5900eb068833416a0a004c825812208c04382000e204101a80c0018005), (427,0x7583801a20b1048812408203f), (428,0x3ac1c00d1058824408203f), (429,0x1d60e006c82c41320710300134070035), (430,0x1b23d4e03ac1b20a804c820008203801a80c0018005), (431,0x1d60e0058824408203f), (432,0xd91eb204cc25812703ac1c00d005c02dc14c0a004f82641220870388104060005), (433,0xeb07002c4122041), (434,0x6c8f4dc0eb06483001700a004c821c10004101800a004001e), (435,0x6c8f591a9c07583801a20c9048021c08203f018007c02800c), (436,0x3647ac8d4e03ac1c00d106482c413208702080a002800c), (437,0x1b23d646a701d60e006882c4082005), (438,0x66e055427013309602c00e0050826410006102800fc04000f), (439,0xd91ea701d60e006882c4082005), (440,0x35921600758380140080028010407e039), (441,0x6f5c4b00eb07002c4142061028010403c005), (442,0x37ae25812703ac1c009004001840a004101f80e403e005), (443,0x1bd7d6489601d60e00588140082005), (444,0x6c8c1d60e006882c4082005), (445,0x1b23075830016209002080fc072029), (446,0x37afa6e07e83ac12007d01e00e806002e010006801c005), (447,0x6c8f4de0ff07e83ac1800b104f8260120061028806001c005), (448,0xd9189901d60e00588104040005), (449,0x1b2315689941d60e006802f816209003f01e004001f), (450,0x6eac5580ff07e83e41d60d006002d4162090), (451,0x1b2308003ac1c00b1020808003e005), (452,0x160075838014008003e81840bc020), (453,0xd9183ac1c00b1020808003e005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 404 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24011e88f2465228913488e44021a10c8862430213906082a41420790388164091e28eec6dc3511a00c9062c3111880bf45d02dc16d0aa052028e1420a004c41c70de86082d41560a9853427e13409904c025010d06e02dc1540a204f027012608704180a4050027 else (if page<2 then 0x3df9e90f2c7943bf9d8cea27273931c6ce327103839bccdaa6bf3589a88d1c67233699a0ca86533289940c7c5ec2e2967cb3a58d2c015e0ae056e2b11574ab85572a914d0a5e52028e145ca2450528193fc9d84e527193809b84d926713289864c225c92dc93e488 else 0x5d6adf56f6b7a5bc2d6565ab2158c2c41618b0657cabb15c6abf554aa4951ea8e545a9ed4f4a6052e29654aaa51526292d444a1e506282940ea064fea7cd3de9e24eca67130a9834bda5e916688943a21690b284f426210505e82e4031ff4ff27f63fa9fb8fd47d5)) else (if page<5 then (if page<4 then 0x7663b11d78eba75b3ac1d5eea074fba79d38e9874ab9d1c9ee4e714b849be8de76e63709b80dad6d13649b1ad6e6b5b5a9acad436a034e9a4cd2567cb3e19eccf567a333d99cccb6643319982cb76523289942c8b640b1698b2c4461db0e9870c37615b0a97c0bda else 0x947ca2650927b939499a4c526192fc9564a7252923c91648524192048fa47b23c91dc8ea47322c912482e3c119e8cac5b62d31528a4c4e627112589244422090f9868c2e61650a883f419e09d0468133fa5fb8fad7d3bde5ed4f5d79dbc59df8ef0777bb49d9cecd) else (if page<6 then 0xb035816bd95ddadcd6aab4d599acbd62eadf53ba74d2128fd47ca3bd1ce8e5471a37d1ae8cb463a30d12688343da1c50b68554259e94f467a13be9decee675f3a09cdce5672138f9c74e2e6fb3769b9cdca6e33709b3cd2a6793299884c3a5e12cf966cb2e5932a2 else 0xb54daa2d4f6a3b4dda56d25691b42da0acf3675b28d8d6c31617b095842c15609))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 51, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 371) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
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
theorem origin3Pg371 : ∀ k : Fin 1, 5342 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 5405 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (371+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 372) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg372 : ∀ k : Fin 1, 5405 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 5462 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (372+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 373) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg373 : ∀ k : Fin 2, 5462 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 5516 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (373+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 375) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg375 : ∀ k : Fin 5, 5516 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 5565 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (375+k.val)-5516) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 380) : 5516 ≤ seedRef (i) ∧ seedRef (i) < 5565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5516) := by
  have h := origin6Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5516 ≤ i) (hi : i < 5565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5516) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5516+(i-5516)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5516) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg380 : ∀ k : Fin 2, 5565 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 5616 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (380+k.val)-5565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 382) : 5565 ≤ seedRef (i) ∧ seedRef (i) < 5616 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5565) := by
  have h := origin7Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5565 ≤ i) (hi : i < 5616) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-5565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5565+(i-5565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-5565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg382 : ∀ k : Fin 8, 5616 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 5658 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (382+k.val)-5616) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 390) : 5616 ≤ seedRef (i) ∧ seedRef (i) < 5658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5616) := by
  have h := origin8Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5616 ≤ i) (hi : i < 5658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-5616) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5616+(i-5616)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-5616) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg390 : ∀ k : Fin 1, 5658 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 5710 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (390+k.val)-5658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 5658 ≤ seedRef (i) ∧ seedRef (i) < 5710 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-5658) := by
  have h := origin9Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5658 ≤ i) (hi : i < 5710) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-5658) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5658+(i-5658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-5658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg391 : ∀ k : Fin 2, 5710 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 5753 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (391+k.val)-5710) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 393) : 5710 ≤ seedRef (i) ∧ seedRef (i) < 5753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-5710) := by
  have h := origin10Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5710 ≤ i) (hi : i < 5753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-5710) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5710+(i-5710)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-5710) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg393 : ∀ k : Fin 11, 5753 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 5802 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (393+k.val)-5753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 404) : 5753 ≤ seedRef (i) ∧ seedRef (i) < 5802 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-5753) := by
  have h := origin11Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5753 ≤ i) (hi : i < 5802) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-5753) := by
  simpa only [show 5753+(i-5753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-5753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5802, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs380 : i < 380
  · by_cases hs372 : i < 372
    · by_cases hs371 : i < 371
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
    · by_cases hs373 : i < 373
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs375 : i < 375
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
  · by_cases hs390 : i < 390
    · by_cases hs382 : i < 382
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
    · by_cases hs391 : i < 391
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs393 : i < 393
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12]
  by_cases h : i<5802
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5802 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5802) hj
    change Sat f (wantedMask (i-5802))
    rw [q]
    exact outGood f good _ hj
