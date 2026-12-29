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
def ws : List Nat := [0xd3702e815c0ac0490228024004, 0x685015c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0xe005, 0x4401a005, 0xb401a005, 0x13401a005, 0x4400e2061018004401c005, 0x4400a00410148080022005, 0x6402a005, 0xd402a005, 0xcdc046013005802080a4040005, 0x1a80b404a005, 0x37ae04d02480d4052005, 0x6c8c1d60cc03e81c40c205c0280134060005, 0x67982300a804c0160082005, 0x26812408a005, 0x53019807d0388134092005, 0x37afb2307583300fa079038813c09a005, 0xa603300e206502e014009a005, 0x21d06302dc15209f047022010e006, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb81840b603c010007c02800c, 0x6f5c0d803c01800b404800c, 0x19b8088026012008a043814006000c, 0x35381100758320180090043814006000c, 0xa603300b6050027813408800c, 0xd4e853019806c02e014008800c, 0x4200d, 0xc405a00d, 0x27807c02200f, 0x1f807c03600f, 0x2f807c03600f, 0x1ac8075836c1a00a00470220098010, 0xcbb0240114010, 0xca483ac120010, 0x1ac907002000c205c02d0124040011, 0x184042011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x122011, 0x32ec013, 0x3592013, 0x19b806c034017c0a0048821c03c018, 0xca483ac130018, 0x66e0130018, 0x184042019, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x132019, 0x2f80fc03e01b, 0x13601b, 0x19b80cf02f814009a04b024410e01e, 0xd806802f814009f04c824410e01e, 0xcdc06781bc0d704d024410e01e, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0xa0030008203701a80c004001f, 0x3645ac70b0038010006102c014004001f, 0x18404201f, 0x2080fc05e01f, 0x2080fc07601f, 0x3f810407e01f, 0xd6483f81c00db04001e40b801f, 0xa0030010004101e00e005e020, 0x1a6e0a003ac18008001c00d4060020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010007d02080f8060020, 0xa0030010004101f00f0070020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0xaa8280101058810407c020, 0x33cc2ac15505001e20b10488200082020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x1ac80b003ac1c00dd068024411008704001840b0020, 0x184082021, 0x3081640a2021, 0x4081840b2021, 0xba021, 0xeb070030013c021, 0x5a80e406a025, 0x26507883ac1d00d006302c014c0a00488220090028, 0x4520e806c03241880b805802a410e028, 0x6798150028, 0x4b2028, 0x2080e406a029, 0x36a5b2307581c40d2029, 0x1a1405702b005c02c, 0x3e81c40da02d, 0x5c029c080038819c0c205b028013c09a030, 0x364617007582000fe071034014009a030, 0xb801e40e2067030814009e030, 0x1b2307582000fa071034014009e030, 0x5c010007103601a00a0030, 0x40a0eb0388104074031, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x5e00fa0790340160082035, 0x1a6e0db03d81d60be05c029812c036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c8104072037, 0x172039, 0xd37690417403a, 0x15509c008203d, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x1f00f00758380102041, 0x1ac907e0380102041, 0x18a045, 0x33210007c83c41d60de068021c09c048, 0x1d60c8058028012409103881840a2048, 0xd4e69b4190048, 0x69bc190048, 0x3081640a2049, 0x3c81840b2049, 0x1b2307581c40d2049, 0x192049, 0x1a9b067033009c04c, 0xdd584001d60d006682300f804c, 0xeb06783341900a0048822010e04c, 0x6a7439e0eb06c03401900b8050026410e04c, 0xeb06e034019a0a0048823811004c, 0x1a9d07583701a00c9050024411c04c, 0x6a743980eb06e034012204c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x353a1cc075834018804c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x3881840a204d, 0x1d60c804801840a204d, 0x34da0ce06401840a204d, 0x1840ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x3881bc0ce04f, 0x5801c008003081780b0050, 0x5c010007103701b00d0050, 0x3081740b2051, 0x4081840b2051, 0x1d60c804801c40c2051, 0x1e00eb0700338190051, 0x1a2051, 0x1ac903c81840b4059, 0x6b241d60c804c01840b4059, 0x1d60c804c01e40c2059, 0x1b2059, 0x1b605b, 0x1f40c205d, 0xd646a6f370091047821c0c205f, 0x758380126060, 0xd916b1c1c0060, 0x36a5b2307303900cc064, 0x1d2069, 0x1baa07c03c01d6069, 0x7e82040fa06d, 0xdbe07c01d60d006482c0152070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0xd9183e01d6078, 0x6b241f0078, 0x1f2079, 0x7f01fa0f4075833417807c, 0xfe04001fa0fa076037017807c, 0x37561fc08003ac19a07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0x6eac1fc07e, 0x202081, 0x1128248114086, 0x1168248114086, 0x6520114086, 0xcc03601700a004f8264110087, 0x4c8244112087, 0x648244112087, 0x7381dc0d00678328112087, 0x6c034013e09904a0244118087, 0x4f824411e087, 0x67824411e087, 0x67827c11e087, 0x29c11e087, 0x31c11e087, 0x33702700cc03e41b00b80500264122087, 0xf883ac1a00cf0580280122087, 0x8003c41d60cf0580280122087, 0x126087, 0x4f826412e087, 0x270132026412e087, 0x7381dc0d0067832812e087, 0x6601f20d805a8280132087, 0x2000f907883ac1b00d006482e0132087, 0x31c14e087, 0x7201f20d70680324152087, 0x6b832418e087, 0x6b833c18e087, 0x39c0eb06f034019e087, 0x6401600a00488238118088, 0x6401a00a00488238118088, 0x3200d0058024411c088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x548264122089, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x13608d, 0x1ba08d, 0x7381dc0d0067832818c08e, 0x6c8c1f00eb0600278132090, 0x1f00d804001e20eb0680324180090, 0x11484001f20f10758340180090, 0x7f42000f10758340180090, 0x8003c41d60cd0580280124091, 0x284132091, 0x7882c4152091, 0x688334192091, 0x68833c192091, 0x788344192091, 0x68833c19a091, 0x78834419a091, 0x78834419e091, 0x43a0f206d03581a8092, 0x12e093, 0x6c8b58e093, 0x3592093, 0x2d4132095, 0x7c82e416a099, 0x27012703e4172099, 0x7c8364192099, 0x1ba09b, 0x7781fc0e006f83681ac09e, 0x49e09e, 0x7f837c17e09f, 0x6f835c19e09f, 0x7f837c19e09f, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x7883a41920a9, 0x1d60ad, 0x6f81fc0c005f82e816c0ae, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x3f417a0b5, 0x7e83e41ea0b5, 0x4ce0b6, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0x1560aa81fa0bd, 0x93c1be0bf, 0x8002020fe07c03c01c00c0, 0x4e20c0, 0x3ac1c00c1, 0xe203d41900c5, 0x6a83341920c5, 0x1c407203501980c5, 0x7381dc0de068033c1940c6, 0x6b833c1920c7, 0x7401e00e006883381980c8, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3741aa0cd, 0x3f41ba0cd, 0x3bc0fe070037c1aa0ce, 0x1b22d6383681ac0d4, 0xd6483681ac0d4, 0x1ae0d5, 0x1b60d5, 0x3f41ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x37c1b20d7, 0x3f41ba0db, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x8083e41e20e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x36a60f2, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x37ae111, 0x41a119, 0x37ae119, 0x432141, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x408161, 0x418161, 0x430161, 0x37ae161, 0x37ae171, 0x41a179, 0x438191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x4521b1, 0x4581b1, 0x43a1b7, 0x43a1bf, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4421cd, 0x4481cd, 0x45a1cd, 0x4481cf, 0x4521d1, 0x43a1df, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4421fd, 0x4581fd, 0x4401ff, 0x4481ff, 0x458201, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x37adbab, 0x6f584e01fc08003e41d607c, 0x1baa0a003c01d60e006482a014009104001840a0020, 0x33700de06c0340140099048822010e01e, 0x375627008003e41d60d8050026410e07c, 0x6eaf6460f907583601920c004802040c2041, 0xeb06783341900a0049024410e04c, 0x1a6f06401840b4059, 0x6c8c1fa0eb06e036016a0a004c821c0f8078, 0x3ac1c00a003081640a0020, 0x26407e83ac1a00cd050024411c088, 0x1bd7d3703ac180080030816c06a02000c805002200c, 0x3593a6e13203c41d60d0060026412c09104702201000790308164040005, 0x37afac9d3703ac18008003c81840b2035010005002200c, 0x1d60d8068033c1920a004f8264128087, 0x7583801920a004381840b2020, 0x13283ac1c00c905001840b2020, 0x6a743980fd075834012204c, 0x9901d60c9060028012208603081640a2020, 0x9901d60c9060024010c06102c8144040019, 0x34dc140075830010004101c008003e011, 0xd3709901e20eb06c03401920c005002641200860400138098020]
def ts : List Step := [⟨0x3ac1c00c905001840b2020,54,0x8f8108024004a802200ba023a050009f008d01e005900b3016b02ba031406300ff0122026c0bd8179032800bc0c900b2005000a40150025032200f4083014402e605d00c78139018e06380748135026c049009e81430270046808d80a70146028004f8188⟩, ⟨0xf907883ac1a00cd0580280124091,8,0x22005b009a00ea01e603ac09a8136⟩, ⟨0x1d60c8060028013009103081640a2035,43,0x44009a00d301a802580488196016401f80338032017200c00530135026c04f405180a000e601d408a810f021a050c09c011a029205fc0be817c018e03a00ba81760274020007f817b00fe020409d80e9⟩, ⟨0x3593a6e07583401800a004882000f206102c80d4040018,36,0x2ee017c039001f008400600170074008a0128023806b0148029c0398075028604e008d014902fe05f40be00c701d005d40bb013a0016000007f80e9021a00b40878115⟩, ⟨0x353a0f007583801900a0048821c0c2051,9,0x91030a025005100b2027a05f007f817b⟩, ⟨0x6a744420eb068032012204c,5,0x1260116023c0488163⟩, ⟨0x13283ac1c00a004881840b2020,51,0x17402d804801ea019c07100ce012c06680cc815402b2055c06c80b90330032401a0197014e028c050007300ea0454087810d028604e008d011b029205fc0be817c018e03a00ba81760274020007f817b00fe06540408188027603a40348111⟩, ⟨0xd64e9b81d60c8060026010006102c80d4040011,17,0x18a014a00c00bb013a02fe05f40be000b000a000007f80e9021a00b40878115⟩, ⟨0x9941d60e005001840b2020,78,0x1d004300e801340678110020a030c09a013f025604b006f80d801e205a80b4015b011e02200ac815602ae040406c819c006c02e400b818c0136001401480b200480254050819b001604440348135026c049009e80a70146028004f807300ea050c09c011a02360000086802d021e04540a4817f02fa05f006380e802ea05d809d008001fe05ec03f81950102062009d80e9⟩, ⟨0x13203c41d60c8060028013009103081640a2020,45,0x16f022c0594093819001220448003811300d0006000500b9032e029401800a6026a028c0bb013a00e601d400000ff01d20434016810f022a02000bf817d02f805ec03f8081027605100ba003d02e6050c09c011a⟩, ⟨0x3ac1c00a004881840b2020,58,0x8480c300fa010c069004c0096035009f0096012602e4048818b0312035c064819e019a066405380a3014001cc03a8000021a00b40878115029205fc0be817c018e03a00ba81760274020007f817b00fe06540408188027603a40a20174020c00f40b9819d028604e008d011b⟩, ⟨0xd64e6e01d60c804c01840b203c010007c018005,7,0x6000500a5006005fc0be817c⟩, ⟨0x1d60e005001840b2020,82,0x368070025c02e808b011c011802380b6815e02c605800b7015602ae036c08481080230032007700df0196022006b81a0019e01c404d81270326001401480910164009004a80a1033e00f4083014402e605d00ce80c7029203a00bf8175000005f4039817601fe00b40be0075027405ec040007f032a020405000a303100434087811501d204cc09a8136024804ec09e81430270046808d80a7⟩, ⟨0x3ac1c00d006482800c2059,74,0x5d00a4024602a005900fc00c4037405700e501cc047804501280186019c07580ed020e06340710182019800e00990137027a015002a80cd02a005fc0be817c02c0055c0b4015602a805880ac80e401ac015c0538100022205cc01e8040028604e008d00c9018e03a007f817b02f201d408a810f004805d401380e9006005d803b00530236043401881a1⟩, ⟨0x3e01d60e006482800c2059,78,0x8c80bd007603b407600e0022e019c06000c100c6004c05d0135019a05400b7015702b605580aa015902e4056807200d600ae029c080011102e600f402001430270046806480c701d000c0018809b01ee02b400a00b201f004f40a5017f02fa015800180ff00a8024407b01a2004805d40bb0076004e03a40998141026e04c80be017b02f201d402981a1022a046c087810d⟩, ⟨0xd4ee7984520eb06c03301920b804001f40e206e03081700a000c,26,0x2d805a00f80178057001d013c019c04c800f028204dc00180c701d005d40bb00ff01d205280a8017f02fa05f00bd8091⟩, ⟨0x1d60e006482800c2059,84,0x2a0374085010e0254038001b8130025a03b40820142030e060c06001a4020402ec0d1809c015a0050059009b012203e007b80f6034404c8099813d028204dc00f005600a801540020003019a05280bf817d02f8056c0af815602a805700ac80e401ac015c0538100022205cc01e8040028604e008d00c9018e03a007f817b02f201d408a810f004805d401380e9006005d803b00530236043401881a1⟩, ⟨0x1a9d11086401d60d806402d4140099048823810e08003c0140098049,19,0x49c0c380c000c8020c03380b201c0026c07d00eb010e0668048813d02fa05f00bd80c9⟩, ⟨0x1b23cdc06401d60d806802a414009f04c824410e080028013409201e,16,0x106018805900c301ea019c08380e2030400e009e80cd019205400bf817d⟩, ⟨0xd4e86401d60d1066828012208e04402000e2068030816c0a004d,19,0x260056806500c2019c04d80e001f203ac0990133028204dc0a5815002fe05f40be017b⟩, ⟨0x1e00eb07002800c2059,74,0x6f012a002a04b408a0187024a03000608012024206a004180b2027a04c4002014a02ac059c054018600b8069c02d800e00d2000c0bf817d034c02080ab80cd010006940aa015901c80358080011102e600f40a181380234032406380e801fe00900ba802701d205f00bd817900ea04540878030006205d803b0053021a015402b811b008001500d080a7⟩, ⟨0xeb07002800c2059,60,0x136007007d80fa0352069c02d800e002206980410186010006940aa015902ae03900a500d6019205fc06680c702fa0400012000301d003fc0be011100d200c00ba817b02e605d80bc803d00ec01d402a805700620100029802700a800780d080a7021a043c08a80e9028604e008d011b⟩, ⟨0x6c8b3700eb06c8340140091044021c09801e,19,0xe4097815b02520548093010401c2022401180cd007805e801580eb012005f00bc013b⟩, ⟨0x1b2207803ac1c008003c81840b005002080e006a01f,24,0xcc0108059804a008e02dc0a4017f029c05300a7803f026e04f005c017a02f004ec0298073028604e008d011b⟩, ⟨0x1b22d3703c01d60e0068028012208804382000f20610280130070035,32,0xd802bc0a880bf009e05340a7812700a40224066803c035802d805c017e027804dc0d501760274014c03a81150236043c086809002f805e009d80bb⟩, ⟨0x27013203ac1a00cd0500244110087,8,0x19a0624083014402e605d00a18138⟩, ⟨0xd9169b81e00eb07002000c205802800e006a01f,28,0xcc0108059804a008c02dc0a4017f029c05300a7803f026e04f005c017a02f004ec029807300ea0454087810d028604e008d011b⟩, ⟨0x3645a6e07803ac1c00c9050024410e0800308140098038,44,0x1b8060405a814802c2013c0a7012902a6049c029012601c2022401180cd007806bc0d68137017005f809e017a035400ac0bb013a00a601d408a810f021a03ac03481ae01ec02400be01780276032808d011b⟩, ⟨0x1b22d3703c01d60e006482801220870308140098038,21,0xb70166021803b8079018806c009b813c017001d408a811b021e043407b00eb012005f00bc013b⟩, ⟨0x6b234dc0f107583801920a004c024411c08704001840a004c,36,0x162004005b804e029005180b5804f028805380a68155024e01480708089026e02e00a18138035404e80298075022a046c087810d0004032807b00eb012005e009d80b4⟩, ⟨0x3591a6e07883ac1c00c9050026012208704001840a004c,30,0x2c80f5021800400060146029a027405500d001a206c80d5008402ec04e80298075022a043c0868002035c03d804801780276032808d011b⟩, ⟨0xd9169b81d60e0064828013009104381840a004c,41,0x16e030005a40a38122002002d407a808601e601e403c00c4036606c40198069035c03ac07b0090026e02e00bf013c02f004ec08d01aa00ea045408d810f021a00c00bb013a01aa0008065017c⟩, ⟨0xab055429012705001800800260104060020,6,0x24006a00e601a40b9811a⟩, ⟨0x337011004f024011406102780c0040005,7,0x5801000050052009001e0175⟩, ⟨0x1bd7d91ea701d60e004f024010e06102680c002800c,31,0x6100280103004403bc00b001a0036005c014009700ae05140a7807300ea0454087810d028604e008d011b007800900ba8176027405e4074817d⟩, ⟨0x1bd7d64e9b85580eb070033413c0900308130060005,42,0x5180f2001202f00898112016402e402e007900f601dc03c00c4012406d409e813102220514037803e007801d408a810f021a01a40b98106028604e008d00570292046c012017502ec04e8074817c⟩, ⟨0x37afa9c075838019c0b104f02400c2005,62,0x6d00a30164050808180160010030c03f80b9006000840218026008e012c0190017009201e40548144018206e004281b7018e03a00be801801fe05f0002809a004806d8074813d02f004ec0338057028a05240398075022a043c0868175007805d809d0179001601a40b98106028604e008d011b⟩, ⟨0x6c8f4dc140075838016209e04882000da04c,32,0x16403d4030005b018201740da8046027a04c4033806902e604180a181380234017c0bb8072008401040260057007805d809d0075022a046c087810d⟩, ⟨0x1b2213309381d60e005f02dc16209104081f8098041,28,0x2dc05c005f00c2016e01e805980f502160248060807900ee031009b813c0170050c09c01310234046c056017a012005f00bc013b⟩, ⟨0x1bd7d9169b81d60e0058827812204c,53,0x51006a06a800b80f4015200c00608032036a06ec003000b000002b007f00e902f405e009d8131029e01cc016017500de01b801f006902e604180a181380234019c0a480740086017c0bb8072008401040260057007805d809d0075022a046c087810d⟩, ⟨0x1bd7d3703ac1c00b104f024410004c,60,0x1c603f40ac000102e2001806100f401ce04000a1001900b602e4018014400b001740dd0047009600c80da804601d204c40888073005805d4037003e00d205cc083014302700468033814900e8017c0bb807200840104061817d0378010c026005700ea045408d810f021a00f00bb013a⟩, ⟨0x37afa6e15683ac1c008102080d406002d,22,0xc800d000c000005580b000f20510060810d021e04540748073028604e008d011b005805d40bb013a⟩]
def os : List (Nat × Nat) := [(405,0x3ac1c00c905001840b2020), (406,0xf907883ac1a00cd0580280124091), (407,0x1d60c8060028013009103081640a2035), (408,0x3593a6e07583401800a004882000f206102c80d4040018), (409,0x353a0f007583801900a0048821c0c2051), (410,0x6a744420eb068032012204c), (411,0x13283ac1c00a004881840b2020), (412,0xd64e9b81d60c8060026010006102c80d4040011), (413,0x9941d60e005001840b2020), (414,0x13203c41d60c8060028013009103081640a2020), (415,0x3ac1c00a004881840b2020), (416,0xd64e6e01d60c804c01840b203c010007c018005), (417,0x1d60e005001840b2020), (418,0x3ac1c00d006482800c2059), (419,0x3e01d60e006482800c2059), (420,0xd4ee7984520eb06c03301920b804001f40e206e03081700a000c), (421,0x1d60e006482800c2059), (422,0x1a9d11086401d60d806402d4140099048823810e08003c0140098049), (423,0x1b23cdc06401d60d806802a414009f04c824410e080028013409201e), (424,0xd4e86401d60d1066828012208e04402000e2068030816c0a004d), (425,0x1e00eb07002800c2059), (426,0xeb07002800c2059), (427,0x6c8b3700eb06c8340140091044021c09801e), (428,0x1b2207803ac1c008003c81840b005002080e006a01f), (429,0x1b22d3703c01d60e0068028012208804382000f20610280130070035), (430,0x27013203ac1a00cd0500244110087), (431,0xd9169b81e00eb07002000c205802800e006a01f), (432,0x3645a6e07803ac1c00c9050024410e0800308140098038), (433,0x1b22d3703c01d60e006482801220870308140098038), (434,0x6b234dc0f107583801920a004c024411c08704001840a004c), (435,0x3591a6e07883ac1c00c9050026012208704001840a004c), (436,0xd9169b81d60e0064828013009104381840a004c), (437,0xab055429012705001800800260104060020), (438,0x337011004f024011406102780c0040005), (439,0x1bd7d91ea701d60e004f024010e06102680c002800c), (440,0x1bd7d64e9b85580eb070033413c0900308130060005), (441,0x37afa9c075838019c0b104f02400c2005), (442,0x6c8f4dc140075838016209e04882000da04c), (443,0x1b2213309381d60e005f02dc16209104081f8098041), (444,0x1bd7d9169b81d60e0058827812204c), (445,0x1bd7d3703ac1c00b104f024410004c), (446,0x37afa6e15683ac1c008102080d406002d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 405 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x26112f09724b725612a89464a024f92308f2465226912c882434218902472e3961bb8dc06dc36b1a90d3868434019f0c306162fd1668b2c5762b41570ab45502941470a103041560aa853428414109a845c2100f506a834c1700a205002781380290138098028013 else (if page<2 then 0x4bd25b12d494b48a244d1f68fa47c23a11ce8b3444a16509e8023fe9fd4fe07b73d21e8cf287893a89cd8e4c71b38b9c58e2a6d93589a30cd065432998ccc1c5c52ce9634b165862c015c0adc5622ae14f8a6a53429794a8a3a5172891440a1e4f4270137099c4cc else 0x650b24991ac88630316d8b4c4461db0e9870c35615b0a984cc0d5f0af8175ab7a5acac8560cafb571ab5d592ac85472a354f2a69533a9894c0a5c526292d448a2250f285942aa14505a82940ea0650127f53f69f94f7a7993b29d34e627213729a14ce264930697b)) else (if page<5 then (if page<4 then 0x77e3bedde0ee876b3b51da4ed07673b35d88eb0755ba91d46ea174ab9adcbee51727b8bdc52e126f23761baadc16e036d9b5adab6d4b695b46d9c6cbb619b02d746b6b5a9ac0d5a6acb53da94d486a3b50da80d31697349da4ad1767cb3dd9eacea667b305948ca2 else 0x929494648f245921490247d23d91e48ee47523591648924171f28ebc75a39f1cc8e447123871a28cf466e32b18d8c045ba2cd1548a8c512277139892c492241118888440e1f30c8861c2e616508783f41b20cf0458134075f82fbe7de3eb5f58fa27bcbdcded4f16) else (if page<6 then 0xa4251fa8f9477a39d1ca8e346fa35d18e8c3449a1c50d285942ba14509682540ba05502680f3e89efcf627a93d29e8cf1e78d3b99d64e827253919bb4dd26e73729b8cdc26d13679b34d926713299884c3e61930a97bcbc259f2ce9444a124f726693149864ab253 else 0x15efaf6d7b2bd75e7af25756b9b5c7adf566eb33589ab855beac955fa97544698b4bb))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 384) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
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
theorem origin2Pg384 : ∀ k : Fin 2, 5299 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5342 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (384+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 386) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg386 : ∀ k : Fin 1, 5342 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 5405 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (386+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 387) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg387 : ∀ k : Fin 1, 5405 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 5462 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (387+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 388) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg388 : ∀ k : Fin 5, 5462 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 5516 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (388+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 393) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg393 : ∀ k : Fin 2, 5516 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 5565 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (393+k.val)-5516) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 395) : 5516 ≤ seedRef (i) ∧ seedRef (i) < 5565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5516) := by
  have h := origin6Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5516 ≤ i) (hi : i < 5565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5516) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5516+(i-5516)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5516) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg395 : ∀ k : Fin 10, 5565 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 5616 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (395+k.val)-5565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 405) : 5565 ≤ seedRef (i) ∧ seedRef (i) < 5616 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5565) := by
  have h := origin7Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5565 ≤ i) (hi : i < 5616) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-5565) := by
  simpa only [show 5565+(i-5565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-5565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5616, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs387 : i < 387
  · by_cases hs384 : i < 384
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs386 : i < 386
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
  · by_cases hs393 : i < 393
    · by_cases hs388 : i < 388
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
    · by_cases hs395 : i < 395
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<42) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<42) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8]
  by_cases h : i<5616
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5616 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5616) hj
    change Sat f (wantedMask (i-5616))
    rw [q]
    exact outGood f good _ hj
