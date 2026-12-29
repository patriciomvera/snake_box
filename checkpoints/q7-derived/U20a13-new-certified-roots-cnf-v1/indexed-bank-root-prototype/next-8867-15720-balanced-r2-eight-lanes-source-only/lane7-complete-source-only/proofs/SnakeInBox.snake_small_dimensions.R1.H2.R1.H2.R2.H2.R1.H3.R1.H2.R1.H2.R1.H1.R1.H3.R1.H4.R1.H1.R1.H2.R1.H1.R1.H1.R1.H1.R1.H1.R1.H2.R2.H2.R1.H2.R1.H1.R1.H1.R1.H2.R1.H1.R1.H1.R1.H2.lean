import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x94012005, 0x2480a4012005, 0x13401a005, 0xd402a005, 0x11402a005, 0x3280d404a005, 0x3539a6d0a403200f20580280134052005, 0x7802000f207103701a00ca050026811006a005, 0x26812408a005, 0x32812408a005, 0x3591a6d066032008a005, 0x53019807d0388134092005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xa603300e206502e014009a005, 0x22c05601b006002e006, 0x10e831814c096047022010e006, 0x5200d00580280124088008, 0x42206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x8240b803c010006802800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x47813c05e01f007c02c00e, 0x5380dc05e028013c09400e, 0xc405e00f, 0xcdc06401820a9046021c03c010, 0x1b22075834010004f0268104040010, 0x4c008003101700b0050010, 0x122011, 0x19b806c034017c0a0048821c03c018, 0x4e008003901b00d0050018, 0x67983300b504f821c050018, 0xcdc06601f20d805a824410e018, 0x66e0130018, 0x184042019, 0x3c80e406a019, 0x3645ac703081680b2019, 0x3c81840b2019, 0x8140f405e02e016c09401a, 0x4201b, 0x1ec07601b, 0x1ec0b601b, 0xcdc06781bc0d704d024410e01e, 0x4480de058028013e096048823811001e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x30817c09e01f, 0x19b808f024411e08702f016c07c020, 0xb0038010006102d814009e020, 0xb0038010006102e01600a0020, 0xb003800fa07903081600a0020, 0x1b22d6385801c008002f01700a0020, 0x7a021, 0x184082021, 0xba021, 0xcdc066016a0a9050021c0c2021, 0x8240e806c0340194088024, 0x8340e806c0340194088024, 0x19e60cc82f81740b805b82c012c08804380d806a028, 0xab044a0eb06c02e01600a9050026410e028, 0xd402e01600a90530290110028, 0x6798150028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0x3c80e406a029, 0x1b5007581c40d2029, 0x960152029, 0x1b406202d, 0x3881b409a02d, 0xfc06202f, 0xb802000f2071037013c092030, 0xb801e40e2067030814009e030, 0x36a017007581f40f2071034014009e030, 0x36a017007582000fa071034014009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608104072031, 0x964072031, 0x9c4072031, 0x40a0eb0388104074031, 0x60810407e031, 0x162031, 0x22107a03ac1780b805b02d4128034, 0x34dc0ba05a02b8158034, 0xd3706d03480f40758374164034, 0x4ca034, 0x3c80e406e035, 0xbc02000fe07903a01a006e035, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0x3e81d40ca035, 0x3e81e40ea035, 0x7a82d414a035, 0x7a82e416a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c81dc072037, 0x3f81dc0ae037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x6eab64413407583041720a903e80f0076038, 0x1ba90b083f81f808003e81e40e807202e0160078038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x10683ac10007903a01b40b0038, 0x2f40fa03f01ec0b403a, 0x3f81f40f603b, 0xbe03f010007d03d01c409a03c, 0x1f408203d, 0x15509380fa03d, 0x6f5b75217e07f02000f206e033818409e03e, 0xbf03f80fe07a038818409e03e, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0x2aa12704001820b004c8258110040, 0x1560aa838010006082a4122040, 0xe004001f20c105a82c0140040, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x808304172041, 0x9c0182041, 0x5200d0058028012408c044, 0xa401e40e2068030812408c044, 0xa401e40ce058028013c092044, 0x18a045, 0x1dc0ae047, 0x1bc0ce047, 0x1dc0ce047, 0xd4e69b4190048, 0x3c81840b2049, 0x3c81a40ce049, 0x2d813c09a04b, 0x17c0b604b, 0x1ec0b604b, 0xd9103ac122088030817c0b604c, 0xfd075834019a0b0050024812204c, 0x35900eb06803341900c1054824812204c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0xb801fc0fa07103701a00a004d, 0x1840ba04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x93c19a04d, 0x96419a04d, 0x99019a04d, 0x9c419a04d, 0xab419a04d, 0xd9103ac1a00c9058028012204e, 0x6c881d60c9058028012204e, 0xd646a6c19c04e, 0x30817c0b604f, 0x3f81840be04f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5801c008003081780b0050, 0x5c010007103701b00d0050, 0x36440eb04881c40c2051, 0xd6403ac1900c1049021c0c2051, 0x1a2051, 0x1b22d6381680ac054, 0x3e81e40ea055, 0x1ae057, 0x5e010007903b01d00d0058, 0x37540f807581840b4059, 0x1b2059, 0x3f81f40f605b, 0x1f40c205d, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0xd916b1c1c0060, 0x4081e40e2061, 0x4081f40e2061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x3e81c40da065, 0x1d40da065, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x1baa07c03c01d6069, 0x1d606b, 0xdbe07c01d60d006482c0152070, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0xdeb07f01d60dc06a82f016a07c, 0x7f01fa0f4075833417807c, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa07a03b017807c, 0x37ac1fc08003ac1b807c, 0x3f810007e83d01d607c, 0xdeb6ea41f807c, 0x55a07c, 0xab01fa07d, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x548244112087, 0x648244112087, 0x4f824411e087, 0x67824411e087, 0x31c11e087, 0x3ac19e0c90580280122087, 0x7381d60d00678324122087, 0x4f826412e087, 0x5b826412e087, 0x6b82dc12e087, 0x5b82a414e087, 0x31c14e087, 0x6b832418e087, 0x6401a00a00488238118088, 0xb8058028013609904b024411c088, 0x7883ac1920b0054824411c088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x6401a00cd0580280122088, 0x3300c105a826412c088, 0xd403a01700b00548298148088, 0x7201d00d80648318188088, 0x1c80e203a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x1d608b, 0x8c41a00b0050024812208c, 0xe603b01b80d0066832818808c, 0x9903980eb06e034019a08c, 0x33412208d, 0x1ba08d, 0x7341a00cd0580280124091, 0x6601700b5054826412c091, 0x304142091, 0x6082c4152091, 0x688334192091, 0x788344192091, 0x78834419a091, 0x4500f206d03581a8092, 0x4600f206d03581a8092, 0x6c8b58e093, 0x1ba095, 0x5f82dc166097, 0x6082e4152099, 0x6f81fc0bf05d02d815c09e, 0x6082fc16e09f, 0x7f830417e09f, 0x6f835c19e09f, 0x6f836c19e09f, 0xe004001820be05e02e01600a0, 0x5f82dc1660a7, 0x7a01f00f007483981c80a8, 0x6082e416a0a9, 0x6082e416e0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x7c83041720b5, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0x7e01f20f607a03a01b00b8, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083fc1820bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x1c407203501980c5, 0x3e80fc07c03d41c80c5, 0x7401e00e006883381980c8, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x3bc0fe070037c1aa0ce, 0x8002020fe07e03e01e00e0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x5560fa, 0x55a0fc, 0x40a10f, 0x40a117, 0x40a11f, 0x422131, 0x412135, 0x41a139, 0x422149, 0x40a14b, 0x41814d, 0x42214d, 0x42a14d, 0x40a14f, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x408171, 0x422171, 0x428171, 0x408179, 0x41a179, 0x40a17b, 0x41217d, 0x40a17f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x4421a5, 0x44a1a9, 0x4521a9, 0x4421b5, 0x43a1bf, 0x4401c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4601c5, 0x44a1c9, 0x4521c9, 0x4601c9, 0x4521cd, 0x4601cf, 0x4521d1, 0x43a1df, 0x4601e9, 0x4401f1, 0x4481f1, 0x4601f1, 0x4601f5, 0x43a1f7, 0x4581f9, 0x4421fd, 0x4501fd, 0x4601fd, 0x460201, 0x15509c04c824e, 0x1560aa84e0264, 0x33cd9b9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x5582aa0e0030417c0bc05802a4140040, 0x19b80cf02f814009a04b024410e01e, 0xa603300b6050027813408800c, 0xeb06783341900a0048822010e04c, 0x7e83ac19e0cd06402c01520a004c824812204d, 0x15505f019a08003e81e40e204d, 0xbf03f810007f03b01b80bc03b, 0xdeb83ac1c00c1, 0x1b5007581c40d2049, 0x6c8839c160075838019a0c904001600a0020, 0x67985582aa14809c03300a00438130050018, 0x1baa0b003e01d60e004001fc0a0020, 0xeb0700304152090, 0x36a1ac80a403ac1900a0048822010e0680308140032005, 0x1bd608003ac1820a904c82440f8040, 0x6ea81d60e004001700a0049022008003200c, 0x1baa07583801900a0048822010006802e0140040019, 0x2aa08003341920c1054824411004d, 0xdeb6ea441210e02e00ec040014008003c018006, 0x3e41d60e006082a40a0020, 0xeb07003300fa079030814009e04d024811004000c, 0x8003ac1c00c806082a40a0020, 0xa401e40ce058028013c092005]
def ts : List Step := [⟨0x6c881d60e003e81e40e2068028013c092020,23,0x801e8012017a02fc00580bb033604f00a30143028a00dc06180ca000004c00780088017005f40bd8132⟩, ⟨0x1d60e006683201820a90388140098020,98,0x188019020800fc07000960036012c00800650042019800f018f00ce014c02a005200060210058806d0024020405f000b020402ec012004903360648055004c0276052c09e0139029004dc09c0146028805140a10190014c02a006a812001a4034c0ce00a40310043c0880117018604d009780c802520004000017a026205f000f80d801ae04c007800f801f2064404400b802fa05ec0638198030404cc06b019a031a021c0bf0180030204c80c180c90308063009700ca⟩, ⟨0xeb07003341900c105481c40a0020,62,0x5d8009033602a005200d503120480069018a029a04f001201460286051402d8195006c027c0050099033a030c09a012f019003fc000017a026205f006c00d7026003c007c00f90322022005c017d02f6031c0cc0182026603580cd00c6031a021c0bf0180030204c80c180c90308063009700ca⟩, ⟨0x7583801900c105481c40a0020,57,0xb60118022c06a801402400218042808201a402f00408017001a003c09e013f027a05380a28142006c0264002000c012a06780c6812a02560054064017f03060324000013001e00220043817e030002e00c0817d02f604c80638198025c06100c600ca030404cc06b019a⟩, ⟨0x75838019a0c806082a40a0020,72,0x20603800c280f70044042c012016202ae058008c807f022406500a98151029e0020050009f00140010075008f01f8044008b8134025e03fc000017a026205f006c00d7026003c007c00f90322035808e8135016a04f00a2803701a40470062819f019206680640088010e05f80c000b8030205f40bd8132018e06600970184031803280c10133⟩, ⟨0x3ac1c00c806082a40a0020,60,0x10a02d804000c1011202d004580bc0028026c0cc8017003000100060095034004f009f813d029c05140a10037016a0354069011d023803140cf80d603340220043812a02560054064017f017005f40bd8132030603240bf0180000004c00c080f0018e06600970184031803280c10133⟩, ⟨0x375416007c03ac1c008003e814009e020,13,0xb2006a00dc05c018102fa05ec09900c7025c03280c10133⟩, ⟨0x19b815608941d60b805802a414008703c81840b2028,4,0x48010001400b3⟩, ⟨0x6ea8558225110887440a1c00bc04d02000f4075837418c0c105e02a412207d03c81c40d006102b0130062020,48,0x68023400880ae0212040402c00af00b40164036805e03460420035805200aa011402b007300f4043c0880117026804bc0be817b02640004000017a026205f00bf018001b0035c098018101e003e007c815c02be02e40800138⟩, ⟨0x75838019a0c10548140098020,103,0x4401a008d01c203880570058015e0164036805e03460148022805600fc061408d0128034801380a5813a029004e00a20143028a05080d100e4016003f409101250200034809a809101260250048008e021e044008b812a0258049009a012f0190060c000800002f404c40be017e0300028c07b0150029e05440a9016502e205dc0b1015301d2036006b813001e002e405c00c7030404cc06100c6018805c007880f401f003fc0c0817d02f604c807c80fa03220684064812e019406100c60198⟩, ⟨0x3ac1c00cd06082a40a0020,80,0x1c40194020805d029601880658144019a03500c7012801aa068c08d010b030a012008c811200b6007404f00a10140027c0cb01a5018402e406300c402c405740bb817002d405d80a9815101e203a407d00f4021e044008b8134025e032006480ff017005f40bd813202f404c40be017e0300007c06c00d7026003c00638198025c03280c10133014606840c08184031803e007c8191⟩, ⟨0x37540f8075838019807d038814009e020,33,0xbc014e003c055013f0290051404e01a2025404ac0bf81830192000009800f0013202540c000b9017006040be817b0264031c09700ca030404cc06100c6⟩, ⟨0xdeb05842000f807583301820a904881f00e206102c814009e020,51,0x1540cb8193000c006801200a5030e022801400b2019000040bd013102f805f800f80040286050409b0142014e013405e000f027e026404a8180000004c00c080f0030603240bf817d02f604c8095012b018e04b80c200ca030404cc0a40145⟩, ⟨0xdeb05f82f010007583041600a905002000f807903701a00ce06102c013c082031,31,0x4200b18115021805d803280cf00d2032c037006d00ea014802b010f0220045c096012f02f805f80c001810308046006900c801940608099812e⟩, ⟨0x6f582c210007c03ac1980c105482440f8071030814009e020,60,0x19603440368174004c016c0b0802402f201e80c9807d035206a009a012f02f404c40be017e01f003e405c80c2018c034c06900c8029c05080a58144014e013405e000f027e026404a8180000004c00c080f0030603240bf817d02f604c8095012b018e04b80c200ca030404cc0a40145⟩, ⟨0x37ac16107c03ac1980c105482440f8071030814009e020,48,0x26062c02580c1014c01d406a812003540128055004d014e02f0007813f029005380a28142025404ac061801502fe05f40c180c9000004c00780099012a06000c0817b026402e406380c2018c061006900c801940608099812e⟩, ⟨0x3ac1c00c105481c40a0020,28,0x16400d401b01ab034e02e40638198025c03280c101330146068407c00f90322026404a81a6030002e00c08184031805f40bd8132⟩, ⟨0x1d60e006082a40a0020,30,0x77016602c805bc0b700dc0222039c07d810d018a06b00d301a1025404b00968133019204b806500d801ae04c00c08184031803c007c8191⟩, ⟨0x1b22d6385841fc0cc04001fc0dc06c02f01700a004f02680f806e005,7,0x1a00070077027e05380a28142⟩, ⟨0x37540f807803ac0fe07d03081780b8059028013c09a01a,13,0x29028e02d004500980164030805400c5019204b80650133⟩, ⟨0x1baa0fc07d83901a807f03c01d60e006603241880b805b02d41600a904402000fe07d02f01700a004f01f00dc06a01a,31,0x458031011401d8039007180ed021c06bc05980a9035c027009580b802fa000006b813001e002540c0018102f604c805400c5019204b80650133⟩, ⟨0x1d60e00648304152050,96,0x29c01dc0a5006a00ba030806380cb023c033806901b001500484062812701ce0374051812a02580324015003b0232016c06b007902e805900ab016c02e405780b3817302b202dc017015701aa00bc06400ca030404cc097007800c8043c082018602b60554073010201b4036007c80df0048009401800f501e800700a90158007804480bc007d007404d0097803101f005e8098817c02fc060001901ad017005f40bd813201ae04c00c08184031803c000f8191⟩, ⟨0x37ac2300fe07401d60e006f83701a20cc06402f016a09f03f81c40a0035,37,0x3e000e018005d80c0013005240a0013e001a027006600fe020c041c091818d018c030c07f817d0306032409700ca012a05ec043817e0018000009800f0030006040c20132⟩, ⟨0xeb0700304152050,82,0x3600a90110018402e00d2018e047008d80c50364021c0d880f401ea019006a80b701d000700c3002f005c05ac0a9015b02e805680ab815802aa055801e00d601cc044802d80790204036806f817802320090018003100fa0094019003a007600e40d6810f026804bc06401820266032409700ca017005f40bd813202f404c40be017e0300007c06c00d7026006040c2018c01e003e007c8191⟩, ⟨0x7583801820a9,29,0xf401e202540b800970188028805580ac015a06cc07c80f80322032409700ca030003fc05c017d02f604c806b8130030206100c600f0⟩, ⟨0x6ea846020d07c03c01d60d0064831815008804001f40da035,21,0xb300de03bc02300610214031c095012b025c03280c10133008404c40be017e030006040b4016d⟩, ⟨0xdeb08c038016107e03ac1a00c906303041780b0054028011007d03881840a004f,58,0x3b007100f0035403e011f022601ec0da80aa014e02f002f811200b605e4009807d0088010c022804f029a05200a70144028605140a1012a0256030c00a8134025e03200c1013302fe05f40bd8132018c011c0c180c9025c0328021013102f805f80c00181030802d405d0135⟩, ⟨0x75838019a0c906082c012207d0388140098020,47,0xb401980b7007006d807200fd024a0244049809201200238097017a026205f00bf0180036802d405d00b8014603d80a9016501e203e807a00ff02fa05ec099015b029e05880a980e901b2035c09801810308063007800f8⟩, ⟨0x5841f80fa04001f40e206802e014009e04d01e008002800c,14,0x38002b005802a003900aa002c05340a4014c028605140a1009c⟩, ⟨0x3ac1c00cd064830416009103e81c40a0020,50,0x1180270166068801a80360370001403a00d40224016c04e80a1013e00100db815702a203a40518134025e00000bd00f801b2035c09800f0008e060c064812e019401080da013102f805f80c000b5017402e00c08184031805f40bd8132⟩, ⟨0x3ac1c00d006082440fa071028013c060020,42,0x8280d5004000c001380a6006602cc01a8038006c05180a4804f0190060809980d7026003c00bd00f8008e060c064812e019401080da013102f805f80c000b5017402e00c08184031805f40bd8132⟩, ⟨0x75834019e0c90500244118087,6,0xaa016a01ca037806d80d9⟩, ⟨0x1d60e0066832418209103e81c40a0020,17,0x57037406e405201bb01f403d007c00d7026003c00bd8132030006040c2018c⟩, ⟨0x33702aa068030412208c044021c0c2021,16,0x2ae054407580e50224036806f8178004800c0018807d004a00c801d00f8⟩, ⟨0xeb07003341920c105802440e2050,77,0x75029c02f00a1000900f00640054007c01aa031c0318120023c035803f811200b6020c06680d002c4028007980f202ec054c04700f601e203a4095012b025804900bf80ff000002900dd80f8018c011c0c180c9008406d008c012601a406f00de80fa01e803640bd013102f805f80c000d7026003c005c0181030805f40bd8132026804bc0c600c801940608099812e⟩, ⟨0x1bd60b083ac19a0c9060824410007c03881a00a0030,36,0x2d205d404800d00134048005d80d5014e02a00288050029005180a280c3014806ec07d00f401f0035c09800f002f604c80c001810308049806900c801940608099812e⟩]
def os : List (Nat × Nat) := [(412,0x6c881d60e003e81e40e2068028013c092020), (413,0x1d60e006683201820a90388140098020), (414,0xeb07003341900c105481c40a0020), (415,0x7583801900c105481c40a0020), (416,0x75838019a0c806082a40a0020), (417,0x3ac1c00c806082a40a0020), (418,0x375416007c03ac1c008003e814009e020), (419,0x19b815608941d60b805802a414008703c81840b2028), (420,0x6ea8558225110887440a1c00bc04d02000f4075837418c0c105e02a412207d03c81c40d006102b0130062020), (421,0x75838019a0c10548140098020), (422,0x3ac1c00cd06082a40a0020), (423,0x37540f8075838019807d038814009e020), (424,0xdeb05842000f807583301820a904881f00e206102c814009e020), (425,0xdeb05f82f010007583041600a905002000f807903701a00ce06102c013c082031), (426,0x6f582c210007c03ac1980c105482440f8071030814009e020), (427,0x37ac16107c03ac1980c105482440f8071030814009e020), (428,0x3ac1c00c105481c40a0020), (429,0x1d60e006082a40a0020), (430,0x1b22d6385841fc0cc04001fc0dc06c02f01700a004f02680f806e005), (431,0x37540f807803ac0fe07d03081780b8059028013c09a01a), (432,0x1baa0fc07d83901a807f03c01d60e006603241880b805b02d41600a904402000fe07d02f01700a004f01f00dc06a01a), (433,0x1d60e00648304152050), (434,0x37ac2300fe07401d60e006f83701a20cc06402f016a09f03f81c40a0035), (435,0xeb0700304152050), (436,0x7583801820a9), (437,0x6ea846020d07c03c01d60d0064831815008804001f40da035), (438,0xdeb08c038016107e03ac1a00c906303041780b0054028011007d03881840a004f), (439,0x75838019a0c906082c012207d0388140098020), (440,0x5841f80fa04001f40e206802e014009e04d01e008002800c), (441,0x3ac1c00cd064830416009103e81c40a0020), (442,0x3ac1c00d006082440fa071028013c060020), (443,0x75834019e0c90500244118087), (444,0x1d60e0066832418209103e81c40a0020), (445,0x33702aa068030412208c044021c0c2021), (446,0xeb07003341920c105802440e2050), (447,0x1bd60b083ac19a0c9060824410007c03881a00a0030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 412 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2f69644b2057c2bc95acace5552a81534a8052b270930095c4ac250927093047f23c11cc8cc45822b111487042b212903c8104011b60ca46503261878bd45b62b21568a1c4fc271135883c2ee16a0a8053c2921460a084fc27611d084034c1a409f0430214052028 else (if page<2 then 0x48f24691ce8d146823211828a8449222d11488743d21a10b2849412208d04481640aa0110048013fb1fbcfce7e53e79f28f787b83da1ea4f167883c29df4ef47753a21cc8e527273931c94e327183861c2ce1070336e9b10d7469233e9958c9c64532198fcc50616 else 0x5dc2ed976aba15cfadd96eab6f590ac3d5f4ae856c2b01572ab8551aa19504a7253729554a6a51527a931492a3e51ea8f146ca33518a8c145ea1950c285d426a05500a8013f89f14f7a7a53ce9e44f0a78136a9a54d2267131c9874b825612ae9554a0a48524091f)) else (if page<5 then (if page<4 then 0x7783b89dc0ec9762bb09d70eb2751ba71ca0e4071a38cdc40e1a6e63729b90dc26ddb6b9b5ada86d33691b3ed956c4b611accd606afb549a98d3e69bb4d1a3ad1c678338598acae64db26192cc8e64332098fec7762330e5860c2f616b0a9840c1b5f92f5978ebc3 else 0x970cb825af2d3959ca9253527d938498e4b525691cc8da469232918c8c245f22e91048623ff1fe8cb464a31f1818ad4502271124891c48a24312088fc41e1f70fa876c3361850b985442960f507282dc0ea07302e813406600efbc7d9bec9f5efab7cc3d65e80f1b) else (if page<6 then 0xa34d19e8cd465a31d15e87b42ca14d076837419a08501a80b3ff9fe4fee7db3dc9e9cf3e78f3bd9ddceea7633ad9d5ceaa74f3a09c7cdfe6fd3719b54da66d13679b34d966c935d9ae4d6e6b53599ac4cfe6733319964caa63731a98bcc0a60330097fcbfa5cb2e2 else 0xafe57eebf35f3af757a2bc55dfaedd752ba15caae1562eabf557a8c54429db4c6a4bd22290f478a39d1ca8e146b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 5, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5241 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 389) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg389 : ∀ k : Fin 3, 5241 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 5282 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (389+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 392) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg392 : ∀ k : Fin 1, 5282 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 5325 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (392+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 393) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg393 : ∀ k : Fin 1, 5325 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 5370 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (393+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 394) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg394 : ∀ k : Fin 2, 5370 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 5415 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (394+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 396) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg396 : ∀ k : Fin 2, 5455 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 5499 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (396+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 398) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg398 : ∀ k : Fin 1, 5499 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 5545 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (398+k.val)-5499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 399) : 5499 ≤ seedRef (i) ∧ seedRef (i) < 5545 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5499) := by
  have h := origin7Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5499 ≤ i) (hi : i < 5545) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5499+(i-5499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-5499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg399 : ∀ k : Fin 2, 5545 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 5584 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (399+k.val)-5545) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 401) : 5545 ≤ seedRef (i) ∧ seedRef (i) < 5584 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5545) := by
  have h := origin8Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5545 ≤ i) (hi : i < 5584) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-5545) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5545+(i-5545)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-5545) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg401 : ∀ k : Fin 11, 5584 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 5629 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (401+k.val)-5584) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 412) : 5584 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5584) := by
  have h := origin9Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5584 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-5584) := by
  simpa only [show 5584+(i-5584)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-5584) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5629, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs394 : i < 394
  · by_cases hs392 : i < 392
    · by_cases hs389 : i < 389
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
    · by_cases hs393 : i < 393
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
  · by_cases hs398 : i < 398
    · by_cases hs396 : i < 396
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs399 : i < 399
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs401 : i < 401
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
theorem osLen : os.length = 36 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 36, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<36) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<36) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<5629
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5629 < 36 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5629) hj
    change Sat f (wantedMask (i-5629))
    rw [q]
    exact outGood f good _ hj
