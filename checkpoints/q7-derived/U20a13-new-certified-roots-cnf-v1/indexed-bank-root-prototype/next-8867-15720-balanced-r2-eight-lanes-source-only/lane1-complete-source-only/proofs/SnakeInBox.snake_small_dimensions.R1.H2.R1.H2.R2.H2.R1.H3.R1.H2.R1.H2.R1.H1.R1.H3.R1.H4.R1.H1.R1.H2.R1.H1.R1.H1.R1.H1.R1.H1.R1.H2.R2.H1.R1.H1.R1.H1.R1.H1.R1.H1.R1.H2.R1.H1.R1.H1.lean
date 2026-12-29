import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb002800c004, 0x22c00c004, 0x10e004, 0xcbb0248114004, 0xe005, 0x82408802400a0030010005, 0x108819409203500a0030010005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x1a9a0640260012005, 0xb401a005, 0x13401a005, 0x19b80508078020005, 0x26005, 0xd402a005, 0xcdc04600ae0410148080032005, 0x4600b00410148080032005, 0x6a6840a11806402600e405a02080a4040005, 0x1a80a404a005, 0x1a80b404a005, 0x26807302080d4052005, 0x26812408a005, 0x2a813408a005, 0x3370160050824410006102e014009e005, 0x4580fe05602080fc02e006, 0x10e831814c096047022010e006, 0x148064012007, 0xf806402e007, 0xcdc04601300380100058028008, 0x4600b00380100064028008, 0x46006e035010007c032008, 0x112009, 0x40a05a01d007803600a, 0x329000b, 0x8240b803c010006802800c, 0xd916b1c1fc0e006602000d6061027813404000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x4200d, 0x65e03300d805a82a41400990490228024010, 0x122011, 0x40a07202d01580a8012, 0x8240fe07d03d81580a8012, 0xcbb6524124012, 0x2e013, 0x32ec013, 0x6c8b58e11e070027810006102f00f807002000f806402c014, 0xd4032015, 0x2b807c032017, 0x1640ae017, 0x12e017, 0x19b80cc03e41b00b5050024410e018, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0x184042019, 0x2080e406a019, 0x2c8154092019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x132019, 0xcdc09c01bc0d8050026411c08804380ec03c01b, 0x16c03e01b, 0x14c0a503300d806a02d013408801b, 0x1ac60a6052819806c035016808801b, 0x17c0b601b, 0x4480de058028013e096048823811001e, 0xcf02f814009f04d025811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x18404201f, 0x2080fc05e01f, 0x3f810407e01f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x3f81840be01f, 0xdeb66e32ec2050be04d023010107e03c81e20ea07203801b609804501e00d804101e00d4052020, 0x19b808f024411e08702d813c07c020, 0x1b2207583401800800278134082020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x184082021, 0x142021, 0x5a81d406a025, 0x14a025, 0x8941e40ea07402e016a0b0054822010e028, 0x13288843500f207503a01700b0054822010e028, 0x9944520f207503a01700b0054822010e028, 0x6d3b6422650d403a01700b0054822010e028, 0x33cc22507883601a00c905a82c010e028, 0xd403a01700b00548290110028, 0x3c41b00d006483101700b00548298110028, 0xd403a01700b00548298110028, 0x4b2028, 0x2080e406a029, 0xd0a02ec05c02c, 0x2d807c03801b40c802c, 0x679c55422c0a084041f80f107503901c00780360104078035, 0xd916b1c2f80fc04001fc0fa06c02e0158078035, 0x10407a035, 0x5a82cc14a035, 0x99016a035, 0xdb02f81700b7059029812c036, 0xd20684c16c036, 0x4ce036, 0xd3668fc17403a, 0x68501d603b, 0x5f01f808003e81ac0b803c, 0xbe03f010007d03d01b00b803c, 0xbe03f010007d03d01d00b803c, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xd3703000d6040, 0xd370300116040, 0xd37679c180040, 0x69b0180040, 0x6c882020eb068813c09a041, 0x18a045, 0x5600f006002c81580a8048, 0xd4e69b4190048, 0x6a68190048, 0x30814409e049, 0x3645ac703081680b2049, 0x2d813c09a04b, 0xe603b01b80d0066832811804c, 0xd646a6c19804c, 0x6b1819804c, 0x30814409e04d, 0x6681b40a204d, 0x1740aa04d, 0x1740b604d, 0x1840ba04d, 0x1f40ba04d, 0xd646a6c19c04e, 0x6b1819c04e, 0x30817c0a204f, 0x3f81840be04f, 0x5801c008003081780b0050, 0x1a2051, 0x1af406b03500ac054, 0x6bc81ac056, 0x17c0b2057, 0x3645af307003680c005a, 0x6c201b405a, 0x3f81840be05b, 0x3f81f40f605b, 0x1b605b, 0x1f40c205d, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0xd910380126060, 0xd916b1c1c0060, 0xd916bd41c0060, 0xd906c241c0060, 0x20903901a80cc064, 0xda76c840cc064, 0xe6067, 0x1ce067, 0xdbe6d3c1d406a, 0x1ba8d916b1c1e406a, 0x6deb64206a, 0x6ea01e406b, 0x69bb3ce06b, 0x34d806b, 0x1da06d, 0x1de06f, 0x1e2071, 0xdd46dec1e4072, 0xf6073, 0x6c88126073, 0x6c801ac073, 0x6c8b58e073, 0x1ee077, 0x1f2079, 0x55607a, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x202081, 0x1108248114086, 0x1128248114086, 0x1168248114086, 0x1188248114086, 0x6520114086, 0x34c0e605b02b814e086, 0x369db210e403a01b00d00668324110087, 0x548244112087, 0x6c034013e09904a0244118087, 0x4f824411e087, 0x57824411e087, 0x67824411e087, 0x25c11e087, 0x29c11e087, 0x31c11e087, 0x6401a00cf05802a4122087, 0x126087, 0x4f826412e087, 0x5b82a414e087, 0x31c14e087, 0x73833c18e087, 0x6401600a00488238118088, 0x3200d0058024411c088, 0x6a41a00b004f8248122088, 0x6401a00cd0580280122088, 0x6601b00b50548280132088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x548264122089, 0x6482a4122089, 0xcbb652412408a, 0x4420ea05d02b815808a, 0x4480ea05d02b815808a, 0x11a08b, 0x11e08b, 0x13608b, 0x15a08b, 0x15e08b, 0x1d608b, 0x69bb3ce08b, 0x34d808b, 0x6401a00b0050024411c08c, 0x8c41a00b0050024812208c, 0x33412208d, 0x7381bc0d0067832818c08e, 0x7381dc0d0067832818c08e, 0x67827c12208f, 0x284132091, 0x6401a00cd05802a4132091, 0x3d819007e03b41c80d005802a4132091, 0x28413e091, 0x7882c4152091, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x4500f206d03581a8092, 0x12e093, 0x136093, 0x6c8b58e093, 0x3640093, 0x2d4132095, 0x7b82dc14e097, 0x49e09e, 0x1ba0a1, 0x5a82b41520a5, 0x7282d41520a5, 0x7b82fc16e0a7, 0x3dc1ce0a7, 0x7c82e416a0a9, 0x7c83c41d20a9, 0x684815c0ac, 0x4581f00f603f01e40f107503a01c80d006783301600ac, 0x7883b419a0ad, 0x1d60ad, 0x3dc0fe077839819c0ae, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x5d82dc16a0b3, 0xf907403601aa0d0066832418c0b5, 0x3ec0fe07b83981ac0b6, 0x7c83dc1ae0b7, 0x7c83dc1ce0b7, 0x1d60bb, 0x4e20c0, 0x8083e41e20c1, 0x3dc1ce0c7, 0x1560aa8520270133096049c0cc, 0x7883b41ca0cd, 0x7781fc0e006f83681ac0ce, 0x1b60d5, 0x1b60d7, 0x3dc1be0d7, 0x7c83dc1ce0d7, 0x5220e0, 0x8083e41e20e1, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0x1ce0e5, 0x3dc1de0e7, 0x1da0eb, 0x1de0eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0xdd56df758e0f2, 0x1ee0f3, 0x1bd6dd48aac1fc0fc, 0x55a0fc, 0x40a117, 0x41a119, 0x40a11f, 0x412135, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x40a14b, 0x41214d, 0x41a159, 0x42a161, 0x41216d, 0x41217d, 0x40a17f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x43a1a7, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4401b7, 0x44a1b7, 0x4401c9, 0x44a1c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4481cd, 0x43a1cf, 0x43a1df, 0x4421ed, 0x4481ed, 0x4481ef, 0x4481f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x34d99e7, 0x34dd9e9, 0x347da13, 0x3481a15, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x3751b7d, 0x37adbab, 0x2250c883e41e40f1075034019c0cd05802a414e087, 0x12706781bc09f04d025812208e, 0xdeb6c881f80f206601a80c205d, 0x3645a6d06401840b4059, 0xcdc06601f20d805a824410e018, 0x2660db03e41ce0b805b82c814c096, 0x1f20f106582d4152091, 0xb0038010007f030813c09a020, 0x14107f03f010007f03e81d80d406102f01640a204d02080d4032012, 0x14108083e41e40f106c033016a0a904982440ec035, 0x358c0e806c02c015209104381840a204d, 0x5041f20e806c034019e0cc05a82c015209104381840b4059028013401800a]
def ts : List Step := [⟨0x1ac60a083e41e40e806c03401980c005a82c015209204882000c205f02c810406a020,50,0xa802a00b800f009c0036019c010006780c100420120027801800a602300ba80fd00d604300950129026604b80b38169025e008805f8174017800b0017009301360110011808900d204ac0060084001e000c0ac015a02b803840b08163⟩, ⟨0xd6305042020f907903c41b00cc05a82a4124091030810406a020,46,0x2000c1006c0084024003b009e006003f008c01da03bc0bb00440136015402a01740046022407f00ec016e045c086010d025404ac099812e00d20088007800c0006021005f80bc005800b80ac015a02b803840b08163⟩, ⟨0x82409204401a80a4018005,4,0xa0024009800f⟩, ⟨0x4480fe07b83c41d80e806802a4122087,11,0x40c08d80c2020a0338063815402a604e407600bf⟩, ⟨0x358c14107f03e41ee0f106c03401980b5054824410e05a02480d4036005,28,0xa0168004006002dc050c09f0179015405e0021801601fc03b007e8130025404c409580a902b405700b08163001e003004200bf⟩, ⟨0xcf305041fc0f707883a01b00d006603241700b5054824410e06a02d013405001b,15,0x1ec0308042018a02a806701790272017c0760130025404c409580bf⟩, ⟨0xcdc05040f006002681040520240100064028005,12,0xf8005800b80050020001c008812b024e04c8096000c⟩, ⟨0x11207b035019007f03f01ee0f107403401700b50548264122087,8,0x1a403e806280ea019c05e407600bf⟩, ⟨0x353414108083e41ee0f106c02d4152091043818009a04101a80a4040005,26,0xbc001600fc03b40be81440274054409f013f027a05b801b017c002602cc07f00fd02420480095815a02b80584007800c⟩, ⟨0xd916b184ca10107c83dc1e20d805a82a41220870268104050018,24,0x11803bc03d017d00ba051009d0151027c04fc09e816e006c03f807600fd02420480091815a02b805840b180bf⟩, ⟨0x34d80eb,9,0x15e00de03fc038010b020804080af8160⟩, ⟨0xd6305041f80f1068833016a091040017007803801a8080032005,41,0xae00e600a803300810028016401d0032004a0014013001e003a001800b000a00fc023007680ef012002b0095012d026204d409a012b024e04b0017015802b405700b08163001e0030042003f⟩, ⟨0x358c14108083e41ee0f106c033016a0a9048817007803801a80a0040019,37,0x7e02f605e80208048018203380c08023016e0484090012b0152003c0060003010804e402d8180017e02f0016002e02b005680ae01730164048c070816102c603f407600fe⟩, ⟨0x6a6855829013806402820e806c03401980b805802a412208702d01500700350140080032005,32,0x16802b8087802a00dc00c800f801e003a002806a014c028a018802400f7018c031406080ce0254049c096002e02b005680ae0161001e02fc031803f⟩, ⟨0x358c14108083e41ee0f106c033016a0a9048810406a020,66,0x4a8113013e02c005080a2005400c800f001d000c002803f00ed030602900b400b50110021c04501820272016c0c00039007e05fc0bf0177017e003000780bc000600b0017015802b4057005480e102c202100b180fe01d803f4035810c021a045808b8125024004a809681270258059c0b4812f02e602c80918069⟩, ⟨0x6a682c00f107003441220800308170040019,5,0x3b00fc01500768090⟩, ⟨0xd4d05042020f907b83c41b00cc05a82a412208702080d4050020,54,0x18802f009a014003400480154033c0bc8185007205b802f013f016a02d8052005d00b605680b600a503000570054816101fc03b007e806b016e04840900128025404d40958133025c05cc059006902ca02740b38117024406100b4812f024602fc0078002⟩, ⟨0x5041f80f204001ac0b803c,6,0x5a8071014e04bc09a812b⟩, ⟨0x5042020f907b83c41b00cc05a82a412208702080d4050020,35,0x41408e811c02aa016c09d8139018e03bc0458171016c02940c380890106061807f00ec01fa02dc0908120024604cc097016600d202740c2016702d204bc08b80bf⟩, ⟨0x3e00f107583a01a00b0,3,0x41408e811c⟩, ⟨0x44a1f60e703f81ee0ea07403981a00cf06502e016a0b00548238110087,10,0x8a00e50210032c06500d201f404640918143⟩, ⟨0x2250fb07381fc0f707503a01a00cf06502e016a0b00548238110087,4,0x1cc046c066018a⟩, ⟨0x3f81ee0f1074033c1940b805a82a4122087,13,0x18b031205540ab814f027604e409b80c3018e03bc07600bf⟩, ⟨0x6b1f53614107f03c81c00ce0660200040005,14,0x5280b6004805c4006008b010604cc0970166013a059c0b4812f⟩, ⟨0xd63e6e02820fe04001fc0fa07603081040700290100064028005,19,0x1d000c8097012c007401f0010000e004401f8136024c04a8093812c02ce05a40978004⟩, ⟨0x28210107c83dc1e20d806602d4152091043810406a020,47,0x20004b007e00aa0150076809002fa051009d0151027c04fc09e816e006c063805a80b602b405b0052815c015205840c6818c00c80620007800201fc03f40b800b70242048009180b2026604b804e818402ce05a40978117⟩, ⟨0x358f9b80a083f81b00b505802a412409104302000fe07d03b01840820380148080028005,14,0x9d013f019a034406d80da01aa03a005e0036005806380ac000e⟩, ⟨0x32f019806c02d41520990490244114012,3,0xa00740029⟩, ⟨0x6b1c2820fe07903c41d00e006c033016a0a9049024410c08003f81f40ec04101a80a4040005,43,0x34c06b007b00fa001401d8007002200d40c880ef001804f40a680d7031a020c05c00bb01780584070015c02b40640009806401d804ac093812c02b2056c0ae816202c8059804e816702d204bc007000f⟩, ⟨0x8b03e01ec07e03c81e20ea074034019e0cc05a82c01520a5,3,0x40007d00f9⟩, ⟨0x6b1c2820fe07e03c81e20e807003301700b5054824812208a04302000700280100064028005,31,0xec03e801e01ac0080030019301de06340b0815c02b405600a1015402a4035c08f00ba017002e405e00ec024e04b00b20166013a059c0b4812f⟩, ⟨0x34da141054824411206101c0080032014,12,0x7601f400f00d60040049c096016402cc059c0b4812f⟩, ⟨0x358e14107f03f01e40f107403801980b805a82a412409104302000820350140080032005,24,0x32601800aa814302a204ec09c8138019c0654077818d02c2038406d80df032800e4076009d02ce05a4097800f⟩, ⟨0xd6385041fc0f207883801b00cc05a82a412208b0400080030005,22,0x9d013f01c4034406a80e801de00d80c6815a02c2038007080db01b403b00b1016402cc059c0b4812f⟩, ⟨0x6ea758e14107f03f01e40f107403801b00cc05c02d4152092048821810007602080d4040005,21,0x191006a04f406b80b80178065c0cb0192001c05640ad815d02c405900b3016702d202d805a812f⟩, ⟨0x3300d805a82a4132091,3,0x34406a80e8⟩, ⟨0x6b1c2820fe07e03c41c00d806602d4152092048822810c08003f81f40ec06a02080d4040004,43,0xb40b90056005e0134028004e008e039c0670195007200c001a819901de022c0b8808302c205700ad0158027a04e400180b8017203b0094012a026604b80ad815d02c405900b30099013a059c0b4812f⟩, ⟨0x1a6dcdc05041f80f707883a81d00cf06602e016a0ae05602a413409104702180c204101a8080032007,33,0x4601d6012000e00f601f6007405e801b01a4018008d0193020005540a181410280054409d8139026e04e00670195007200c001f80ec0246049c09600ef⟩, ⟨0x1ba9d6385041fc0fc07b83c41d00e006c03301700b50548248122086040010406a020,41,0x13a027e03880cc80e8006c066c077808b02e2020c0ad016101c0000407080db01b4037806e80dc01be06680cc0187013202d405b00ec024602c8099812e02c405900b30069013a059c0b4812f⟩, ⟨0x14108083e41ee0f106c033016a0a9048810406a020,17,0xa5014e06700c7818401fc03f405b8117024204800b38169025e05cc0590123⟩, ⟨0xa084041f20f707883601980b50548244082035,48,0x2f0005803f00ed019c04e8060817f027e02f001400d5000600b00170048006c05600ad015c01c205840420163013a012801b8057004e01600ce802901d801ac08b812b02b2056c0ae816202c805980b38169025e05cc0590123⟩, ⟨0x5042020f907b83c41b00cc05a82a4122035,63,0x2600b6811101da045006700450274054006480c1027c04fc09e008f006c012001a008e010a00e00258058011606340c600bf017802d8001802c005c029404e81580106058c0ad016100ec01e003c8077033c05cc07f00ec01fa05c005b810d022e048409180b2026604b80b1016402cc059c0b4812f⟩, ⟨0x3645ac707003601a00c005a8244118021,19,0x30005e00f5005800b801b004802b0056803c00770070012c02b809d01e605880b20166⟩, ⟨0x1b2207003601a00c005a8244118021,19,0x30005e00f5005800b804e003600900560025003700ae056803c815c01c205840b181a0⟩, ⟨0x66e01f20d8068033416a0b0054824410e018,5,0x13a027e03a40b70036⟩, ⟨0xd4d08444122050c884601f20f7078836019c0cd05a82a4122087027810406a020,53,0x650098002c06c004800a4001806100c1002401f800d00d4014004380518119006603e807c801d01a4001c00a816a00b605280a18139026e04e007f00fd024604a009480e1015206000af8160017e00100078002007e00e40d1015a02b8058407700ec⟩, ⟨0x34d822507c83c81d00b505802b81520a604b022006c035,14,0x36816f023203fc03500fa01f203480a4014301fa05800c0006e⟩, ⟨0xd916a6823c11808083e41ee0f1066832016a0a9048823c10e04f01a808003e019,51,0x14803a809400d804480a38091012404600830109021401b407f80d9020204400bc81a4013c00e801d8032003e007800e800a00fc03f807600fd022e048409180ee02c003840c0015a02b802fc0078002007e00e403c8161021a031406100c4⟩, ⟨0xd6305042020f907b83c41b00b5054824410e035,64,0x22a03c008c0051022002a802e0179028c052c0a5014d0292041c06a01a5018c003406700d0034600fc0d1008c031802fc00100c8016603f801480ec01fa05c003581210240048c0968128025404a409a812b024e04b00d080ee01c8067c0b38169025e045c070818000d201e4086815802b405700b08163⟩, ⟨0x8142c00fe07002000fe07d03b01c80c2041010007c032012,10,0x15003c007a025c02b007400a0013409b0099⟩, ⟨0x35e80d606a01840b2019,3,0x24401e003d⟩, ⟨0xd6309382c0118070034019a0b004f826812c09104001840b805801c0080032014,13,0x16b0280039c09b808c01a0026c046802000ac015000f00eb⟩, ⟨0x1ac610488142c011807f03f01e20e8070033415209a04b024410007f03e81d80e406102080d4040019,35,0x554082813b015602a8068009a00e4025806b002b005401f801e003b007a06a407580480092069c01c803001d804d809a80ee00d200b80ac015a02b805840b18099⟩, ⟨0x6c034019a0b505802a4132091,4,0x27c04e40cc80e9⟩, ⟨0x5042020fe07e03dc1e20e8070036019a0ca06002e016a0a904881e006a018,55,0x19c08800aa02f205280a600be00fa01fc02a808e0116063005f8099017802d405b0124014800b00528122013a03cc0b2816300d2058408f80a800f003800ae002e02b400d401b00b7024604cc097015b02ba05880b20166034203900b38169025e06ac07700ec⟩, ⟨0xd916b1c39817c0b003f01c00dc068033419408c04001fc0fa05e01e00d4040019,9,0x82010c02a8034003d00ac015404c809d⟩, ⟨0x3645a9b11205f02c00fc070034019a0ca05802a412208a04402000fe07d01e00d4040019,23,0x2f0016002e018e011c0458050011c06b407580f801a0053809c815b02ba05880b2016601c803cc04e8163⟩, ⟨0xcf385041fc0fc07903a01c00d806803341940c005c02d41600a9048820006a019,42,0x1d807d002202f8001005b017205280d700b5016c02900ca80a502440274079816502c600e40348161023e02a003c00e002b804d40958127025804cc097016202c805980d080e402ce05a40978030⟩, ⟨0x6b1f3702250a083f81ee0ea07402e016a0b0054822010e08003f81f40c204101c0080032014,5,0x18e00b6000809180b2⟩, ⟨0x44a0f707503a01700b505802a4110028,7,0x46407e00fa00c401800918143⟩, ⟨0x6b1f3702250a083f81ee0ea074034019a0b805a82c0152098048822010007f03e81840820380100078032014,35,0x1d003a8097012c011801f0033003c007400d8000031c06c406d80dc017806c00a0013701a002c809b012a024e04b0011002c01e6059c0b4812f005c05600758048⟩, ⟨0xd63e6e044a14107f03dc1e20e807003341700b5054826012208003e81a80c204101c0080032014,29,0xe10178065405f81b20312055807180eb0090069c05b002c014a02c407980ec024602c80950133025c059c0b4812f01c803b80170158⟩, ⟨0x44a14108083e41ee0f106c02d415209103e8184082035,48,0x15a02d805301aa015e03d007880f2017203840b081a602c606cc0c38099016404a80958127025804cc09701a101c8059c0b4812f035600c00ad01af01dc048c05b80ec00d200e40d6019f0240048408b810d02e003f407f00b3⟩]
def os : List (Nat × Nat) := [(374,0x1ac60a083e41e40e806c03401980c005a82c015209204882000c205f02c810406a020), (375,0xd6305042020f907903c41b00cc05a82a4124091030810406a020), (376,0x82409204401a80a4018005), (377,0x4480fe07b83c41d80e806802a4122087), (378,0x358c14107f03e41ee0f106c03401980b5054824410e05a02480d4036005), (379,0xcf305041fc0f707883a01b00d006603241700b5054824410e06a02d013405001b), (380,0xcdc05040f006002681040520240100064028005), (381,0x11207b035019007f03f01ee0f107403401700b50548264122087), (382,0x353414108083e41ee0f106c02d4152091043818009a04101a80a4040005), (383,0xd916b184ca10107c83dc1e20d805a82a41220870268104050018), (384,0x34d80eb), (385,0xd6305041f80f1068833016a091040017007803801a8080032005), (386,0x358c14108083e41ee0f106c033016a0a9048817007803801a80a0040019), (387,0x6a6855829013806402820e806c03401980b805802a412208702d01500700350140080032005), (388,0x358c14108083e41ee0f106c033016a0a9048810406a020), (389,0x6a682c00f107003441220800308170040019), (390,0xd4d05042020f907b83c41b00cc05a82a412208702080d4050020), (391,0x5041f80f204001ac0b803c), (392,0x5042020f907b83c41b00cc05a82a412208702080d4050020), (393,0x3e00f107583a01a00b0), (394,0x44a1f60e703f81ee0ea07403981a00cf06502e016a0b00548238110087), (395,0x2250fb07381fc0f707503a01a00cf06502e016a0b00548238110087), (396,0x3f81ee0f1074033c1940b805a82a4122087), (397,0x6b1f53614107f03c81c00ce0660200040005), (398,0xd63e6e02820fe04001fc0fa07603081040700290100064028005), (399,0x28210107c83dc1e20d806602d4152091043810406a020), (400,0x358f9b80a083f81b00b505802a412409104302000fe07d03b01840820380148080028005), (401,0x32f019806c02d41520990490244114012), (402,0x6b1c2820fe07903c41d00e006c033016a0a9049024410c08003f81f40ec04101a80a4040005), (403,0x8b03e01ec07e03c81e20ea074034019e0cc05a82c01520a5), (404,0x6b1c2820fe07e03c81e20e807003301700b5054824812208a04302000700280100064028005), (405,0x34da141054824411206101c0080032014), (406,0x358e14107f03f01e40f107403801980b805a82a412409104302000820350140080032005), (407,0xd6385041fc0f207883801b00cc05a82a412208b0400080030005), (408,0x6ea758e14107f03f01e40f107403801b00cc05c02d4152092048821810007602080d4040005), (409,0x3300d805a82a4132091), (410,0x6b1c2820fe07e03c41c00d806602d4152092048822810c08003f81f40ec06a02080d4040004), (411,0x1a6dcdc05041f80f707883a81d00cf06602e016a0ae05602a413409104702180c204101a8080032007), (412,0x1ba9d6385041fc0fc07b83c41d00e006c03301700b50548248122086040010406a020), (413,0x14108083e41ee0f106c033016a0a9048810406a020), (414,0xa084041f20f707883601980b50548244082035), (415,0x5042020f907b83c41b00cc05a82a4122035), (416,0x3645ac707003601a00c005a8244118021), (417,0x1b2207003601a00c005a8244118021), (418,0x66e01f20d8068033416a0b0054824410e018), (419,0xd4d08444122050c884601f20f7078836019c0cd05a82a4122087027810406a020), (420,0x34d822507c83c81d00b505802b81520a604b022006c035), (421,0xd916a6823c11808083e41ee0f1066832016a0a9048823c10e04f01a808003e019), (422,0xd6305042020f907b83c41b00b5054824410e035), (423,0x8142c00fe07002000fe07d03b01c80c2041010007c032012), (424,0x35e80d606a01840b2019), (425,0xd6309382c0118070034019a0b004f826812c09104001840b805801c0080032014), (426,0x1ac610488142c011807f03f01e20e8070033415209a04b024410007f03e81d80e406102080d4040019), (427,0x6c034019a0b505802a4132091), (428,0x5042020fe07e03dc1e20e8070036019a0ca06002e016a0a904881e006a018), (429,0xd916b1c39817c0b003f01c00dc068033419408c04001fc0fa05e01e00d4040019), (430,0x3645a9b11205f02c00fc070034019a0ca05802a412208a04402000fe07d01e00d4040019), (431,0xcf385041fc0fc07903a01c00d806803341940c005c02d41600a9048820006a019), (432,0x6b1f3702250a083f81ee0ea07402e016a0b0054822010e08003f81f40c204101c0080032014), (433,0x44a0f707503a01700b505802a4110028), (434,0x6b1f3702250a083f81ee0ea074034019a0b805a82c0152098048822010007f03e81840820380100078032014), (435,0xd63e6e044a14107f03dc1e20e807003341700b5054826012208003e81a80c204101c0080032014), (436,0x44a14108083e41ee0f106c02d415209103e8184082035)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 374 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1a90d3c69a34b1a48d1868033619a8cb86583271820c005ca2bc14f0a6c5242901478a2450224b0fa87943c21d70e3070434219b0a4850426810b07d03981b80c906002f41520a004f025411008704101e00e0066032016c0b005502a00e005e02a014009c012005 else (if page<2 then 0x3c31e04efe7773ae1c40e187083791bb8dcc6d23581abcd5269c34418ccc5e62130b9834bee5f32f894c0a404df267130c9804bb25892b09564aa25411a88c843d21690788364152010ff87c03cd1e20efc7723a91d30e9073e39e1ce0e4c7203741b88dbc6cc362 else 0x5472a2d502a74539a9c94e0a6f533a9314449f14f5a78139a9c94e4271d3849be4d4a68932a9934c9261d30c9834b3a59528693b48e246923090346ea34117a8b3456a2a514889d43ca1dd0b884f41920ad0468224101ff0ff47f93fb1fd0fd67e83f31f58f50791)) else (if page<4 then 0x6a4b521a62d1b68bb3c59d8cdd659b15584ec136083015806bff5f82fb97d4bde5ea2f3d79cbcd5cd2e45720b765ad2d656b0b565aa2d456a0b4e5a5ad29688b435a0ac6562ab0a584ac0d602aee575aba95c4adf56bab4957cab655a2a9d54aaa15502a7d53ca98 else (if page<5 then 0x82bc15a0ab054826412e09504982440be052ffc7f93f91f9efc77d9bec5f60faf7d73eb5f28f6d7b43d81e94f4879dbce1e6cf357923c89e3ef1e7893c11dfcefd77a3bcdd8eec67623addd1ee8c741394dc34e156f63725b8edbb6d93671b04d776b3b589abcd4a else 0x24ff27e93ec9ee4f527892ec70e3851bf8cc45fe2d71698b245722b51588abc55a2a91528a8453e29b14b8a4c51e28d14587b43be1dd0ec87343821bf0cc85d42da15b0ac855c2aa153086842c1c60e106f83741b60cd05a))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4460 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4460 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4460 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4460 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 42, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4460 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 362) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg362 : ∀ k : Fin 2, 4460 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 4528 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (362+k.val)-4460) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 364) : 4460 ≤ seedRef (i) ∧ seedRef (i) < 4528 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4460) := by
  have h := origin1Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4460 ≤ i) (hi : i < 4528) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4460) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4460+(i-4460)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4460) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg364 : ∀ k : Fin 3, 4528 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 4603 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (364+k.val)-4528) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 367) : 4528 ≤ seedRef (i) ∧ seedRef (i) < 4603 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4528) := by
  have h := origin2Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4528 ≤ i) (hi : i < 4603) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4528) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4528+(i-4528)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4528) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg367 : ∀ k : Fin 7, 4675 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 4736 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (367+k.val)-4675) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 374) : 4675 ≤ seedRef (i) ∧ seedRef (i) < 4736 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4675) := by
  have h := origin4Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4675 ≤ i) (hi : i < 4736) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4675) := by
  simpa only [show 4675+(i-4675)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4675) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4736, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs364 : i < 364
  · by_cases hs362 : i < 362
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
  · by_cases hs367 : i < 367
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<4736
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4736 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4736) hj
    change Sat f (wantedMask (i-4736))
    rw [q]
    exact outGood f good _ hj
