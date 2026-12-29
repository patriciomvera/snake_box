import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x19e608c02600700350100058010005, 0xd4d66eb31811804c01600ae03a01c0064010005, 0x6bd35359bacc604601ac0d404c01840b003a01c0064010005, 0x679b37598c08c02600f205701c0064010005, 0x6f5c0aa0440120074010005, 0xdeb813c09a030010007c010005, 0x6f5c09e04d0178080010005, 0x6f5c49005502680d4010005, 0x16005, 0x5401a005, 0x11401a005, 0x13401a005, 0x6f5c0a002d014808001c005, 0x26005, 0x37ae04401680a4028005, 0x37ae06502680a4028005, 0xe806402a005, 0x2a806402a005, 0x9402a005, 0x2a80d402a005, 0xdeb83a01b00cd05481c4030005, 0x8c02600f206101c0074032005, 0x25c08c03801300570200080032005, 0x37afaf406a03380ca0610288090032005, 0x37ae06502680d4032005, 0x198c08c026006e035014808003e005, 0x6f5c0c204f01680a403e005, 0x46005, 0x3280a404a005, 0x6f5f4240cc05601940c20500268110052005, 0x32813408a005, 0x32815408a005, 0x1b0a0688130090005, 0xd850330098005, 0xd7a6a6c2980d406601b00c2005, 0x35342a009602b00d6005, 0x34018c0b0053028012c08e046022010e006, 0x10e831814c096047022010e006, 0x111031814c096047022010e006, 0x114831814c096047022010e006, 0x116831814c096047022010e006, 0x118831814c096047022010e006, 0x3a01ce0d806803241880a604b023810e006, 0x118835c18c0b7054823810e006, 0x22907403601920c6053025810e006, 0x6f5c0a00300100038018008, 0x6f5c0a002f010007c018008, 0x37afac8d4d823c10e0710180080018008, 0xdebe84811e0870280080018008, 0x4601b20970100064028008, 0x8c02600b0038010006402c008, 0x4601b209701c0080032008, 0x1bd7d85684811e08702680e8040008, 0x290110048014009, 0x42a03a00f007002400a, 0xa603300fa065030813408800c, 0xd8581ac09e00d, 0xfc03e00f, 0x11e00f, 0x46013007903080a4032014, 0x26813205a01d00ca03c01d00d4052014, 0x2a807302c0154088014, 0x12a015, 0x1b807c032017, 0xfc03e017, 0x17c03e017, 0x12e017, 0x1a9c0600260080018, 0x6630130018, 0x6798130018, 0x6a68130018, 0x37ae05e01b80bc03e019, 0x6d942c00f207803801a80ce04001c80e006102f814003e019, 0xcdd046013005802a80e0040019, 0x2f012804001e40ce05801800a4048019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0xbc02000f20760340160052019, 0x25c1240380072019, 0xb0038010006102b814009e019, 0xb0038010007f030815c0a0019, 0x3081640aa019, 0x3c81840b2019, 0x1a9acdd00e803c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x679813801c, 0x4900e0060010407a01d, 0x5801c0080030817809a01d, 0xcf3028813c01e, 0xcdd663413c01e, 0x50018008002080dc05201f, 0x6a6b4800a9053810407e01f, 0x53819c06e030813c09401f, 0x30817c09e01f, 0x13e01f, 0x37afa9b15003c011e08703080b4052020, 0x6d97535a3e12405002020f907903c01c00a905281c0052020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x1a9ad2004601680980438160070020, 0x1a1212405001c00c00560200082020, 0xb0038010006102c015c09e020, 0xb0038010007f030816009e020, 0xb0038010006102f01540a0020, 0xb0038010006102f01600a0020, 0x19e805102600c2021, 0x3f01f00e406a0330190074022, 0xcf36634144022, 0xcf466ec144022, 0x14a025, 0x5c02a410e028, 0x1c4062029, 0x3c81a40ca029, 0x7482a414e029, 0x960152029, 0xd0a679c15802c, 0x6a6815802c, 0x4ba02c, 0x3881b409a02d, 0xd0a679c15c02e, 0x6a6815c02e, 0x3881bc09e02f, 0x82031, 0xa2031, 0x69034262480e004001c00c105c0280080034, 0xd4d6900168034, 0x4ca034, 0x3a81940aa035, 0xd4d690016c036, 0x5e010007903a01a00b0038, 0xd85033809c03a, 0x42008103881940c203a, 0x33760e004081c40cc03a, 0x41807e03e01c80d403a, 0x42807e03e01c80d403a, 0x6f5c1e00c805c02a410e03a, 0x6a6b47e03a, 0x6a7348203a, 0x17a03d, 0x37261c006082f01700a003f01f00f0040, 0x11407002000c105f02e010e040, 0x2000e806082d415a0a90530280110040, 0x6a68180040, 0x26412e09201c0040, 0x4081c40c2041, 0x3e41e6041, 0x18a045, 0xd6307201d00d8044021c09c048, 0x1b0a0e403601a00c4044021c0ac048, 0x192049, 0x52809804b, 0x1ac8067033009c04c, 0x11083541a00cd062023c10e04c, 0x1d80e806e03601aa0cd064823011004c, 0x4420dc06c03541a00cd065031013c04c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0x96419a04d, 0xeb074036019e0c9063023811004e, 0xe703b81a00cf065031811c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x1840a204f, 0x1b0b07803800a204f, 0x3f81840be04f, 0x1ac806703300c2051, 0x1a2051, 0x35e9ac706c83240ac054, 0x1b0a06c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd7a6b1c1ac056, 0x6c281ac056, 0x1b2059, 0x1be05f, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x36160e607202040e2061, 0x37260fe07e02040e2061, 0x36160e906482a4102061, 0xd7a83c0102061, 0x37af9e80d403c81d40e807003601a00cc06482e01600a9050023810e061, 0xdebe7a01f20e707003601a00c9050023810e061, 0x1bd7cf407241c00d0051028011c061, 0x1b6407501a80cc064, 0x1f00f003c01c00cc064, 0x1e00e607201c00cc064, 0x1b0b07801c00cc064, 0x2c40e0064, 0x6cd81c8064, 0xce065, 0xd6065, 0xe6065, 0x3e81e40ea065, 0x36160f807801e00e0066, 0x366e0f807801e00e0067, 0xe6067, 0x1ce067, 0x1b6407503981c806a, 0xf007303900e006b, 0x6d941e40f003f01f00e4070, 0x6d941f80f207801f00e4070, 0x36ca0f807903c00f0070, 0x36161c807803601a00cd06482a410e070, 0x1b0b0748324152070, 0x6d942020f907903c0182070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0x6c2c1f20f707a83c01da070, 0xd8583cc1e0070, 0x1b0b07f03f01e0070, 0x6d9c1e0070, 0x6e481e0070, 0x1b0b07c0380102071, 0x6d9b616073, 0x1ee077, 0xdc983e01d6078, 0xdc983e01e6078, 0x202081, 0x7c83d81d00e706c03181700a604b0238110087, 0x2a4112087, 0x116087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x6b827c12e087, 0x146087, 0x6a01d00b805782a4148087, 0x5b82a414e087, 0x7382a414e087, 0x37ae1a907802e0152087, 0x11603d81dc0e80738318152087, 0x118039c1c80d00660324152087, 0x7201d00cd0648318188087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x7201d00d806b8340192087, 0x8881d00e706c0340192087, 0x8701a00b00500238118088, 0x8a41a00b00500238118088, 0x116834019a0c1058027411c088, 0xd403a01700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x1f20f607a03a01b00d00648318170088, 0x7201d00d8068032418c088, 0x22304f027012408a, 0x22d04f027012408a, 0x88c1b80bc050027412808c, 0x8a01b80bc050027412808c, 0x33413a08d, 0x14208d, 0x1a208d, 0x88c1bc0be050027c12c08e, 0x14208f, 0x16208f, 0x1a208f, 0x7501e80dc06c0354188094, 0x7501fa0f906a8334192094, 0x28413a095, 0x6d81ec0be05c02dc14c096, 0x6d81f20e705b82c8152096, 0x7581ec0d806b834818c096, 0x32c0d605b0278130097, 0x28413e097, 0x492098, 0x13e09d, 0x6082f416a09d, 0x7e82f416a09d, 0x24807e838017a09d, 0x6e835419a09d, 0x7e837419a09d, 0x7e83741aa09d, 0x37c0fe06002fc15c09e, 0x6082fc15e09f, 0x1620a1, 0xf907b03d01d00d806483181700a1, 0xcdd66341820a1, 0x6a681820a1, 0x1a20a1, 0x4580f207503981c80a2, 0x5a82b41520a5, 0x23007c83d81d00e706c03181700a6, 0x8741ec0ee074039c18c0a6, 0x2c415a0a9, 0x7201d00cd06483181880a9, 0x7201d00d806803241880a9, 0x3900e706c033c1920a9, 0x74839c1920a9, 0x7c83a41920a9, 0x4ba0ac, 0x77839c19e0af, 0x1820b1, 0x1a20b1, 0x6c81680b3, 0x4ca0b4, 0x7c83d41aa0b5, 0x7f830417e0b7, 0x7b839c1ae0b7, 0x7c83dc1ce0b7, 0xfc03e41e80e8073835c1aa0b8, 0x36cdb0b0fc04001f20ea074035c1aa0b8, 0x7e02000f907b03a01b00b8, 0x26412e09201c00c0, 0x6a83341920c5, 0x6c83541920c5, 0x34419a0c9, 0x34419e0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7281980cb, 0x72819c0cb, 0x7f83bc1ce0cf, 0x7481a80d3, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x1d60e7, 0x3dc1de0e7, 0x1e60e7, 0x37ae119, 0x37ae129, 0x37ae12d, 0x41a133, 0x37ae135, 0x37ae141, 0x42214b, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae161, 0x37ae179, 0x43a197, 0x4621b3, 0x4501b7, 0x4621b7, 0x4501bf, 0x4581c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4461cb, 0x4461cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4441f9, 0x4501f9, 0x4581f9, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x36c9b0b, 0x3725b0b, 0x1b00d506683241600a0047822010e04c, 0x1bd7d8503a01c00d8064828011c088043818409c03a, 0xdebea6b4819ba054829c10e067030813c074008, 0x6f5c1e00b8054826410e03a, 0x7803a41920a903c01c80e006a, 0xd85679b37598c08c036419209803c80a4032005, 0xdeb83c01c80b8054821c0c003a, 0x37af9ba07002600ca06102a80a4032005, 0x1b0acf305801c00d8066832416008f044021c1000610280130074020, 0x37afa9a07803901c00b8054821c0e203a, 0x6f5f5e9a9bcdd0a801e00e006c0334192098047822010e06102600a4040019, 0x37ae0f007203801700a904382000e203a, 0xdebeb2353625907803300e206503080e8052005, 0x37afa9b078039c1c00d805c02a410e08103881940c203a, 0x37af9e808003e41d00e707203801b00d006603241700a904c023810e061, 0x37afaf4d4de6e835010007c83a01ce0e407003601980c905c02a413008703f01f00f0071032018408003a]
def ts : List Step := [⟨0x37ae0f007203801b00b8054821c0e203a,52,0x22404d80a301390226059c0138156017e05780ae017f0200005809e80a3030806080720001000005a403b807301e0038805b0095016e02e005d80dd01de03d80460089019a02e40b8016e02fc01b80b5816d011c05bc0b880bc030005ec0760178⟩, ⟨0x6b23537a14cf3853811e087038818409401f,6,0x3f006100f8029807400e9⟩, ⟨0x37afa9bcdd09641e00e006482e013008804382040e20650308154074029,54,0x1f0084002a045804780810120056c07e0186024004bc0b5003800b2026c0a68045008c011c003013d01460540045808a02f800840c08088003c03200638037003a00280078000029c054808a017402e005b807100b6012a02dc05c016d011c05bc0b880bc⟩, ⟨0xdebebd353624807003501980710308100010005,11,0x25003d008300f6002401200a002a205c4058016e⟩, ⟨0xdebea6c1e00e8070036419a0c906302a414c09804381840ae05502000a4040019,20,0x250057004b80270020019003d00330030004c0720001006e0074005000f000005a403b814a⟩, ⟨0xdebeb2353608f04381f80f807103301900b005501d00c0040008,13,0x6f007e00e8005800c014c00c4074801d0000054c0b8016e⟩, ⟨0x1bd707803901c00b8054821c0e203a,76,0x174046009a0112012002440ab015b004c03ec07d00fc020a045402c8006012e03cc05f818a00e403f4090012f008a01180c4813d0310061c05900b0028004fc05a018500dc05ac0b6808e011205bc07b00ef019a05c406e80bb017202e005b8095016c02f0071018002e805c00b7017e00e803b0072000100ee00dc039801d0014003c00000f0011804500bc017b⟩, ⟨0x1bd7d4d03c01ce0e406602e015208f04381c00cc03a,56,0x10a0440024813101940188092003d0138008c03c800b001a0038019015902ae017403e80ab01fa03c807380e601d003a4085010b0078039001b8073003a00280078000029403c0037016b02da02380b7817102e4036c0bd80ec009005e00b5016c011a03bc095808c⟩, ⟨0x6f5f535a40d0906a01d00cc05c02a414c087032818409a019,11,0x3f409201270104007c00d0020014400000720073⟩, ⟨0x37afa9acdd039c1c80e00660324152098047021c10007903080e8052020,24,0x15803c8036802b0086011002b80340024014001e805601c8000401b801d0014003c000014a02a8012007780f6⟩, ⟨0xdebed975340f9078039c1c80e006c03401980b8054823810e03a,27,0x3f408f0065017c060c0720073029e03c008a006e02d605b4047016f02e205c806d818b02f603b00bc008d029203bc095808c⟩, ⟨0x37afa9a078039c1c80e006c03301700a904382000ca03a,64,0x1fc01e4041001c0036017404280eb005a038c09281460164014c032809c01fa04f809800ac031e03280c701730160008c050818d03180390000814a029e0550078011400dc01c00b5016c011a03180be004800e205ac0b6808e02de05c40b900db031603b000e817b02f001cc000014901de04ac07b008c⟩, ⟨0x1bd7d4d69034241a807383801b00d506683241700a904c021c100061,39,0x208092000200d2013c04980fd0242047802200bf0058027409d8001006e0074005000f000005280a7811400dc05ac0b680ec009005a807780a300ee01cc0ae8100027a03d8072012b⟩, ⟨0xdebebd3535a40cf307581ce0e006c03501a40c6047821c1000650308150048019,19,0x4d40888085015e0124031005300ba01f4053801901ce039807400e901d800000aa00b0⟩, ⟨0x1bd7d4d03c01ce0e407003601700a904382000ca03a,57,0x8202480008034804f012603f40220121023c009c05f8192028806440b2816302b80574080013d032003d809580ef01c8000401b800a001e05280a780f001180450037016a02d8023400f017c009001c40b5816d011c05bc0b8817201b6062c076001d02f605e00398000⟩, ⟨0x37afb0ad4d03c01c00cc05c02a410e08003801940c203a,46,0x21803400da014002b017901da01f4018012400ae020800f80120034008000880a2001a008c01b80730014003c0a5015401e00230038801d000001b80b5816d011c05bc0b8817201b603b0024017802d8023406380c8⟩, ⟨0x6c035419a0c9047822010e04c,3,0x5d40850109⟩, ⟨0x1b0acf366e82300f007483601a00c906202a413008e04381c80e006a03080a4040019,22,0x13815c01ea011004c80b300680014028005602f201d80720001006e0028007809a00e003b000e8000⟩, ⟨0xdebea681e00e407003601700a904382000ca03a,59,0x49004100fd00040180021005700b601a40330067009e024c090811e017e04a40cb0195027604f40518194016203580c9817c0190031c0720077006e01cc005000f0294053c078008c022801c400e800000dc05ac0b6808e02de05c40b900db031605ec076004802f005a80b6008d⟩, ⟨0x6f5f5359e8cf306a01ce0e407003601a00cc06482e01600a9047021c100061028008003200c,27,0xbc01d8067009e01fc02e80930226048401580bd01e403b00720001006e01cc00e800a001e00000a78147029203bc09580f6⟩, ⟨0x1bd7d4d03c01ce0e407003601980b8054821c10003a,58,0x9200790104007000d805d010a03ac01680e3024a0518059805302ec04880cc00c1014400340c7002303180004039814a02a801c4037016b02da02380b7817102e4036c0bd804802f001c00b5016c011a03b000e800001ec030c06680fd01de04ac04600c4032e062c07800e4⟩, ⟨0xdebea681e00e707203801b00b8054821c10003a,41,0x124025a0208029004d009601540588191033203f4061812b01de03340720073029403c0046011400e20074000006e02d605b4047016f02e205c806d817b01d801200bc016c011a03100cb818b⟩, ⟨0x1bd7d4d66e81c009804001e40c205001d00a4040005,14,0x218057006801b400b805000ac00dc00e800a001e05280aa0048⟩, ⟨0x37afa9acdd09201c00c004001400740290100064018008,10,0x2b803b00b600bc0330067009e01fc049814f⟩, ⟨0x1bd7d4d09201c00a9052818409e04d014808003e005,12,0x264049004a007900f401fc00e0007006e0074005000f⟩, ⟨0x37afa9acdd09203500e8070035c18c0c105c02c01520a6047021c1000610278134074020,26,0x840028016a03ac08e805c00ba015c0ce80fd01d80390000815402d405b0046812100fa002001b8073003a00280078000⟩, ⟨0x1bd7d856a681e00e006c02e01600a904382000e006a033818409a03a,39,0x5dc0cf00f50166014c0bb0121033805e40cd803601440034072003700e60028007815401e0023008a0071003a0000037016b02da02380b7817102e4036c076004802f005b004680cc⟩, ⟨0x1bd7d4d66e81c009804001e40ce06101d00a4040005,10,0x2600800028066c01e8056029605280aa8048⟩, ⟨0x6c2b3cc16007003601920b0047822010e0800308130074020,6,0x54008702fa03a40508170⟩, ⟨0xdebec2b5340f907403981c80e006c032411c088043818409c03a,13,0x960246024c052015f024203d004c0176010e03b004d0170⟩, ⟨0x6f5f5340f007203801b00b8054821c10003a,61,0x5f00ba024c0428113024200b401380bf02c0057007c00f50166014c0bb80a8034406840658179034000880cf80cc01840358067819a018803140cb80e4000200dc039800a001e053c0aa009a011801c400e800000dc05ac0b6808e02de05c40b900db031605ec076004802f005a80b6008d⟩, ⟨0x6f5f615a9a078039c1c00d905c02a410e08003801940c203a,43,0x48405f809301d204a00278087027804f4001806a0162065005700370014003c0a5015400dc01c00b5016c011a02d009580f6011805f0024007102d605b4047016f02e205c806d80ec003a05e00398000⟩, ⟨0x1bd7d4d03c01ce0e407003301700a904382000ca03a,34,0x9f80b0019402840c7018d031803c0037016c011a0334077812b011805f0024007102d605b4047016f02e205c806d80ec003a05e003980000348068c0c5817b⟩, ⟨0x1bd7db283c81e00e006a033810007003281840b0024010007c032005,7,0x1b4025001902a805c806d80c8⟩, ⟨0xdebed973cc0f007383801b20cd06482a411e08704001c00ca0610260090040019,15,0x57404e81280278069802e80e701d203b000000b4029204ac07b013d⟩, ⟨0xdb2ea682300f9078039c1c00d906482a41300870380184074029,37,0x9201aa0484096809301040148027804d0008050009f80e4006e0028007811400e205ac0b6808e02de05c40b900db009001c00b5016c011a03b000e800001680524077812b⟩, ⟨0xdebea681e00e707203801700a904382000ca03a,83,0x48408e0104021e045c08d012e028602140ad0158014e041403180d101e2010401500290150016802b80c901be02b40340034006a01000cd8017010c0144002805000ea00f406901a8034e028c0d28173034805f000f00c801c8000403b803700e60028007814a02aa01c4037016b02da02380b7817102e4036c0c5817b009005e0038016a02d80234076001d000002d00d1814901de04ac07b008c⟩, ⟨0x6f5f5340f007383901c00b8054821c10003a,51,0x4900410025009a030000201a8028004fc060817a01fa030c06201a9025603bc0a380cd01c800dc005000f02d201dc039814a029803c0046017b00e205ac0b6808e02de05c40b900db031601200bc007002d405b004680ec003a000005a01a3⟩, ⟨0x1f00f007303900f0070,6,0x6700d201c0038406e00cf⟩, ⟨0x37afa9a07803901c00b8054821c10003a,50,0x7e812401dc04b4042808201880148027004d02f800100588140027e04b00d5817a01ac06a805a01a300e005a80b60048011a039001b80730014003c0a500f0011804500bc017b00e205ac0b6808e02de05c40b900db031603b000e8000⟩, ⟨0x1b0b12e09203f00f907803a01ce0e006b8354170070,10,0x99013a0266035409b813801b6036406b8173⟩, ⟨0x37afa9b15009201e00e807383801b00d506482e014c08f04382000e006503080a4040019,32,0x1a00324035808600ea015806901ad016401480b38053015201e801700a600c803980748001000005500aa817102e405cc06c80de02e005b806d80f6⟩, ⟨0x6f5f53624807c83c01d00e707003601aa0cc06482e014c08e044021c1000700328184052019,39,0x40c08c011b0204041c075816602d0047c07f80e3026e05180590054028a034006880400072008000880a2001a028007280ea000005440aa017102e405cc06c80de02e005b806d80f6⟩, ⟨0xdebea6c1f20f007383801b00b8054821c1000700328184074019,59,0x4980a1814201b00368086009f013c043408c810e02020590083011302b805740b080be005804ec06980f7027a028c0d780e501d4039000080d901ae05cc07b01ae016005f0038801d000003bc06a017002dc01b80b5816d011c05bc0b8817201b603b008a0178011805a403b8073⟩, ⟨0x6f5f5360f007383801b00b8054821c1000700328184074019,52,0x25402980ae006b004e034002200c900680218028007500ac03480d801ae016005f00720001006e0028007816900ee01cc0a5015402aa0450038801d000001b80b5816d011c05bc0b8817201d805e00b980d401b203780b8016e01b603bc07b008c⟩, ⟨0x1bd7d7a6a6f4299e7cc683c01c00d8064823c1100870400184040008,22,0x58019500d8028003100080152017803e00a601ce03a0074815402e201c40b580ec003a00000b8016e⟩, ⟨0x1bd7d0a679f31a2480d403a01c00b8054821c10007f030813c09a020,24,0x2640250092007f00f001e8003801c00b003b402e007c0154002001b80730014003c0aa007102d603b000e8000⟩, ⟨0x1bd7d4d83e41e00e707003601aa0cc05c02a410e08003801940c203a,49,0xa5028205200b0816201fe03e409f00a60366051406800d10072008000680a002a203c008a017301a8036406f017002dc03d80d90046008e06c4037016b01d805e00b6808e02de05c40b900db011800dc039801d0014003c00000e4⟩]
def os : List (Nat × Nat) := [(389,0x37ae0f007203801b00b8054821c0e203a), (390,0x6b23537a14cf3853811e087038818409401f), (391,0x37afa9bcdd09641e00e006482e013008804382040e20650308154074029), (392,0xdebebd353624807003501980710308100010005), (393,0xdebea6c1e00e8070036419a0c906302a414c09804381840ae05502000a4040019), (394,0xdebeb2353608f04381f80f807103301900b005501d00c0040008), (395,0x1bd707803901c00b8054821c0e203a), (396,0x1bd7d4d03c01ce0e406602e015208f04381c00cc03a), (397,0x6f5f535a40d0906a01d00cc05c02a414c087032818409a019), (398,0x37afa9acdd039c1c80e00660324152098047021c10007903080e8052020), (399,0xdebed975340f9078039c1c80e006c03401980b8054823810e03a), (400,0x37afa9a078039c1c80e006c03301700a904382000ca03a), (401,0x1bd7d4d69034241a807383801b00d506683241700a904c021c100061), (402,0xdebebd3535a40cf307581ce0e006c03501a40c6047821c1000650308150048019), (403,0x1bd7d4d03c01ce0e407003601700a904382000ca03a), (404,0x37afb0ad4d03c01c00cc05c02a410e08003801940c203a), (405,0x6c035419a0c9047822010e04c), (406,0x1b0acf366e82300f007483601a00c906202a413008e04381c80e006a03080a4040019), (407,0xdebea681e00e407003601700a904382000ca03a), (408,0x6f5f5359e8cf306a01ce0e407003601a00cc06482e01600a9047021c100061028008003200c), (409,0x1bd7d4d03c01ce0e407003601980b8054821c10003a), (410,0xdebea681e00e707203801b00b8054821c10003a), (411,0x1bd7d4d66e81c009804001e40c205001d00a4040005), (412,0x37afa9acdd09201c00c004001400740290100064018008), (413,0x1bd7d4d09201c00a9052818409e04d014808003e005), (414,0x37afa9acdd09203500e8070035c18c0c105c02c01520a6047021c1000610278134074020), (415,0x1bd7d856a681e00e006c02e01600a904382000e006a033818409a03a), (416,0x1bd7d4d66e81c009804001e40ce06101d00a4040005), (417,0x6c2b3cc16007003601920b0047822010e0800308130074020), (418,0xdebec2b5340f907403981c80e006c032411c088043818409c03a), (419,0x6f5f5340f007203801b00b8054821c10003a), (420,0x6f5f615a9a078039c1c00d905c02a410e08003801940c203a), (421,0x1bd7d4d03c01ce0e407003301700a904382000ca03a), (422,0x1bd7db283c81e00e006a033810007003281840b0024010007c032005), (423,0xdebed973cc0f007383801b20cd06482a411e08704001c00ca0610260090040019), (424,0xdb2ea682300f9078039c1c00d906482a41300870380184074029), (425,0xdebea681e00e707203801700a904382000ca03a), (426,0x6f5f5340f007383901c00b8054821c10003a), (427,0x1f00f007303900f0070), (428,0x37afa9a07803901c00b8054821c10003a), (429,0x1b0b12e09203f00f907803a01ce0e006b8354170070), (430,0x37afa9b15009201e00e807383801b00d506482e014c08f04382000e006503080a4040019), (431,0x6f5f53624807c83c01d00e707003601aa0cc06482e014c08e044021c1000700328184052019), (432,0xdebea6c1f20f007383801b00b8054821c1000700328184074019), (433,0x6f5f5360f007383801b00b8054821c1000700328184074019), (434,0x1bd7d7a6a6f4299e7cc683c01c00d8064823c1100870400184040008), (435,0x1bd7d0a679f31a2480d403a01c00b8054821c10007f030813c09a020), (436,0x1bd7d4d83e41e00e707003601aa0cc05c02a410e08003801940c203a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 389 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x235917888242a1fd0efc72e33a1858aac53628c13f89944c224d12187983c61e10ed07643b01d70ea87503641b10d4064030e1860a6842c1fc0f607a83881920c205c02cc15c0ad053829414009e04b024c11e08d04481c80d606002f01740b405702b012405e02b else (if page<2 then 0x5912be55d2ae6536a8b9456a284eea761366923465a178ff67fa3f39f14f127823c09dfceee7663ae9d64e7c7353951c90e4471e3891c14e086ea36f9b00d7c6ae3531a14cf667733a1920c145f12f597a0bca5db2de96c4b5058e2c69630a2c4e126793389884a6 else 0x8b945c62e116c8b4c5722b51578aac552141090832c18e0a304f824411a08902c809bf0df7efbb7dcbeddf4af997b7bd35e80f3e791bbfddeaed075e3aedce0e6c725b861ba0dbf6df35fdaf6d706a23311984cbb6533291932c8d63db0857c0bb55d12e85688b23)) else (if page<5 then (if page<4 then 0xa3ad1c28d7454a265126875438a1b50c285f42ea16508283f41ea0b504e81b40c9f44f6e7b33d59e84f3e7733b59cfcd4e66532e98a4c2e5c72d696acb465a12ce966cb2a55327c92cc94648f24590fc85a3e51f08f6c75e3911c78e046ee3731af8cc465232118e else 0xc24610708180cc045f9ef7b7afbd75e92f437a0bc7de02ee9771bb85d8ee8172bb945c92e3971bb7fdb72db36bab3d598acc165eb2a594ec6b628b12588ac4161fb0e586ec1d5beacd5646b0d580abe556aa85539a8d544aa1b4f3a76535a9a54baa5cd2a694f485) else (if page<6 then 0xef9f7a7baddc1ede75d7ad9cdae4aeddb6ddb13d896c3f619b0bd856c2760db05d826c0f5dfadfd6f6b77535a95d47ea2b4fda7bd3d69e74efa76d3469874aba53d24e8574119dbcdde6bf3539a0cc4e5a72bf955ca464d71c98e3c6fe287135889c3d61670af84a else 0x1e03f00f803bffdfe))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6937 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6937 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6937 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6937 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6937 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6937 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6937 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6937) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg373 : ∀ k : Fin 2, 6994 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 7057 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (373+k.val)-6994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 375) : 6994 ≤ seedRef (i) ∧ seedRef (i) < 7057 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6994) := by
  have h := origin2Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6994 ≤ i) (hi : i < 7057) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-6994) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6994+(i-6994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-6994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg375 : ∀ k : Fin 1, 7307 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 7361 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (375+k.val)-7307) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 376) : 7307 ≤ seedRef (i) ∧ seedRef (i) < 7361 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7307) := by
  have h := origin8Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7307 ≤ i) (hi : i < 7361) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-7307) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 7307+(i-7307)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-7307) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg376 : ∀ k : Fin 1, 7361 ≤ seedRef (376+k.val) ∧ seedRef (376+k.val) < 7408 ∧ seedMask (376+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (376+k.val)-7361) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 376 ≤ i) (hi : i < 377) : 7361 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-7361) := by
  have h := origin9Pg376 ⟨i-376,by omega⟩
  rw [show 376+(i-376)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7361 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-7361) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7361+(i-7361)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-7361) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg377 : ∀ k : Fin 2, 7515 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 7578 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (377+k.val)-7515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 379) : 7515 ≤ seedRef (i) ∧ seedRef (i) < 7578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7515) := by
  have h := origin12Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7515 ≤ i) (hi : i < 7578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-7515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7515+(i-7515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-7515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg379 : ∀ k : Fin 2, 7578 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 7631 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (379+k.val)-7578) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 381) : 7578 ≤ seedRef (i) ∧ seedRef (i) < 7631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-7578) := by
  have h := origin13Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7578 ≤ i) (hi : i < 7631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (i-7578) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 7578+(i-7578)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt13 (i-7578) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg381 : ∀ k : Fin 8, 7631 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 7684 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (381+k.val)-7631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 389) : 7631 ≤ seedRef (i) ∧ seedRef (i) < 7684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-7631) := by
  have h := origin14Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7631 ≤ i) (hi : i < 7684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (i-7631) := by
  simpa only [show 7631+(i-7631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt14 (i-7631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7684, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs376 : i < 376
  · by_cases hs373 : i < 373
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs375 : i < 375
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs379 : i < 379
    · by_cases hs377 : i < 377
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs381 : i < 381
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15]
  by_cases h : i<7684
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7684 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7684) hj
    change Sat f (wantedMask (i-7684))
    rw [q]
    exact outGood f good _ hj
