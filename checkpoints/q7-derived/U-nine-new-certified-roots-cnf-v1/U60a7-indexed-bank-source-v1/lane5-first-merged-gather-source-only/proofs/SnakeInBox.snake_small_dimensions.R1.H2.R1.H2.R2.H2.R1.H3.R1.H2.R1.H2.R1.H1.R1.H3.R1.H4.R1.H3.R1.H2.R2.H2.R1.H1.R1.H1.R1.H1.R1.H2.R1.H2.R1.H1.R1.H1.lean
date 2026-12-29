import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x6a6800c004, 0x65023805c014004, 0x1a00ce0580280124076004, 0x5c02980f006601c40d006502b013408e005, 0x29006802b8134092005, 0x2900680308154092005, 0x2900790388154092005, 0xdeb821808c02600b0038010007, 0x13c01e007, 0x11c04e007, 0xea0330190076007, 0xa703380dc05e02b814009e007, 0x1bd7d630330190030016808001c008, 0x37ae0f006701c40ce04f026812401c008, 0x8c02600b003800c8058028008, 0x4a015006801b80a4048008, 0x33760a803400e004c008, 0x1a9acdd85200d00580268124076008, 0x19bb0a401a00c20580278124076008, 0x6181c40c205802b8124076008, 0x5200d00570280124088008, 0x5200e206802c0124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d006502b8134092008, 0x6a6b48214803901a80d006102c0134092008, 0x5200d006702a813c092008, 0x690418607102b8154092008, 0xc30248048014009, 0x6a68130009, 0x361400b, 0xcf484b015806c01800a804800c, 0x11a00d, 0xa703380dc050027812808c00e, 0x11e00f, 0x3614013, 0x9a02d00e803c01c00d4064014, 0x5500e805c02c01540a4014, 0x2a80d4032015, 0x12a015, 0x4d807c03801b80c804c016, 0x3b815c0a6017, 0x2f81640ae017, 0x12e017, 0x7241ae0d505d02e01400990490228110018, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0x1f80f807083541860b804e8264110018, 0x19807083601aa0b804e8264110018, 0xcc7030c130018, 0x6a68130018, 0x7c83541860b50548280132018, 0x492018, 0x3c80e406a019, 0x5e00f2076034015406a019, 0x5001820710308104076019, 0x2800790388104076019, 0x1400400104076019, 0x5200d006702b8140092019, 0x2c8154092019, 0x308164092019, 0x3c8164092019, 0x3c81840b2019, 0x50010004101f00f0070020, 0x50018008002080f8078020, 0x408104072021, 0x184082021, 0xa2021, 0x4b00e204d01e00b4054024, 0x1a80b4052025, 0x3280b4052025, 0x19408a025, 0x14a025, 0x19e905701b8076026, 0x3380dc052027, 0x19c08e027, 0x14e027, 0x648224076028, 0x6a01f20f10548290132028, 0x66ec150028, 0x4b2028, 0x3c8104072029, 0x1a150fc03f41f20e106b8104072029, 0x353598d0808384076029, 0x7602b, 0x4ba02c, 0x7302e00f0068030c15a08003881a009202d, 0x7302e00f0068030c15a08003881a00a002d, 0x114834017a0ad050023811002d, 0x6b81dc0be057829811c02e, 0x2a1097013c07602f, 0xb803c0100071034019409a030, 0x82031, 0x76033, 0x30c168034, 0x6854168034, 0x4ca034, 0x3c8104072035, 0x12e0104072035, 0x3c81d40aa035, 0x6a6b37612805401e40ce035, 0x1a9ad09e6ec16c036, 0x685416c036, 0x12e0104072037, 0x2800c00400104076038, 0x50018008002080f8078038, 0x19bb12e02a0082039, 0x25c03c81800b2039, 0x9240b2039, 0x172039, 0x7a03b, 0x7e03b, 0x198d0e004001820b8056828008003b, 0x2800c103c818408203b, 0xcdd85200d0058027812408e03b, 0x64021809003b, 0x19bb079033809c03b, 0x19e905701c409e03b, 0xfc04001f20f407083540c003b, 0x1a4106001c40c203b, 0x67a454012c05601c40ca03b, 0x33760f806082e40ca03b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0x1b93cf4028810c03b, 0x66e810c03b, 0xcc6827813803b, 0xcc6838414203b, 0x331a0c105f82f415e03b, 0x663826c0f9061830417203b, 0x1b93080838418203b, 0x1b9308083e418203b, 0x7c832418603b, 0x6e4818603b, 0x1b9308083e41c203b, 0x1b93d2084041e203b, 0xcc683f81f803b, 0xdc983f81f803b, 0x36ce03b, 0x6f5b72603b, 0xa844b8140040016408203e, 0x2000e1068030c1820b804c8180090040, 0x2000e106c03401820b804e82540c0040, 0x4900fd06082f40c0040, 0x26412e09200c0040, 0xd4d030010c040, 0xe004001820b505682a4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x7002000c105f02f0140040, 0x6904180040, 0x26412e09201c0040, 0x4081c40c2041, 0x1b9307c02040e2041, 0x960182041, 0x974182041, 0x328154092045, 0x668134096045, 0x1b40ca045, 0x33815c092047, 0x1bc0ce047, 0x353410007083781a00c606202640c0048, 0xcdd85202000d0061828013206803001600a0049, 0x1c40a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81640ae049, 0x3c81840b2049, 0x192049, 0x4001fe0e106e033c19a0c3050018009c04c, 0xf083f41c20cf066830c09c04c, 0x45a0e1067830c09c04c, 0x4001c20dc06c03341940c405002300c004c, 0x2000f007083601aa0d006182800c004c, 0x6b181fa0f907603841b00ca06202800c004c, 0x9201e20cd06503101600a004702200e204c, 0x7301aa0d0061827411804c, 0x1cc070830c13a04c, 0xcdd83c819804c, 0xb803c019e071034019c09e04d, 0x67833409e04d, 0x3881b40ca04d, 0x4001c20d8061827c0c004e, 0xe703781a00cf065031811c04e, 0x6c035c1a00cf06182fc13e04e, 0x7381ae0d0067830c13e04e, 0x3881bc0ce04f, 0xa8419e04f, 0x5c01e008003881b00d0050, 0x5201f20e106c830c0d0050, 0x1a4112c85c010007203881b80d4050, 0xe106c830c0ac054, 0x6c281a8054, 0x3c81840b2055, 0x35340c806182600b2055, 0x6c281ac056, 0x3c81840b2057, 0x510218100058, 0x1b2059, 0x1ba05d, 0x1be05f, 0x6d981d40e607203800d4060, 0x3f41c20d5064830c110060, 0x8003841b80d8064830c110060, 0x11684001fe0e106c03401740a004e0248114060, 0x2000e106c03541a00c30500274128060, 0x8003841aa0d00618274132060, 0x38210007083601aa0d00618280138060, 0x10007f03841b00d7066830c13a060, 0x45a10007e83841b00d7068030c140060, 0x22807c83841b80d8068030c140060, 0xff07c83841ae0d20680318140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x10007a03841b80d806a8340186060, 0x1d708003f41c20d806b8340186060, 0x1f908003f41c20d806b8340186060, 0x1cd08003f81c20d806b8340186060, 0x1cf08003e41c20de06b8340186060, 0x1b9307c02040e2061, 0x1a4103901a80cc064, 0x36cda4105d01a80cc064, 0x1b93d20830c0e2069, 0x18606b, 0x1da06d, 0xa801e2071, 0x1ea075, 0x1ee077, 0x202081, 0x22107a03601aa0a204a0248114086, 0x186087, 0x8a41a00b00500238118088, 0x248070835c1860b8050027c132088, 0x3900d80680324186088, 0x11a089, 0x2a4132089, 0x324132089, 0x324152089, 0x18608b, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x2bc13e08f, 0x33c15e08f, 0x186093, 0x19405a0270130095, 0x6a8274132095, 0x6a82d4132095, 0x6a82d413a095, 0x5e82e416a095, 0x7581ec0d806b834818c096, 0x6b827c132097, 0x492098, 0x24807f03e41c20dd06182a413a099, 0x3a80e106a830c13a099, 0x3ac0e106b830c13e099, 0x6082e4152099, 0x6082e416a099, 0x3ac0f906b830c16e099, 0x7c83641aa099, 0x7e830417a09d, 0x7083741aa09d, 0x6082fc15e09f, 0x7f82fc15e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x7e83e41c20de06a83401860a0, 0x30c1820a1, 0x1860a3, 0x4b20a8, 0x9601620a9, 0x4ba0ac, 0x1620af, 0x7f83c41de0af, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x6082e416e0b5, 0x7a82f41720b5, 0x7e83d41aa0b5, 0x1860bb, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x7083641aa0c9, 0x7083741aa0cd, 0x70837c1ae0cf, 0x7c83641ae0d5, 0x7e83e41ea0d5, 0x5420f0, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae171, 0x37ae179, 0x450195, 0x45a199, 0x462199, 0x4581a9, 0x4521af, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4601c9, 0x4421cd, 0x4521cd, 0x4521cf, 0x4421d5, 0x4601d5, 0x43a1d7, 0x4441d7, 0x4401e1, 0x4461e1, 0x4501e1, 0x4581f5, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3615ac7, 0x8841f20d806a830c16a099, 0x7501fa0f906c035418609d, 0x1e80d806a830c1700a004c8250110018, 0x22808003fc1f20d806b830c170040, 0x18603a, 0x7c83601ae0d0061827c132060, 0x7c83541860800388180082039]
def ts : List Step := [⟨0x25d07c830c1000710300124082039,59,0x120027004f008804f002900b300ac034c06d007f01b602240af80d5018a006c0610160010e046c08f006e00a801f8097013701c0055c0ab007d00f4007000f00230100032c04580e10242048008f81230190031c074010e006200e4099008c010c05780aa015802b2049402a8111⟩, ⟨0x3e01c20c30400124082039,35,0xbc08c007f02b803a807c80ed00bc013c06100c500c2014405300a800f801f804001230190031c074010e006800c401c8132011802180af015402b00564092806d⟩, ⟨0x30c1000710300124082039,47,0x22406c80d502080314032801b00ce03080b08160010e058808d811e02aa049003f015702ac01f403d001c003c008c04000cb011603840908120023e048c06400c701d00438018803902640230043015e02a805600ac8125⟩, ⟨0x1f20f006182000e206f0300154092030,44,0x160016c04480de01aa028406280160036046808d811c023c056403d813300f4007000f0023024a0200065808b01c20484090011f0246032006380e2017c0290070015702ac01f408700e8026e0230043015e⟩, ⟨0x2000f006c035418609903881bc0da060,24,0x178037c05c00b700fe02bc068011902ae055803e810e01d0021803d00800196022c07081210240047c091815e⟩, ⟨0x1860800388180092041,43,0x1f00b200a60184059405f00e30180023404d809c010601a00b18031019000e4063815402b00564092807b00de04c809b808c01c0055c0ab007d021c03a004300a400b8032c045815e01c20484090011f⟩, ⟨0x2000f9078032018607103281800aa038,56,0x500024000800000060348059806600fe04100af80c4002a02740ac015900de01740988134026e005806d80d90112035408d811e0100048c05f81330118032c04580e10242048008f80a401c0031400d815702ac01f40870086003801cc074001e0046049403d015e⟩, ⟨0x8003e418607103381800aa049,38,0x5c80dc01ea04a0024807400960068050811b0238048803f007a0196022c07081210240047c00b00e0014804cc04600c50036055c0ab007d021c03a0043015e003800780118125⟩, ⟨0x3c01900c303881800aa041,68,0x4403a400600d401e203fc02a811002a603b4027805000a40104036016700f004ac03f012e00b8036804480d200fe057c0620015013a03780b4007b02b0056407300bf0266023005200e001aa031400d815702ac01f4087001c003c008c092811b0134059803980e8010c047803d00800246032c045815e01c20484090011f⟩, ⟨0x1900c303881800aa041,64,0x9e01380230048008801540a900e3006805a4059807f02be031001d8015013a03780b4013c01a6036c04480d5018a006c08d811e02b0056403d806e00a801f8097007a0038007801181250100048c07300bf01340598099808c0196022c07081210240047c052007301c0055c0ab007d021c03a0043015e⟩, ⟨0x8003e41b00d706a8340186060,16,0xec04a806d008901aa046c08f00800196022c07081210240047c091815e⟩, ⟨0x4001b00d506181a00ca06002b812408a030,34,0xf80f3004002b809380b4008e027c00c011a0238048802a007e00fa0438074012e02660230043001c003c008c09280800196022c07081210240047c091815e⟩, ⟨0x49010006c03541860b004701c40c004c,21,0xec015c02c409380af0168046808e012200fc03a003d00800196022c07081210240047c091815e⟩, ⟨0x14e06681b80a004f026811808a00e,3,0x8405b009e⟩, ⟨0x10007c835419c0c3038819c0c0049,64,0xb2044c084813d009802280a780070218035c02d002a0194038c005800d025e04d404000170140007000f002301780020000000402da03d00890075006802e003f80d0006200e8062816b02a805600ac812500f4048c05f813301180290070015702ac01f408700e8010c032c045815e01c20484090011f⟩, ⟨0x5c019e071034019c09e04d,3,0x38c05e80b5⟩, ⟨0xc806181c40c0041,53,0x17002de05b407a011200ea02e003f80d0006200d001d00df02d80050062816b018405a805f809a01cc0598065811f0240048409180e1023205500ac0159011604cc09b808c01c0055c0ab007d021c021803d001c003c008c09280a400e60578074005c⟩, ⟨0x64030c0e2041,35,0xcc061005e014a00c403e006200d4031c01f803700e202700868099008401dc0b8815402b00564092806e00de01f8099008c02ae055803e810e010c01cc0af00e8⟩, ⟨0x12e03e41b00d706a830c080018,31,0x4ec0a50030020001fc0750098022a00cc076810f02a2048c08680820262023004b815702ac01f408700e8010c057801a003102a805600ac8125⟩, ⟨0x30c15006801b80d405a008,9,0x45001e013c03f00e8025a0230043015e⟩, ⟨0x7c835c1aa0c30340100030008,40,0xfe03e007e802d005c03b40ba00660208017c09d014b02b4050409f013f00e0044402a81730246043404200820262023004b815702ac01f408700e8010c0578082803102a805600ac8125⟩, ⟨0x30c0e206102b8124076008,2,0x538013⟩, ⟨0x7041f20d706a834018604e,18,0xad808900fe047405d814b0290052409f0140027e048c094807400fc05780740122⟩, ⟨0x1f20d5064030c0e2061,50,0xae8147011402c808300f200fe02e804a809402ee01d005a0012003200f00ba812901040210091012301c205500ac015900f601f809881330118038003d010d012e05c80ab815600fa043804300c502ec007000f002300e603a00af0125⟩, ⟨0xf806181c40c2049,8,0x18e02a406e807c01d00438043015e⟩, ⟨0x64030c0e2061,29,0xa013a00080000015000a0294061017802f204840ac015902660230070015702ac01f40870086003800780118125014801cc0af00e8⟩, ⟨0xf9064030c0e2055,52,0x68024001d8094002a050404e80d301bc02240b400d5017e020808d811e024605500ac015900f604c4099808c01c001e8052010d0106032c0bd008b01c20484090011f012e05c8062801b02ae055803e810e010c0070039815e01d000780118125⟩, ⟨0x64030c0e2055,28,0x1402740010000002a0018053007c02f604840ac015902660230070015702ac01f40870086003800780118125014801cc0af00e8⟩, ⟨0xf8064030c0e2058,56,0x140037c060807901ac025005600900112050405580ad024e01d005a00fe00e4004400b80a30244048c08c815802b201f8099808c01c001e800e001e00460290039810d0106032c0bd008b01c20484090011f012e05c80ab815600fa0438074008602bc03080be0125⟩, ⟨0x7c0320186071,41,0x14e01ae0530085010100fe03400628031015000f4064017d00f8048c0aa015802b201e8039810d0106032c0bd008b01c20484090011f012e05c80ab815600fa0438074008602bc03080be0125⟩, ⟨0x64030c138071,42,0x408075012a025005c00d100fe048c03d010d010603080be00820262025c0b9015402b0056409280bf02fc04cc04600cb02f4022c07081210240047c052007301c0055c0ab007d021c03a0043015e⟩, ⟨0x320186071,37,0x8f019e05fc05f808202fc03080be0083019605e8086809702e40290039811f02400484070815402b00564092808b026204cc04600e002ae055803e810e01d0021803d015e⟩, ⟨0x2000d506182740e2060,37,0x24006a039002f80d801f4009c0190107019e03400ac0159024a01b802e81300118055803e810e01d001e803e0085010c020009181260196022c0af00e10242048008f8180⟩, ⟨0x1c0080030c15e09c04c02540e2060,49,0x580222015407781390122019007b805f022a037c07d8079012c02540840097007000c807f011902b00564092807e025a04c8046015702ac01f408700e800f401f00428180010c0200065808b01c20484090011f01e801fc0af0123⟩, ⟨0x2000d506182640e2060,24,0x114042c06600a201dc046808d815802b20494043007a01540600065808b01c20484090011f00fe06040af0123⟩, ⟨0x10006a830c0e2060,52,0x22e0450073814d01ae054008580ce0114024004b00950210025c01c0182006403f80c180750170034403f818101e003d808c815802b20494099008c02ae055803e810e01d001e803e0085010c020009181260196022c0af00e10242048008f8180⟩, ⟨0x6a830c0e2060,46,0xa300570288044402a80eb00d6010c0268069008002480638053010602200730184024c032c08f81200242048c070815802b20494037006f011604c809b808c01c0055c0ab007d021c03a003d007c010a0600043015e⟩, ⟨0x354186071,42,0x2f806401be040c0810079005803ac07700c50062031801f00c8018e043406e8077030a03c007b00e1023205500ac0159024a022c03f012d0118055c0ab007d021c03a003d007c010a0600043015e⟩, ⟨0x30c0e2061,13,0xc701860374074010e00f802140c0008602bc03080c30125⟩, ⟨0x618264102071,36,0xbe019006f8103020401e4047011902b00564092807e025a023003d00aa00f8032c0c3808b01c20484090011f01cc025c04d00850300055c0ab007d021c03a0043015e⟩, ⟨0x6182d00e2019,21,0x2400c6009801a805f00dc0174098008c02ac01f408700e800f802140c0008602bc03080c30125⟩, ⟨0x1b00c304401c40b0035,51,0x31407e00290056009400700e500c6009801a803602360478096013602700230070015702ac01f403e0085010c03080c30032003a06200ac0159024a032406680cb011603840908120023e061c07300c701d004380a5814301d6060003d015e⟩, ⟨0xd806182200e2058,51,0x12803300df0020013c08b007900da024c0380111012201800c50142028a03ac08c807e01c001e804000cb030e022c07081210240047c09180e6012e0268042818002ae055803e808602bc03f800e81890064062006380e8021c05600ac8125⟩]
def os : List (Nat × Nat) := [(353,0x25d07c830c1000710300124082039), (354,0x3e01c20c30400124082039), (355,0x30c1000710300124082039), (356,0x1f20f006182000e206f0300154092030), (357,0x2000f006c035418609903881bc0da060), (358,0x1860800388180092041), (359,0x2000f9078032018607103281800aa038), (360,0x8003e418607103381800aa049), (361,0x3c01900c303881800aa041), (362,0x1900c303881800aa041), (363,0x8003e41b00d706a8340186060), (364,0x4001b00d506181a00ca06002b812408a030), (365,0x49010006c03541860b004701c40c004c), (366,0x14e06681b80a004f026811808a00e), (367,0x10007c835419c0c3038819c0c0049), (368,0x5c019e071034019c09e04d), (369,0xc806181c40c0041), (370,0x64030c0e2041), (371,0x12e03e41b00d706a830c080018), (372,0x30c15006801b80d405a008), (373,0x7c835c1aa0c30340100030008), (374,0x30c0e206102b8124076008), (375,0x7041f20d706a834018604e), (376,0x1f20d5064030c0e2061), (377,0xf806181c40c2049), (378,0x64030c0e2061), (379,0xf9064030c0e2055), (380,0x64030c0e2055), (381,0xf8064030c0e2058), (382,0x7c0320186071), (383,0x64030c138071), (384,0x320186071), (385,0x2000d506182740e2060), (386,0x1c0080030c15e09c04c02540e2060), (387,0x2000d506182640e2060), (388,0x10006a830c0e2060), (389,0x6a830c0e2060), (390,0x354186071), (391,0x30c0e2061), (392,0x618264102071), (393,0x6182d00e2019), (394,0x1b00c304401c40b0035), (395,0xd806182200e2058)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 353 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3c69ac8d4069e34e1a68d10687342995cca85ec2f11780bba5c62e29704b745af29614a0a4e4f2275930c9664a723f91b48584031db0e506da34419a8cb465432818e0c6c6323131860c286122ec16f8a8c53a29a12f094849222b10e07043801b60da00a402e011 else (if page<2 then 0x6d6b69db4cd9e6ce366db18d856bf35f1aead726b6b5b1aced646b0357d9dace166e3365930c9163d31bd8dac4761fb0e186cc2a613b095760b9d5c62d99690afa5732b3d524a414e726c535c9594a9a4fd1de8d146622bd14689244721d50e88543f81f7cfae7a5 else 0x86bc33217b0a6843c2160f5051813c06602f0107f4bf45f74fa87d3be8df26f927c63df9eacf547a9bd41e9ef477a1bcc9e44f147833bd1de0ed576a3ad5d2ee817403999cc4e61728b8b5c3ee1e70ab81dbe0dda6ecb745ba0dcb6e33701b7cdbc6dd36ddb6adb1)) else (if page<4 then 0xb51da7ece1663b2158eac67630b15582abe35e7adf56cab61594abbd5ceae5569aabd4faa3f4ffa2450f67ff3fa9f04c666172eb93c49d2489221910487e43d21d906482a3fd1fd8fe47963c11db8eb47463a11cf8d8c66e3231838b2c5562a514289f44de2510d8 else (if page<5 then 0xdc46e1f6c7b52da0ed03667b29d8a6b6f59fac9d5e6aa7521a89d3e69d74d1a55d17674f3959afcd0660326192ec96e4b325792ac94e48f245920c8d64671b988fc4462030ff87ec33e17707d7ffbfc5e3eea9740b9adccee4d725b8a5c3add56d5b685b16d576a5 else 0x1ec3f60fb03d4fe2cec5f11b867c31e1770b3857c26e08702f815bf6debef5b7abbbfddeeef3771baedd46e9b73db9adccee33717b8a))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg346 : ∀ k : Fin 1, 7234 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 7282 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (346+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg347 : ∀ k : Fin 1, 7548 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 7595 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (347+k.val)-7548) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 7548 ≤ seedRef (i) ∧ seedRef (i) < 7595 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-7548) := by
  have h := origin8Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7548 ≤ i) (hi : i < 7595) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-7548) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 7548+(i-7548)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-7548) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg348 : ∀ k : Fin 1, 7710 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 7754 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (348+k.val)-7710) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 349) : 7710 ≤ seedRef (i) ∧ seedRef (i) < 7754 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-7710) := by
  have h := origin12Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7710 ≤ i) (hi : i < 7754) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-7710) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7710+(i-7710)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-7710) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg349 : ∀ k : Fin 4, 7837 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 7876 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (349+k.val)-7837) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 353) : 7837 ≤ seedRef (i) ∧ seedRef (i) < 7876 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7837) := by
  have h := origin15Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7837 ≤ i) (hi : i < 7876) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7837) := by
  simpa only [show 7837+(i-7837)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7837) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7876, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs347 : i < 347
  · by_cases hs346 : i < 346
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
  · by_cases hs348 : i < 348
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs349 : i < 349
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16]
  by_cases h : i<7876
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7876 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7876) hj
    change Sat f (wantedMask (i-7876))
    rw [q]
    exact outGood f good _ hj
