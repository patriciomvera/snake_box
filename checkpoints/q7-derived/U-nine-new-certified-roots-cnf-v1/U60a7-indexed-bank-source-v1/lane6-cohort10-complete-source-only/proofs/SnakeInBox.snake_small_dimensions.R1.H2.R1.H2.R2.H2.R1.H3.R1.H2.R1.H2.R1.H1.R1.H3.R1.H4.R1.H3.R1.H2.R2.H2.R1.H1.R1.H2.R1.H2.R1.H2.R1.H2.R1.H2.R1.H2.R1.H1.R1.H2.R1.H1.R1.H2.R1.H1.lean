import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x2a806402a006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x6f5c08c02600b0038010007, 0x13c01e007, 0x2b806402e007, 0x37ae08103f807c032007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x10e007, 0xcc60248114007, 0x6f5c0a00300100038018008, 0x6f5c10c0500208038018008, 0x92009, 0x6f5c0b803c010007402800c, 0xa603300d8050026812808800c, 0x5680b405600d, 0x4b80dc03e01780a804c00e, 0x4b815c06e01780a804c00e, 0xa200f, 0x11e00f, 0x5500e805c02c0154088014, 0x8602b806402e015, 0x2a80d4032015, 0x12a015, 0x5580ec05e02c015c08c016, 0x2b807c032017, 0x26010c018, 0x384142018, 0x46013005802a80e0040019, 0x218042019, 0x6f5c13006702a8124070019, 0x21803c01c, 0x30817409a01d, 0x46013008602b8124070020, 0x46013008602c0154070020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0xb0038010006102e01600a0020, 0xb003800fa06102f01600a0020, 0xb0038010006102f01600a0020, 0x2180c2021, 0x142021, 0x5680b4056025, 0x1a40ca025, 0x1a40ce027, 0x19e8054028810c028, 0x4b2028, 0x5200ca0580278124088029, 0xd2081a4092029, 0x4ba02c, 0xa804c8258124014409202e, 0x67a415c02e, 0x6202f, 0x6f5c13008602c0140070030, 0x82031, 0x6854168034, 0x4ca034, 0x2300980430160082035, 0x40810407a039, 0x172039, 0x2040fe03f, 0x97023009804301800b0040, 0x30008103c01c00c0040, 0x36ce22d114088438010007e03e41e40d00678304152040, 0x6904180040, 0x1b6704081c80e2041, 0x4081f40f2041, 0xd7a8380102041, 0x290058028012408c044, 0x29005702a813c092044, 0x29006702c0140092044, 0x29006802c0140092044, 0x2900710340160092044, 0x34812408e045, 0x2a8134092045, 0x348144092045, 0x1a40ca045, 0x18a045, 0x29006802c0140092046, 0x2b813c092047, 0x33813c092047, 0x348144092047, 0x67817c09e047, 0x1a40ce047, 0x18e047, 0x6904190048, 0x14409a049, 0x29006702c015409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x4c825812402b80a2049, 0x29007103381600ae049, 0x3881a40ce049, 0xd2081e40d2049, 0x192049, 0x52809c04b, 0xa804c825812402b809c04c, 0x3e210007603841b80cd04f82300c004c, 0x1a9d0e603c41b80d006202b411804c, 0x7301e20dc066831015a04c, 0xd4e87301ca0e106a834015a04c, 0x6a7419804c, 0x67833409e04d, 0x3081740aa04d, 0x6e833419604d, 0xe703b81ce0d0067832810e04e, 0x7381dc0de068033c11604e, 0xe703b81a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0xe703fc1e20e1067831811c04e, 0xe703b81c20d9067831814204e, 0x7381dc0de067832818c04e, 0x6a7419c04e, 0x30817c0ae04f, 0x97019e04f, 0x1ac90f004001fa0e106781800ac054, 0x6b241a8054, 0x6b241ac056, 0x1ae057, 0x510218100058, 0xd7ae904190059, 0x2040fa05d, 0x1ba05d, 0x2040fe05f, 0x1be05f, 0x1fe0f907883a01c20d805c02800e0060, 0xd20838010c060, 0x1af5d1f87802000f90678334132060, 0x36ce1e008003c81c20d806a834013e060, 0xdb387c42000f907903a01c20d806802e0140060, 0xf003f41f20e106c0334140060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xd208380190060, 0x7802000e106f03701b0060, 0xd208300102061, 0xd7a83e0102061, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x9741c2061, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0x1af507f03e41ea064, 0xce065, 0x1b40d2065, 0x1d40d2065, 0x1ca065, 0x6bd41cc066, 0x1bc0d2067, 0x1dc0d2067, 0x1ce067, 0xd2083200e2069, 0x1d2069, 0x1b670f804001d00e5068033c0e4070, 0xf907903c41d80ea07403401780ad0550290118070, 0x1e108003fc1f20f10770340144070, 0x35eba41d1f87c02000f9078834015a070, 0x23007903c41dc0ea0740384160070, 0x6d9c162070, 0x2000f907a03c41d80e806c0340170070, 0x36ce10007e83d01d80e806e0340178070, 0x7f83e41e20e706f034017c070, 0xff07c83d01e20e806f83601a0070, 0x2000f907b03d01e20ee07403601a0070, 0x1e107f83e41e80f107403601a0070, 0x7c01fe0f9078839c1a0070, 0x7c02000f107703a01a0070, 0xd63e9041e0070, 0x542070, 0xd7a83e0102071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x2040fa075, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x6bd41fe07c, 0x6bd41fc07e, 0x11683401600a20500248110086, 0x21d0510248114086, 0x22d07b03781b00d70690288114086, 0x32c0b604f026012e086, 0x110828813a086, 0x10e828813e086, 0x34c0b605702a014e086, 0x38c0e606b032018e086, 0x7181f20e6070836418e086, 0x116087, 0xf883401600ad04f026411c087, 0x33c11e087, 0x126087, 0x1108278138087, 0x1140304142087, 0x11e089, 0x22d070828412408a, 0x19608b, 0x8c41b80bc050027412808c, 0x11e08d, 0x14208d, 0x33415a08d, 0xe703b81bc0d0067832818c08e, 0x14208f, 0x33c15e08f, 0x12a093, 0x12e093, 0x7501ca0e106c035419a093, 0x1a6093, 0xea03f41ca0dc06a8348188094, 0x1f80ca03f41f20e807082e0138095, 0x8b41ec0f206f035c18c096, 0x5c82dc14e097, 0x492098, 0x6bd4142099, 0x7c82e416e099, 0x7083641aa099, 0x7c83841b2099, 0x663413c09c, 0x38414209d, 0x7e82f415a09d, 0x7e83841ba09d, 0x38414209f, 0x70837c19e09f, 0x12e87802000e106e03601a00a0, 0x6082fc1720a1, 0x6082fc17a0a1, 0x3841820a1, 0x34820a3, 0x3d41ca0a5, 0x22110e83f01e20e8073835c18c0a6, 0x8741ec0ee074039c18c0a6, 0x6a815c0ab, 0x4ba0ac, 0x8881fa0e8072831016a0ad, 0x7e830417a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x7f830417e0af, 0x7883bc19e0af, 0x4001f20f607a03c41dc0ec07403601a00b0, 0x1820b1, 0x3e80fc07a83901a80b4, 0x7e02000f907b03a01b00b5, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0xd7a87e02000f907403841aa0b8, 0xd7a87e02000f907403601ae0b8, 0x7e02000f907a03a01ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x11403f41f20f107603701aa0bc, 0x8842000fd07a03b01b80bc, 0x8742000ff07b03b81bc0be, 0x1c407203501900c5, 0x7581ec0de06c035c1a40c6, 0x7281980cb, 0x7501f20e507083541a40cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x3c41a20cf, 0x12c07802000fd070835c1aa0cf, 0x70837c1ae0cf, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7481a80d3, 0x7a83741aa0d3, 0x7481ac0d3, 0x7c83841b20d5, 0x7c83d41ca0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x7c83dc1ce0d7, 0x7f83e41ee0d7, 0xfc04001fa0f907b03a01ca0d8, 0x3f41ea0dd, 0x4041e20e1, 0x1ce0e5, 0x7f83c41de0e7, 0x7f83e41ee0e7, 0xd7a83e41e20e9, 0xdb36c2f4820ea, 0x1fe0eb, 0x35ea0eb, 0x1b6708083e41e40f1, 0x1fe0f3, 0x35ea0f3, 0xd85e9041fc0fc, 0x6bd41fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae12f, 0x37ae149, 0x42a14b, 0x37ae14d, 0x37ae155, 0x37ae157, 0x37ae161, 0x428181, 0x442195, 0x462197, 0x43a1a7, 0x4621a9, 0x4421ab, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4421cb, 0x4421cd, 0x43a1cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4501f9, 0xa804b8258, 0x34839e6, 0x34259e7, 0x34299e9, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3c41c20a3, 0x34820d406401c40d0006, 0x1fa0f107083041700ad, 0x10007f83e41e20e706c0340170070, 0x33d02480d403e41ca0b80508278138028, 0xd2087e02000f907b03a018007d03a01b00c202d, 0x69041fe0e804381c00ca049, 0x1a4107f83c41d00e1064021c0c8060]
def ts : List Step := [⟨0x1a4107f83c41d00e106402040e2064,39,0x42807b811000d6045803b000302b403e002a800c0234045c022807b00a602c80230061009a018802f8111023a02d40968153024405580aa01510246025004b005a00fc055c0aa8152⟩, ⟨0x6d9f53a22108c03941c20d5068033412608604081f40b004c,14,0x21004701be03c004800b801ac01a8084015702aa050009e80d7⟩, ⟨0x34821ce0e303e41dc0e607083781b20d0067821809c0460130064010007,10,0x30008003001ec03901170186054c0aa8152⟩, ⟨0x1a4107f83c41d00e10678334190086032014009c04c,63,0x1c806100d201fc020c0b180400046007c0428092006602dc018803500c6014c006000400f4058805e0070024c04ac0a8014e029a02e404f8011009601680968153012804400870144027c04ec0a18142028e052c0a300a2024405580aa0151024602d408e816100fa01f80ac809602ae05540a90111⟩, ⟨0xd2083fc1e20e8070833c19a0c804301900a004c,55,0x45c07f007b008000200118006003e001c0428004016e01e8018806300d4014c04980f000aa01e00b2012602a005380a68011009601680968153012804f40a20142028e052c0a300a2024405580aa0151024602d408e816100fa01f80ac809602ae05540a90111⟩, ⟨0x69041fe0f1074038419e0cd06402180c8050,44,0x170018c08400d700a601e8007000c00e0013c001806c02ca012c02d012d02a60250088010e028004f807080c0028602fc0a200a2024405580aa0151024602d408e816100fa01f804b015702aa05480888159⟩, ⟨0x34820ff07883a01c20cf06402180c8050,53,0x7b004c0374017011a0080022c056009201fa045408b0033016e00d4031805300f40030027800300d605980a58142028c051c087011001440498088811d016a04ac091015602a80544091809602c201f40ac804b00b401f80ab815502a404b40a98094⟩, ⟨0x34820ff07c83c41c20d5043019c09e049,37,0x3a0076010002280a801d40374079808a01e002480a60033015600d405680b1022c014c0b0809600aa0260088811d025a054c090811500fa01f8032015702aa05480ac805d⟩, ⟨0x29006502c013c092045,5,0x5300140144002805d⟩, ⟨0x1a4107f83e41e20e106a821809e049,52,0x17c036c06e813501b4022408c00ed010c051c0a18144014c01ec04900a402b802b8053805400b200cc0500049006801300b48120023e027004a816800ba04a8093011102b204740968153024405580aa01510246048408a807e00c8055c0aa8152⟩, ⟨0x34822a012c078039c1ca07f83e41e20ee070833c18c08603a016009c044,34,0x1e801b00cc006400f80dc00dc01e8042808c0114041c06980d200ea01cc049010e0260054c0a8014e029a042c092812702b001fc03e80eb0172055c0aa8152⟩, ⟨0xd2083fc19e0690330138092047,63,0x30407e00f5015402080158044005a0578024008402d603b803e812002be02e409500eb0264054c03f009a0132014404a8036029800cc01a80b10278051009f0136028605080a381390290052c0a300af021e027009280b700c60558093815802ae05540a900a1021602c0050006402a8054402c8056⟩, ⟨0x1a4111407303880fe07c83c41c80e006402b410c050,23,0x1a4035806d00f40414081008001e400a4047802d00fa03ac099015300fc02e807a012902ae05540a9008d⟩, ⟨0x348223111407383981c407f03e41e20ee072038019e0c806302b40a004e,17,0x8f005803240170082012201c8063016d011a04c80a9807e02ae05540a9010b⟩, ⟨0x6f5c46222d11087381fa0ee07383841a00cf06302b410e04e02200b4048008,18,0x6680e30190007008480d001cc000008380720002032c03780c6001a031c062013c⟩, ⟨0x1a410f004001fa0f9070833c19a0a0043018002a006,12,0xf4000808a801f011002140ab815502a405400a7014d⟩, ⟨0x34821ce0e503b819e0cc063021810207803801b00c00500270110018008,17,0x4302660040097001800ca01c4009810700d605480978153021602c00aa0151⟩, ⟨0x690419e06902b8138092047,71,0x3f4020007a004c0008017001f02e002140b880000002002c09580a1027805080a58099012401f40b7816e00ac04f409d0146013604a40b6010f0060025404e0058009c016409f01430290051c0a200a502a005380a6812502b002dc031812702ac03c001b014c006600d4058810b016002800aa01510022054c03f006402ae05540a900eb⟩, ⟨0x34820cf0348138092047,53,0x106022404340860117023201ec0b9016e025205b00a40146027404f409f8144027c05040a18142028e0294078014c006600d40588150029c05340928158021602dc031812702ac016402b009b012a043c04e005802ae05540a900b0014001900aa0151⟩, ⟨0x2580fc07d03c01d608003e41ec0f107703a01c80e106b833c18c070,11,0x44c07c811c020c03e8056008e021a045c049010b⟩, ⟨0xd2083f01c006903281780a0049,21,0x2d0056057c05a0128016a04c80a9815602a80544093815800fc055c0aa8152014202800468064⟩, ⟨0x1a4106781a4092047,62,0x47802c019200b804880c602da04a80ba808d02e8046403d805700a805cc087809b0138025402b005800b204c80a9807e0142052009d013d029205100a081430284051c0a58146014a03c00a60033006a02c40a8014e029a04940ac010b0160028003200b700c6049c0ab815502a405580aa0151⟩, ⟨0x6f5c4620e0068033c0c2021,4,0x18c0244016802e⟩, ⟨0x34820e0067821c0d2049,48,0x5402000478069019201ac0488003018c00340990146027a0510029004900bc05d803f012d02ee02340a400a501e005300198035016205400a7014d024a056005b8063024e055c0aa815202ac042c05800a000c805500a88153⟩, ⟨0xd2088b443a0f907703801a00cf063023810c06102e01600a0020,21,0xd501b4046805e007b019801dc0688072010402e8014002901d604c80a9812702ae05540a9013e⟩, ⟨0xd2083b81c00cf06302840d2049,55,0x900048025000602cc034007f010005e400f80dd019e034805a8143028e04f40a20052009201780bb012d02ee02340a400a501e005300198035016205400a7014d024a056005b8063024e055808580b0014005500a8815300fa05e003f006402ae05540a900eb⟩, ⟨0x34821d40e603c41ca0d206802b412808c0408174092045,14,0x3d00d8009e02d0034007f010002d4093815802ae05540a90052⟩, ⟨0x34820e006782800d2049,73,0x14001e005801c80380064011009500ba005205ec06b80d40176034c06700ca0030024409601320022029c01b0147028c050009e81440272025804e803101280144024805e02ec04b40bb8148014a03c00a60033006a02c40a8014e029a04940ac00b700c6049c0ab010b016002800aa015102a60120047807d02f001f80ab815502a403ac0468064⟩, ⟨0x1af510e87e03540ff07c83c41dc0e807283781ae0d006082b4142070,15,0x3b0051810101de03a407400f5020804680920125024e056007980cf⟩, ⟨0x34820fe07c83a01c00d006082b40e006403081600a0020,20,0x10002a401480f2012e02e8094813202a60494093815801e602580ab815502a402c00aa0151⟩, ⟨0x1a41070033c0d2049,58,0xbe80c2010405e80158110017205f80be008f00fa05e00bb809f012c0250028804900bc0234075812d0264054c03f00a1029004e00a2013b0286052c0a300a501e005300198035016205400a7014d024a056008580b00140019005b8063024e055c0aa815202ac05500a88176⟩, ⟨0xd2083fc1dc0e506782840d2049,52,0x17a046806180c2022401c0039006a00ba016c0b3810e01d602840a3813d027e04f809d81430136047806900c801ca03880bf8144014a03c00a60033006a02c40a8014e029a04940ac010b0160028003200b700c6049c0ab815502a405580aa0151⟩, ⟨0xd2087e03c010007e83e41e80e8070835c19e09804301800b0020,9,0x27008001e407f807c0256054c0aa8152⟩, ⟨0xd2083b81ca0cf05082040d2049,85,0x4a02f601d003d001201b2040007e8024000200fc020001e00340020013001d0228030803d81810102025c05d0129030004ac096813102a601f80508036028004d009e813f027c04ec0a18142028e052c0a301760124047804f0094013600b806780dd0040011407500c801ca03880bf8144014a03c00a60033006a02c40a8014e029a04940ac010b0160028003200b700c6049c0ab815502a405580aa0151⟩, ⟨0x69041ca0cf05082040d2049,58,0xa7803c02ba03c4020005200740124030012901ec04400c1003d007c00ec064004501b8039407100ea01ba04ac096815300fc02840a20145026e052005280f0029800cc01a80b102a005380a6812502b0042c05800a000c802dc031812702ae05540a9015602a805440bb017f⟩, ⟨0x34822a012c07c41fa0f907a03c41d00e106802e014008603b01b80ce05e024811807c026,43,0x540178037002e0000025800400020068004003d003a007c06e003e00f6038003d004501fe021c07e815b025604b0096813102a6004403f0064024a049c0ac015702aa054801b00f00298052c0a30092⟩, ⟨0xd2083f419e09804301a4092038,36,0xf200980108022003e04ac0a9807e0284051c05280f0029802c40a8014e029a04940ac010b0160028003200b700c6049c0ab815502a405580aa0151012405fc0198035⟩, ⟨0x34820fe072833c140086034817809203e,51,0x3ec086811b01160378070018500800610050814a028605080a3814b028c0294078014c016205400a7014d024a056008580b0014001900bb009202fe00cc01a811e013a00c404f00940252025c05b8063024e05580aa01510136055c0aa8152⟩, ⟨0xf884001f20e1068033c1600ad050026410e060,7,0x39804580c501c005080a380c6⟩, ⟨0x12e88843c010007e83841b00d0067828010e060,5,0xc801c80398073808b⟩, ⟨0x69041fc0e506782040d2049,53,0xe30190040c033810901a001ac02e007a022a06200c300810082025c05d0129025a054c03f01440284051c0528150029c05340928158021602dc031812702ae05540a90156012405fc07980f0029800cc01a80b101600280032015402a2025004d8183⟩, ⟨0x34820e506782040d2049,50,0xb5805000ba030c0b3808b016c05800870110017206240c1811e013601f8050813c028804f809d81430284051c05280f0029802c40a8014e029a04940ac010b0160028003200b700c6049c0ab815502a405580aa0151012405fc0198035⟩]
def os : List (Nat × Nat) := [(353,0x1a4107f83c41d00e106402040e2064), (354,0x6d9f53a22108c03941c20d5068033412608604081f40b004c), (355,0x34821ce0e303e41dc0e607083781b20d0067821809c0460130064010007), (356,0x1a4107f83c41d00e10678334190086032014009c04c), (357,0xd2083fc1e20e8070833c19a0c804301900a004c), (358,0x69041fe0f1074038419e0cd06402180c8050), (359,0x34820ff07883a01c20cf06402180c8050), (360,0x34820ff07c83c41c20d5043019c09e049), (361,0x29006502c013c092045), (362,0x1a4107f83e41e20e106a821809e049), (363,0x34822a012c078039c1ca07f83e41e20ee070833c18c08603a016009c044), (364,0xd2083fc19e0690330138092047), (365,0x1a4111407303880fe07c83c41c80e006402b410c050), (366,0x348223111407383981c407f03e41e20ee072038019e0c806302b40a004e), (367,0x6f5c46222d11087381fa0ee07383841a00cf06302b410e04e02200b4048008), (368,0x1a410f004001fa0f9070833c19a0a0043018002a006), (369,0x34821ce0e503b819e0cc063021810207803801b00c00500270110018008), (370,0x690419e06902b8138092047), (371,0x34820cf0348138092047), (372,0x2580fc07d03c01d608003e41ec0f107703a01c80e106b833c18c070), (373,0xd2083f01c006903281780a0049), (374,0x1a4106781a4092047), (375,0x6f5c4620e0068033c0c2021), (376,0x34820e0067821c0d2049), (377,0xd2088b443a0f907703801a00cf063023810c06102e01600a0020), (378,0xd2083b81c00cf06302840d2049), (379,0x34821d40e603c41ca0d206802b412808c0408174092045), (380,0x34820e006782800d2049), (381,0x1af510e87e03540ff07c83c41dc0e807283781ae0d006082b4142070), (382,0x34820fe07c83a01c00d006082b40e006403081600a0020), (383,0x1a41070033c0d2049), (384,0xd2083fc1dc0e506782840d2049), (385,0xd2087e03c010007e83e41e80e8070835c19e09804301800b0020), (386,0xd2083b81ca0cf05082040d2049), (387,0x69041ca0cf05082040d2049), (388,0x34822a012c07c41fa0f907a03c41d00e106802e014008603b01b80ce05e024811807c026), (389,0xd2083f419e09804301a4092038), (390,0x34820fe072833c140086034817809203e), (391,0xf884001f20e1068033c1600ad050026410e060), (392,0x12e88843c010007e83841b00d0067828010e060), (393,0x69041fc0e506782040d2049), (394,0x34820e506782040d2049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 353 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x48222090de86c3f59f7cf7c7b73b91bdccd26552eb16b0b1054e2a014049ee4d0267933899a4cc25812b484c3e51c18cdc656300150893c48e22b10487e83e41ad0d505702b413d08e83c81b209904a822c11408003f81f80ce06102d013807e03e01e807801e006 else (if page<2 then 0x689b4219d2ce066ab2f593cc476163091840c1e60bb059822c0c5feaf55770baf5d4ae7972ab795a62cf9666b305942c615e4ae55712b855a8ace5662b0153ca9b54b2a31516a8a541aa014f8a65531297d4a4a4c525a921482a2850ba8153c09d24b625992ac924 else 0x809c022008ffd7fabfa9fc6fce7e3be85f38f8f7c73de5ed0f617a93d2de8cf457a23cd5e68f2f7963ca5e28efd778bb31d2ee8c73b39a1ccce5f728b911c84e4071fb8f1c58e2b6feb7f1bd8de86f236a1b46d8c6c53615b08d836bd35a5ac2d4869c3469a32d14)) else (if page<4 then 0xa39d1ca8df45da2a513e87542da13507e839410a06d01a8073f79f8ce4e7253869a84c4661b30b982cbde5d32dd9694b325792b895a4a8e50327092ac90a41f1ef8f1c78a3ad1d58e4c71e37b1928c445ea2df1678af45061750ac840c1fe0d305681640aa037015 else (if page<5 then 0xba75d1ee8573cb97dcaae516f3b78db9edb76d1b675a72d0767cb35598acbb61eafbd792bc35e0aed575eb9f5c4ae1d6fab655a6ad1d646b07575ab3d59aac9563ab0d56eab154faa75536a8d53fa9ed4f2a75539a9c54bea5d52aa8e53a699d4a0a4a524690547d else 0x1ab7d59eabf327984c7162870937c3be05efef7d7bdbde5eeef757b7bdb5ed6f697a9bcd5e46f1978bbc55e26f11787bc35dceeb3754))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 25, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 345) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg345 : ∀ k : Fin 1, 6209 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 6271 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (345+k.val)-6209) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 346) : 6209 ≤ seedRef (i) ∧ seedRef (i) < 6271 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6209) := by
  have h := origin3Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6209 ≤ i) (hi : i < 6271) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6209) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6209+(i-6209)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6209) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg346 : ∀ k : Fin 1, 6271 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 6334 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (346+k.val)-6271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 6271 ≤ seedRef (i) ∧ seedRef (i) < 6334 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6271) := by
  have h := origin4Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6271 ≤ i) (hi : i < 6334) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6271) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6271+(i-6271)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6271) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg347 : ∀ k : Fin 1, 6334 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 6395 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (347+k.val)-6334) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 6334 ≤ seedRef (i) ∧ seedRef (i) < 6395 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6334) := by
  have h := origin5Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6334 ≤ i) (hi : i < 6395) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6334) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6334+(i-6334)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6334) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg348 : ∀ k : Fin 2, 6521 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 6578 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (348+k.val)-6521) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 350) : 6521 ≤ seedRef (i) ∧ seedRef (i) < 6578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6521) := by
  have h := origin8Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6521 ≤ i) (hi : i < 6578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6521) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6521+(i-6521)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6521) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg350 : ∀ k : Fin 3, 6770 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 6840 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (350+k.val)-6770) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 353) : 6770 ≤ seedRef (i) ∧ seedRef (i) < 6840 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6770) := by
  have h := origin12Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6770 ≤ i) (hi : i < 6840) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6770) := by
  simpa only [show 6770+(i-6770)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6770) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6840, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs347 : i < 347
  · by_cases hs345 : i < 345
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs346 : i < 346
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
  · by_cases hs348 : i < 348
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs350 : i < 350
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13]
  by_cases h : i<6840
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6840 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6840) hj
    change Sat f (wantedMask (i-6840))
    rw [q]
    exact outGood f good _ hj
