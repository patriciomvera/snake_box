import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xc3009002800c004, 0x66e800c004, 0x34280ae05100a404e004, 0x6f5c0ca04d0120050010005, 0x6f5c0aa04d01a8090010005, 0x6f5c0aa04401a80b4010005, 0xe806402a005, 0x37ae06502680d4032005, 0x12400d404a005, 0x35e9a9b06a033008a005, 0x2b806402e007, 0x2b807c02e007, 0x4a00f206701a80b4052007, 0x8c016007002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9402a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0xa2009, 0x6f5c0c2049018006401c00c, 0x1bd702a813408202d010007402800c, 0xa200d, 0x6f5c0bc03e010007c02c00e, 0xa200f, 0x6f5c0b8035016808003a014, 0x2a80d4032015, 0x2a80d403a015, 0x5a80e406a015, 0x12a015, 0x2b807c032017, 0x12e017, 0xcdd026010c018, 0xcc02e014009904b0250110018, 0xcc03841b00b804c8250110018, 0xcc7030c130018, 0x492018, 0x4a015006701a80b4052019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x4b824803000e4052019, 0x3c80e4052019, 0x2080e406a019, 0x3c80e406a019, 0x5e00f2076034015406a019, 0x66e82300980308154070019, 0x3c8104072019, 0x25c1240380072019, 0x6c826412a019, 0x920132019, 0xcdd021803c01c, 0xcdd663413801c, 0x13a01d, 0xcdd663413c01e, 0x6f5c0bc05701b80bc04001f, 0x3f80fc05e01f, 0xa2021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x1a80b4052025, 0x3380bc052027, 0xc304c01e40a2028, 0xd402e01600a90530290110028, 0x2000fd07c83a01b00b505682a4110028, 0x4b2028, 0xdeb81d00d8068032811005a029, 0x3c80e406a029, 0x1b0b06181a4092029, 0x7482a414a029, 0x960152029, 0xd602f01600ad055029011802c, 0x3581aa05e02e81600ae056829011802c, 0xd603b01780b005682a814802c, 0x4ba02c, 0x36819409a02d, 0x7682f415a02d, 0x97015a02d, 0xd0a679c15c02e, 0xa2031, 0xda03d01780b805a8290128034, 0x1a40d0986d01e80bc05c02c8148034, 0xd20684c168034, 0x4ca034, 0x3c81d40aa035, 0x99016a035, 0xd20684c16c036, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0xe004001820b505682a4140040, 0x7002000c105e02e0140040, 0x7002000c105f02f0140040, 0x2000e106f03701b00d006082f0170040, 0x32815409a045, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0x1a9b07f03401860ad04e018009c04c, 0xff078837819e0cd06182b409c04c, 0xa804c825812402b809c04c, 0x1ac8067033009c04c, 0x358c0ff07883841900c303801800a204c, 0x1900c304c01e40a204c, 0x8003c41dc0cd06182b40e004c, 0xd4d84001dc0d006182b40e004c, 0x3980f1066830c15a04c, 0xa804c8258124033815c04c, 0x7301fa0f1070833418604c, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x96419a04d, 0x97019a04d, 0x35e9a9b070837c0ac04e, 0x4001dc0e106f03701a00cf06182800c004e, 0x8003c41d80cf06182bc0e004e, 0x10e83f41c20cf061827011c04e, 0xe703781a00cf065031811c04e, 0xa804c8258124033015c04e, 0x39c0f1067830c15e04e, 0xe703b81bc0d0067832818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x1840a204f, 0x1c40a204f, 0x77837c19e04f, 0x1c40c2051, 0x7f8360186051, 0x1a2051, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x3f81e40ee057, 0x1b2059, 0x1ba05d, 0x1be05f, 0x4001f20f407403841b80d806802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x25c12403e4172060, 0xd916c2c1c0060, 0xd85830c0cc064, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x8003c419e0cd06182bc15a070, 0x7c02000f1077033415a070, 0xdb387c02000ec074038415a070, 0x12c07c02000f10740334160070, 0x6d9c162070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0x1ea075, 0x3727b0b07883a4152078, 0x3727b0b07c03981c8078, 0x6d9c1f0078, 0x4620c80540260112086, 0x186087, 0x8c41a00b00500238118088, 0x2a4132089, 0x8741b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x88c1b80bc050027412808c, 0x8a01b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x2b413a08d, 0x37413a08d, 0x33415a08d, 0x8a01bc0c105b827c12c08e, 0x33c13e08f, 0x37c13e08f, 0x33c15e08f, 0x186093, 0xda03d01780b805a82c8148094, 0x6c826412e095, 0x19406a02d0130095, 0x5a8274132095, 0x37413a095, 0x5b82cc14e097, 0x492098, 0x384142099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0xcdd663413c09c, 0x3b80fc06e835019809c, 0x7e82f415a09d, 0x37417a09d, 0x7e837419a09d, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x37c14209f, 0x70837c19e09f, 0xcdd66341c20a1, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x3c41620a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7301fa0f107083341860ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7f83c41de0af, 0xd902e816c0b3, 0x3e80f807a83901a80b4, 0x4ca0b4, 0x7e83e41ea0b5, 0x7c83a41b20b9, 0x36ce0bb, 0x8842000fd07a03b01b80bc, 0x8a02000fd07a03b01b80bc, 0x8b02000fd07a03b01b80bc, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x3a80fd07c83841aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7e83741aa0cd, 0x7e83841ba0cd, 0xdb38a803e010007e83c41d00cd, 0x7e83c41da0cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0x7c83641ae0d5, 0x7083741b20d5, 0x7c83841b20d7, 0x7c83d41d20d9, 0x3f41ea0dd, 0xa803e010007883b81d00e1, 0x1b6708083c81e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x8083f41f20f1, 0x8083fc1f20f1, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae179, 0x462195, 0x444199, 0x462199, 0x4521a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x4421b3, 0x4381b5, 0x4421b5, 0x4401c1, 0x4501c1, 0x4581c1, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4501d5, 0x4421dd, 0x43a1df, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4581e9, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x9704b0248, 0x9744b2249, 0x4ca249, 0xa804b8258, 0x9944ba259, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0x3725b67, 0xdb, 0x9402a00d003801680a4010005, 0xd2066343500e805c02c015a0a204400d0050022, 0x8003841aa0d00618274132060, 0xd4d030008003a, 0xcdd04001fa0e106c034019e0c304e02380c004e, 0xd8583f818607e, 0x1b0b06181e40d2029, 0xd85ea681860a8034014407002d, 0x1b6707c83a01a00cd06182b40e004c, 0xd858324186051, 0xdb3e6e82000fd07403841ba0d0067830c0e004e, 0x6f5f5379ba070837c18607f028813805e019, 0x6c2c1e20cc06182a4130051, 0xdb383e41e20e8070833c19a0c305482600a204c, 0x6bd358f9ba08c03e41c20d904c0144070019]
def ts : List Step := [⟨0x36160f1074038419a0c304c014409e04c,43,0x49404b0077022202340ab002c01ae0088022803e013604f40a080e0028605100a800a800be019c045008900d202b806c00f901f403f401f8113021a0184077008e018c02b00390151021803e007b80f6⟩, ⟨0xd8583c41c20c305482600a204c,53,0x125012c01dc088808d02ac00b002280d7013604f401f00e002820540054014300d60058012806000ce04fc044008702ae055406c00f901f403ec01f814501fa044c086806101dc014c00d0018011c03180aa00ac015401c80a88146021803e007b80f6⟩, ⟨0x6d9f5362a007e83e41e20e806a833418604c,11,0x49009b007801fc0400080810f01e403d00a280fd⟩, ⟨0x6c2c1e20c305482600a204c,55,0x1801b000100400028048000f001c0414049008d0222056404780310066008801f014101c0050c0a201500150017c033808c00d402700ac00aa015801c805700d801f203f401f809f0140044c086814600c203b808600f801ee03d800a803c011c05440630154⟩, ⟨0x36160f106182a4130051,41,0x860204040c08880e5024e049009a8136014802a8021010b010e0128070009c00ce01f403f007b00f401f0034015a02a8037407980f401f2027c050014501fa051808600f801ee03d80470151⟩, ⟨0xd85ea6c1fe0f106182600a204d,71,0x15002b00c401da042001400cf00a0036806d809e020c0288053810a010004e009a012d023e035c011012a025000f401f00860282040808581030286027004380a800be01ec03d007c00d002b806c00f301e803e407d003f013e02800a000fc028a03f408a010d00c203b808600f801ee03d80470151009c038009d00dc02b60318089008d⟩, ⟨0x1b0bd4d83fc1e20c304c01c00d0051,40,0x50008801e803e0282050c02f805700d201d804380e8020601cc05400ae01b000fc08a010d00c203b802700e0027403700ad80c600f2051407e8110015801c80ae0151021803e007b80f6⟩, ⟨0x1b0bd4d83fc1e20c305681c40a204c,11,0x408037008701380228046009f014001e40a280fd⟩, ⟨0x6c2f5360ff078830c130051,21,0x9e02ba05400af00ac00f201c80ae014501fa043007c00f701ec02380a880e0027403700ad80c6⟩, ⟨0x36160ff078830c130051,69,0x8500e004a4039812101d0018c071006c0296015802b802b00ba00a0024015601ae00f401f00ac021605040390071015002700a1806800d201ac00b002500c0019c09f815f011a02b806c00f901f403ec01f809f0140050007e014501fa0450089810d00c203b808600f801ee03d8029801a0030054402700e0027403700ad80c6⟩, ⟨0x3617a9a078830c130051,67,0x49003a812000e0019004080e702960168071806c005600a802b0057029e00a002400d7007a00f80858141015002700a1806800d201ac00b002500c0019c09f80ae01b003e807d803f013e02800a000fc028a03f408a010d00c203b8029801a0030054402700e60222058007c810c01f003dc07b00e0027403700ad80c6⟩, ⟨0x1a9b12c09201fa0f907883401860ba04401c009c04c,33,0xd5015e020c05e00b101a403c007600e301d601bc0508087016602fc07980f401c2039805d010f024c0494093812300ea01e40a280fd01c004e80540147⟩, ⟨0x6c2c1e20c304c01c00a204c,50,0x6a00bd020e022c0578097013402c807f809c0112058803a00b3017e027c05000ee011c038405d010f015801c8088816001f2043007c00f701ec04b809180ad024c02b80a88131024a01d403c814501fa0584070013a01b8056c0630147⟩, ⟨0x36160f106182600a204c,47,0x30807600b501e0034007a80b201fe01b404e008a0118058c0960116024a04980878075017402b003c8072016602fc04f80a0028a03f4077008e02a20398088816001f2043007c00f701ec038009d00dc02b603180b08147⟩, ⟨0x4001fa0f107083781a00cd06182b4140060,5,0x1310134049407f80e5⟩, ⟨0x1b0b078830c130051,62,0x38002013a004401480270080015c042016502a6035c0110052007a00f804081410216050c04e00870150017c03d807a00f801a00b2016101cc0534088816001c0013809d00dc02b6031805700d801f203f007d003f013e02800a280fd0228043403080ee021803e007b80f600a600540470151⟩, ⟨0x1b0b06182b815005102680d405a019,26,0x38002013a00440148027008004500868053002a00f405701410286017c034015100c203b808600f801ee03d806c003f⟩, ⟨0x6c2f37410007e83b01c20d0067830c16a0ad03801a409c029,13,0xec01e004dc05601520146053804f010c01f003dc07b00e3⟩, ⟨0x342812805702a014406802880e005a029,5,0x2029000500298015⟩, ⟨0x6c2c2000fd076037819e0c305702b4150099028813405a019,44,0x264048804c0063019a0178056002b005a01740b4816801c601580b3803d015c05080a000fc02280434047007c00f4031c04e007b013e028001f01410286017c034015100c203b808600f801ee03d806c003f⟩, ⟨0x2000fd07c83c41c20b505682a4132028,4,0x88033406f00b0⟩, ⟨0x36160fd07883841bc0cf06182d41600ae05682a40a204e02400e4050019,35,0x2dc05b008301be04a408e011b02420480031005e006402ac0b580d901c603cc07a0142028003f00a3006101dc02380a8810b021803e007b80f601f2031c0b300e6⟩, ⟨0xd8583f41e20e106f033c1860ad05481c00a204e02400e4050019,36,0xca03900a900cd00bc02a8056002e005e01580b6005d0284050007e0146011c0598052803e0282050c02f815100c203b806c003f01020398085810c01f003dc07b00f9⟩, ⟨0xdb384001fa0f907883841a00ad05482640e0060,8,0x26e025805180cd0194037806380e6⟩, ⟨0xf084001fa0f807603841bc0d0067830c1740b405682640c004e,20,0x1d403c40a500d001a602c405e0083025204e4099012f026204c007b00b3017e03cc07a0147⟩, ⟨0x3617ac7d2004001fa0f807603781a00cf06182d015a099038018009c019,35,0x244018009e0120023c0a900cc0196026804c816f00ac03f40a000fc022a043407700c70138027c050003e0282050c06c003f029a04480558146021803e007b00f7⟩, ⟨0x19ba07e83841ba0cf06182f01700b5052025009c034,8,0x10402f008f00ce00a8034c08480fa⟩, ⟨0x358fa400bc04001fa0ec07083781b20d0067830c1700b505802b414809904401fc0f206002700e0050019,27,0x27802d8149015204640778131026002680b88091012000d0066009201f403f4063803e0282050c06c003f01c6016409e0035⟩, ⟨0xd85eb1c4ba0fd078837819e0c3056814409a019,54,0x5b80b60106037c094811c023604c4098009802e4032006c80e302e002ac0b7016d009402c00b5013b009c03cc07a0115021a0518047005f00d0054403080ee014a031c0a681120102039803d010b013801ec04f80a0021803e007b80f601f201f001a8166⟩, ⟨0x11083b01780b005702b414802c,4,0x9a037c08e011b⟩, ⟨0x6c2f58e0fd078837819e0c3056814409a019,47,0x5c401a009a013204c00ba005901900364071817002dc0370028813d02e604f001a808e015002940638166007c05040a1805f00d0054403080ee01b000fc04080e600f4042c04e007b013e028008600f801ee03d807c807c⟩, ⟨0x1b0b07e83781ba0d9067830c1780b805a8290132055028813406802d,48,0xbc02ec00b80e90182007c02a81710284050007e010d003000f00848037023c0208094811d0250020c05e00ce01a6027003d809f014000f80a0814300be01a00a8806101dc043007c00f701ec036001f80fa01e601e804700f4⟩, ⟨0x1b0bd6387802000fd076037819e0c305c02d415c0ad05202640a204d,45,0x1d003605d80ba0128010602f00670037011e034c04980cb0134026407980f401f403f4086803c011c01e8052807c018e027003d809f014000f80a0814300be01a00a8806101dc043007c00f701ec036001f80e3⟩, ⟨0x6c2f58e10007e83b01bc0cf06182d415c0ad05482640a204d,23,0x2dc05b008301be04a408e011b026204c00bb80c801b2038c07980f4011c01e8052807c021803e007b80f6⟩, ⟨0xd85eb1c1fa0f106f033c1980c305682a40a204d,49,0x5800b8023c023814e019602480228099010805bc02b00eb02f002ac0b700fd028003f008a810d028c023802f806802a2018407700a8018e05980a681120102039803d010b013801ec04f80a0021803e007b80f601f201f00130175⟩, ⟨0x6c2f58e0fd078837819e0cc06182b40a204d,52,0x6027400f00020082004c0090168008003ac02b804e010804e801e80dc02f200980ba80ae022804340298015011c02a001f014101b000fc029008101cc01e8085809c00f6027c05000f900f803f00a1805f00d0054403080ee021803e007b80f6⟩, ⟨0x6f5c540258124033015c0550270110010005,5,0x500ae0138042013a⟩, ⟨0x6f5c49005502680d4010005,2,0x20008⟩, ⟨0x1b0bd4d83f41e20cc06182b40a204d,73,0x1170168008c061805602f8032405800dc02f60024000800b0042016800c808f007400ec0a500b801a0034c0130039019c054c06b007f012805e80290081029a039808900fa028003f0086801a002a00f00470144015001f0043807a028a03f408580f9018e027003d809f0140059801f01410286017c034015100c203b808600f801ee03d806c003f⟩, ⟨0x3481a130da03d01780ad0548264128034,4,0xa8032006c8056⟩, ⟨0x6d03641ac0d506a03300f405e02e816a0b005702b41520a004c8250118035,15,0x10c062804a004604f801a80e900a204f0060004c00b2032006c80b0⟩, ⟨0x37afa1413209201980ae05101e40d0055028813406a02d,13,0x1000040100023804502f8021008a0053002a01e8054007c⟩, ⟨0x11803c81600ae05502880d403e019,6,0x6801c005e008000a803c⟩, ⟨0xd85ea6c1e20cc06182b40a204d,90,0x24804b008a06000420026030203ac0bf817e01be02f805780b0006c036c04f00d1018802e401c010a0208033c09c01340234046009c812d023e047408e011b025404ac09400ab0120023c0400086019a033006580920204040c046811102fa02b807980f4028003f0089810d028c02380a200a8014a01f0043807a028a03f408580f9018e027003d809f0140059801f01410286017c034015100c203b808600f801ee03d806c003f⟩, ⟨0x1b0b06181e40aa04d01a80b4052007,11,0x1180278066013a003002c014e0228043407b80f6⟩, ⟨0x6c2f3740f1067830c15207803801800a204e,25,0xa6021c04dc04a809602a4044404680cd019402a80560146011c042c08600f801ee03d807c80c70138027c0500166⟩, ⟨0x6c2c18607902a813406a02d0148048014008,7,0xc18004021a03dc07b0040⟩, ⟨0x6d9f374100070835419e0c304c81800a204e,10,0xa601110178023406700cb029403e407d008e⟩, ⟨0x37afa9bd0a04001fa0f107083601860b805a826411c08803f81800a204e,25,0x15300a400900418085023004a40998131012e030c069814c01e603d007e008e010e051407e80c7007c050406c003f⟩]
def os : List (Nat × Nat) := [(343,0x36160f1074038419a0c304c014409e04c), (344,0xd8583c41c20c305482600a204c), (345,0x6d9f5362a007e83e41e20e806a833418604c), (346,0x6c2c1e20c305482600a204c), (347,0x36160f106182a4130051), (348,0xd85ea6c1fe0f106182600a204d), (349,0x1b0bd4d83fc1e20c304c01c00d0051), (350,0x1b0bd4d83fc1e20c305681c40a204c), (351,0x6c2f5360ff078830c130051), (352,0x36160ff078830c130051), (353,0x3617a9a078830c130051), (354,0x1a9b12c09201fa0f907883401860ba04401c009c04c), (355,0x6c2c1e20c304c01c00a204c), (356,0x36160f106182600a204c), (357,0x4001fa0f107083781a00cd06182b4140060), (358,0x1b0b078830c130051), (359,0x1b0b06182b815005102680d405a019), (360,0x6c2f37410007e83b01c20d0067830c16a0ad03801a409c029), (361,0x342812805702a014406802880e005a029), (362,0x6c2c2000fd076037819e0c305702b4150099028813405a019), (363,0x2000fd07c83c41c20b505682a4132028), (364,0x36160fd07883841bc0cf06182d41600ae05682a40a204e02400e4050019), (365,0xd8583f41e20e106f033c1860ad05481c00a204e02400e4050019), (366,0xdb384001fa0f907883841a00ad05482640e0060), (367,0xf084001fa0f807603841bc0d0067830c1740b405682640c004e), (368,0x3617ac7d2004001fa0f807603781a00cf06182d015a099038018009c019), (369,0x19ba07e83841ba0cf06182f01700b5052025009c034), (370,0x358fa400bc04001fa0ec07083781b20d0067830c1700b505802b414809904401fc0f206002700e0050019), (371,0xd85eb1c4ba0fd078837819e0c3056814409a019), (372,0x11083b01780b005702b414802c), (373,0x6c2f58e0fd078837819e0c3056814409a019), (374,0x1b0b07e83781ba0d9067830c1780b805a8290132055028813406802d), (375,0x1b0bd6387802000fd076037819e0c305c02d415c0ad05202640a204d), (376,0x6c2f58e10007e83b01bc0cf06182d415c0ad05482640a204d), (377,0xd85eb1c1fa0f106f033c1980c305682a40a204d), (378,0x6c2f58e0fd078837819e0cc06182b40a204d), (379,0x6f5c540258124033015c0550270110010005), (380,0x6f5c49005502680d4010005), (381,0x1b0bd4d83f41e20cc06182b40a204d), (382,0x3481a130da03d01780ad0548264128034), (383,0x6d03641ac0d506a03300f405e02e816a0b005702b41520a004c8250118035), (384,0x37afa1413209201980ae05101e40d0055028813406a02d), (385,0x11803c81600ae05502880d403e019), (386,0xd85ea6c1e20cc06182b40a204d), (387,0x1b0b06181e40aa04d01a80b4052007), (388,0x6c2f3740f1067830c15207803801800a204e), (389,0x6c2c18607902a813406a02d0148048014008), (390,0x6d9f374100070835419e0c304c81800a204e), (391,0x37afa9bd0a04001fa0f107083601860b805a826411c08803f81800a204e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 343 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x30417e0bc65d62b79588ac05512909438a1250226a13349924c025f92f89604af25692ac9524a7253121c8fa46122e90dc80e3e81e88ef87623ab1c20d8862830c15c0ad451c246120890047c23d11888a04421e90e907402b00f5063821c0bc05a02580ac026005 else (if page<2 then 0x5d6ae95748b8e5c6ae2570ab815beadd56dab3b59d2cad654b285932c9563aaf5578abc15dcaed5762ad14bca56529291d40898c4b425712b693549a24111fa8e646a234519c8b543e20c8fea7f33eb1eacf3e7983ca9db4ecc7443891c00de86da3699af0cde636 else 0x7f1bf2df88fc37dabe89f32f967c73e2df0ef867c03dddee0f5a789bbe1cf4e5e72c3941c8ae1c7093841bf2df16f6b7adbd2dab6cab641a7ecff67a33b99dacec675b37d9bcca765032518fac7062eb10d882c28606afcd7e2bed5f5afa17ccbe55ec2f55772bae)) else (if page<4 then 0x975cbaa4f527993c49de4ed27593a49ce4e126b932498e47d23d91dc8d642f1f28f047723ab1c98e0c6e23631ae8d4c6a234d1a58ce46622e91708b6452e26711587ec3761a10cb862430217b0b8855c2921450a084f420e10107f83b41b6093010801c009ffcfec else (if page<5 then 0xac0d592ac7561aafd576a8d543aa15502a7f531a9654aea55528a93d486a3950ca815406a014fea7ed3f29f54f8a7bd3769b94daa5f52f69714aca535292945492a47d21a8f53b79d24e467113859c24dfe6b53599a9cd4a69932d9904c5262731197e4be65e12ef else 0x5cfee7b738b9adccee5b718b865c2ee096feb6adb42d936bbb5cd64ab17589ac3d61ab0b584))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 7, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 327) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg327 : ∀ k : Fin 2, 5775 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 5825 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (327+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 329) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg329 : ∀ k : Fin 5, 5825 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 5898 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (329+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 334) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg334 : ∀ k : Fin 9, 5898 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 5952 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (334+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 343) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5952, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs329 : i < 329
  · by_cases hs327 : i < 327
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs334 : i < 334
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<5952
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5952 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5952) hj
    change Sat f (wantedMask (i-5952))
    rw [q]
    exact outGood f good _ hj
