import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x13401a006, 0x2a806402a006, 0x2a80d402a006, 0x11402a006, 0x13405a01d007803801a80b4032006, 0x1a80a404a006, 0x3280b404a006, 0x2a813408a006, 0x32815408a006, 0x25807001e007, 0x13c01e007, 0x10e007, 0x6f5c0a00300100038018008, 0x6f5c10c0500208038018008, 0x32009, 0x52009, 0x26010c009, 0xa603300d8050026812808800c, 0xa603300d805c028013408800c, 0xa603300d806102a813408800c, 0xa603300d805c028013409400c, 0xa603300d206502e014009a00c, 0x13405a00d, 0x4a015006801c00b405200f, 0x5781bc05e00f, 0x663023009802b80e0040014, 0x5500e805c02c0154088014, 0x1f106802e01600a2050022010c018, 0x26010c018, 0x7041d00d806803241700b0051028010c018, 0x6630130018, 0x384142018, 0x492018, 0x37ae05c01a80b403a019, 0x6f5c0fa06102a80b403a019, 0x184042019, 0x218042019, 0xbc02000f20760340160052019, 0x5e0100079034015406a019, 0x5801c0080030815409a019, 0x3081640aa019, 0x3c81640aa019, 0x3c81640ae019, 0x5e010007903b01d00d0019, 0x21803c01c, 0x33d00a8051027005001c, 0xa603300d806502a814009a01d, 0x30817c0ae01f, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x69042800c004000f8070020, 0xb003800c205702a813c09a020, 0xb0038010006102c015409a020, 0xb00380100079030815409a020, 0xb0038010007f030816009e020, 0xb0038010006102f01540a0020, 0xb003800fe079030815c0a0020, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0x6bd42c00e003881700b0020, 0x218082021, 0x2180c2021, 0x142021, 0x4a015006801c00c0052026, 0x1dc0ce027, 0x19e8054028810c028, 0x4b2028, 0x1c4062029, 0x1a4112e05e010007902b8154070029, 0x25c03c8180072029, 0x5c01e0080038819409a029, 0xd7a89202e00f0054820009a029, 0xd2081c40d2029, 0xd0a679c15802c, 0x67a415802c, 0x4ba02c, 0x3e810407a02d, 0xa603300ca05c028013408802d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x5c01e008003881b809a02d, 0xa804c8258124033009c02e, 0xb803c0100071034019409a030, 0xa800e2031, 0x6854168034, 0x4ca034, 0x12e05e010007903281600aa038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x6081e4082039, 0x9240b2039, 0x25c12401e40c0039, 0x3c81dc0ea039, 0x172039, 0x1680ac04301f408203d, 0x2040fa03d, 0x1fc0de03f, 0x6f5f47e23111407381dc0e006f034019e0870308138090040, 0x2000e106e03601a00c105e02e00c0040, 0x26412e09200c0040, 0x1b93d7a87c43800f907883a01b00c105c021c0f0040, 0x1b6707c83c81d00d8068032418c0c105c0280110040, 0x7002000c105a8274132040, 0x1a4107c82e4132040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x6904180040, 0xd7a82040c2041, 0x1b6704081c80e2041, 0x1b93d2082040e2041, 0xd7a82040f2041, 0x960182041, 0x974182041, 0x1bd712c03300f2071030815409a044, 0x3a81740aa045, 0x36ce0f207801940c2045, 0x1a40ca045, 0x18a045, 0x6904190048, 0xd2083c41d2048, 0x2a013209604900cc03881bc09e04b, 0x1d00e506683241600ad050023810e04c, 0x6a7419804c, 0xd7a89602e00f004001900a004d, 0x1c40a204d, 0x3081740aa04d, 0x3e81740aa04d, 0x3881b40ca04d, 0x6d9c2e00f004001a00ce04d, 0x12405c01e208003881b80d004d, 0x2e00cd04001c40d004d, 0x3e81c40da04d, 0x96419a04d, 0x35360c9063821c0ac04e, 0x7381dc0cf065032410e04e, 0xa804c8258124033015c04e, 0x6a7419c04e, 0x30817c0ae04f, 0x5c01e008003881b80ca050, 0x5c01e007103701b00d0050, 0x1af512c03e01e0050, 0x6b241a8054, 0x3c81840b2055, 0x3e81840ba055, 0x3c81d40ca055, 0x3e81e40ea055, 0x6b241ac056, 0x3f81840be057, 0x5801c008003081780b8058, 0x5e010007903b01d00d0058, 0x510218100058, 0xd6487e02000f907402e00c2059, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1fc0ee05f, 0x1be05f, 0xdb3ec2f4820f907903a01c20d805c02800e0060, 0x8b03c00f207883a81d00e106c02800e0060, 0xf004001fa0e106a8340132060, 0x7803b810007e03841bc0d806a0280138060, 0x36ce1e008003c81c20d806a834013e060, 0x1fe0f907403841b00d005f82e0140060, 0xfd07c83a01c20d506802e0140060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x36ce1e008003dc1ea0e106c0340140060, 0x2a012e03e4172060, 0x6bd41c0060, 0x36ce0f204081c80e2061, 0xd7a83e0102061, 0x6f5c4620e0068028011c061, 0x2a011603c81e20e80708304170061, 0x9241c2061, 0x9601c2061, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0x6bd41cc065, 0x6bd41cc066, 0x3f81c40de067, 0x3f81e40ee067, 0x4081c40de069, 0x3617a41d1f83e00e2069, 0x1da06d, 0x2040fe06f, 0x1de06f, 0x4001e20ec07403401700a90530290110070, 0x35eba41d1f87c02000f9078834015a070, 0xd7ae8fc3e00f1074038415a070, 0x1b6711603e41e40e806c0340170070, 0x7c02000ff07883a019e070, 0x6d9c3e010007603a01a0070, 0xd63e9041e0070, 0x542070, 0xd7a83e0102071, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x2040fa075, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x1f2079, 0x6bd40fc07c, 0x6bd41fc07e, 0xd7a83e01e0081, 0x4620d806802e01600a20500264110086, 0x110828813a086, 0x10e828813e086, 0x6082e0152086, 0x6bd454010007883a01b00d00668324110087, 0x324112087, 0x116087, 0x31c11e087, 0x33c11e087, 0x126087, 0x1108278138087, 0x1140304142087, 0x31c14e087, 0x12c02e0152087, 0x5421c908003c41ca0d0064830415a087, 0x7201d00cd0648318188087, 0x6b832418e087, 0x73832418e087, 0x6bd43900e806c0334192087, 0x7201d00d806b8340192087, 0x8881d00e706c0340192087, 0x3900f10738360192087, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e706c033c192088, 0x324132089, 0x142089, 0x324152089, 0x231070828412408a, 0x22207403601a00c9063028812408a, 0x7501e80dc06c03541a4094, 0x19405a0270130095, 0x492098, 0x6bd4142099, 0x35ea22d0fc04001f20d006482e0160099, 0x7c82e416a099, 0x7c8304172099, 0x7201f20e80680324188099, 0x6c835c192099, 0x708364192099, 0x7c8364192099, 0x663413c09c, 0x7083741aa09d, 0x12487001fa0f106082e016a0a0, 0x3841820a1, 0x34820a3, 0x39418a0a5, 0x4b20a8, 0x7c83041720a9, 0x7201d00d806803241880a9, 0x3900f106c032418c0a9, 0xd7a83a41920a9, 0x4ba0ac, 0x3c41620ad, 0x1b0b12c03e41d00e106a830416a0ad, 0x1af507083641920ad, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x4ca0b4, 0x7c83041720b5, 0x7e830417a0b5, 0x7c83041720b7, 0x4421f808003e41d40e806c02fc17a0b8, 0x6bd43f010007c83541920b8, 0xd7a87e02000f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3f41ba0bd, 0x3f41da0bd, 0x9741da0bd, 0x3fc1be0bf, 0x12c03f41d00e507083541920c1, 0x7283341920c5, 0x7283541920c5, 0x1c407203501980c5, 0x3b41ca0c5, 0x34419a0c9, 0x34419e0c9, 0x3841a20c9, 0x3c41a20c9, 0x7083641ae0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0xd7a83e41d20c9, 0x7281980cb, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7481ac0d3, 0x7e83841ba0d5, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x7e02000f907b03d01d00d8, 0x6bd41cc0e4, 0x35ea0eb, 0x5420f0, 0x35ea0f3, 0xd85e9041fc0fc, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae155, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x45a199, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x45a1c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x45a1cb, 0x43a1cf, 0x45a1cf, 0x4421d3, 0x4421d5, 0x4421dd, 0x43a1df, 0x4401e1, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x542265, 0x34839e6, 0x34259e7, 0x34299e9, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3725b0b, 0x23009804301e40aa038, 0x3f41e20e106082e015a070, 0x9904601f60f007783901c40db06d03641980ca03f41f00f107403841ac0cc06483041780b804c821c0c0040, 0x1fa0f107083041700ad, 0x16c0a8051026010c05c01a80b4050014, 0x1af50f884001fe0c105c02b410e040, 0x4b8248070030410c040, 0x6f5c4620e0068033c0c2021, 0x3482049, 0x6f5c0ca0440148050018006, 0xd2084001aa070, 0xd2083801ac0c704001c40b0057, 0x2600c2021, 0xd2083641aa071, 0x1a4107c03c01c0071, 0xd2084001c00d5, 0xd2084001aa0cd, 0x6f5c10c0650278134088030016806401e008, 0x34821c808003c41aa086, 0x34821000788354130086, 0xa844ba1c907883601a00a20500264110086, 0x34821000788354160086]
def ts : List Step := [⟨0x1a4108003c41aa086,50,0x3000f7022600c4066805c00560260037006c021204340c80025004205a80c780940194029805080ed01ea06380b3015a029e05380c68101019604e40ba017702ea05c8099817902f005d80b98188024401e00c180b202d803200c2818a⟩, ⟨0x1af50e484001c20d806a834010e060,13,0xfe01ba02a0051815a01e005380a8814d026605e406c80dc⟩, ⟨0xd2084001e20d5,20,0x23a04c007500e8032403600c880b202d8032003c817802ec05cc0c401850244062803c0183⟩, ⟨0x69043900e806c03541a0087,11,0x4c0072011d01d603a80bc017602e6036003c0183⟩, ⟨0xd2083c01d2050,9,0x8e0206049c083817802ec05cc03c0183⟩, ⟨0x34820f007081c40c204d,14,0x248103008802b405880b2019604f40ba013302f205e00bb0173⟩, ⟨0xd2084001aa087,17,0x192032805e00bb0188024401e00c1819500fc06580c9807c031605cc0c50185⟩, ⟨0x34820f004001c409a029,10,0x598082009004f40ba017902f005d80b9804a⟩, ⟨0x1a4112c87e02000d5,21,0x10400d8044c03780d20330040c022017802ec05e80bb817502e401e00c1818500f8062c0b98193⟩, ⟨0x1a410e484001aa040,61,0x8a001604a4002013400260068006812c0138025001280a70150029800e8011020001a40360136027405d00bb817502e406200910055032c06280ad014e01fa03500a680d50298065c080801700a201340b5813200be044c047019900fc01f00c58185032601e00c18166029e05e00bb0173⟩, ⟨0xd2087242000d5,35,0x340027006200a400c40190071007c01b80cd005f02260134047016b033205980a780cb027204f40ba017902f005d803c018300fc01f00c58173030a04c80c98197⟩, ⟨0x690418008003780e005a020,11,0x3400270062006200cc09c817402f005d80b9806c⟩, ⟨0x1a410800354180080,51,0x630007008a002203b001000f501dc02a00ad81670226017c0ce003e00d806200910078030606540cb018a032e066c04700b6011801d804e001600a8015409d0017009a05ac099007d0088066009e8174032605e00bb007e030a01f00c58173⟩, ⟨0xd2084001aa080,57,0x19001a014c044802500f4007400880f401f0044c0b3815b021c02a00850100033a004804e0076002c005c046005401020420026807d011c05ac0220198027404f40ba017702ea05c80bc01760310048803c018300aa04c80ca807e032c064c03e018b02e606280c28197⟩, ⟨0xd2083301680a804302040e206f01c00b403200f,26,0x500050044015800a81700198018404d804301a0006005e80ba020204dc09c013a02e805e00bb007e002e014403e0173⟩, ⟨0x1a4106602d815009804301b00b805001a80b405000f,13,0x4001405fc01100150026040409d0174003a005c03e0173⟩, ⟨0xd2084001aa0b9,73,0x12b01e404b8079812f0260059c06a0155027e0558096811b02b6056406500a8013602700d0005602e0010c025008d033e00340128051002e040c00e8011009a0410088810f01f002ac02f8101019604f40ba013302f20620091007803060154099019500fc065803e018b032e03480c9817802ec05cc080006c00de06780c2817a02ee05d40b9018a⟩, ⟨0x69042000d5,32,0xd602900a4813402d0029408981a1020001b003780d2033c06580ca819300fc01f00c58122031406200c2817802ec05cc0bd017702ea05c803c0183⟩, ⟨0x1af50fc84001b00d006082e00c0040,13,0x135022e0468035006b015202a00a4815b02d0059c08000ac⟩, ⟨0x69042000f906082e0102071,30,0x89006a00d605240ae01590154045408b01a30200049809100ac00de02b4065817a02ee05d40b90131026605e40938078030605e00bb0173⟩, ⟨0x7e03c210007c83a81d00d806082e0140040,6,0x89006a00d605640a4815c⟩, ⟨0x1a4112c82000e204d,4,0x3300320022016c⟩, ⟨0x6bd44b01f808003e41d00e106c03401820b8,9,0x1a5015402c8080013102f201c408b0115⟩, ⟨0x34821f808003e41b00d006082e00e204d,28,0xce010006c003d030c026004c807f0158069c04a0114020204f00ba013302f2023c0d1012700f0060c0bc017602e601c40d301a4⟩, ⟨0x34820f906c82000aa04d,13,0x187006a02b009300fc013404f00ba017802ec05cc03c0183⟩, ⟨0xd2087e02000f906082e00e204d,23,0x22c04b009900fe02280560121024402500d40114027805d00938078030605e00d481a4011e06880bb0173⟩, ⟨0xd2089601a20cc04001540a004d,20,0x9e013403a816b00fe01f409900ac0246048809d013d02e804cc0bc817802ec05cc03c0183⟩, ⟨0x1a4108003e41980c105c01c40a004d,33,0x1d001803e400400770028014400b804d02d2008401400b2034606ac09d013c02e8049c03c018302f001c40d301a90348023c0d1017602e6053c0b301aa⟩, ⟨0xd2084001f20c105c01c40a004d,33,0xd301da03d400f802901fa068c04c00d501a8048007281ac029e05a00b2016602ca06a80d48071034c0690080808f034404340938078030605e00bb0173⟩, ⟨0x348225808003e41b00c105c02000e0061,29,0x98013201980b3014902c00588060010802d601c4080817102de05b80bd0177019e049c0bc017602e6031809180c502ea05c803c0183⟩, ⟨0x2590e407102000f107403601a80c906082e00e004d,12,0x17e047c081011e01be0358082810601de02180818123⟩, ⟨0xd2084001f20c105c02000e004d,24,0x34e068c05601ae00e206bc0a58150018406a40998179011e0688093817802ec05cc09180c502ea05c803c0183⟩, ⟨0x34820f906082e00e0060,15,0x27c0800126015805dc0ba8172026605e40938078030605e00bb0173⟩, ⟨0xd2084001f20d806082e00a004d,55,0x8c01680d0006000f001d801d012800fc04c80f6022801980b3014902c005880600108009a02c80b581af02960540061013c02e805c40b7816e02f405dc0998179021a033c09380c6024603140ba817200f0060c03f808f034401b40d881b0035a05e00bb0173⟩, ⟨0x69042000f906082e00a004d,50,0x11804d005a00740c0806302a605800b1015d018604a8018009e01a00344045003b007800d00c380f40128049807e0125013406c8036807f036206c009180c5035a049c09e017402ea05c80bc017102de05b803c0183011e06880bb0173⟩, ⟨0x1a4108003801b208003c81c00c204d,28,0x2c4030c0c100d101140254045809401f4061c04b0036027805d00bc0079024603140ba817200f0060c048007f011e06880bb0173⟩, ⟨0x1a4108003641820b803801840a004d,41,0x88025403440450095011604a001d015402a4025004301870160049005900fb036804f00ba013300f0031803c80c502ea05c80c1807f0130024004781a2019c05e405701b302f005d80b98101⟩, ⟨0xd2084001820b803801840a004d,46,0x5780b201b406bc07880de02a005280af816002c405840af00c40178005006b81b50010000406c000c01b8036404c00ae0120040409d0174011e068806701b302f205e00bb0173018c01e409180c502ea05c803c0183⟩, ⟨0xd2089602000e106082e010e070,20,0x26806000be00c1021005ac038817702f005d80b9817102de05b80630079018a05d40b90183⟩, ⟨0x12c87c42000f107403601a80c906082e00e004d,5,0x1af02a005280b0815e⟩, ⟨0x348210006c0304170087038014009a040,35,0x46006500640100027000980bc018806e00040001036e035c06c000c019604e80ba013302f2023c0d100c600f2048c062817502e401e00c180ac036c05e00bb0173⟩, ⟨0x1a4108003601820b8038014009a040,36,0x23401ac051014902b603500ab813402c405840af017c018204200b5810301ac06e4080817702e205bc0b701a2018c01e4062817502e4060c08000ac036c05e00bb0173⟩, ⟨0xd2084001b00c105c01c00a004d,41,0xa002b4054007880e601c6037006c809401ac0118081804400e0016c03900710374040409f0174026204cc04781a2019c06cc0bc8079024603140ba817200f0060c08000ac036c05e00bb0173⟩, ⟨0x69042000c105c01c00a004d,38,0x3000c015c0328070001000040230010001801100bd816b00ba042004a00f40216049007d81bb015806d80630136027c05d003c0183011e068806701b302f205e00bb0173⟩, ⟨0xd2089601c20d9,10,0xb4810801e8042c07d817802ec05cc03c0183⟩, ⟨0x69044b80a804001e40e2068030016008802900c8050018006,10,0x2100b3008206100130047008a04dc09f0174⟩, ⟨0xd20897010007903401600aa038,14,0x6480b9012602cc02d005900b0032c09f017402f205e00bb0173⟩, ⟨0x348207903b819c0b00550268110072014,10,0x4000d0003602e402f013b02e805e00bb0173⟩, ⟨0x348225c07c03c41c20d006082e0158087038819c0aa04d,66,0x73017d0280056c0b181580286053c0a50142028204fc0a481480288051c0a2811001fe0158025805001700324065009300580700065813300f0021009e807100f2060c0b68100016406f40d3000801e8009c09f0174000400300df802a004205a806400bb02e205bc0b7017702ea05c806380ce02f205e00bb0173⟩, ⟨0x348225c08003841820b8056021c0a004d,59,0x1a002b0146005c013002580e7005e001c04080b701680704080813a00f001c40d58084027a01e40c181bd01e8009c09f0000001e05d00df0002005400840b500c8011c002004781a20002038000600b2034c02ec0b8816f02dc05dc0ba8172018e06f006701b302f205e00bb0173⟩, ⟨0xa603300fa07102a814009a006,5,0x13010a02000008008⟩, ⟨0xd2084001c20c105c021c0a004d,30,0xe1010802fc03280e1800c019604e80998179011e068804200bb02e205bc0b7017702ea05c809e8174011c069806381bc02f005d80b981b3⟩, ⟨0x69042000e106082e00a004d,45,0x10c0232007005f006a01da05a4041801e003a00840150098038806f4080010100f00434067017900e206ac04200bb02e205bc0b7017702ea05c809e8174011e068803c808e034c031c0de017802ec05cc0d98183⟩, ⟨0x348210006082e00a004d,29,0xc001000fc03980360158071404201a60176031c0de00ce036604f009e817402ee05d40b9017102de05b80bc8178011e06880bb0173⟩, ⟨0x2a108003c41d00e506683241880c10438184098021,13,0xe901b4038403d810802d200840120040021a048006c016c⟩, ⟨0x3482100070030410e07903881a0098045,33,0xb9012e032403a0091007a071c05a80b3001201dc09e013e02e801e003e000c015a04cc0bc80cb0120023c0d100ac02f005d80b98079030603200c480cf⟩, ⟨0x69041c00cd060821c0f207103401540a0020,38,0x6f00af029e0544071011c016a024806d8097010e022804e803700720324048803d007005c809e013e02e8048003c00ad026605e40658090015805e00bb017300f206240678183⟩, ⟨0x15084001e20e807283341920c10438184098021,2,0xe3811c⟩]
def os : List (Nat × Nat) := [(401,0x1a4108003c41aa086), (402,0x1af50e484001c20d806a834010e060), (403,0xd2084001e20d5), (404,0x69043900e806c03541a0087), (405,0xd2083c01d2050), (406,0x34820f007081c40c204d), (407,0xd2084001aa087), (408,0x34820f004001c409a029), (409,0x1a4112c87e02000d5), (410,0x1a410e484001aa040), (411,0xd2087242000d5), (412,0x690418008003780e005a020), (413,0x1a410800354180080), (414,0xd2084001aa080), (415,0xd2083301680a804302040e206f01c00b403200f), (416,0x1a4106602d815009804301b00b805001a80b405000f), (417,0xd2084001aa0b9), (418,0x69042000d5), (419,0x1af50fc84001b00d006082e00c0040), (420,0x69042000f906082e0102071), (421,0x7e03c210007c83a81d00d806082e0140040), (422,0x1a4112c82000e204d), (423,0x6bd44b01f808003e41d00e106c03401820b8), (424,0x34821f808003e41b00d006082e00e204d), (425,0x34820f906c82000aa04d), (426,0xd2087e02000f906082e00e204d), (427,0xd2089601a20cc04001540a004d), (428,0x1a4108003e41980c105c01c40a004d), (429,0xd2084001f20c105c01c40a004d), (430,0x348225808003e41b00c105c02000e0061), (431,0x2590e407102000f107403601a80c906082e00e004d), (432,0xd2084001f20c105c02000e004d), (433,0x34820f906082e00e0060), (434,0xd2084001f20d806082e00a004d), (435,0x69042000f906082e00a004d), (436,0x1a4108003801b208003c81c00c204d), (437,0x1a4108003641820b803801840a004d), (438,0xd2084001820b803801840a004d), (439,0xd2089602000e106082e010e070), (440,0x12c87c42000f107403601a80c906082e00e004d), (441,0x348210006c0304170087038014009a040), (442,0x1a4108003601820b8038014009a040), (443,0xd2084001b00c105c01c00a004d), (444,0x69042000c105c01c00a004d), (445,0xd2089601c20d9), (446,0x69044b80a804001e40e2068030016008802900c8050018006), (447,0xd20897010007903401600aa038), (448,0x348207903b819c0b00550268110072014), (449,0x348225c07c03c41c20d006082e0158087038819c0aa04d), (450,0x348225c08003841820b8056021c0a004d), (451,0xa603300fa07102a814009a006), (452,0xd2084001c20c105c021c0a004d), (453,0x69042000e106082e00a004d), (454,0x348210006082e00a004d), (455,0x2a108003c41d00e506683241880c10438184098021), (456,0x3482100070030410e07903881a0098045), (457,0x69041c00cd060821c0f207103401540a0020), (458,0x15084001e20e807283341920c10438184098021)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 401 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x27b93ac9ac4cd266132c9944c926413109864c025392949424652118fc87ca3d11df0eec7743b41bb0d7466e3361848c1c60630017b8a8c54229e0f9075032418809f84ac25012209004741c00d706a826412a08a02d015408404001900bc0560230110078022006 else (if page<2 then 0x5dc2ed5762ba95b02cd5584ac054029f14f6a7a52c28f947aa1d50928154049e04e126fd34299b4cb26212f49764ac255127c933492247923491948523d11e68e7437a1b0fe87e13bc9cfce787383949c84dee6f23789a5cce867131d98a0c0c5d62d61628aae501 else 0x7733b21d8cebc7473a0dce8e6c72fb949c78e2c715b7f1bf6df16f637a1b8adb06ceb62db14d886c2b611ae8d706b4b591ac6d3a69cb469a30d14689b4259f6ce967333859b6cd56673331992cc565eb1a98a6c4f616309183ebf95f0af65794bc75e1af0177abb9)) else (if page<5 then (if page<4 then 0x97f4b6e5792b2958cac25572a794fca6a503270901c7f62c115f8a6c52a29313e89cc4d22630f3876c3ae1d30e187043761ad0d1865c2ea15908183fc1f60ad054827408202b0137fbbfcdfd4fe07ea3f39f8efa17ce3e3df1cf8d7bcbda1ec2f517a1bcc9e36f14 else 0xb68db26d6b69cb3e59aac9562bb0557debc35e0aed573ab8958eab4d592abd55aaa7d4fea7951ca8d5442a1f50ea855426a0d505a72d3669a94d1a58529a93949ba4d51fe8fb472a35d19e8b744ba2450f685b428a044ffa7f13f79f24f5e7a93cd9da4e0e6a1311) else (if page<6 then 0xc72e38b17b883c125f1ef877c0bdfdefaf7b7bcbdddeeaf6f7b6bdaded2f597abbd4de92f4779cbcdde6af31797bc8de2ef15789bc45e1ef0d774bb9ddc6ee1769bb25d52e9d74bba3dcfee75739b9c5cdee6d735b96dcaae51727b935c96e49723b885c2ee0b6e0 else 0x1bb2dd86ebf757ba8dceee53701b61dafed7b6bbb47d9a6b3b2758ef))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 59, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 379) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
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
theorem origin2Pg379 : ∀ k : Fin 1, 6159 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 6209 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (379+k.val)-6159) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 380) : 6159 ≤ seedRef (i) ∧ seedRef (i) < 6209 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-6159) := by
  have h := origin2Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6159 ≤ i) (hi : i < 6209) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-6159) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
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
  simpa only [show 6159+(i-6159)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-6159) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg380 : ∀ k : Fin 2, 6271 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 6334 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (380+k.val)-6271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 382) : 6271 ≤ seedRef (i) ∧ seedRef (i) < 6334 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6271) := by
  have h := origin4Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6271 ≤ i) (hi : i < 6334) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6271) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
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
theorem origin5Pg382 : ∀ k : Fin 3, 6334 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 6395 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (382+k.val)-6334) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 385) : 6334 ≤ seedRef (i) ∧ seedRef (i) < 6395 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6334) := by
  have h := origin5Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6334 ≤ i) (hi : i < 6395) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6334) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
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
theorem origin7Pg385 : ∀ k : Fin 1, 6455 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 6521 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (385+k.val)-6455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 386) : 6455 ≤ seedRef (i) ∧ seedRef (i) < 6521 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6455) := by
  have h := origin7Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6455 ≤ i) (hi : i < 6521) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6455+(i-6455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg386 : ∀ k : Fin 1, 6840 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 6882 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (386+k.val)-6840) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 387) : 6840 ≤ seedRef (i) ∧ seedRef (i) < 6882 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6840) := by
  have h := origin13Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6840 ≤ i) (hi : i < 6882) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6840) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 6840+(i-6840)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6840) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg387 : ∀ k : Fin 2, 6939 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 6991 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (387+k.val)-6939) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 389) : 6939 ≤ seedRef (i) ∧ seedRef (i) < 6991 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-6939) := by
  have h := origin15Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6939 ≤ i) (hi : i < 6991) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-6939) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 6939+(i-6939)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-6939) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg389 : ∀ k : Fin 5, 6991 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 7046 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (389+k.val)-6991) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 394) : 6991 ≤ seedRef (i) ∧ seedRef (i) < 7046 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (i)-6991) := by
  have h := origin16Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6991 ≤ i) (hi : i < 7046) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (i-6991) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 6991+(i-6991)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt16 (i-6991) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg394 : ∀ k : Fin 7, 7046 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 7091 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17) (seedRef (394+k.val)-7046) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 401) : 7046 ≤ seedRef (i) ∧ seedRef (i) < 7091 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17) (seedRef (i)-7046) := by
  have h := origin17Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7046 ≤ i) (hi : i < 7091) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17) (i-7046) := by
  simpa only [show 7046+(i-7046)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt17 (i-7046) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7091, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs385 : i < 385
  · by_cases hs380 : i < 380
    · by_cases hs379 : i < 379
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
    · by_cases hs382 : i < 382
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
  · by_cases hs387 : i < 387
    · by_cases hs386 : i < 386
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs389 : i < 389
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs394 : i < 394
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh18]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State18]
  by_cases h : i<7091
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7091 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7091) hj
    change Sat f (wantedMask (i-7091))
    rw [q]
    exact outGood f good _ hj
