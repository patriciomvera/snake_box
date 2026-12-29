import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c0a002d014808001c005, 0xdeb89700d005502480b4032005, 0x5200d005802a8140092005, 0x5200f206502c0140092005, 0x2900680308154092005, 0x2b806402e007, 0x5200ce06102480a4032007, 0x27812408e007, 0x33812408e007, 0x8c016007002000c8058028008, 0x9401a007003501680a404c008, 0x679823009803c8154070008, 0x5200d00580280124088008, 0x5200e206802c0124088008, 0x5200d0058028012408c008, 0x5200ce05802a8134092008, 0x4b015803c01680a804800c, 0x4b015806c01e00b404800c, 0x9602b00fa06501a80c005a00c, 0x4200d, 0xa200d, 0x11a00d, 0x11e00f, 0x2a8074032015, 0x9703300f507083601800b804c82200c0018, 0x19807083601aa0b804e8264110018, 0x3a01b00d706a82e01600a90518280132018, 0x6798142018, 0x492018, 0x3e414605702480e4040019, 0x6798042019, 0x2080e4052019, 0x3c80e4052019, 0x2c8154092019, 0x308164092019, 0x3c8164092019, 0xd7a6a6c2900d606701a0092019, 0x4b824803000f405a01d, 0xb003800c205c02b815409e020, 0xb003800fa06102f01600a0020, 0x62021, 0xa2021, 0x1a80b4052025, 0x3380bc052027, 0x19c08e027, 0x1dc0ce027, 0x33cc1a805c028c132028, 0x3500e805c02a4146028, 0x4b2028, 0x1c80dc06a029, 0x5e00fe079032816006a029, 0xd6385201ac0d40518184092029, 0x28c0d2029, 0x4a805c02b, 0x6b01d80ad055029011802c, 0x684815802c, 0x4ba02c, 0x97006202d, 0xd8583f41e00a303c81a00a002d, 0xd646a6c2980cc03281840aa02d, 0x2040e2031, 0x1f40da06b03280f806a02e016a0b0056828c130034, 0x4ca034, 0x3c81d40aa035, 0x68f816c036, 0x2f007903981a00b0038, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x25c12401e40c0039, 0x2040fa03d, 0x1a9c0640300090040, 0xfc06002a40fe040, 0x7e03000fe040, 0xd4d030010c040, 0x1b0b05182040c2041, 0x1b0b05182040e2041, 0x36160e607202040f2041, 0x1b0b078028c102041, 0x328154092045, 0x33813c092047, 0xdeb83c019c071033813c09a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x2c815c0aa049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81640ae049, 0x3c81a40ca049, 0x3c81a40ce049, 0x1b0b05181c40d2049, 0x2c4152049, 0x2d807c03801b40c804c, 0x3c210007883901c20cf066832015a0a905002200e004c, 0x3981c407603901a00cd065032011804c, 0x1ad07603901a00ce066832011804c, 0x23007603901a00ce066832011804c, 0x4420ec07203701a80d0066832011804c, 0xd646a6c19804c, 0x6bd358e2210fc07c02000f907903c41d40e807303901920b804301c009e04d, 0xd646a6c19c04e, 0x30817c0ae04f, 0x12c05c01e007d03c81c40d0050, 0x1a2051, 0x35e9ac707083640ac054, 0xd7a6b1c1a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x1b2059, 0x2040fa05d, 0x1fe0f907883a01c20d805c02800e0060, 0xdb387c01fa0f907403841b00d005c028c0e0060, 0x22d08003841b80d80680248114060, 0x2000f907403841aa0cd05c02d4140060, 0x4001fa0f907403841b00d506802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0x33cc1e008003841b00d706a8340140060, 0xf004001c20de06e0340140060, 0xd8588b44460f906c0334146060, 0x1b6711684001c20d806a8340146060, 0x1b67d8588b42000d806a8340146060, 0xd858380146060, 0x26412e0920180060, 0x1b0b05182040e2061, 0x36160e607202040e2061, 0x36160e607202040f2061, 0x9601c2061, 0xd85828c0cc064, 0x1d2069, 0x2040fa06d, 0x1b6708003e41e20ed07403601920b8054828c110070, 0x4001e20ec07403401700a90530290110070, 0x8003c41d80c905c02a4146070, 0xf803fc1e20e806682c015a070, 0x4b02280f803e41e40f10740334160070, 0x12c07c02000f10740334160070, 0xd8589904b02480f804001e40f10740340160070, 0x23007903c41dc0ea0740384160070, 0x6d9c162070, 0x1b6711603e41e40e806c0340170070, 0xdb387c02000f2074033c19a070, 0x7c02000ff07883a019e070, 0x7c02000f107703b01a0070, 0x6d9c1e0070, 0x542070, 0x1b0b05182040f2071, 0x36160e607202040f2071, 0x1b0b07882d01520a30500264102071, 0x1b6707e03c80f8072, 0x2040fa075, 0x1ac70d403e41700b0054828c132078, 0x1b0b07c03981c8078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0x202081, 0x3901c607403981a00ce0648310110086, 0x6082e0152086, 0xd4d02e0152086, 0xd8502e0152086, 0x38c0e606b033818e086, 0x146087, 0x8801a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x2000f907a03a01b00b805802a4146088, 0x6a01d00b805802a4146088, 0x11803a01c80d0066032418c088, 0x11e089, 0x2a4132089, 0x142089, 0x324152089, 0x14608b, 0x6b01d80bc05802b414608c, 0x33413a08d, 0x33415a08d, 0x1a208d, 0x33c13e08f, 0x77833c19608f, 0x77837c19e08f, 0x146093, 0x492098, 0xfd07c8364146099, 0x7c8364192099, 0x7083641aa099, 0x7c83641aa099, 0x7083641ae099, 0x7c83641ae099, 0x7c83841b2099, 0x679813c09c, 0x3780fc06002f416809c, 0x6b01fa0ec05802b414609d, 0x70837419a09d, 0x70837c19e09f, 0xf004001c20de06e03601a00a0, 0x14a0a3, 0x14e0a3, 0x6a01f20c905c02c01520a3, 0x3c41b00c906202e01520a3, 0x15004001e20ec06482e01520a3, 0x1560a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x6d9b6160a3, 0x6a01e20c905c02a414c0a4, 0x4b20a8, 0x15007c02000fd078832415a0a9, 0x3a41620a9, 0x3c41620a9, 0x7201d00d806803241880a9, 0x7883a41920a9, 0x4ba0ac, 0x7883b419a0ad, 0xfc04001f20e806c03541700b5, 0x7c83d41aa0b5, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1c407203501980c5, 0x1c407203641980c5, 0x76837419a0c5, 0x77837c19e0c7, 0x3841a20c9, 0x3c41a20c9, 0x7c83841b20c9, 0x3d80fc07803b41c80cc, 0x3841a20cd, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0xa803e010007e83c41d00cd, 0x7e83c41da0cd, 0x3841a20cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x3f41da0dd, 0x3fc1de0df, 0xdeb6c2c1cc0e4, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x43212b, 0x37ae12d, 0x37ae149, 0x37ae14d, 0x37ae161, 0x43016d, 0x37ae171, 0x37ae179, 0x442195, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4581ad, 0x4621ad, 0x4421b5, 0x4421bd, 0x4421c5, 0x45a1c5, 0x43a1c7, 0x45a1c9, 0x45a1cd, 0x4401e1, 0x45a1e1, 0x4601e1, 0x4421ed, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4501f9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0xc004, 0x663413801c, 0x2180c2021, 0xc004, 0x26010c018, 0x92009, 0x218082021, 0x218042019, 0xcc686601ae0d505c0264110018, 0xd4e68fc180040, 0x66341c20a1, 0x6f5c4620e0068028011c061, 0xc00540218080028, 0x23009804301840ae038, 0xc005a0218080034, 0xc80600218090040, 0x6c2c2900a3030815c092029, 0x23009804301e40b0035, 0x6f5c13008602c00d4060029, 0x6c2c1500a303400e005a029, 0x1bd703281600a004901c00c0052020, 0x46013008602b8124070020, 0x9702300e004c02180b0040, 0x46013008602c0154070020, 0x12e04601300860300160080019, 0x46013008602c010406a019, 0x96014602c, 0xe60720380180021, 0x1700a605201e00cc03881a00ca0500278134092008, 0x1b0b0a403981c806802c0134092008, 0xd6383e41b20c00518104070020, 0x1b0b07e83e41d00d805c028c102041, 0x6c2c3520fd07c83a01b00b805802b4146060, 0x1a807c83a01700b0054828c082039, 0x6d9f58e1f808003e41e40e806c02e00ac054, 0x4001f20e805c02c01520a30300164092019, 0xd403a01700a90518180090040, 0x3617a9b0708344146079, 0x36160e906002a410c041, 0x5c02a4146080, 0x36160e9054828c102061, 0xe905c02a4146078, 0x11808003f41e20e907083601a00cd054828c11807903801800b004c, 0xe906c02e01520a302c0130040019, 0x1f80e905c02a414608c02c0130040019, 0x353614808c04001fa0f107083641a00c806002c015a0a304601e40d006002c0130080019]
def ts : List Step := [⟨0xe905c02a414608c02c0130040019,47,0x2d404780760148047408c8062004802ac05d00bc028c03640ad80ee01d8056807e010001f4027404080d50270033c0a9807a02ac011806c00900126055c0aa80cc0196034409501540142027c03180a0014604b00680159⟩, ⟨0x7482e01520a302c0130040019,49,0x5001204c400b8001004001a80360030017402f00930146025e00dc06c80b0016205700ac80cf025203f007d0081025004dc03d0156012204cc02300d80120024c0ab81550198032c068812a02a8028404f80630140028c09600d0⟩, ⟨0x3617a1212403341800a304682040f20680300160098008,34,0x7f0035020600ac02e808000640270041001000220028015003e00600094022007b024c04bc01b80d9016002c400a80cf01fa03fc08280fa0122024c06600cb⟩, ⟨0x3617ac708003a41a00cd054828c13208c03e01e40e006002c0130070035,19,0x1a805d003f02b0010c04a809c019c034007e007a012003440208081020a03e806600cb⟩, ⟨0xd85eb1c4900e906803341800ac054828c13208103c8160098020,44,0x284020000a002d002201080410096008a057c005002a007c00c0022007b024c00e401b80d901fa03fc08280fa013a02440af0133008c036004800930198032c0688156025004dc0aa00a3025404b00680081⟩, ⟨0x35a10007883b01c80d006683201600a004602200e004c,10,0x5a008f00be04840528115023001800888110⟩, ⟨0x33cc1e00d604001fa0ec070834019e0cd05802b4146060,7,0x30c05f8076018203b009c00cf⟩, ⟨0x1b67cf304001c20d006783341900b005682a414608c04401c00c004c,19,0x2cc05280bf02400308047807601e203c007d816200bc03380b080da012004e006780cb⟩, ⟨0x3a41700a90518160098020,56,0x25c00000038016005c0038053010e00a201840328163006c058406d016002bc02ac099001c02ba03140650129020003e804e808101aa049c09401370270033c0a9807a02ac04cc02300d80120024c0ab81550198032c068812a02a8028404f80630140028c09600d0⟩, ⟨0xd85828c0f2058028013c092047,9,0x302620200003804f020003e806600cb⟩, ⟨0x1d20b8054828c0b004c,59,0x200009002c02be002801f0030008801ec093003701b2058c032816501560578099001c001c007800980290050059009480fd01fe040007d009d010203540938128026e054c03d0156012204cc02300d80120024c0ab81550198032c068812a02a8028404f80630140028c09600d0⟩, ⟨0xe905c02a4146059,39,0x42008d813600ea02ac036006a0264016002b002300da04a404e8127025004dc09c00cf02a601e80ab00a0008c0360048009302ae055406600cb01a204a809600d002a8028404f80a3⟩, ⟨0x7482e01520a3,23,0x5980a581670266011806c00900126055c0aa0081025404b0068009f01a2040007d00a1014603300658155⟩, ⟨0x6c2c146079034016009e049,8,0x1c0594028810001f403300658133⟩, ⟨0x7c41700a905181e40b0049,51,0x1e4034803d0286002c09e00d9004004d409f8146026402ac054002f021c0488089010f020c0484090011d0252028007e00fa013a05a004d008b01e4024004980d100f401f80938128026e013006580a10198055404f80a3025404b00680133⟩, ⟨0x6c2f5361f008003a019a0a303c81c00b0049,12,0x6805a4018006501100234067012c01a0022c04800d1⟩, ⟨0x1700a905181e40b0049,21,0x8000b201680a5806302d605a8099812c01a0028008000fa013a05a004981550198028405180cb⟩, ⟨0xcf307803901c60e204001d00e106803381980c9063828c110060,10,0x3a80e101c4028804f00cb0146033009c00cf⟩, ⟨0x36cf9e611807c03c01c80e307102000ed07403841980c905182200e0060,16,0x1f001d807d80e4011c05b405480cb01e404e0067808a01200338066808b⟩, ⟨0xb8054828c0f2058,51,0x1d807180f9013c03ec04680ee02dc022808f011a022e045808a010e02160434084810a019202b40a9013d02d8049c09c00f2025001e8048008b012204dc03f00930098032c06600cd019c033c095012c01a0027c06880a1014602740aa8168⟩, ⟨0xd8588b44460f90668324146060,3,0x39c03b807a⟩, ⟨0x7883341700a90518160090040,29,0x14401b202e407380da0106021403e01700216043406900ad027a0314063009f01a203f007d009d02aa05a004c016f0196033005080a3⟩, ⟨0x3617ac711686a41f20f107403341800b005181c00c0041,14,0x99001f006002f80a6008700ee0478086010b019c04d0051807a⟩, ⟨0x11683c419a0b8054828c0b0041,29,0x6a00f005140a6014f012e05c8068009f01a204a405000fc01f402740b4009802de032c06600d601d404d0025807a0094055405080a3⟩, ⟨0x3c419a0b8054828c0b0048,23,0x5300a7808c021a05cc025813402e203a806b00ce013e034409480a002aa05a004c016f0196033005080a3⟩, ⟨0x19a0b8054828c0b0048,21,0x7702160434073815200f404f403e804d012005d004f80d102aa05a004c016f0196033005080a3⟩, ⟨0x361622d08003e41d00cc06482a4146060,10,0x7080d700f0039c072807a0196034408b8115⟩, ⟨0x1a907c83241700ad054828c0e004d,26,0x6a00fb011c01940320125023c0438085810a0196033006680ce0258034009480a0013a05540b400910120034405080a3⟩, ⟨0x6482e01520a3038016009a040,23,0x31c0bb80d9028802e40738083010a024004580d101f803e804e815502d002600b780cb0198028405180ad⟩, ⟨0x1700a90518160090040,21,0x10d02ec054803e8178027a027c04e815502d002600b780cb0198028403181750140028c09600d0⟩, ⟨0x1f20c905c02a4146041,14,0x4180e7010a02b4068809d02d0012c026807a0094055405080a3⟩, ⟨0x1f20d805c02a4146041,15,0x3ec037814d019c03440b4004b009a04e003d004a02aa028405180cf⟩, ⟨0xb8054828c0b0041,36,0x11200c008f003e003e042c0a38132016e053c05f014c02f603c803d008b009a01280258134019c027c0688129014003f007d009d02aa05a004c016f0196033005080a3⟩, ⟨0xd6384601f20e106c828c0b0049,11,0x740a2813500d404c803600f4017c03d805180d0⟩, ⟨0x1b0bd4d833014606102c015409202d,12,0x100003c01d806302580340080010101f403300658133⟩, ⟨0x1b670f804001e40e806682c015a070,5,0xfb010c03b40488090⟩, ⟨0x7003341700b005682a4146070,22,0x9c80ac01540484042017f01b403a806280c6019c03e806600cb013a05540b4009001a201e805080a3⟩, ⟨0x3641700a905182600e0058,29,0x1d027601b0079806a02fc060006c8038028804c8068005c00f405240be817902f802600b780fc01f4028409480a00198027c05180cb⟩, ⟨0x1b20b8054828c0e0058,42,0x328026011c01b808f009b00d8042c035004701f602f404b80bb017006040a4807a02fa033809600d0013e04a405000fc020403e804e815502d002600b780cb019801700bc817c0120034405080a3⟩, ⟨0x1b0bd4d89603520f907402c014607003081600aa049,9,0x17e010e0520067009001a2043008f010b⟩, ⟨0xd482e01520a303801840b0055,38,0x7680fb00c603780a58033006800c00c18125023c043808580ce0258034009480a0020003e804e815502d002600b780cb019804cc02e017902f8024404800d10142028c0c1006b⟩, ⟨0x6a01c00b8054828c0e0058,26,0xc000d9028803f004b805c025202600b78063029600d00178168026605e40be010001f4028406600cb0140028c09600d0⟩, ⟨0x2e01520a303801840b0055,27,0x180400131009c001000601320068025c017818400a404a4050010001f405a004c016f0196033005080a3026601700bc817c⟩, ⟨0x3e41b00b8054828c0e0060,15,0x47c038007401f601bc079013800f4033806781680120034405080a3⟩, ⟨0x1c20b8054828c0e0058,46,0x7d80f701da031008f80eb0246018c0a8006c029604f801a011a0060023003f80f202700338067812c020003e804e815502d004cc0bc817c01220240068806a030c061c0c1009802de032c06600a10252028005180d0⟩, ⟨0xb8054828c0e0058,43,0x19801380650136023802380fb01ea054006f8125023c04380858185031001a80c300520260061c0c10090019c04b0068009f01a204a4050010201f402740aa8168013005bc06580cc0142028c0bc817c⟩, ⟨0xd505c02a4146058,40,0x280025c017813c021a01c803c809f01a202740b4005c007804e0067817d013005bc07e012901d2018c0a5805b026605e40be010001f4028009600d000f401f40c480cc02aa032c05080a3⟩, ⟨0x5c02a4146058,24,0x100200098804e000401a80c5000e001a014c02d8189026605e40be00d00252028008000fa0142028c06600cb⟩, ⟨0x1700a905181c40aa049,36,0x29c03ec06c80de00300494083810e021a029c04b80ab00d804c802a002100b80338068009f01a204a4050009d02d001b40c58098012401e803e80cc02aa032c05080a3⟩, ⟨0x1700a905181c40aa040,18,0xb80176021604340a9013d0318026003e809201960330050809f014602740aa8168⟩, ⟨0x1a80c905c02a4146070,30,0x3880e300f4038403f0114013204340850083019003980690085015a032c05700b6018a0318066009d02aa05a0036818b0120034405080a3⟩, ⟨0xb8054828c0aa040,18,0xc3809800aa0158023018e031a032c066012a02580340050809f014601b40c5806b⟩, ⟨0x5c02a4146041,10,0x4c017b0098032c06600a101460554036818b⟩, ⟨0x5c02a4146079,28,0x264008c05581520150043403c015300f4022c03f00930196033006880a1013a05540b4006d031601a80c781900252028005180d0⟩, ⟨0xb8054828c0e0049,30,0xd006c003604c802b802202d001a80c781290140049c09401370320027c095012c01a0022c068818700da062c04c01910196033005080a3⟩, ⟨0x5c02a4146070,20,0x1060214056813d0324024004f80d1013a05540b4006d0316064004c01910196033005080a3⟩, ⟨0x5c02a4146048,25,0x79021a03940a9013d013e034404e816800da062c035018f032004a405000d000f401f40c980cc02aa032c05080a3⟩, ⟨0x2e01520a3,50,0x5780d9018003a005900180032025003b8078020e0470089810f01ea0370085810d0214029c04b80ab0264054402e0194027001e803e819301300644035018f032001b40c58168013a055409480d10140027c05080cb0146033006780d0⟩, ⟨0x6d9f5360e1068828c0d0049,19,0x2000a5005000c6019404800e901de03c8034012c01a004cc0800101020804b40958129⟩, ⟨0xdb384001f20e806c03541a00c005c028c0c0040,28,0x80037401880fb027801cc06d80e0019c04dc095012c01a0050401a013a0290034c0ca813800f4033c0920079025604a402480a3⟩, ⟨0x4b0170078030014607903881a00a0040,11,0x12004e003a00ce032c0660148025604a402480a3⟩]
def os : List (Nat × Nat) := [(348,0xe905c02a414608c02c0130040019), (349,0x7482e01520a302c0130040019), (350,0x3617a1212403341800a304682040f20680300160098008), (351,0x3617ac708003a41a00cd054828c13208c03e01e40e006002c0130070035), (352,0xd85eb1c4900e906803341800ac054828c13208103c8160098020), (353,0x35a10007883b01c80d006683201600a004602200e004c), (354,0x33cc1e00d604001fa0ec070834019e0cd05802b4146060), (355,0x1b67cf304001c20d006783341900b005682a414608c04401c00c004c), (356,0x3a41700a90518160098020), (357,0xd85828c0f2058028013c092047), (358,0x1d20b8054828c0b004c), (359,0xe905c02a4146059), (360,0x7482e01520a3), (361,0x6c2c146079034016009e049), (362,0x7c41700a905181e40b0049), (363,0x6c2f5361f008003a019a0a303c81c00b0049), (364,0x1700a905181e40b0049), (365,0xcf307803901c60e204001d00e106803381980c9063828c110060), (366,0x36cf9e611807c03c01c80e307102000ed07403841980c905182200e0060), (367,0xb8054828c0f2058), (368,0xd8588b44460f90668324146060), (369,0x7883341700a90518160090040), (370,0x3617ac711686a41f20f107403341800b005181c00c0041), (371,0x11683c419a0b8054828c0b0041), (372,0x3c419a0b8054828c0b0048), (373,0x19a0b8054828c0b0048), (374,0x361622d08003e41d00cc06482a4146060), (375,0x1a907c83241700ad054828c0e004d), (376,0x6482e01520a3038016009a040), (377,0x1700a90518160090040), (378,0x1f20c905c02a4146041), (379,0x1f20d805c02a4146041), (380,0xb8054828c0b0041), (381,0xd6384601f20e106c828c0b0049), (382,0x1b0bd4d833014606102c015409202d), (383,0x1b670f804001e40e806682c015a070), (384,0x7003341700b005682a4146070), (385,0x3641700a905182600e0058), (386,0x1b20b8054828c0e0058), (387,0x1b0bd4d89603520f907402c014607003081600aa049), (388,0xd482e01520a303801840b0055), (389,0x6a01c00b8054828c0e0058), (390,0x2e01520a303801840b0055), (391,0x3e41b00b8054828c0e0060), (392,0x1c20b8054828c0e0058), (393,0xb8054828c0e0058), (394,0xd505c02a4146058), (395,0x5c02a4146058), (396,0x1700a905181c40aa049), (397,0x1700a905181c40aa040), (398,0x1a80c905c02a4146070), (399,0xb8054828c0aa040), (400,0x5c02a4146041), (401,0x5c02a4146079), (402,0xb8054828c0e0049), (403,0x5c02a4146070), (404,0x5c02a4146048), (405,0x2e01520a3), (406,0x6d9f5360e1068828c0d0049), (407,0xdb384001f20e806c03541a00c005c028c0c0040), (408,0x4b0170078030014607903881a00a0040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 348 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x249091023b889c1fd87f51edc7ac1ea078e1db47571c886e21b646ae1a806991998663191c616170c5a51644587138848f1228488121843410c8420102c3e90f9c3df0f2c37f0ba42ab093824d08d821b08442050678193064018c060c16704740dc03680c9030807901e0076013403a else (if page<2 then 0x3994e4238e4e373838e023800dff37f8dfd37d0dea3790dde3720dac36a4d8135dcd493514d3334b4d0f3358ca73274c2d309cc023004c002ff8bd82f48bab2e80b992e54b812e00b7f2df8b7d2dd8b752dc4b6d2cfcb212bb8ae82b60ac92998a64298ca3d287c9a5260498025fc949 else 0x4ba52e44b8d2e24b852e04b792bc4a9d20c480d20247e11d4471d1b94695198460117d45ed17445a914c452d13144c112d43c106e4195064418d03940d501d4069018405500b3ff4fed3f64fbe3eecfba3ed8fb43e94f923e3cf813decf783dd0f703dbcf5b3d34f363cd4f0e3bb8e81)) else (if page<4 then 0x590563a58d162157f95bb568559e563558b562158255fd57055a5566558555e55715585555553554954c54e553354c951e541950354094a8529949b523947551ad433508940d4ffd3e64f953e44f7d3814df937d4de93794ddd3764dd53654d913634d893614d813304c8d3054be92ee else (if page<5 then 0x64098f763818db63618d56335890622988761d986a6199861615585060d982a5fe97ef5fb97ed5fb17e85f997d55f217c75f197b85edd7b65ed57b45ecd7a75e7d79e5e6d7705d9175a5d617555d117365ca17275c9171c5c6d71a5c657185c5d70c5c2d6fc5bd16e05b4d6c75a55688 else 0x6abdaad6aa5aa76a79a866a15a8269f1a7869b1a6268fda3c68d19ac666598f65f19546541947650594064bd917642d904))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 46, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 302) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg302 : ∀ k : Fin 31, 6176 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 6576 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (302+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 333) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg333 : ∀ k : Fin 3, 6658 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 6733 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (333+k.val)-6658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 336) : 6658 ≤ seedRef (i) ∧ seedRef (i) < 6733 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6658) := by
  have h := origin4Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6658 ≤ i) (hi : i < 6733) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6658) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6658+(i-6658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg336 : ∀ k : Fin 4, 6733 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 6785 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (336+k.val)-6733) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 340) : 6733 ≤ seedRef (i) ∧ seedRef (i) < 6785 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6733) := by
  have h := origin5Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6733 ≤ i) (hi : i < 6785) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6733) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6733+(i-6733)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6733) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg340 : ∀ k : Fin 8, 6785 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 6832 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (340+k.val)-6785) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 348) : 6785 ≤ seedRef (i) ∧ seedRef (i) < 6832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6785) := by
  have h := origin6Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6785 ≤ i) (hi : i < 6832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6785) := by
  simpa only [show 6785+(i-6785)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6785) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6832, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs333 : i < 333
  · by_cases hs302 : i < 302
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
  · by_cases hs336 : i < 336
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs340 : i < 340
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<6832
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6832 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6832) hj
    change Sat f (wantedMask (i-6832))
    rw [q]
    exact outGood f good _ hj
