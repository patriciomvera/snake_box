import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x13401a006, 0x22c03600f006002e006, 0x2a813408a006, 0xf806402e007, 0x10e007, 0xdeb813c09a030010007c018008, 0x32009, 0xa2009, 0x26010c009, 0xd2087802000d806602800e206002e011005a00c, 0xa603300d805c028013408800c, 0x13405a00d, 0xa200d, 0xa703380dc05e028013c08c00e, 0x4200f, 0x6f5c0aa04d01e008003a014, 0x6f5c0aa04d02080b403a014, 0x2c8154032015, 0x35920d4040016003a015, 0x3a81740aa015, 0x12a015, 0x46013005501c0080032016, 0x5580ec05e02b814808c016, 0x5580ec05e02c015c08c016, 0x6f5c0a0030016807c032017, 0xfc03e017, 0x6601700a004c82200b2017, 0x1c906c03401600a2050022010c018, 0x26010c018, 0xcc03601700a004c8250110018, 0x6630130018, 0x384142018, 0x492018, 0x6f5c0aa04d02080b403a019, 0x37afaf506002180aa04101c00b403c019, 0x1a41067033015a06e02f01700aa04602200b4040019, 0x46013005802a80e0040019, 0xa0030010c08003f810406a019, 0x4901180308154070019, 0x3c8104072019, 0x25c1240180072019, 0xdb383e01800800340160082019, 0x5801c0080030815409a019, 0x2c815c0aa019, 0x3081640aa019, 0x3c81640aa019, 0x21803c01c, 0x82403c01c, 0x86403c01c, 0x2080f405a01d, 0x3e810407a01d, 0x4900e0060010407a01d, 0x663413c01e, 0x69042800c003080e005a01f, 0x2080fc06e01f, 0x30817c09e01f, 0x13e01f, 0xa003000fe07102080e005e020, 0xd20850018008003e80e006a020, 0x97428008003c810406a020, 0x50018004101f00f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0x1af50a0038018005f02c0104070020, 0x46013008602c0154070020, 0x50018008002080f8078020, 0x124050018007d030010407a020, 0x12c0500100079036810407c020, 0x25c124050018008003e8180082020, 0xb00380100079030815409a020, 0xb0038010006102f01540a0020, 0x69041c00cd060821c0f207103401540a0020, 0xb003800fe079030815c0a0020, 0xb0038010006102f01700a0020, 0x6bd42c00e003881700b0020, 0x6d9f53a16007883b41c00ad04001840b0020, 0x1bd7d7a83c01c008003881a00b0020, 0x184082021, 0x218082021, 0xa2021, 0x2600c2021, 0x5680f405a025, 0x248060018007a025, 0x5c02a410e028, 0x101078838410e028, 0x19e8cc682a0144028, 0x4b2028, 0x3c8104072029, 0xdebebd44900f00700300082029, 0xd7a89202e00f0054820009a029, 0xd7a81e40d2029, 0x7882c405c02c, 0x2d807c03801b40c802c, 0xd0a679c15802c, 0x4ba02c, 0xa0030010006102080e006a02d, 0x500180079030810406a02d, 0x1b67cc68500180080039010407002d, 0x69042800c003e818407002d, 0xdeb81f40e806c030815408202d, 0x68541800b404001e40c202d, 0x3e81c40da02d, 0x1af5d4e85c01e00e6064831410002d, 0x2580b803c010007d03881a00a0030, 0xb802000e206e03601a00c2030, 0x82031, 0x5b02d006c034, 0x17403a817408a034, 0x4ca034, 0x2080f4072035, 0x3c8104072035, 0x685416c036, 0x69042800c003f8184070037, 0x3f810407e037, 0x690410007903401600aa038, 0x5e010007903b01d00b0038, 0x69044900c004302000c0038, 0x6081e4082039, 0x1a4107381e4082039, 0x9240b2039, 0x6002180f2039, 0x4c825c12403800f2039, 0x172039, 0x6f5c10007d03a01b00b803c, 0x69044b2080038818407e03d, 0x9740da03d, 0x6f5c10007f03b01b80bc03e, 0x1fc0be03f, 0x1fc0ee03f, 0x17e03f, 0x6904180040, 0x5c01e007103701a00c2041, 0x1b6704081c80e2041, 0x1b93d2082040e2041, 0xd7a82040f2041, 0x18a045, 0x18e047, 0x6904190048, 0x3482049, 0x2000f107403341920c4056821c0e004c, 0x1d00e506683241600ad050023810e04c, 0xa804c8258124023c10e04c, 0x8841d80ce066831011204c, 0x1a9d0e603c41b80d006202b411804c, 0x6a7419804c, 0x14409e04d, 0x12405c0100079038819c09e04d, 0x5c01e0080038819c09e04d, 0xd2089601a20cc04001540a004d, 0x1c40a204d, 0x1a4112c82000e204d, 0x6a7419c04e, 0x1840a204f, 0x3f81840be04f, 0x3f81bc0ce04f, 0x35ea0f004001c40d004f, 0x5c01e008003f81c40d804f, 0x69041d2050, 0xd2087802000d805001c40c0051, 0x1c40c2051, 0x1b671320920162051, 0x1a2051, 0x2c815c0aa053, 0x6b241a8054, 0x3081640ae055, 0x3c81640ae055, 0x3081740b2055, 0x3c81840b2055, 0x35eb98d030817c0ba055, 0x3e81840ba055, 0xd2083841b208003c81a00c0055, 0x3c81d40ca055, 0x3e81d40ca055, 0x1aa055, 0x6b241ac056, 0x3c81dc0ce057, 0x5801c008003081780b8058, 0x510218100058, 0x6c2f5eba4112e03e41e20b805481e00e0059, 0x1ba05d, 0x1fc0de05f, 0x1be05f, 0xdb3ec2f4820f907903a01c20d805c02800e0060, 0x69042000f906c03580e0060, 0x44221d0f004001f80e507083501a00cc050027010e060, 0x69042000e806c033410e060, 0x22d08003841b80d80680248114060, 0xff07c83a01c20d706802e0140060, 0x4001f20f607403841b80d806802e0140060, 0xe484001f20f207503a01c20d806802e0140060, 0xdb387c42000f907903a01c20d806802e0140060, 0x8a02000f907a03a01c20d7068031c140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x2a012e03e4172060, 0x26412e0920180060, 0x6bd41c0060, 0xd208300102061, 0x6f5c4620e0068028011c061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0x69041d2061, 0x6bd40cc064, 0x8083c4162064, 0x6bd41c8064, 0x1b40d2065, 0x6bd41cc065, 0x6bd41cc066, 0x3f81c40de067, 0x1ce067, 0x3617a41d1f83e00e2069, 0xd2089700f2069, 0x1d2069, 0x1e108003c81e20ea07403981b00c90580288110070, 0xd7ae8fc3e00f1074038415a070, 0xd7a87c02000f10740334160070, 0xf803fc1e20ec0740340160070, 0x6d9c162070, 0x1b6711603e41e40e806c0340170070, 0xd7a8404182070, 0x6d9c3e0100074039419a070, 0xd2087c02000e806f83741a0070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0xd63e9041e0070, 0x6d9c1e0070, 0x542070, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x3617a41d1f8404182078, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x1f2079, 0x6bd40fc07c, 0xfe07d, 0x1fa07d, 0x6bd41fc07e, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x69044901f00e404001fa0f907883841b00b80568280132086, 0x110828813a086, 0x10e828813e086, 0x6bd454010007883a01b00d00668324110087, 0x324112087, 0x116087, 0x31c11e087, 0x33c11e087, 0x126087, 0x45a0f807403801a80d00648310130087, 0x6bd41f00f007002e0132087, 0xeb03e41ce0d70690324132087, 0x1108278138087, 0x1188278138087, 0x43a0ff070837c138087, 0x43a0e106b82f813e087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x6bd43900e806c0334192087, 0x7201d00d806b8340192087, 0x1a4108003e41ac087, 0x8c41a00b00500238118088, 0x1f106803301600ac050027011c088, 0x12406601b00b8050026412c088, 0x7201d00e10648318132088, 0x19907e83e41ce0d80680324170088, 0x1f80e404001f20e50708324170088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e706c033c192088, 0x324132089, 0x142089, 0x22d070828412408a, 0x231070828412408a, 0x22207403601a00c9063028812408a, 0x37413a08d, 0x33415a08d, 0x16208f, 0x6f835c18e097, 0x492098, 0x6bd4142099, 0x7c82e4152099, 0x7c82e416a099, 0xfc04001fa0f9074036016a099, 0x7c82e416e099, 0x7201f20e80680324188099, 0x6c835c192099, 0x663413c09c, 0x7e83841ba09d, 0x70837c1ae09f, 0x4420fd07c83d41cc0a2, 0x34820a3, 0x3c01580a8, 0x4b20a8, 0x7c82e416e0a9, 0x25c07c83801720a9, 0xd7a83a41920a9, 0x4ba0ac, 0x8b01fa0e8072831016a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0xdb389201e20b1, 0xd7a87e02000f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x1b6708083c81c20c1, 0x1b6708083c81e20c1, 0x69042000c1, 0x3900e806c032418c0c4, 0x7283341920c5, 0x1c407203501980c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x6b833c1920c7, 0x73835c1920c7, 0x34419a0c9, 0x3841a20c9, 0x3c41a20c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0xd7a83c41d20c9, 0xd7a83e41d20c9, 0x7e83841ba0cd, 0x70837c1ae0cf, 0x7481a80d3, 0x69042000d5, 0x7f83841be0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0xd2089601c20d9, 0x1af512c03e01e00e0, 0x1b6708083e41e40e1, 0x6bd41cc0e4, 0x7f83e41ee0e7, 0x35ea0eb, 0x5420f0, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x410117, 0x420117, 0x37ae119, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x37ae157, 0x37ae161, 0x42216d, 0x37ae171, 0x430175, 0x37ae179, 0x440199, 0x45a199, 0x462199, 0x45a1c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4461cd, 0x4421d3, 0x43a1d7, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x34839e6, 0x34259e7, 0x34299e9, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3725b0b]
def ts : List Step := [⟨0xd2089202000f906c028013208603e01c40c003d,36,0x134045004f806901ea02000980061018c01bc0380162031004540608124018001f403b8087010a04e40aa01470284031c046008d01d0055c07380e9031a06300c50187⟩, ⟨0x69042000f906c03580f8060,51,0x4d8094817f0220059c0b2801c003002080418044031e039c074015c02be062002880a50116043c060007d00ee00880ab802102a805080638147022a007801680b4010e02e8042813901d206340c6012a016202980a5818a030e042c046008d⟩, ⟨0x34822480e404001f20e607083601700a004c821810002d,19,0x3d00bf8134022201a40a9012a02c406200c681150248051c0c6018a030e0508046008d⟩, ⟨0x348210007c83601ac060,47,0x1f805b00af017e03380a980d5032201a003080f1008e01140778190018001f403b8021003c008801680b4010e02e80a100c7025403a40ae018802a8055c0c680a60296051c046008d031802c40c5018700a2042c0428139⟩, ⟨0x1a4108002180c2057,9,0xb4014e032009500a6029606280c38139⟩, ⟨0xd2084001f20d6,11,0x5140c900c70326042c058818c0314061c046008d⟩, ⟨0x690449010007c82e0132060,22,0x8e80c4021c043c08a811f0284031c0b6017d02e605980bf0135028806500a3808c011a06300c50187⟩, ⟨0x348210007c82e014008603000b4032008,32,0x60001c011800d012602680a4014902b0030c06200be031002980a5806c00a2021409c8142018e05cc0bf0135028806500a3808c011a06300c50187⟩, ⟨0xd2089202000f905c0218100060,46,0x18000700460034049813b02a402680a0013f0224044c08b019600c200a80050020032a01dc0c400a6029601b0028808502720508063816c02fa049807b817b01ec05f009a81440328051c046008d031806280c3812a⟩, ⟨0x69042000f905c0218100060,52,0xbc0258049803b01a602680a400f102b0050009f8196018602f805c810f01e6045408f800800f40478011019702e605b00bf017d026a05700b10188031606240c30157031a051c0a2019400a2021409c8142018e06300c501870118023405a012a⟩, ⟨0x2800c005b02d010c08003f810407e019,3,0x1b403a0027⟩, ⟨0x348210007c8218100060,24,0x7000c00368034007803b80cc8121024604780110077007e010403e819802b806200c6018a030e01440428139⟩, ⟨0x34821f108003e4132060,20,0x2a404f80a000c20248043c08a811f028e06500a100c7031806280c3808c011a05e00b68179⟩, ⟨0x348210007c82e410c060,71,0x24409f8093022404e8002008a000004cc02a80e8007c0100007001b000a00680120013002e010c0050020023c066c093016d01ee03d80bc817502ec03680980061018a01f409500e902b605700c40185030606080ab818d014c052c0360147028806500288142018e06300c501870118023407300e4011006680428139031c062c0c48186⟩, ⟨0x1a4108003e410c060,37,0x13c027a036c071811202f004580b4016d02fa02e406f01350338039006e808803340508063818e031606240c30157031a052c0428139028e06300c5018702880650046008d⟩, ⟨0x1a4112403e41c209904001840b204d,17,0x5c016a048004c812c00b2033006581620310062c0c48186031806280c380ed⟩, ⟨0x34821c808003e41a0086,52,0x3e059800b007d02fc004401f814e006a053401800f100720270026019e012604f809d809b02a402680a0013f022604900ae01600310051c0a2019400a202140548022023e063008a801e005c02d00640139025402980a5818a030e0674046008d⟩, ⟨0x1a4108003e41a0086,31,0x4b00658120019204d408e017d003a05b00b7019f0310051c0a20194023e063008a801e005c02d00640139025402980a5818a030e0674046008d⟩, ⟨0xd2084001f2086,25,0x9700b2024c02d81410286050805201a0004400b805a00c8033a0620095018c01180234053014b0314061c0428139⟩, ⟨0x348224808003801a2080,17,0x9700b2024c02d8141028602900c4018c01180234053014b0314061c0428139⟩, ⟨0x69043f010007c818405a018,28,0xda048c03981220040039c074006400c40194074815c0310055c0c68085019004e403e8135028806500a3808c011a06300c50187⟩, ⟨0x348210007c83800c2018,22,0x960180025c01840d1813502fa05b008501a20044051c0c6018a030e05100ca008c011a06840640139⟩, ⟨0x1a4108003e41c0061,45,0xe00144054802481000084009803e8135029405f40b8817002ee05b00b4816a02100424049802e005806900ad815c02c006200aa0157031a02980a58147031806280c381440328023004681a1019001400428139⟩, ⟨0xd2084001f2061,56,0xe4018001c00da006c039008201a300fe02100100028007e0104096812000fa04d40be817702d805a40960119021403280658142034a0140064012a02b605700c40189030c06140c18182014c052c0428139028e06300c50187028803e807e8106034202300468194⟩, ⟨0x69042000f9,29,0x12702b004040a601280186031008c017202dc05a808c810a0284031c0d3010601fa03e80d081440328051c095018c0314061c046008d⟩, ⟨0x69042000e806c035c10e060,24,0x24e0560080814c0250030c062011802e405b80b50119021404180950142018e06300c501870118023407d00fd⟩, ⟨0x6904392100074036010e060,47,0x880c0002b00c2035804c800b01c202d806180c402ee05c808c016b02dc062c0c48186030a060c0c10089010a04e40a100c70118023407d00fd0008000804980bc000c02a005881a8014c052c07601a7031a06300c50187⟩, ⟨0x6904200071033816009e04d,21,0x220056025406b01620310062c0c48186030a060c0c1008901d8069c0c6818c0314061c0428139⟩, ⟨0x348211708001f00e006d032016009a01e,19,0x4800a005f006205840ac815a031002980a5808901d8069c0c6818c0314061c0428139⟩, ⟨0x3482100074036010e060,85,0x6101ae009401580030356004003a000f0102027407880f00074043408180bb0204006408d00b80018043006200b6022e02f40bd017902ea05d806c80e201c803740d500b2027a025006900d302a4026807d8107020a022c0890113035202a005881a80004001004980bc01f2001807e80fa025405740af015f031006240c3015402ae02980a5808901d8069c0c6808502720508063818c0314061c046008d⟩, ⟨0xd20840010c060,17,0x22005e01dc05a007b025402980a5808901d8069c0c6818c0314061c0428139⟩, ⟨0xd2084001b2060,16,0xb201740a780ad014c052c04480ec034e06340428139018e06300c50187⟩, ⟨0xd2084000c0018,43,0x5d0050810c014600840110142018e03e407e009a013c0360037803d030204b00aa808901d8069c042813902b80620029011b01260260072818d014004ac0a3012f035806b80d6808c011a06300c50187⟩, ⟨0x6904200060,18,0x17802b035e03600d601ae035a02980a5808901d8069c0c6818c0314061c0428139⟩, ⟨0xd2084001b0019,40,0x12603e00a1804801c8039806500d6005000a4015815b02c006200c58189030c06140c18182019a014007c80b4015406c0053014b011203b00d3818d031806280c38085027204a8046008d⟩, ⟨0xd2084001b0069,37,0x93009003e00a180cc01c8039806b80d602c006200c58189030c06140c18182019a014007c80b4015406c0053014b011203b00d3818d031806280c38085027204a8046008d⟩, ⟨0x69042000d8,48,0x16c013404900e602de04ec08d80f80210024c09801a2009005400c000cb02a4016403c805a00ea06c801101b102c006200aa0157019a014007c80b4015406c0053014b011203b00d3818d031806280c38085027204a8046008d⟩, ⟨0x6904200068,48,0x1620494025802001ce02ac0560049009a0288047013b012604c002401500300053c0a90059004401e402d002b00ea03a40b00188011802340668050016802a80d800a60296022407601a7031a06300c50187010a04e409501b3⟩, ⟨0x3482100,51,0x39c041804100cc01d803c80d1015c0548068013b011c024c02400cc0260018407200d701ac06d005a00aa00a003340d8008901d8069c0428139014c052c09500e902b805800b20188031606240c30185030606080c6818c0314061c046008d⟩, ⟨0x348207903481840aa038,52,0x2a000003700760012058c04180b3009200c807380540066010801b8065008200fc074816002c8063402b805d01c804c0031815c0310000403080d7000c02d005500f20254014004280df01ac06140c1818201da062c0c48186031806280c381b5⟩, ⟨0x1a4103c81a40c2055,62,0x98815800ce03700c2017900b003f8010011f011e04ec04801520044015803c802900fa06d8049804e009001bc0280063010a050c098006100ae016406f80e401ba039806b805d01ac05700b00188031606240c30185030606080c6818c0314061c046008d019a02c007680b4015403c80da812a⟩, ⟨0x1a4113203941c00d406002c015a0a804381e40e006102600b4050018,30,0x98815800ce03700c2017900b003f8010011f011e0240073012a01e406d40668141004404ec046008d0264054002c80ed031806280498187⟩, ⟨0x69041c00790308154082020,48,0xd6011806a008201ce02b0024804d014406e00980061019e054003e006f01a4034c0a9005600b20088038807900f00168014806c01d205700b1018d031806280c380b001da02d0095007d00ea06dc055004801e406d40b00188⟩, ⟨0x34820e003c81840aa020,18,0x2500a201be02140dc8093009005800c4018c0314061c05a00aa01e406d409501b7⟩, ⟨0x1a4107001e40c2055,20,0x27003fc042805300a006e80ab818d031806280c380ed016804a803e8075036e03c80da80aa⟩, ⟨0xd2081e40c2055,16,0xb4021402c8137019606ec03a81b70154055c0c6818c0314061c07901b5⟩, ⟨0xd2081a00c2055,36,0xb2016c035002201dc00b805b804f010c05880360049014403940ab01600310014004280ea030a060c0c1015101d606f00c58189030c055c0c6818c0314061c07901b5⟩]
def os : List (Nat × Nat) := [(399,0xd2089202000f906c028013208603e01c40c003d), (400,0x69042000f906c03580f8060), (401,0x34822480e404001f20e607083601700a004c821810002d), (402,0x348210007c83601ac060), (403,0x1a4108002180c2057), (404,0xd2084001f20d6), (405,0x690449010007c82e0132060), (406,0x348210007c82e014008603000b4032008), (407,0xd2089202000f905c0218100060), (408,0x69042000f905c0218100060), (409,0x2800c005b02d010c08003f810407e019), (410,0x348210007c8218100060), (411,0x34821f108003e4132060), (412,0x348210007c82e410c060), (413,0x1a4108003e410c060), (414,0x1a4112403e41c209904001840b204d), (415,0x34821c808003e41a0086), (416,0x1a4108003e41a0086), (417,0xd2084001f2086), (418,0x348224808003801a2080), (419,0x69043f010007c818405a018), (420,0x348210007c83800c2018), (421,0x1a4108003e41c0061), (422,0xd2084001f2061), (423,0x69042000f9), (424,0x69042000e806c035c10e060), (425,0x6904392100074036010e060), (426,0x6904200071033816009e04d), (427,0x348211708001f00e006d032016009a01e), (428,0x3482100074036010e060), (429,0xd20840010c060), (430,0xd2084001b2060), (431,0xd2084000c0018), (432,0x6904200060), (433,0xd2084001b0019), (434,0xd2084001b0069), (435,0x69042000d8), (436,0x6904200068), (437,0x3482100), (438,0x348207903481840aa038), (439,0x1a4103c81a40c2055), (440,0x1a4113203941c00d406002c015a0a804381e40e006102600b4050018), (441,0x69041c00790308154082020), (442,0x34820e003c81840aa020), (443,0x1a4107001e40c2055), (444,0xd2081e40c2055), (445,0xd2081a00c2055)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 399 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x25d92d89624b025512088f446d233116486843321110148023fd1e90f447a03cb1db0ea474839f1c58d1068432818e8c6062a30c1790ad856627513189644a625211c88e046621f10c87783b81900be056429a12e09383b41cc0e105182400ce044013004c022006 else (if page<2 then 0x4aba5492969474a1a4ed25892b48aa4412008d6466a31d12a89344420b90368044012004ede76d3b31d04e6672f3931c88e2470d3759b70d74692338994cbe45e52e9173cacc55e2891438a0a50327993c49e04ec27293909c64de26c13549a84d3265130097c4bd else 0x6d13681b04d7d6bb3589ac0d4269fb4eda4ed1168534199fccf967bb3d99e6cf2678b3b99d8ce96743399986cc165e326d934c9162fb16d8b4c55627b12d7eabdb5eaaf4d7a4bd05e6ae7172cb875c1ade169eae25602a8947ea3551428553fe97a4bc25d92da961)) else (if page<5 then (if page<4 then 0x867c3021590aa85442020fd07882040fa075022810c07e02b0128084032004ffc7fabfb1f96fbe7debe59f28f8f7c0be01ef0f717b4bd85eb4f517a7bd21e1eec075ebae5d42e96744b9f1cd8e667313955c4ee25712388dc2ae0d6ecb725b8edb56d9b6a9b4ada4 else 0xa875426a114fda7ad39e9cd4dea6c528292b452a1a50ba84d418a024fc27d13d69e7cdde6b131f9824b8e5af2d29654b2258d2bc953ca525031f58dfc6ce31b18c8c5c5e22ef16c8b3c58a2b915b8a3c51a26712f891445a229113886442e2150e286d43661af0d1) else (if page<6 then 0xbdedef2f777b9bdc5eb2f577aabd4dea2f4f795bca5e4aef576fbb25d6eeb5759bac5d5eead74eb815c06dfd6eab6e5b5ad8f6bdb525a46d1766bb0c583ec1b602afe57c6be15e6ae4d6c6b5359fac8562eb11585ac055baab7550a9ed4f2a67532a96d4b2a51511 else 0x5fa2fc97e1bf05f7efbd7ddbee5f6efb17d7beb5f56f957c4))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 15, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 399) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6125, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
  have v := h (seedRef i) (by omega)
  rw [origin0Lift (seedRef i) lo hi, ← eq] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1]
  by_cases h : i<6125
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6125 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6125) hj
    change Sat f (wantedMask (i-6125))
    rw [q]
    exact outGood f good _ hj
