import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xd7a888400c004, 0x10e004, 0x6f5c49005502680d4010005, 0xa4012005, 0xb401a005, 0x21502080e8042005, 0x12e04b00d804101a80b4048005, 0x1680a404a005, 0x4a00d003801680a404c005, 0x4a00f206701b80b4052005, 0x94019c09203701a80c0052005, 0xdeb81dc0ce05802480e0052005, 0xd2085200e406102a8124052005, 0x37ae05502480d405a005, 0x29006802c0134092005, 0x5200d005802a8140092005, 0x9702900650308160092005, 0x6bd42900e003c8198092005, 0xdeb821808c02600b0038010007, 0x26007, 0x9401a00700300148098048008, 0xa401a00ce05702a8124088008, 0x5200d005802a8134092008, 0x5200d005702a813c092008, 0x5200d006702a813c092008, 0x35eba9d0a403c41da0ad0340160092008, 0x42009, 0xa204c0218052009, 0x42a03a00f007002400a, 0x5600b, 0x9601b007803001680a804800c, 0x4b015803c01680a804800c, 0x4b015806c01e00b404800c, 0x4200d, 0x11e00f, 0x1f80dc066017, 0x3e20d005c02c01440a004c822010c018, 0x492018, 0x104042019, 0x2080e4052019, 0x3c81840b2019, 0x10404201d, 0x10404201f, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0xa002000fe04101e00e006e020, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0x69042800c004000f8070020, 0x1af507f838018008002c0104070020, 0xb0038010006102c015409a020, 0xb0038010006102c015c09e020, 0xb0038010007f030816009e020, 0x6d9f53a16007883b41c00ad04001840b0020, 0x1a9d0b003801ac0ce04001840b0020, 0x184082021, 0x4c0218082021, 0x26412e0300082021, 0xa2021, 0x1a41060026010c021, 0x142021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0x9a02d00e803c01c00d4064024, 0x1a80b4052025, 0x1b80bc052027, 0x1f80bc056027, 0x1f80dc066027, 0x3b80fc06e027, 0x4b2028, 0x2080e406a029, 0x2080e406e029, 0x4b80c00300104072029, 0x3c8104072029, 0x500180079030810407c029, 0xbc02000f207603a01a0082029, 0x1a4103901a4092029, 0x348207903901a80d2029, 0x5c82a4112029, 0x5c82a414a029, 0x5c82a414e029, 0x4a805c02b, 0x15602b, 0x67a415802c, 0x4ba02c, 0x21d0da02e016a0ad055821806802d, 0xa0030010006102080e006a02d, 0x2080f406a02d, 0x34820c003c818406a02d, 0x69042800c003e818407002d, 0xd0a830016808003c818407402d, 0x3e810407a02d, 0x342a0f905c82a407a02d, 0x3e81b40ca02d, 0x4001e20e8073834017c0af05302380e002e, 0x8b017c0af056029811c02e, 0x6b81dc0be057829811c02e, 0x67a435c0ee05f02a814c02e, 0x67a415c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x82031, 0x4421b607c83c81d40b705a82a4126034, 0x6854168034, 0x4ca034, 0x3e81e40ea035, 0x685416c036, 0x3f810407e037, 0x342a2480a003801800b40400184082037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x50018008002080f8078038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x68542800c005b01fc0c2038, 0x608204082039, 0x4b82480700300082039, 0x172039, 0xcdd832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x36179bb04301f80f803a, 0x6a6b37603a, 0x3b, 0x7003000fa079030814008203d, 0x17a03d, 0x1fc0ee03f, 0x2040fe03f, 0x17e03f, 0xd7a82040c2041, 0x1b6704081e40e4041, 0xd7a82040f2041, 0xd7a8380102041, 0x7c8304172041, 0x18a045, 0x18e047, 0x6904190048, 0x2000f107403341920c4056821c0e004c, 0x11683b01c80d006683201600ad050022010e04c, 0x7301d80dc068033411604c, 0xe603b01b80d0066831011804c, 0x4420ec07203701a80d0066832011804c, 0x6a7419804c, 0x1840a204d, 0x96419a04d, 0xf1076039c1c00d006782c015208c044021c0e004e, 0x1a9d077839c0e004e, 0x7381dc0de068033c11604e, 0xe703b81bc0d0067831811c04e, 0x6a7419c04e, 0x1ac70e403c41d00d8064821c0ac054, 0x6b241a8054, 0x3c81640ae055, 0x3c81840b2055, 0x3c81d40b2055, 0x3c81d40ca055, 0x6b241ac056, 0x3c81840b2057, 0x3c81dc0b2057, 0x3c81dc0ce057, 0x510218100058, 0xd7ae904190059, 0x1b2059, 0x1b67d85e9042000f907903a01c20d805c02800e0060, 0x1e008003f41c20d50680280132060, 0x25c12402e4132060, 0x25c12402e416e060, 0x2a012e03e4172060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0x6bd40cc064, 0x6bd41c8064, 0xce065, 0x1d40da065, 0x1ca065, 0x6bd41cc066, 0x3f81e40ee067, 0x36ce06b, 0x2040fa06d, 0x1da06d, 0x4001e20ec07403401700a90530290110070, 0x10007c83c41ce0d806482e0152070, 0x6bd43e00ec0680304152070, 0xf803fc1e20e806682c015a070, 0xe484001e20e8073834015a070, 0x35eba41d1f87c02000f9078834015a070, 0xd7a87c02000e8073838415a070, 0x8c01e20ec073838415a070, 0xdb387c02000ec074038415a070, 0xf803fc1e20ec0740340160070, 0xf803f41e20ee0740340160070, 0x2000f907a03c41d80e806c0340170070, 0x1b6711603e41e40e806c0340170070, 0x7f83e41e20e706f034017c070, 0xd7a8404182070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x35920c906281f40f2075, 0x2040fa075, 0x1ea075, 0x1b0b12e07201b00d00648310152078, 0x6d9c1f0078, 0x6bd40fc07c, 0x6bd41fe07c, 0x1fa07d, 0x6bd41fc07e, 0x6f041fc07e, 0x202081, 0x2210510248114086, 0x118828813a086, 0x10e828813e086, 0x6082e0152086, 0x38c0e606b032018e086, 0x1af50e403a01b00d00668324110087, 0x1af50f883a01c20d50680324110087, 0x1c807883a01ce0d50680324110087, 0x2a4112087, 0x116087, 0x8c41ae0c605b82a411c087, 0x11083b01780b0056829011e087, 0x2bc11e087, 0x126087, 0x6a01d00b805782a4148087, 0x4440e806c03401920b805802a4148087, 0xd7a86a01e20b805b82a4148087, 0x5b82a414e087, 0x7382a414e087, 0xd403a01ca0b805b82b4152087, 0x7201e20d806b8324152087, 0x6b832418e087, 0x73832418e087, 0x8881d00e706c0340192087, 0x7201f20e706c0340192087, 0xd483c81e20ea06c0354192087, 0x3900f10738360192087, 0xd403a01700b00548298148088, 0xfd07283601aa0d006482b4152088, 0x11104001f20e50708324170088, 0x7201d00d00648318188088, 0x2a4132089, 0x324152089, 0x21d04f027012408a, 0x22d070828412408a, 0x231070828412408a, 0x11e08b, 0x33415a08d, 0x14208f, 0x3a80f406e03601aa093, 0x492098, 0x6bd4142099, 0x6082e4152099, 0x7c82e4152099, 0x7c83841b2099, 0x7703900fc07283841ba0d0064831415209c, 0x3bc0fe06f835819c09e, 0x35ea0a3, 0xd603f419a0b505802b41540a4, 0x8841e80ec07403941880a4, 0x8881e80ec07403941880a4, 0x11083f41d80e807283541920a4, 0x5a82b41520a5, 0x7282b41520a5, 0x7282d41520a5, 0x150039416a0a5, 0x22110e83f01e20e8073835c18c0a6, 0x5b82bc1520a7, 0x3c41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c82e416e0a9, 0x36cfaf515007202000f907903c41d00e106683241700a9, 0x7c83041720a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0x3900f106c032418c0a9, 0x3900e706c033c1920a9, 0xd7a87201d00d706a83401920a9, 0x7201ca0e106a83401920a9, 0xd7a83c41d20a9, 0x4ba0ac, 0x1af507083641920ad, 0x7883b419a0ad, 0x35eba3f07883b41cc0ad, 0x7e83c41da0ad, 0x7883bc1ce0af, 0x7f83c41de0af, 0x3617a410fc04001f20e8070836016e0b5, 0x2210fc04001f20e807283601700b7, 0x6bd43f010007c83541920b8, 0xd7a87e02000f907403841aa0b8, 0xd7a87e02000f907403601ae0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907b03a01b00b8, 0x8842000fd07a03b01b80bc, 0x4041fa0bd, 0x8a02000ff07b03b81bc0be, 0x26412e09201c00c0, 0x7283341920c5, 0x7283541920c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x73835c1920c7, 0x3c41a20c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7e83841ba0cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x70837c1ba0d9, 0x7c83dc1ea0d9, 0x3fc1ee0df, 0x1b6708083c81e20e1, 0x6bd41cc0e4, 0x7e83c41da0e5, 0x35ea0eb, 0x4041fa0ed, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae129, 0x42812b, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae179, 0x4521a9, 0x4621a9, 0x4421ad, 0x43a1af, 0x4421b5, 0x43a1b7, 0x4421c5, 0x43a1c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4421d5, 0x4421dd, 0x43a1df, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x542259, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0x3781af5, 0x6bd41f20e806c02e015a08103f01c80cc041, 0x6082dc152086, 0xd7a8884052009, 0xd7a88b43f01c408003e41d00d006482e0160099, 0xd7a87e02000f907403601700b5, 0x6bd73760a8, 0x6f5f5ebac9cf487c41f20f106002e4152081024810407002d, 0x35eba1512485001800b90548200082038, 0x35eba1512488c42800d006002c01520880430200082038, 0x69044620d806803001600a20440218082021, 0x1af5cdd89601e2041, 0x6bd7483a3f07c83c41d00b805a82b40e0059, 0x6bd73760f10568200082039, 0xd7aea774821480788344052005, 0x6bd73760f907883201700ad0438160082038]
def ts : List Step := [⟨0x1af5d4e896439016007c83c41a00cd06482e015a0a904382000b0041,24,0x12c00dc01d0149014200ec09a813b015e023809200de01fc025408c817c0242044c065817301c205340a7017e⟩, ⟨0x35eb9bb07c83c41700ad04382000b0041,48,0x6c00ec057813c030801b00010093031e040404e0183025606380ab017c0242044c0c2818c000605780b6816302e005c80b780bf031a0004025017502aa05d80bc817702e805e80bc00420210010c0a6814e02fc032c0b9818a⟩, ⟨0x1af5cdd83e41e20b8056821c100041,34,0x87014901d003c405300a703200484089818502dc058c0b800bf031a0004025017502aa05d80bc817702e805e80bc00420210010c0a6814e02fc032c0b9818a⟩, ⟨0x37afaf5d4ee9044901c807c83a01a00a9043816406a008,13,0x20138024c09b014901bc046c07880a6014e05f000080e1⟩, ⟨0x37afaf5d4e89203900f907403601a00c9054821c06a008,11,0x804e0093026c052406f011b01e205f000080e1⟩, ⟨0x35eba1512405001c00c005a0200082037,2,0x3880af⟩, ⟨0x37afaf5d4e89203900f907403841a00c9054821c06a008,2,0x9e0193⟩, ⟨0xd7ae6ec1f20f1056821c100041,56,0x168023c058007c001400640070051011a065407d8194032401bc03601870230046808b019102c605c005f814d02a005500bc817702e805380bf00cd0242044c03500cb02e6063007100e601c20614001818d000201280c5017a02f00108084004302ea05540bb0080⟩, ⟨0x35eb9bb12c83c41900ad04382000f2038,44,0x2e0023c07e00c20290030405a0011016a02c0005807c00ec006400700a6011a055c0a701210226032c0b980e201cc03840c28003031a00040ba815502ec01480bd017800840420021804a016e05f80668080⟩, ⟨0x1af5d1f87c01e20e8070834015a070,6,0x9280c0019405200bf014e⟩, ⟨0x1af5cdd83c41c20d006482b410e08003c81c00d0038,24,0xec027405200a1016a03b404e00f002c6037c0b701700330048c0ab817602f205dc0ba017c02ea04840708185⟩, ⟨0x6bd75922210bc03b01d00e50648290100079034019c0b0038,7,0x33808500d301a002d803a8076⟩, ⟨0x1ac70e403c41d00c904381e40c2059,4,0x136028804f00a7⟩, ⟨0x35ebac911085e01d80e80648290100079034019c0b0038,3,0x2c40cd00b2⟩, ⟨0xd7aeb243900f1074034019208804381e40ea066,5,0x9c01c0028005a80b0⟩, ⟨0xd7ae6ec3900f1070032417208704001e4082038,36,0x6a045c06b006f016c01c80ce807500ec066c0ab817b00fe05f009080e1030a0634000817502aa05d8029017a02f0010808400430094062805b817e019a00ec0578080⟩, ⟨0xdebebd753a2210f803c41d00e006803241600ad05202000f20700340160070020,14,0x1c00d7012e02d406180c9033800e40ab015702fe05f80be00af⟩, ⟨0x1af5d0a87242800f1073835c1a00c605682a414c0a404381c00c2038,15,0x38c03b80e401a604c806a814c0190044405f0121022605840b00164⟩, ⟨0xd7ae6ec1e20b9056821c100041,56,0x29e030c07a812502920680077007d0138028804f00a7033e05b80b10161033c015002a815402f601fc0bc817702e805f0090811301c2061401d80af0332065c02900b7019a03480cb017e031a0004025017a02f00108084004302ea05540bb018c019605cc0c50080⟩, ⟨0x1af5cf487242800f107603401700ad054821c0f20700308104070029,19,0x52409380ec00ce01dc034804f01ae02f006180c902fe05e0090811302b205900b70162⟩, ⟨0xd7ae6ec3920f1056821c100041,45,0xa10144044407580ef0072049409301a202c005840aa015602f205dc0ba017c0242061401d80af0332065c02900b7019a03480cb017e031a0004025017a02f00108084004302ea05540bb018c019605cc0c501a1⟩, ⟨0x6bd73760f1056821c100041,44,0x1ee033807700d300fa02d8052019d00ea01d80cd81a3015e06640cb805201a406580c680e1000205540ab817602f601fc06680b702fc05f00ba817a02f0010808400430242061402500cb02e606280c60080⟩, ⟨0x6bd7593ac7d2087201d00d005481e40c2059,7,0x47c03e809c014402780530080⟩, ⟨0xd7ae6ec3c01dc0e404001d00d7068031c13808604001e4082029,38,0x5701060288035406b007e016c014004f80b50292027009c811f02ae05d80be8052016e05f8066811b014c029c05781a5014a06140bd017800840420021817c02ea05ec03f8080⟩, ⟨0xd7ae6ec3900f105682000f2041,61,0xae0284041c08f00cc01a80524067012000a00270051809d0142069806d016a01b605a40b4017102e005b00b68198029002bc0d2811b023a055c0bb017b00fe05e40bb8174029c05f00ba8121030a032c0b980a70274029805281a400a405e80bc00420210010c025018a016e05f80668080⟩, ⟨0x6bd747e2210f803c41cc0d506482b4152070,9,0x14f01860430087012502920484089813a⟩, ⟨0x35eba9d0f803f01e20e807003001600ad03c81c008203d,10,0x4a0093010202f4066014f029c05f806680af⟩, ⟨0x6bd73760f105682000f2041,45,0x6700d2049c06980c401aa06a4018804f019002f80d4009c013c00ec057819802dc05880b081a702a805d80bc817702e805f00ba81210226061402500cb02e606280c6013a014c02940d2017a02f001080840043⟩, ⟨0x35ea2210fc03e41e20d806482dc152070,8,0x29202ec0950118024205340a7017e⟩, ⟨0x1a4111885001a00c00580288110086040010407c038,4,0x66062405380a5⟩, ⟨0xf906082a410c041,2,0x6e008a⟩, ⟨0x35eb9bb07882b4100041,49,0x18b022c01b0016007e00e006b00c481ad00de06ac0b9016f02e205b405f814d008206a809d00f9014c029c05281a4031805500bb017902ee05d00be817b00fe05380bf017a02f0010808400430242044c0c2804a019605cc0c50080⟩, ⟨0xd7a88882000f907883841920b805682a4110070,4,0x29202ec07b0123⟩, ⟨0x35eb9bb0fc073838c0e806c03401900b8056821810207e03801a0082008,40,0x132026806e801801fe051c097812e030002a0096813002aa05d80be817b00fe05f80668086013804b00448041011005e40bb8174029c03600be017501ac02340bd0178008404200218080⟩, ⟨0x1af5cdd83c41900b8056821808203f,61,0x8b002a042c08700b5029205180638133027c04fc04d00170142050c0d8001900a20298046815502ec03340bd0178008404200b7018202da01280b3015f02d80270096017202de06600a000cb02e606280448041011005e40bb8174029c010c090818501b005f00ba808501ac02100d70080⟩, ⟨0x6bd444410007c83c41c20c905c02b4152070,2,0xd780f9⟩, ⟨0x1af511085002000ec07083501a00cd064030011804c02080f8070020,13,0x138012204c4049013d010403300178032029c05f80668165⟩, ⟨0x1af5cdd83c41800b80568218082038,52,0x4803e0013003f008006cc0d881540226006407f007c002c02980aa8176030405b4028808d036405b8066817a02f00108084004a013804b00b9016f03300500065817303140224020808802f205dc0ba014e008604840c280d8035c05f00ba8080⟩, ⟨0x6bd73760f105c02b4082038,28,0x36806b40c700a6036405b80cc014002420104044017902ee05d00a7008901b006b80658173031406140bd0178008404200218080⟩, ⟨0x35eb9bb07882e015a041,77,0x13f013002680a78145002e042404800a100b403640a180e900d60610086805900d801bc0268078009601300da807c002c006402880a6011a06c804e012c02aa05d80a580cd02f805d40bd01780084042008980d8010c0104044014e008605b80ad015c02ca06080b6804a02cc05740b6015902e205c80b78198028002240d700cb02e60628090818502f205dc0ba0080⟩, ⟨0x1af5cdd83c415a041,84,0x8000000f00120044015c011804800ca019802201280170033c03380d600fc01a00428030005e02300c481950238048c03d8186008a018402c806f020201b005600530230041002a811a022c01e80db016302b606080b8817002d805b40208198028002180440089035c05480a9815402ec05e40bb817402fa05ec03f814e02f805d40bd017800840420021812102260614035004a019605cc0c50080⟩, ⟨0x6bd742a2a012e05001f20c005c82a408202d,6,0x2d808600d802b008b007a⟩, ⟨0x35eba150a003001720a904001e40c202d,8,0xee0450069805f00bc05e803d0080⟩, ⟨0xd7ae85454025c0a003001720a9043010405a029,13,0x2b007801b405500ad0372061c04380d2037005f8066807a⟩, ⟨0x1af5cdd8a804b80b9043010405a029,40,0xdc014003f0049005a00b800a005c008a0148043803c003601b003780d2020604540c0808a037405400aa015702ec05f40bd807f019a02dc0bf017a02f001080840043030a01a803d0080⟩, ⟨0x6f5f5eba1512e03041720a902080b4052005,24,0xe6014006980b300c402c0003000900a4021c037806c01a4045c08a808a02a005480ab80cd016e05f80bd0007⟩, ⟨0x6bd73762a005c82b0082029,40,0xac054400f8005008c0170015806f00da02ac05680080372061c029008701a406e00de0004000e00040dd807a02a005480aa0176019a02dc0bf017a02f006140910058008404200218080⟩, ⟨0x1bd7d7ae9041e20e806002b00f207002080d405a029,38,0x98000003800140b681510194015805c8047003a05000a40020003e01d000a00290054006801080af00b80114015805d02a005480aa014e00d401380438052016e05f80668080⟩, ⟨0x1af5d0a89904b814007e83c41aa0d006002a41100860400180082038,11,0x2a40b58102031004040a400ad015e05380bf0113⟩, ⟨0x6bd73760f106002180f2041,70,0x7e80fa0200050803200da01b6059c09a016302c805800b08025034a00a00df817b00fe0214066014e014e0340089006700d201bc03800f90274029804e009f00a001d804180d300c000c401a003d00da06f802c00cb02e604840c28122036e05500ab8176009c021c029017a02f0010808400430094062805b817e019a05f00ba8080⟩, ⟨0x35eb9bb07883000f2041,58,0xa480f30220058c073806401e403940e0009c0224027c05300a700ce014003b006f00d2020c03800d300c002140188034007a01b003681be00a4021c027015402ae05d80a5814e019a02dc0bf017c02ea05e80bc0121030a032c09100580084042002181bd036e01280b9818a⟩, ⟨0x1af5cf485002000f106803001700a904382000e004101c00b4052020,26,0x5d014a021e052403180e501d4019c037806900e00330069806c00c002140158031006805380bf00cd02f405e009080e1⟩, ⟨0xd7ae6ec1e20c00438200082038,47,0x3c028809c011a050409e00a7015002bc01d8040007c07080c6800102a805540bb017d02f601fc066817c02ea05e80bc0121030a032c02c0042021006f40db804a02e606280a68041038205e40bb8174008605380bf0080⟩, ⟨0x6c2f5eba4112e03e41e20b805481e00e0059,15,0x31409c013701a2058c0a480c6017604e805300a7024205340a7017e⟩, ⟨0x1af5cdd83c41c20d805b82d414c08803c0184082005,39,0x1ec05d8010029202c408800f402b005c8094815502ec0484089814d02fc0710020817902ee05d00a701bd009404880db80cb02e606280c2817a02f00108084004302fa05ec03f8080⟩, ⟨0x35eb9bb0788300100041,48,0x18027004681410278071403c80ea00d80094037804d0096009c02601c301c20004052815502ec03340be0175038801040bc817702e805380e081bd009404880db80cb02e606280c2817a02f00108084004302fa05ec03f8080⟩, ⟨0x6f5f593a4112e03e41c20d9060018005a005,9,0x6d015a0034080809c011a04140a0813c⟩]
def os : List (Nat × Nat) := [(399,0x1af5d4e896439016007c83c41a00cd06482e015a0a904382000b0041), (400,0x35eb9bb07c83c41700ad04382000b0041), (401,0x1af5cdd83e41e20b8056821c100041), (402,0x37afaf5d4ee9044901c807c83a01a00a9043816406a008), (403,0x37afaf5d4e89203900f907403601a00c9054821c06a008), (404,0x35eba1512405001c00c005a0200082037), (405,0x37afaf5d4e89203900f907403841a00c9054821c06a008), (406,0xd7ae6ec1f20f1056821c100041), (407,0x35eb9bb12c83c41900ad04382000f2038), (408,0x1af5d1f87c01e20e8070834015a070), (409,0x1af5cdd83c41c20d006482b410e08003c81c00d0038), (410,0x6bd75922210bc03b01d00e50648290100079034019c0b0038), (411,0x1ac70e403c41d00c904381e40c2059), (412,0x35ebac911085e01d80e80648290100079034019c0b0038), (413,0xd7aeb243900f1074034019208804381e40ea066), (414,0xd7ae6ec3900f1070032417208704001e4082038), (415,0xdebebd753a2210f803c41d00e006803241600ad05202000f20700340160070020), (416,0x1af5d0a87242800f1073835c1a00c605682a414c0a404381c00c2038), (417,0xd7ae6ec1e20b9056821c100041), (418,0x1af5cf487242800f107603401700ad054821c0f20700308104070029), (419,0xd7ae6ec3920f1056821c100041), (420,0x6bd73760f1056821c100041), (421,0x6bd7593ac7d2087201d00d005481e40c2059), (422,0xd7ae6ec3c01dc0e404001d00d7068031c13808604001e4082029), (423,0xd7ae6ec3900f105682000f2041), (424,0x6bd747e2210f803c41cc0d506482b4152070), (425,0x35eba9d0f803f01e20e807003001600ad03c81c008203d), (426,0x6bd73760f105682000f2041), (427,0x35ea2210fc03e41e20d806482dc152070), (428,0x1a4111885001a00c00580288110086040010407c038), (429,0xf906082a410c041), (430,0x35eb9bb07882b4100041), (431,0xd7a88882000f907883841920b805682a4110070), (432,0x35eb9bb0fc073838c0e806c03401900b8056821810207e03801a0082008), (433,0x1af5cdd83c41900b8056821808203f), (434,0x6bd444410007c83c41c20c905c02b4152070), (435,0x1af511085002000ec07083501a00cd064030011804c02080f8070020), (436,0x1af5cdd83c41800b80568218082038), (437,0x6bd73760f105c02b4082038), (438,0x35eb9bb07882e015a041), (439,0x1af5cdd83c415a041), (440,0x6bd742a2a012e05001f20c005c82a408202d), (441,0x35eba150a003001720a904001e40c202d), (442,0xd7ae85454025c0a003001720a9043010405a029), (443,0x1af5cdd8a804b80b9043010405a029), (444,0x6f5f5eba1512e03041720a902080b4052005), (445,0x6bd73762a005c82b0082029), (446,0x1bd7d7ae9041e20e806002b00f207002080d405a029), (447,0x1af5d0a89904b814007e83c41aa0d006002a41100860400180082038), (448,0x6bd73760f106002180f2041), (449,0x35eb9bb07883000f2041), (450,0x1af5cf485002000f106803001700a904382000e004101c00b4052020), (451,0xd7ae6ec1e20c00438200082038), (452,0x6c2f5eba4112e03e41e20b805481e00e0059), (453,0x1af5cdd83c41c20d805b82d414c08803c0184082005), (454,0x35eb9bb0788300100041), (455,0x6f5f593a4112e03e41c20d9060018005a005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 399 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3181898c3e61b30c97e4bf05ea2f41794ba05ce2e69730b925c82e29710b805a62d11600a7e50224991f489c3e71d08c2852426d131098447a22e10b08404001f10f807ac3b21a708503ec17e0bc05c02dc1420a004d826012608b04081fc0f4055024011403c009 else (if page<2 then 0x54f2a514d2a6352e2909462a2a50c28514269f74f827b93d49e74ed26f934499f4b024951fc8f9478a3b91be8db45ea2510d286643121710b4852428213d08283c4019ff4fe27ee3f59f60f6279e3ca9e08f0276c3b19ce0dcc6e336e1b24d2e681339997cc9a631 else 0x7f3bf8dfbcfd87eb3ef5f32f977c83d65e8af37796bc91e40f11751ba6dd2ae93748b965caee336ff37f5bc8dd96eb3755ba2dc96e1b709b7cdbb6d2b495a2ed0d67ab3bd9becbb657b221904c79631b1797e8bdc5e12e216fcb735b6ad69596aca564aad955aaa2)) else (if page<5 then (if page<4 then 0x93bc91a429211908482a3ff1fa8f1c7863b31ce8d2468e3431a08cb46563131848bf45ee2ef1768bac51227d13c89c448623b11988c445e1e50e986f43761890b885842ba1570a98534266109072838c1c20d505c82d408603f00b802c00a000ff57fa3fb5fd4fe8 else 0xaf1d782ba55b4ad9d6bab2558aac4d5e2aeb552aa45512a73526a90d47aa35517a89d4029d14caa6452de96d4b1a57d28692d489a44521e905481a3fd1e28eb472a38d1ae8d5468a33511a87d42da0fd072837412a06d0328073fe9c84daa6c73449a1ccda64f296) else (if page<6 then 0xc37e1bb0d5869c3461970c9863c3161830bd85dc29e10b065831c1860bf05d82dc0d606701f80abfd5fb6fd17e0befdf76fb97dbbeadf42f6d7b1bd25e7ef2f795bb7dd0ae076f0b685af2d696afb4359feceb671b3558f6c6b627b0ed856c1f608b0357fabf95ea else 0x6a77537a9ad4cea63525a90d45e9d74dba49d1fe8473c59bf))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 384) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg384 : ∀ k : Fin 2, 6588 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6665 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (384+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 386) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg386 : ∀ k : Fin 1, 6665 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 6717 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (386+k.val)-6665) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 387) : 6665 ≤ seedRef (i) ∧ seedRef (i) < 6717 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6665) := by
  have h := origin8Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6665 ≤ i) (hi : i < 6717) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6665) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6665+(i-6665)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6665) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg387 : ∀ k : Fin 3, 6717 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 6768 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (387+k.val)-6717) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 390) : 6717 ≤ seedRef (i) ∧ seedRef (i) < 6768 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6717) := by
  have h := origin9Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6717 ≤ i) (hi : i < 6768) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6717) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6717+(i-6717)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6717) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg390 : ∀ k : Fin 9, 6768 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 6814 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (390+k.val)-6768) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 399) : 6768 ≤ seedRef (i) ∧ seedRef (i) < 6814 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6768) := by
  have h := origin10Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6768 ≤ i) (hi : i < 6814) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6768) := by
  simpa only [show 6768+(i-6768)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6768) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6814, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs386 : i < 386
  · by_cases hs384 : i < 384
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs390 : i < 390
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<6814
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6814 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6814) hj
    change Sat f (wantedMask (i-6814))
    rw [q]
    exact outGood f good _ hj
