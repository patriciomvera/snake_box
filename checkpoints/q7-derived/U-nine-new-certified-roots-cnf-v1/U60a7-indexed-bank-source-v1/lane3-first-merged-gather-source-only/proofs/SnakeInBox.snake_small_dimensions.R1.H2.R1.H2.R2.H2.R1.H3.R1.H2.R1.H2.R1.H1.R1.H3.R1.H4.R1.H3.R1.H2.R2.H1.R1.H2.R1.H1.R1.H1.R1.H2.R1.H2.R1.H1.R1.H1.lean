import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xc304c006000c004, 0x66e800c004, 0x7401a005, 0x6f5c49004d02480d4028005, 0x5200d006502c0140092005, 0x35e9ac70a403841b20680338140092005, 0x27812408e007, 0x33812408e007, 0xd6067012408e007, 0x6f5c0a00300100038018008, 0x8c026007002000c8058028008, 0x3481a1308c02e416a0a902c007c032008, 0x9402a00f206801a80b4052008, 0xcdd89202500a803c8194070008, 0x5200d00500248118088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x5200d006102b813c092008, 0x66e8032009, 0x5480e4052009, 0x618260092009, 0x112009, 0x1ac8d4d853019c0cc036017008800c, 0x13405a00d, 0x6f5c0bc03e010007c02c00e, 0x13c03e00f, 0x11e00f, 0x12a015, 0x12e017, 0x1c20a20508100044018, 0xcdd026010c018, 0xcc02e014009904b0250110018, 0x33019405c02d014009c04c8258110018, 0x19ba070835c1aa0c305c0264110018, 0xcc7030c130018, 0x492018, 0x8403e019, 0x35340ba01d0088042019, 0x3c80e4052019, 0x3c8164072019, 0x3c8164092019, 0x3c81840b2019, 0xcdd021803c01c, 0xcdd663413801c, 0xcde663c13801c, 0x3e01d, 0x4900c0030010407a01d, 0x24803e818007a01d, 0xb002000c205e02b81540a001d, 0x3081740aa01d, 0x13a01d, 0x6a6b47e0ba04f00e804401e, 0xcdd663413c01e, 0xcde663c13c01e, 0x3f810407e01f, 0x3f81840be01f, 0x13e01f, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xb002000c205e02e01600a0020, 0xcdd66340c2021, 0x142021, 0x33d00a80510218050022, 0x3841440a103c80e4052022, 0xcf466ec144022, 0x186023, 0x66ec150028, 0x4b2028, 0x12400e4062029, 0x3c80e406a029, 0x5e00fe079032816006a029, 0x3c80e406e029, 0xbc02000fe07903a019c070029, 0x3c8104072029, 0x9702900790308124088029, 0x290067030815c092029, 0x12405c0152080038819409a029, 0xb802a410007103601940a0029, 0x15005c010007f038819c0a0029, 0x4ba02c, 0x3e810407a02d, 0x3e81b40ca02d, 0xd20684c168034, 0x6854168034, 0x3c8104072035, 0x1a40d0986d81ec0be05902a412c036, 0xd20684c16c036, 0x50018007f0308104070037, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x3481a130db03d817c0b205301e4082039, 0x3c81d40b2039, 0x25c12401e40c0039, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x6f5c10007f03b01b80bc03e, 0x1fc0ee03f, 0x17e03f, 0x7002000c105e02e0140040, 0x7002000c105f02f0140040, 0x2000e106f03701b00d006082f0170040, 0x6904180040, 0x7083040c2041, 0x328134092045, 0x1a40ca045, 0x1b40ca045, 0x1d40ca045, 0x33813c092047, 0x6a68190048, 0x3c81640ae049, 0x3c81840b2049, 0x3c81a40b2049, 0x1ac8067033009c04c, 0xe603701a00cd065031011804c, 0xd20833018604c, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0x35e9a9b070837c0ac04e, 0xd646a6c19c04e, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x35e80e106c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3c81dc0b2057, 0x3f81840be057, 0x3f81e40ee057, 0x1ae057, 0x5e010007903b01d00d0058, 0x7081840be059, 0x1b2059, 0x1ba05d, 0x1fc0ee05f, 0x1be05f, 0x8003841b80c906182e8132060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xd916c2c1c0060, 0xa802e007903881b80d0061, 0x7002000e106082f8170061, 0x7083741b2061, 0x70837c1b2061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0xd85830c0cc064, 0x36160c303e01c40de064, 0x1b40d2065, 0xe6065, 0x3e81e40ea065, 0x3f81e40ee067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x1de06f, 0x1e108003c81e20ea07403981b00c90580288110070, 0x4001e20ec064830c152070, 0x1b0b0748324152070, 0x12c07c02000f10740334160070, 0x6d9c162070, 0x8b02000f207883a81d00df06e8340174070, 0x6d9c3e010007603a01a0070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0x1b6707e03c80f8072, 0x1ea075, 0x1ee077, 0x1f2079, 0xfe07d, 0x1fe07f, 0x11083d01b80d806a8288114086, 0x22107e83b41c20d806a8288114086, 0x34c0e605b02a014e086, 0x186087, 0x3900d80680324186088, 0x2a4132089, 0x324152089, 0x970192089, 0x8741b40ba04f027012408a, 0x8841b40ba04f027012408a, 0x8b41b40ba04f027012408a, 0x8c41b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x8c41b80bc050027412808c, 0x33413a08d, 0x8741bc0be050027c12c08e, 0x33c13e08f, 0x186093, 0x3a80fd06c0354186094, 0x7501b80d806a8348188094, 0x6c826412e095, 0x19405a0270130095, 0x5a8274132095, 0x6d81ec0be05c02dc164096, 0x7581ec0d806b834818c096, 0x5b827c132097, 0x37c13e097, 0x492098, 0x3a80e106a830c13a099, 0x384142099, 0x5c82dc152099, 0x6082e4152099, 0x7083641aa099, 0x7083641ae099, 0xcdd663413c09c, 0x13e09d, 0x38414209d, 0x7e82f415a09d, 0x7e82f416a09d, 0x7e830417a09d, 0x7083741aa09d, 0x38414209f, 0x6082fc16e09f, 0x37c17e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x7002000c105f02f01700a0, 0x4001fc0f807083781b80d806b83401860a0, 0xf004001c20de06e03601a00a0, 0x3841820a1, 0xcdd66341c20a1, 0x1860a3, 0x4b20a8, 0x3900f106c032418c0a9, 0x4ba0ac, 0x7e83c41da0ad, 0x6c81680b3, 0x7e830417a0b5, 0x7e83d41aa0b5, 0x36ce0bb, 0x3f41ba0bd, 0x3f41da0bd, 0x3f41ea0bd, 0x3fc1be0bf, 0x18a0c3, 0x18e0c3, 0x1c807403601920c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1a60c3, 0x3a80f406e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7581ec0de06c035c1a40c6, 0x3841a20cd, 0x3841a20cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x7e83841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x7f83841be0d7, 0x3f41da0dd, 0xa803e010007883b81d00e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x444199, 0x450199, 0x462199, 0x4521a7, 0x4421b3, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x4601cd, 0x4521cf, 0x4381d5, 0x4421d5, 0x4601d5, 0x43a1d7, 0x4401d7, 0x4441d7, 0x4601d7, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x4601e1, 0x4521f1, 0x43a1f7, 0xa804b8258, 0x542259, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xdb, 0x8003841aa0d00618274132060, 0xd4d030008003a, 0xd8583f818607e, 0x1b0b06181e40d2029, 0xd8584001b80d8064830c110060, 0x1e107e83841a00cf066830c09c04c, 0x1b0b06181e40e2069, 0x6c2c186051, 0x36160f006182000f2060, 0xd85830c0fc07c, 0x8841f80f806e03601aa0c3, 0xd858404186079, 0x9642000f107703601920c3, 0x7002000ff06183041700ad050010003c01c, 0x8741fc0f806f03601ae0c3, 0x3617a1507883701b00c304c81fc0f20770340160092008, 0x36160e006182000f2061, 0x1b0b06182040f2061, 0x12e05200f20650308154092029, 0x35e80d606401e40c2059, 0xd85ea6c39c0de06b034018609f03c81840b8020, 0x1b0b06181f80f2061, 0x36160c906181e40c2039, 0xd85e9001b00d006181e40c2039, 0x36160d606a0320186068030817409a008, 0x1bd7d7a6a6b37425c08003701a80c805e02d414009d04c82500f20610280100074030014808003e008]
def ts : List Step := [⟨0x1b0bd20034018609e04a01e40c2039,61,0x12f00f00310062807b02c4058401d80dd006e036401a00f701f6051c082811a0224018c0a801540136053008980b502bc0404088810001fe03f801f80490088026400980eb02be01480228142020800f0081008d01ae036000f004002860514075004101720098021809a012e05800ac815a⟩, ⟨0x1b0bd4d87381bc0d606a034018609f03c818404001d,5,0x31010405740a30105⟩, ⟨0xd85e9001a00c304a01e40c2039,52,0xd203c00a50164024c04c008f011f003e00ac06800da02c6018c0aa0113016a05780808111020003fc07f005f007e0124029004500ac011c0a101040078040805d80eb0130035c06c0160003c01000a1814501d4010405c8026008602680ac815a⟩, ⟨0x6f5f5359ba08003f41bc0d606402e016e0b5050027c12c06802c014008003a018008003a008,15,0x400100080012031c00d00c6024801a407080f0001e05280398118⟩, ⟨0x6c2f4800d006181e40c2039,59,0xc00440085010405180b3002b01b20334065816501b0035c04c008d02c0041408d011200c605400aa014c022602d40af01010222040007f80fe00be00fc02480440132004c075815f00a4011402b00470284041001e0102003c01000a1814501d4010405c8026008602680ac815a⟩, ⟨0x1b0b068830c0f2061,25,0x4c00ee027403f8095015a0420083810a028e041408d811201fe03f804c814001d60530021809a02b2056805a015e⟩, ⟨0x36160c303c818409e039,56,0x2b0050c05700400218042c045804d00000004041007100e000100ad809c010a0018039001101d40414020811b0238044c05a815e020200980a300620094026c0078150023004480a6007500c2059c0b4015f00c603c8088810001fe03f800980eb008602680ac815a⟩, ⟨0x37afa9bd2084001fa0e1068030c14008003f81e40d00650308138092008,24,0x216039c042807c01120538086008b00f20208038801002b604700a300750094026c021809a023001f40a38105⟩, ⟨0x6c2f58e0e106c835c1860680338124030006,9,0xa03600828118022403fc07f0150⟩, ⟨0x1b0b06181e40c2039,51,0x1a409200f302ae03980b5808500f8001c025809c02d405a40078075028c0184036006202ce057c0098049004c00fc02f80ea020a010408c011200c603c80a800b302a803ac0a60043013405640ad0113016a05780808111020003fc07f0168⟩, ⟨0x3617a9b06181e40ce061,75,0x25806b0060003c00d8034002a00800198019014300fc02f80a2807c01c601840ab80fa026204a809280fd016c04300410085028c02e406180c801d4041402081440284041003180f20166055004d80eb022602d408080b1009002b8027011b028005400888100011a00a403a808c010c020c02d00a102bc047008900ff01fc05b00a60043013405640ad0148⟩, ⟨0x1b0b06181e40ce061,74,0x35014a006c00cc07180680102019809400b601ce0294096812a01e8043c05300d402aa03e805380a8017a0088039814102da020c043008c00ea00a404680ae015402c402d004e0090028405c80c301d40414081804102880508082011b0238044803180f202a0055004d814001d60530021809a02b2056808980b502bc0404088810001fe03f80b4016c⟩, ⟨0x35341c008003f41520a004e826408003a,4,0xd2037806b014a⟩, ⟨0x14007082000fe06102080e004001f,3,0xd801d006d⟩, ⟨0xd85ea683920d806b830c0f2061,59,0x148023000b002400a4034801e01bc05bc0a50170006602fc071812802ae04b4094812a0172030c06401440284041008a8117023804480598154008603ac04d0113016a0578080816c013805b801e00e90080050c0a2806201e4018c088810001fe03f8075004102b205680810148⟩, ⟨0x4b81c806c03401920c3,2,0x5d00bd⟩, ⟨0x37ae25c04001e40d00650308124070029,6,0x388059009401d408c011c⟩, ⟨0x3617a9a06181e40c2058,48,0x10202d80b8812a02e40238040003b010802c4047808900b2016805c80c3020a046808e015002bc05a001e00400286051403100f200c6044408000ea008204080398173013805b80b6014c0086026804d815902b4044807f80fe⟩, ⟨0x1b0bd4d030c0f2061,73,0x5500b0038806880ef00b6036407880b101ce034c05b010c021a020409d013e024604880990171025604a4095002202e4020c0430029011a05d003980e90080050c0a28062028202e406180ea0204041408180410284041008e006301e402cc0aa00eb022602d40af0101022204000b40173013805b80b6014c0086026804d815902b4044807f80fe⟩, ⟨0x36160c906181e40c2059,42,0x5380ae009801e809700b7021804a804101720106023405c80f7018603a807d8147020a046c08901540136026402180eb013405640ad0113016a05780808111020003fc07f0168013805b80a30175⟩, ⟨0x1b0b064830c0f2061,38,0x9500b6021805c80410080010802c4044805900b405d805c80c301d4041408e011201360530021809a02b2056808980b502bc0404088810001fe03f80b4016c013805b80a30175⟩, ⟨0x1b0b06181e40c2058,65,0x180032007001a00cf01c601f009a80e6016c042c04700820076021404200b1011e019c04480b200b2016805c80c301f003f0082811a023805400598154016a05780b4014602ea00f0074804002860514030817702e602700b7016c0298010c04d009b0224018c0790111020003fc07f00ea008205640ad0102⟩, ⟨0xd85830c0f2061,47,0x15c02b006001aa035801080bb010400780ae0083005205e00200143028a01840bb814602ea05cc04e016e02d805780a600eb0086026c04d015902b402e40750105008205100a10104022e044803180f20222040007f80fe⟩, ⟨0x1b0bd4de6e81b80d806b835418608003f81e40d0038,49,0x1c0030033c01200670164007802d8019029202c401a00bf026802d8071807c012004e009c80e6012403a405c80c3019003a807c00fc0204041408e011201e4044408000ff01fc02cc0aa010a02a202500bc80a3014802d40450148⟩, ⟨0x36179bb12403701b00c906181e40ca038,10,0x680bc002a053408b011201fe03f80aa0179⟩, ⟨0xd85ea6f42a0d806b83541a00c305002600fe0790340194092018,48,0xc0000007000300dc014c00d807a01e2032805b80b6025c04c803e013901cc024805c80f7018603a807d80fc028e041408c011202a002cc0aa00b5021802c005a01010222040007f80fe013e02500bc80a3014802280690014⟩, ⟨0x1b0bd4d835c1aa0c304c02000fe07903401940b2038,40,0x5c00b001c80db003a03a001e817c004400a0030817b01a4040c08b811200c603c80850151028a050c020017a021802c005a01010222040007f80fe013e02500bc80a3014802340750041⟩, ⟨0xd85ea6c1ae0d506182000fe07903401940b2038,31,0x2fc071813901cc02480a480d402fa030c06400f2016605500850151011a02d408600b001680404088810001fe03f804f809402f2028c0520148⟩, ⟨0x2000f407083701b00d5068030c174060,11,0x3080490133027203f405b00b9018603200750148⟩, ⟨0x6c2f58e0d506182000fe07903401940b2038,65,0xa0024009400f001c0036052406780ca018204d009900e3027804e009c80e6012403a40200143028a01880bf0085011202c802d80b102fe043005800b5016802e407b80c3019003a807c00fc020204080828041022a0470089006301e4044408000ff01fc02cc0aa010a02a202500bc80a30148023404f8148⟩, ⟨0x3617ac706a830c10007903401940b2038,36,0x12604e80610136026e04180870085010e02c802d80a002a4052c0c000c3019003e007e0105023804480790111020003fc07f01540214054404a0179014602900468148⟩, ⟨0xdb387802000f107403841b00d506182800e0060,15,0x39006001130156037c08600930124030c0640100020203c80850148⟩, ⟨0x1b0b12c07841e20e806c035418607903801b0090044,38,0xb008e0212005c0a9811300f603b803980a90158044007c813d025804ec09c8101028e041408c811201660550085009402f2028c05200aa0222040007f80fe009e03b409f80af⟩, ⟨0xd8583c41aa0c303c81a40ca059,37,0x61028a03b00a1812d0084010006100e90304060c021809e00de053c0a600760144030c06400ea01f00408020806301e4044408000ff01fc055004a0179014602900468148⟩, ⟨0x70830c142018,8,0x5a00d4016002201b6038006a0103⟩, ⟨0xd8583601aa0c3050027813808003c81d00ca02d,42,0x36006a00a00194032005101ec02c00898145021802380a180930124010009e012701b2030406000c3019003a80808102008204480790111020003fc07f01540214054404a01790146029004f8148⟩, ⟨0x6d9c3c010007903841b00d5068028013e060,5,0x11301c804300498092⟩, ⟨0x6d9f58e1f60e006d834c1980ca04001fc0e106f83201860bc05a02c813e09c04c81e40b2039,26,0x2e00610170018005d8074019c0394010010d010a038806880e3017203fc08281440284041003180f20166017c0c28027⟩, ⟨0x36cfac708003f81c20d5068030c13e09c03c81800b2039,43,0x180035805400a4018403a008502ae062004880cc01de03c407a817f01920430089810502880508082006301e402cc02f8132023a048809c81210276048c09f01380250048009e0187030a009c0468101⟩, ⟨0x1b0bd63835418609c04001e40ca059,50,0xa18145008001b00ab002a00a000bc032008e00a2054c0a90114016a0624094013c0272061c01c0186017203a808080410224044408000ff01fc02cc0aa010a011a017c02e804f01da01780118185004e06040c20151012805e405180a4⟩, ⟨0xd85eb1c1aa0c304001e40ca059,44,0xd801a402a005301e203700a2812802a6050c09e0139008002480bf801e01be05240c5018501da0178011802700be060405c80ea008203c8088810001fe03f805981540214025005180a4011a06100a88179⟩, ⟨0x1b0bd4d03c41aa0c304e81e40d0059,47,0x30029004f007c03c40b900ec0258054c039813b02720048014009202fe007806f8149017203e00a10104022c044805981540214023407480400286051403100f200c6044408000ff01fc03a8020809402f2028c0520102⟩]
def os : List (Nat × Nat) := [(355,0x1b0bd20034018609e04a01e40c2039), (356,0x1b0bd4d87381bc0d606a034018609f03c818404001d), (357,0xd85e9001a00c304a01e40c2039), (358,0x6f5f5359ba08003f41bc0d606402e016e0b5050027c12c06802c014008003a018008003a008), (359,0x6c2f4800d006181e40c2039), (360,0x1b0b068830c0f2061), (361,0x36160c303c818409e039), (362,0x37afa9bd2084001fa0e1068030c14008003f81e40d00650308138092008), (363,0x6c2f58e0e106c835c1860680338124030006), (364,0x1b0b06181e40c2039), (365,0x3617a9b06181e40ce061), (366,0x1b0b06181e40ce061), (367,0x35341c008003f41520a004e826408003a), (368,0x14007082000fe06102080e004001f), (369,0xd85ea683920d806b830c0f2061), (370,0x4b81c806c03401920c3), (371,0x37ae25c04001e40d00650308124070029), (372,0x3617a9a06181e40c2058), (373,0x1b0bd4d030c0f2061), (374,0x36160c906181e40c2059), (375,0x1b0b064830c0f2061), (376,0x1b0b06181e40c2058), (377,0xd85830c0f2061), (378,0x1b0bd4de6e81b80d806b835418608003f81e40d0038), (379,0x36179bb12403701b00c906181e40ca038), (380,0xd85ea6f42a0d806b83541a00c305002600fe0790340194092018), (381,0x1b0bd4d835c1aa0c304c02000fe07903401940b2038), (382,0xd85ea6c1ae0d506182000fe07903401940b2038), (383,0x2000f407083701b00d5068030c174060), (384,0x6c2f58e0d506182000fe07903401940b2038), (385,0x3617ac706a830c10007903401940b2038), (386,0xdb387802000f107403841b00d506182800e0060), (387,0x1b0b12c07841e20e806c035418607903801b0090044), (388,0xd8583c41aa0c303c81a40ca059), (389,0x70830c142018), (390,0xd8583601aa0c3050027813808003c81d00ca02d), (391,0x6d9c3c010007903841b00d5068028013e060), (392,0x6d9f58e1f60e006d834c1980ca04001fc0e106f83201860bc05a02c813e09c04c81e40b2039), (393,0x36cfac708003f81c20d5068030c13e09c03c81800b2039), (394,0x1b0bd63835418609c04001e40ca059), (395,0xd85eb1c1aa0c304001e40ca059), (396,0x1b0bd4d03c41aa0c304e81e40d0059)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 355 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2f3178cbc45e12d91678b385842c095d8ac25602a99544a8e54629e14e4a4852229094389e04e426792c092c48b24391f48da46322e90dc8184071e88d9c6763141800b8c52228c13f89e44c826212e894849e24811b088841e1f60fa87cc2c616104281cc02600d else (if page<2 then 0x5ff2ff57d6bad5c2ae056f6b535942bf95f8afb5762b25580abf55f2aa14e8a6152f29594a4a29513a87942ea0b50226312d095c4ada54929e94749da4dd26c91748424112048dd4692344fc47cb3d59d30e9474939e1ce8e4a72038c9c58e2470c37a1bbcc105f8 else 0x7b8bdc1ed8f607ad3d01df0e9f743ba19cdae657303929c8ae3170e386dc26e106feb7e5be2de66f2b74db8edab6cab641af8d5a6acb53da8cd3f692b491a46d1e68eb461a04cff676b3ad9a4ca7652b281928c8b641b1f98fac7863b31d58e0c69631b1758aec54)) else (if page<4 then 0x93a49ce4df26d935c9aa4d1264931c92e487242920c8d63dd1eb8e946e234b18a8b844561fb0f1874439e1c90e286fc36e1ab0d1860c2f21750b8859c2be1490a084f4206101076837c1b609103d81940ba0070007ff3fbdfdcfe37e1beb9f30f897c03dddeeaf74 else (if page<5 then 0xab1d52ea8552ca9554a6a51527a8a5446a2150fa87542aa13500a7e53e29e14eea76d3b29d74dea6ed36e9b54d9a61d2e2939492a48523e90547aa32d13283140b9fc4ede7493919c44d6a6b33529a5cc8a63b3189894c0a5f92f49734a8e4f527993c49de4ed275 else 0x626b133898c4a624710b87fc3ce19b0cb859c17e04afe57e8beddf5af877c0bdcdedee2170bb825b56da16b9ac5d626b0f586ac2d612b03565))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 8, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 328) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin6Pg328 : ∀ k : Fin 1, 5775 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 5825 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (328+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 329) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg329 : ∀ k : Fin 3, 5825 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 5898 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (329+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 332) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg332 : ∀ k : Fin 2, 5898 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 5952 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (332+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 334) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg334 : ∀ k : Fin 4, 6044 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 6094 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (334+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 338) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg338 : ∀ k : Fin 4, 6094 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 6145 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (338+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 342) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg342 : ∀ k : Fin 2, 6145 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 6195 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (342+k.val)-6145) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 344) : 6145 ≤ seedRef (i) ∧ seedRef (i) < 6195 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6145) := by
  have h := origin13Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6145 ≤ i) (hi : i < 6195) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (i-6145) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 6145+(i-6145)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt13 (i-6145) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg344 : ∀ k : Fin 1, 6195 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 6242 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (344+k.val)-6195) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 6195 ≤ seedRef (i) ∧ seedRef (i) < 6242 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6195) := by
  have h := origin14Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6195 ≤ i) (hi : i < 6242) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (i-6195) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 6195+(i-6195)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt14 (i-6195) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg345 : ∀ k : Fin 10, 6242 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 6299 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (345+k.val)-6242) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 355) : 6242 ≤ seedRef (i) ∧ seedRef (i) < 6299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-6242) := by
  have h := origin15Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6242 ≤ i) (hi : i < 6299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15) (i-6242) := by
  simpa only [show 6242+(i-6242)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt15 (i-6242) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6299, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs334 : i < 334
  · by_cases hs329 : i < 329
    · by_cases hs328 : i < 328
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
    · by_cases hs332 : i < 332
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
  · by_cases hs342 : i < 342
    · by_cases hs338 : i < 338
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs344 : i < 344
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs345 : i < 345
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16]
  by_cases h : i<6299
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6299 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6299) hj
    change Sat f (wantedMask (i-6299))
    rw [q]
    exact outGood f good _ hj
