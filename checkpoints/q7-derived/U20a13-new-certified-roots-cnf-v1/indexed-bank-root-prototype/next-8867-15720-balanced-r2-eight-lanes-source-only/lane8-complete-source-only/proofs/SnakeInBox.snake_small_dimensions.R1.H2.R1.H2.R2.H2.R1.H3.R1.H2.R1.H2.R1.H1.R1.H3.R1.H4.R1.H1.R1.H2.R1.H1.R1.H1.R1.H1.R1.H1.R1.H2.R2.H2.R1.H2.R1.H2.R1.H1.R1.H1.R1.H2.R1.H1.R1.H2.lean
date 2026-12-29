import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x34012005, 0xc8044012005, 0x148064012005, 0x4401a005, 0x9401a005, 0xb401a005, 0x13401a005, 0x37af9e714809c049c0eb030810407e0310170080022005, 0x26005, 0x6402a005, 0xd402a005, 0xeb05a026002a005, 0x32ec0900090040014006, 0x46007002000c8058028008, 0x37ae26704f017804001f00d0064028008, 0x9402a00d003801800a4048008, 0x2c806402e009, 0x8140d404101d00c402200a, 0x43205a01d007803600a, 0x40a06a01d00b805800a, 0x1d600b, 0x8240b803c010006802800c, 0x8540b803c010006802800c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x6f5c0b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0xdeb81f40b603c010007c02800c, 0x10481840b603c01d808002800c, 0x6f5c0c205b01d808002800c, 0x353a22107583701a000d, 0x8f02780bc02000f806802c00e, 0x8f02780bc03e010007c03400e, 0x2780bc03e00f, 0x11e00f, 0x36440eb06802e01400990470220098010, 0xcbb0240114010, 0x2aa0a003000fe04101a80a4040011, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x122011, 0x19ba138050013009204802000e204101e00d4052012, 0x43007202d01580a8012, 0x1f807c036017, 0x12e017, 0x19b806c034017c0a0048821c03c018, 0x5600f005902b0150090018, 0x359027007583701b00d0048821c098018, 0xcdd65dc130018, 0x66e0130018, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x3c81840b2019, 0x6ea83900f107583401920c604401840b2019, 0x132019, 0x4f80fc03e01b, 0x16c03e01b, 0xfc07601b, 0x13601b, 0x19b80cf02f814009a04b024410e01e, 0xcf02f814009f04d025811c01e, 0xcf037814009f04d025811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x1f80dc05e01f, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0xa0030010004101e00e005e020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0x2800eb060027813007f03e8104060020, 0x2ac1550a4049c140060020009804101f00f006a020, 0xa0030010004101f00f0070020, 0x5001720b10400104078020, 0x1d60b1048810407c020, 0x19e60cc82f81740b805b82c012c08804380d806a028, 0x3f01c80d404001f20e806c03401920b5054821c06a028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080c405a029, 0x1a140758104062029, 0x2080e406a029, 0x3c8104072029, 0x2aa12701e4072029, 0x1b2307581e40d2029, 0x19e707580e805c02c, 0x1a1405702b005c02c, 0x1b406202d, 0x3e81b409a02d, 0x19e7075827812007102080fc06202e, 0x162031, 0x4ca034, 0x2080e406e035, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x1babd6483f01c008003c816c076035, 0x1ac907e038010007f0360158078035, 0x1f407a035, 0x3e81e40ea035, 0x7a82e416a035, 0xdb03d817c0b805b829812c036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x19e612702a0130039, 0x1a4106002e808003a, 0xd37690417403a, 0xbe03f010007d03a01b00b803c, 0x15509c008203d, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0xeb06602c01400910438138098048, 0x6a734da0e806c0340132094048823010e048, 0x3081640a2049, 0xd4e83ac1920a0048821c09c04c, 0x1a9b067033009c04c, 0xdd584001d60d006682300f804c, 0x1d60dc06a834019e0cd064823810e04c, 0xeb06e034019a0a0048823811004c, 0x36440eb06d034014009904b824411004c, 0x1a9d07583701a00c9050024411c04c, 0xfd075834019a0b0050024812204c, 0x7301d60dc066832412204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x353a1cc075834018804c, 0xd646a6c19804c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x3881840a204d, 0x99019a04d, 0x6c881d60c9058028012204e, 0xd646a6c19c04e, 0x6a7419c04e, 0x3881840a204f, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0x1a9d075832414009104381c40c2051, 0x69bf2900eb04881c40c2051, 0x36440eb04881c40c2051, 0x1a2051, 0xd6481680ac054, 0x1ac906b03500ac054, 0xb6055, 0xb6057, 0x3645ac703c81840b4059, 0x1ac903c81840b4059, 0x1b2059, 0x3f81f40f605b, 0x1b605b, 0x1d606b, 0xdbe07c01d60d006482c0152070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x1d6073, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0x6eac1f807c, 0x55a07c, 0x6eac1fc07e, 0x1560aa852027012c06601b00cc0500264110087, 0x23c112087, 0x648244112087, 0x25c112087, 0x648264112087, 0x6482a4112087, 0x6c034013e09904a0244118087, 0x19907403601a00c904c8244118087, 0x75834019e0c90500244118087, 0x3ac1b00d006783241700a004c825011c087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0x67827c11e087, 0x31c11e087, 0x3ac19e0c90580280122087, 0x7381d60d00678324122087, 0x1d60dd0678324122087, 0x126087, 0x5b826412e087, 0x6b827c12e087, 0x270132035c12e087, 0x7381d60cf066832413e087, 0x7381d60d0067832413e087, 0x5b82a414e087, 0x4b022507c83601a00c905c02c0152087, 0x7201f20d70680324152087, 0x67832418e087, 0x6b832418e087, 0x6401a00a00488238118088, 0x64019a0c90580280122088, 0xd9103ac1d00d80678324122088, 0x6601b00a004c8258128088, 0x7201d00d8068032418c088, 0x10e03a01c80d806a032418c088, 0x8741dc0eb068033c124089, 0xfc83601700a004c825012208a, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x12a08d, 0x17a08d, 0x1ba08d, 0xcf037817c0a004f826812c08e, 0x6c01800b105702b0150090, 0x1f00d804001e20eb0680324180090, 0x7341a00cd0580280124091, 0x6c034019a0b505802a4132091, 0x3300f906482d4132091, 0x7882c4152091, 0x21d07703781a00cf06302e8158092, 0x2000f907883ac1b00d0067832418c092, 0x4500f206d03581a8092, 0x2d4132095, 0x6601b00b705a8280132096, 0x8941ec0de06c035c18c096, 0x5c82dc16a099, 0x7c82e416a099, 0x964172099, 0x49e09e, 0x6f835c19e09f, 0x4b20a8, 0x7c82e416a0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x8083c41d20b1, 0x4ca0b4, 0xf907403601aa0d0066832418c0b5, 0x7e83e41ea0b5, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0xfe04001fa0fa07a03b01b80bc, 0x4e20c0, 0x3ac1c00c1, 0x6a83341920c5, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x3741aa0cd, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0xd6483681ac0d4, 0x5220e0, 0x1d60e5, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x8083fc1f20f7, 0x5560fa, 0x55a0fc, 0x37ae119, 0x37ae11f, 0x37ae129, 0x408141, 0x410141, 0x428141, 0x37ae141, 0x408159, 0x410159, 0x37ae17d, 0x37ae17f, 0x438191, 0x448191, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x46219f, 0x4521a9, 0x4381b1, 0x4401b1, 0x4521b1, 0x4621b1, 0x43a1b7, 0x4421c5, 0x4401c9, 0x44a1c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4581f1, 0x4601f1, 0x4421fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x37adbab, 0x364614007c83ac1b00c9060024410e08002080a4040019, 0xf107583a01b00c905802a4122087, 0xd91e7981f20eb0680324140099048821c082031, 0x7203881b00c803e41d60d806a03401920c60600280122088, 0x6f5f53a221075832413605c01e0080028005, 0x3ac1c00a003081640a0020, 0x3755b2207883ac1a00c9050024411c0870308164098019, 0x19b81550300150098040010407e03801800a4040005]
def ts : List Step := [⟨0x1baad9103ac1920c0050026012208703081640a2020,48,0xea057402d80e700ae01a006e013a01e200f805f80c302b8037404680900128035008280aa015602b408700ae0232043c0aa0113029c0448052009d0132031c00000b7013801f007f00f801ee00f401b814b0220053c0a88152⟩, ⟨0x69b833c1180758280134091043810407e03801880a4040019,14,0x22004d006401dc007814d0008017807f014b0220002c000007b⟩, ⟨0x1b220a004601d60da064830014009104382000f006102880d4040019,45,0xac0150033c02d815f02100418096813a028c0228044812601b8039006980dd011a0240049806800aa00e001c810e015c05400a70112013a031c05b809c022001e403e014f02a2054807f00f801ee04640878101⟩, ⟨0xd9103ac1920c0050026012208703081640a2020,42,0x838085011a002000e00bf009203c408d0148029201a40b00121023605540af00a6001600f001e803700f2052c03e0110029e05440a900f701f003f808c810f02a005380890101013a026400000b7⟩, ⟨0xd4e83ac1d00da06c03401920a0048823810e04c,12,0x1ac04dc06881270212034808300dd010a023805b8151⟩, ⟨0x7583a01b00d00678324122087,6,0x9b813e01ac031406800b7⟩, ⟨0x1b23d37e6e01d60e006482801220870308164040019,57,0x8f0234004007981070024039c044802101b804ec020813a026c012007880d6017e030c01200dd02c40238048009502c60298082809e0152054404d814f02280464087810a02020408052009d0130056c05b811c02aa054c06d014a018e036c01d803a00160000058003d⟩, ⟨0x364626512c03e41d60d806483001520a0048821c1000610288120082019,24,0xfc034c04b0091024e02a4067015700d003d001c00fb00d2045004e80b7024205540a980790232043c08080f6⟩, ⟨0x1fa0eb067028012208e04401c40c2051,8,0x20e0214041009601220538089009d⟩, ⟨0x66e01d60e0064828013009104381840b2020,39,0x55c07380a902cc02fc078811a029005240b2816301ec016c02e015600f804400b200b0007a00dc07b80f801fc045008c810f0202029004e8099010002dc090815502a605840ad8102⟩, ⟨0x1babcf383ac1c00c9050024410e079030816406a020,34,0x32807800c601c003680b2011002380480095018801a002780a300a001b004e8099012e056c06381210248055403c807d01ee04640878101020405440a78110⟩, ⟨0xcf466e42800f106002c412208002080f006a020,5,0x5f00b401440738068⟩, ⟨0xd91e6e41d60e00648280122087030816406a020,36,0x28c037007c816901ba0238048009502c6041405801680218043408880a4013a0264063812102aa054c03c807d01ee04640878101020402a404d014f0220052c0ad8114⟩, ⟨0x26407e83ac1a00cd050024411c088,3,0x2140838092⟩, ⟨0x1d60e0064828013009104381840b2020,44,0x1600414030005a00a2039c034016301880254048008e02d602fc078811a02900524034816a0152026803c814f00fa04400a58167024205540a98161016e03dc08881140232043c08081020148027404c815b⟩, ⟨0x1bd7d3703ac180080030816c06a02000c805002200c,17,0x64029a00a403b804f0070007c09080790232043c080803900f803f807c00f7⟩, ⟨0x1baacdc03c41d60d4068033c1920c0044021c10006102e016c0b204101c008003200c,31,0x48000c0051008201a002400f90198051409e013901ae00f8085810c021a0290005800001a001e408c810f02020414055810e007a02b80aa0113⟩, ⟨0x69bb370265075834019e0cd064830012008704001c00c205c02d8164040019,37,0xf901c4050809800d8017405b807e0105015402ac056815502da00e407d8069021c043008680ae02a8044c05200c7007a002c00280260294036c00000d000f803f807c00f7⟩, ⟨0x1b22cdc03ac1a00c9060024010e08003801840b80590270130040019,43,0x45407480aa015602b40aa801c009204680a4014902de01e403e00d0029e023404a01510078054807b80f801fc04380570119021e05500898150029c044808080a4018e00f40058005004c052806d8000⟩, ⟨0xdd5ea7737026507c83c41d60d8068032414008702e01580a804e026008002800c,28,0x25c01180a080c901e4033006100430090006400e806f0164045408480e9014c03f0068009e011c02540a880c702aa041403480fb⟩, ⟨0x37579b813283e41e20eb06c03401920c0050021c10006102e01580a804e0260080032011,30,0xa0031008401540078019006000e403c816d00f8053c0b8806901ee03e007f00ae002c046408781010014002c00180050000046c0908155⟩, ⟨0xcdc03ac1920c0050026012008703081640a2020,50,0x3c801d00f802780a78094012a033009e01420208045402480f1023402cc0a4014902e4055405480b002a605c0002802b005800b4005803a007600f40130037029403dc07c00fe01b6045008c810f029c044808080a4013a026404b8000⟩, ⟨0xcf383ac1c009804802000f206102c80d4040005,31,0x700248005001200980278055006c028c028006c007a036c0a60111021401e403e80f70232043c0808102024205540a9815202a2053c088000c⟩, ⟨0x66e41f20eb064830016a098048021c0e206102c814406a020,51,0x3c803380e8013e013c02a80d701f800e001c803a007603d805d00d0006c016804a808e001c00bc04b0091005a03f8085810d002c053008880a4013a026406380010014000003c807d01ee04640878101024205540a9815202a2053c088014b⟩, ⟨0x33720f907883ac1b00d0064830014009004382000b805b02600d4040019,57,0x45008e0134031800e00ba00a005b00b800b4035806780d1013e040c0460137025a056809d81440284050c07c807b00d0013c02a803800720430086801602980444000800a00f201f407b8119021e0404090815502a605480a8800c00000414047014f0220052c05000a1⟩, ⟨0x13283ac1c00c9050026010e06102d8164098020,60,0x23401ac08a8051009203a406800130038025400f00050058048c0910026006800d80bb00a10140036c05380160298044408500a4013a020004b80c700f201f407b8119021e0404090815502a600300548175016205d0000009901f601a40a90151029e04400a5817302d8056c0810114⟩, ⟨0x1ac903081680b2019,3,0x27801d003b⟩, ⟨0x9941d60e006482801300870308164098020,61,0x6800a603e40660145027804e406b80d60174016801380b40164045808a80fc01d2034004a802c004c00d80bc0177011c036c085810c021a0464087814c0222029004e80c700fa03dc090815502a60414054817501f6054808a00b102e801a4000009902a2053c088014b02e605b00ad8102⟩, ⟨0x4ca0eb070032414009804381840b2020,57,0x6300cc007c027806e016802c80bc00390076045808a803601d203400070095001000ac0480179015205d40588174001803ec03480160228053008880a4013a026406380010014000003c807d01ee04640878101024205540a9815202a2053c088014b02e605b00ad8102⟩, ⟨0x1a9d13203ac1920c0050026012008703c81840b2051,61,0x7a014a02bc03d80b401da038408b80f20194038c04500ea028a04cc097013b010804fc0a00141027c04f408380c2019603400470095015200ac016002d004c029801b00a3007a036c087011402980444052009d01320260063812502aa054c0a90151016604680a480f1029004640878101⟩, ⟨0xd4e88801fa0f9075832418009f048021c0c2051,13,0xe3022a02a404b00950198050c09e8131022802740a90151⟩, ⟨0x364627013207f01f20eb06e02f0130090030814402a005,17,0xa9005a03fc01300fd006c003400580db021804500a601110234052408c810f⟩, ⟨0x33ce26411083e41d60c004c02400c20590288130040005,43,0x18c014802a004c014801b004002f0006400e801b02fa022c0100107011c036c0a60111013a026404b807900fa03dc090815502a605480a8814f022002cc08d014901e201240a40119021e04040a3813b⟩, ⟨0xeb070032414009804381840b2020,33,0x11501d203400548095012202400bf017c016205ec078811a029005240bd015202a2053c088014b02e605b008a0119021e040408100a4013a056c0638000⟩, ⟨0x3645a6e13283ac1b00d00648300140099048821c10005c02d8130070020,44,0xe005c00a811f023c0134025805100ae01a006980410250012009600bb01aa03800468086006a029c00b014e022400fc05c800c00d2000007580fb0296044003c807c01fc03e007b8119021e04040a900a6⟩, ⟨0x6c8b4dc26507583241800a004c824410e07903081640a2020,35,0x10400b8033023e01ec028805700d0024c0040090030001b00510150029c0448052009d0132025c01f800c00d200000a5811000f201f007f00f801ee04640878101⟩, ⟨0x1ac8d4e09942800f107583801b00d006482641220870400130090020,34,0x47807401e6013002a00f5009003c408d007f0176041c070008d006a0538089010a007e01a407580fb0296044003c807c029e03f807c00f70232043c0808102⟩, ⟨0x1b22d4e09941f00eb070032414009104381840b2020,39,0x2f806000560128024c04801820242055405500ab0158060404e0152021c02b80aa0113029c0448052009d013202000ad80eb01f605fc03c807c029e03f807c00f70232043c0808102⟩, ⟨0xd4e09941f00eb070032414009104381840b2020,42,0x2f005801d80320077014d00e601dc026004d006601ec034005500a2048403601550160054c0c18079029601f0088014f01ee03e007f0119021e040408100a4013a02640ad803f017205fc03480fb⟩, ⟨0xd6489941f80f107583801b00d00648280132091046021c10007902f016c09e04c02000b004001f,35,0x3d407980bc011e035403a003200940084011002300c8053403b006d023403dc07c00fe0232043c0850101020402e4034811c02aa054c0a900f1017603ac07d8041⟩, ⟨0xd64e7984ca0f107583801b00d00668324140099048821c10007902f016c09e04c020008003e00d,24,0x220184031005b01ce01a00440185000e00180010119021e031c000011d02aa054c0a900f10176037407580fb⟩, ⟨0x1a9dcf366e04ca0f107583801b00d0064828013209104382000f205e02d8130080020,27,0x35406080bc010e03e80838088010602c800d0186009002ec06e808e0102031c05c800c00d2000007580fb02aa054c0a90151⟩, ⟨0x13283c41d60e006c034019e0c90500264122087,29,0x11a020002d4095814701f401c4078013e027a037406f8163017c030006280bd018c03100860119021e04280808102017201a407580fb⟩, ⟨0x9941f00eb070032414009104381840b2020,49,0x8f023403cc03a008801ca013002400f100d0015405d805000d801e406e8187011c024004a8188024205540b4016a02a602a405180b102a402680a8818402280464087810a02020408052009d013202600ad80c700d203ac07d817f⟩, ⟨0x36441c80e206c03200f9075836019c0c906002e0140099048821c0c2051,16,0x2b2030c0830025011a00d4048009402a405380890101013a00fc05c802e⟩, ⟨0xd91e9b81f20eb06c03401920c005a8280132091043820006a020,41,0xb40230013803900c8019a016407b003300e6016c03d806a00be0148028815800f2052c03e011001ee03e007f0119021e040401f80d901de036c0758134025204bc09c012c01cc04840aa8153⟩, ⟨0x4ca0eb070032414009104381840b2020,32,0x1ba02f00470105012002a404a809a029e062c0c500c5027004c8094013c026a04b0094812a01de03980c480fb00d2045008100a4013a02640ad817f⟩, ⟨0x1d60d8068033c1920a004c8258122087,7,0x4ac06a813e01bc031405e80b9⟩, ⟨0x3591a9b06703300c2051,3,0x24004a008d⟩]
def os : List (Nat × Nat) := [(350,0x1baad9103ac1920c0050026012208703081640a2020), (351,0x69b833c1180758280134091043810407e03801880a4040019), (352,0x1b220a004601d60da064830014009104382000f006102880d4040019), (353,0xd9103ac1920c0050026012208703081640a2020), (354,0xd4e83ac1d00da06c03401920a0048823810e04c), (355,0x7583a01b00d00678324122087), (356,0x1b23d37e6e01d60e006482801220870308164040019), (357,0x364626512c03e41d60d806483001520a0048821c1000610288120082019), (358,0x1fa0eb067028012208e04401c40c2051), (359,0x66e01d60e0064828013009104381840b2020), (360,0x1babcf383ac1c00c9050024410e079030816406a020), (361,0xcf466e42800f106002c412208002080f006a020), (362,0xd91e6e41d60e00648280122087030816406a020), (363,0x26407e83ac1a00cd050024411c088), (364,0x1d60e0064828013009104381840b2020), (365,0x1bd7d3703ac180080030816c06a02000c805002200c), (366,0x1baacdc03c41d60d4068033c1920c0044021c10006102e016c0b204101c008003200c), (367,0x69bb370265075834019e0cd064830012008704001c00c205c02d8164040019), (368,0x1b22cdc03ac1a00c9060024010e08003801840b80590270130040019), (369,0xdd5ea7737026507c83c41d60d8068032414008702e01580a804e026008002800c), (370,0x37579b813283e41e20eb06c03401920c0050021c10006102e01580a804e0260080032011), (371,0xcdc03ac1920c0050026012008703081640a2020), (372,0xcf383ac1c009804802000f206102c80d4040005), (373,0x66e41f20eb064830016a098048021c0e206102c814406a020), (374,0x33720f907883ac1b00d0064830014009004382000b805b02600d4040019), (375,0x13283ac1c00c9050026010e06102d8164098020), (376,0x1ac903081680b2019), (377,0x9941d60e006482801300870308164098020), (378,0x4ca0eb070032414009804381840b2020), (379,0x1a9d13203ac1920c0050026012008703c81840b2051), (380,0xd4e88801fa0f9075832418009f048021c0c2051), (381,0x364627013207f01f20eb06e02f0130090030814402a005), (382,0x33ce26411083e41d60c004c02400c20590288130040005), (383,0xeb070032414009804381840b2020), (384,0x3645a6e13283ac1b00d00648300140099048821c10005c02d8130070020), (385,0x6c8b4dc26507583241800a004c824410e07903081640a2020), (386,0x1ac8d4e09942800f107583801b00d006482641220870400130090020), (387,0x1b22d4e09941f00eb070032414009104381840b2020), (388,0xd4e09941f00eb070032414009104381840b2020), (389,0xd6489941f80f107583801b00d00648280132091046021c10007902f016c09e04c02000b004001f), (390,0xd64e7984ca0f107583801b00d00668324140099048821c10007902f016c09e04c020008003e00d), (391,0x1a9dcf366e04ca0f107583801b00d0064828013209104382000f205e02d8130080020), (392,0x13283c41d60e006c034019e0c90500264122087), (393,0x9941f00eb070032414009104381840b2020), (394,0x36441c80e206c03200f9075836019c0c906002e0140099048821c0c2051), (395,0xd91e9b81f20eb06c03401920c005a8280132091043820006a020), (396,0x4ca0eb070032414009104381840b2020), (397,0x1d60d8068033c1920a004c8258122087), (398,0x3591a9b06703300c2051)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 350 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x23291888c245f22e916c89a44b21a10c884e42320490187d83891bd0ddc6e036e1b58d6c6b23571a48d0067a3241878b905be2dc14d0a6452a2941498a4051c28c1448a004d426412d88bc4081e20ee058c1b20d5069832c1760a004f027413808403e81f0052026 else (if page<2 then 0x4bc25951d08e7459a27d11287d42ca14509c7fd3fa9fb8fba7ca3da9ec4f5a7a43d19e58f2875136e1b54d946b13541a38cec6723341988cac6543299944c0860129a14bca5452728f9470a2e51228793809b84d926713349724b725a92ac95449f24612008f647a else 0x6a034e5a6cd33698b4b1a54d28693b491a34ccf65232898b6c5a62b3111876c3961c30ad854c265feabed5e8ae35642b1d576aa754caa4d51ca7b53d29dd4d2a68533a945498a4b52528fd428a0b505281d40c9fd4fca7cd3dc9e94f3276d3b29ce4e426e536a983)) else (if page<4 then 0x881c3e61870bb859427610f07e833c11a08b0338133ef9f5af747b53da1e6cf2778b3baddccee37623ad9d62eaa750ba61cc2e5f72c3941c9ee2f714b849c1cdeb6ee376db82dbe6ddb6b5b46da26ce3661b24d8e6c6b5d5aded6b6b03579abad576a5351da88d43 else (if page<5 then 0x9eccf627af3d69e8cf267913c79e34f167733a09c9ce4671f38e9c5cdee6ed3739b94dc66e13679b34d926a334a97fcbfa59f2cd9654b2654528f944499a4c525f929c94a4a3247922c90a48324091ec8f247723a912482e3891c38cf466e30116e89dc496249104 else 0x2b1758aac4d54ea4d51ca7a53b290947ea3e51de8e7472a38d1be8d7465a31d186893438a12d02e815408a03d01a7b73da))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 22, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 342) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg342 : ∀ k : Fin 3, 5342 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 5405 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (342+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 345) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg345 : ∀ k : Fin 2, 5405 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 5462 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (345+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 347) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg347 : ∀ k : Fin 3, 5462 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5516 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (347+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 350) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5516, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs345 : i < 345
  · by_cases hs342 : i < 342
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs347 : i < 347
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6]
  by_cases h : i<5516
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5516 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5516) hj
    change Sat f (wantedMask (i-5516))
    rw [q]
    exact outGood f good _ hj
