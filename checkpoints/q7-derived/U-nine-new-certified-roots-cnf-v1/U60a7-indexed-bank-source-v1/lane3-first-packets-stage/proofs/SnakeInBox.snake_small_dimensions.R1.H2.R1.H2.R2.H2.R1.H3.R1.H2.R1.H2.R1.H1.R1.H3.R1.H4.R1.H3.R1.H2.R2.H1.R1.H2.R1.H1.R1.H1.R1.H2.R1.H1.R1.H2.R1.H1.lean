import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xc304c006000c004, 0x66e800c004, 0x22805401a007002a004, 0x9402a00f206801a80b4052005, 0x2500e905c80b4052005, 0x5200d006502c0140092005, 0xa4012007, 0x1780a404e007, 0x8c02600b002000c8058028008, 0x9402a00d003801800a404c008, 0x9402a00f206801a80b4052008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x5200d0067030815c092008, 0x198e0248048014009, 0x4c80e4032009, 0x42009, 0x112009, 0x353400b, 0xa603300d805c028013409400c, 0x4200d, 0x6f5c0bc03e010007c02c00e, 0xbc03e00f, 0x3534013, 0x37ae07d03080b403a014, 0x12a015, 0x17c03e017, 0x12e017, 0xcdd026010c018, 0xe483681ae0d505d02e01400990490228110018, 0xcc036014009904b0250110018, 0xcc03601700a004c8250110018, 0x19bacc686601ae0d505c0264110018, 0xcc03601700a004c8258128018, 0xcc03601ae0b804f8264128018, 0xcc7030c130018, 0x492018, 0x4c80e4042019, 0x184042019, 0x3c80e4052019, 0x3c80e406a019, 0x3c80e406e019, 0x3c8104072019, 0xb0038010007d03081540a0019, 0x3c81840b2019, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xcde663c03c01c, 0xcdd663413801c, 0xcde663c13801c, 0x3e01d, 0x18404201d, 0x3e80f405a01d, 0x3e81840ba01d, 0x13a01d, 0x6a6b47e0ba04f00e804401e, 0xcdd663413c01e, 0xcde663c13c01e, 0x18404201f, 0x3f80fc05e01f, 0x17c07e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x3f81840be01f, 0x13e01f, 0x3535a3f0a0030010007901f00e806e020, 0x96028008002080f006e020, 0x50018008002080f0070020, 0xb0038010006102c015c09e020, 0xb0038010007f030816009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x1800a20430184044021, 0x62021, 0x184082021, 0xcdd66340c2021, 0x142021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x4ba22c08003a01820b80548280110028, 0xd403a01700b00548290110028, 0x66ec150028, 0x4b2028, 0xc405a029, 0x3c8104072029, 0x4ba02c, 0x1c406202d, 0x500180079030810406a02d, 0x3e81b409a02d, 0x3e81c40da02d, 0x67a415c02e, 0x3f81c40de02f, 0x5c019a08003881a009a030, 0xb802000e206e03601a00a0030, 0xd20684c4900e006082f4080034, 0x1a40d0986d01aa0bc05c02c8148034, 0xd20684c168034, 0x6854168034, 0x3e81e40ea035, 0x3535a4005d02d8074036, 0x2ec07e03b81980ac036, 0xd20684c16c036, 0x685416c036, 0x3c8104072037, 0x3c81dc072037, 0xbc01f40f207403401840b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x3c81a40b2039, 0x172039, 0x68fc1900c005d012008003a, 0x34821c008002e81700b5056828008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x6f5c10007f03b01b80bc03e, 0x4901c008003801820be0500274132040, 0xe004001820b505682a4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x7002000c105f02f0140040, 0x6904180040, 0x974182041, 0x2a8134092045, 0x33813c092047, 0x2f813c096047, 0x3b817c0ae047, 0x1dc0ce047, 0x6a68190048, 0x3c81840b2049, 0xff078837819e0cd06182b409c04c, 0x78836019a0c906182b411004c, 0x3c419a0c906182b415204c, 0x3980f1066830c15a04c, 0xd20833018604c, 0xd646a6c19804c, 0x6b1819804c, 0x3e81840ba04d, 0xeb03fc1e20ef06c030c0ac04e, 0x6a6f47e0ff07883bc0ca04e, 0xd646a6c39c0ee065031811204e, 0xd6307381bc0d0065031811c04e, 0xe703b81bc0d0067832818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x1b22d8585801c008002e015c0aa04f, 0x2e00ef07682000e2050, 0x35e9ac706c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3e81840ba055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3f81840be057, 0xd916c2c2c00e004001780b8058, 0x6bd358e17806b035010007d03c81a00ce058, 0x5e010007903b01d00d0058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x1be05f, 0xd85830c0cc064, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x1de06f, 0x7c02000f1077033415a070, 0x8003c41dc0e806c0324186070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0x1ea075, 0x1ee077, 0x1f2079, 0xfe07d, 0x1fa07d, 0x1fe07f, 0x22107a03601aa0a204a0248114086, 0x32c0b604f026012e086, 0x21d06f03601ae0d20630278130086, 0x92045a0d806803241700b00510280132086, 0x186087, 0x8c41a00b00500238118088, 0x7a03601aa0d0064830c128088, 0x3900d80680324186088, 0x7201d00d00648318188088, 0x2a4132089, 0x324132089, 0x142089, 0x1a2089, 0x8741b40ba04f027012408a, 0x8841b40ba04f027012408a, 0x18608b, 0x33415a08d, 0x27c12e08f, 0x33c13e08f, 0x186093, 0x7501b80d806a8348188094, 0x6a8274132095, 0x6a82d4132095, 0x6a82d413a095, 0x37413a095, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x6b827c132097, 0x6b82dc132097, 0x28413e097, 0x7b835c16e097, 0x6e01f00b905b02d0150098, 0x1f40ea06501f00e406c03541a40c406082f415a098, 0x492098, 0xcdd6634142099, 0x6082e4152099, 0x6082e416a099, 0x6c8354192099, 0x6c835c192099, 0x6c835c1aa099, 0x3b80fc070037419809c, 0x13e09d, 0x37414209d, 0x6082f415a09d, 0x7f830417e09f, 0x7f837c1ae09f, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x3900f106c032418c0a9, 0x4ba0ac, 0x3c41620ad, 0x7f830417e0af, 0x6c816c0b3, 0x3e80fc07c03d41c80b4, 0x6082f41720b5, 0x3ec0fe07c03dc1cc0b6, 0x7f830417e0b7, 0x7f83dc1ae0b7, 0x36ce0bb, 0x8742000ff07b03b81bc0be, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x18a0c3, 0x18e0c3, 0x1c807403601920c3, 0x1960c3, 0x6b183980f1076037019a0c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7581ec0de06c035c1a40c6, 0x3c41a20c9, 0x3c41a20cf, 0x7f83c41de0cf, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3fc1ee0ef, 0x432115, 0x37ae119, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae171, 0x430177, 0x37ae179, 0x438195, 0x440197, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4521a9, 0x4421b3, 0x4421b5, 0x4401b9, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x4381d5, 0x4501d5, 0x43a1d7, 0x4401d7, 0x4421dd, 0x4521f1, 0x4381f5, 0x4421f5, 0x43a1f7, 0x9704b0248, 0xa804b8258, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xdb, 0xd4d030008003a, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x25c07001e4072029, 0x1b0b06181e40d2049, 0x1b0b06181e40e2069, 0x6c2c186051, 0x3900f106c0324186099, 0x8841f80f806e03601aa0c3, 0x2c00e006001f40f2061028010407a020, 0x3617ac707e03e01ec0e006f03601aa0c3040016004001f, 0x16007002000fa07903081540a0020, 0xd858404186079, 0xd8583c01c00c304001f40f2061, 0x9642000f107703601920c3, 0x1b0b12e038018608003e81e40c2038, 0x1b67d4d07002000ff05c0264080036, 0x1b0b12e03801b00c304001f40f2061]
def ts : List Step := [⟨0x1b0bd63836418609903b81a00c205f02c0150038008,25,0x141027e01d0028800c005c020c020009d01b8037804d00bb01ca040c0290110021401d8079010901fe03f807e814b⟩, ⟨0xd8589701c00c304001f40f2061,55,0x25c07d80f3025a048809180f002aa019c0a28075011a05080ab81560164028805300a4011c00dc0528049009005280150010005600b4016002601600360012813c027601580a4007102a804480898115021401d8079010901fe03f807e814b02a2051805a0152⟩, ⟨0x6c2f58d9ba07883801860ad04001f40c2058,20,0x10e025401f808d005c029804700370092012005d8112021403f807e814b028c02d00270100⟩, ⟨0x358c21d07f83c41bc0d8068030c0ac04e,7,0x24c047809501f003e80980134⟩, ⟨0xd85ea6846222107c03801b00d006182c015a09904401f40c205602a00b403c018,36,0x1be0534063809901780348064001f0034006401c0039005c02ec0818140027c040808500b501b2014409f814100ea03c803b010901fe03f807e80e500a4040009b011d⟩, ⟨0x6b1843a0ff07883601a00c3030817c0ac01f,3,0x56801f80a6⟩, ⟨0x1b0bd636a681f00f107003241860ad04c82000fa06102b015005a018,34,0x44008d011c01280ae015b025604a009480c102980448085014b028c02d0075004e0200028c0ac8051027e050403a80f200ec042407f80fe01fa03940290105⟩, ⟨0x1b0bd636a681c00c304001f40f2061,32,0x480574042809e010c00b40ac80b302a401640748158027a04040a8004e00a204fc0a0807501e401d808480ff01ca0148080014b0224042807f00fd⟩, ⟨0x1b0bd4d038018608003e81e40c2059,74,0x2180db00ce03b407880bd0208033001f00a60064012801a00a502b604d00a68139003c04ac09401290182053008280d9013a0214012009e010c00b405180c6019403e007e0140027c040808780b3016a051805a005901d403a40ac0152027a040404d015e020605400270051027e050403a80f200ec042407f80e500a404000a58112021403f807e8144⟩, ⟨0x1b0bd6383fc1f80f807883801bc0dc064830c10005802b015004001f,17,0xb801a0053007881350252045c0a7814d013002ec07c00fc0134010804e8103⟩, ⟨0xd85ea681c00c304001f40f2061,65,0x20052002000e810c02ae0450002814f00d0029c03600b201080288037000c001e052404281600036010001700a6014800dc05280490090057c04d015e02a00138028813f028201d409e8018002602ec072810002060404029010d0220044808a810a00ec03c808480ff01fc03f40a580b3016a051805a0152⟩, ⟨0x6c2f5379ba07883801860ad04001f40c2058,22,0x4a0087007e023001700a6011c00dc0248048009c02ec08001430206044808500fe01fa052c0a300b4⟩, ⟨0xd85ea6c1e20e006182b410007d030817c0b001f,17,0x8c010e023804a0048007e00f00a181030224042807f00fd0296051805a00a6⟩, ⟨0xd4de6ec2f0100078830c15a09804001f40f206803081740b001e,27,0x1e8018012700ca015403f012f005200a0015808a004801b804600310148023801b81000202050c0818141027e01440728052⟩, ⟨0x6c2c1c00c304c02000fa07903401840b001e,19,0xc40120035004e01200b201010224045408500fe01fa052c0a8816202c203a40ac0152⟩, ⟨0x6c2f5360f1070030c15a08003e81840b001f,8,0x92058c01e0112021403f807e814b⟩, ⟨0x6a6f42a178078835c1860ad04c82000fa07903401840ba058,21,0xd101a604d0035012c01bc01b0059008a01340288037008c0138029004700f801f8050c0818142⟩, ⟨0x7002000ff06183041700ad050010003c01c,7,0xbc07180e200f801ec0800101⟩, ⟨0x342a17806082e413207d03c81a00c2058,5,0x6600ca01b406d8071⟩, ⟨0xd85ea6c3e01cc08003fc1e20cd06182b410006802c0124060008,17,0x940102041c05380ac001a018004501430206044c006014b0220042807f00fd⟩, ⟨0x36160e006182000fa07903081600ac049,68,0x1260418047809401bc020804d001401000170045816a026804dc098812d02440494091816802d2003000580a6009a00d4025804f0022005402600a00090059c04e80bb01f003e805480aa0286040c08801110224045408500fe01fa052c0a88146016801640a10141027e01440b100e500a405940b3016101d205600a90149⟩, ⟨0x6c2f537a15078830c15a09903e81e40c205802b812404201e,28,0x25a02280460123001a05a00538169001c013401a804b009e004405d80e500a4050c0818110022a042807f00fd02a2051805a0149⟩, ⟨0x1b0b070030c10007d03c81840b0049,31,0x21c0460094014c02380230049009005b00b581650292050c0818112021403f807e814b028c02d009f805102c40394029016602c203a40ac0152⟩, ⟨0x1b0b070030c10007d03c81840b0020,39,0x3700a60165028e04a402a812d01120228046008e013401200a8014302060448085014b0284059803a016d028204fc028816202c203a40ac015201ca014803b00f2021203fc07f00fd⟩, ⟨0x1b0b070030c10007d03c81a00c2058,67,0x24c053009001280280053809601380274050809a01ba037005d0131024c04940b4016901f003e805480aa0286040c0a0013e0204044808a810a02a2051805a00ea0284041403a016d028204fc028816200ec03c808480ff01fc03f4027804b01760394029004d004a00900188035020205980b080e902b00548013816e⟩, ⟨0xd85838018608003e81e40c2058,41,0x5301b404a802a80bf028e02a00b780c1004800c401a80270096013c0b7010500e805b40b30141027e01440b100bb01ee039407c010100a401d8079010901fe03f807e815102a403a40ac0161⟩, ⟨0x10007f83c41d00d806b8324186070,9,0x1040268042c0840128015a03e407c00fc⟩, ⟨0xd1f85802800e0064030017408003e81e40c205002400e8070020,3,0x1140a70072⟩, ⟨0xd85838018608003e81e40d2061,52,0x238008402980da02e40364060001d009c0140028813f028201d00b8814a028e01c005400bb01ca04000290140027c04080878112021401d8079010901fe03f807e814b02a2051805a015202b0028c0168086013a027804d009b02e0040c0a10161⟩, ⟨0x33210007f830c1820ba05c02b4140040,11,0x31407180e200f801ec092011a023203180650144⟩, ⟨0x1b0bd2009741fe0f107403801b00d706a830c1820b803c81c00d0018,45,0xe700c602b807601370240047c06981250246008803d80cd00c40190005005001800048061802102e804f8081010e021403c808480ff01fc03f40a8805901d2009406c801d0176014409f814101ca0148080007f⟩, ⟨0xd85e9004ba0ff07883a01c00d806b83541860c103c81c00d0018,23,0x400300030014019002800db01b405d409f0102021c042807f00fd00b20074028813f0282039402900bb⟩, ⟨0x36160e807003201860c004001f40f2061,52,0x23c046c02a002001800398066805000c80160038805b02e401c80a0013e0204043c089010a0296016407500e902b00548051809a0136040c0a10161009c036400e80bb005a014409f814100e802180b8007601e4042407f80fe01fa03940290100⟩, ⟨0x6c2f4800ee070030c1820b804001f40f2061,65,0x3f009402440528131029a00e80928123004601ec066806200c8002802800c0002400840ba00f801f404f80810143021c044808500f2021203fc07f00fd029602cc0a880b5028c02d002c80e90146009404e809e0134026c081814202c205cc02700d9003a02ec016817000a204fc0a080e500a4040003f8158⟩, ⟨0x1b0b07403801900c304001f40f2061,52,0x20018001800a00c8014006d80da02f002ac030805d00b405d80bb813e02040438089810a0296051805a015200b20560051809d013c026804d8103028405840b9801d00a204fc0a08074010c01d8079010901fe03f807e80e500a402ec0168170⟩, ⟨0x3480128074830c1820b904c81e40d002d,16,0xc0004005000400c8014006d80da017604f80810051027e05040728052⟩, ⟨0x1b0b07003201860c104001f40f2061,46,0x9a0122020801f008580f5021005e00bd007f01f003f0087010a02a2051805a005902b0028c04e809e02840584081817301b2007405d802d00a204fc0a08074010c05c003b00f2021203fc07f00fd01ca01480800179⟩, ⟨0xd8583801900c304001f40f2061,59,0x4d008c00d10040030006980f1019a0140034806400b001c4035805b02e401c80bd80d9003a0138028813f028201d005d80e501f003f00800052028004f8081010f0224042803b00f2021203fc07f00fd0296051805a005902b0028c0168086013a027804d009b02e0040c0a10161⟩, ⟨0x6c2c3920de06e83601ae0d5068032418609904001e40d0018,27,0x1bc0588071017a007806780e10188034805900d00208031806500f801f8045408500f2021203fc07f00fd018204d00940144⟩, ⟨0xd85838018609904001f40f2061,51,0x1e4026804b009e031002500f401c802980be80a5024e053409581280252053005d80c6019403940290112021403c808480ff01fc03f40a580b302a202d40a300b401460094016809d013c026804d8170020605080b08173020a05f00a90144⟩, ⟨0x1b0b10e83801be0c304001f40f2061,62,0x6700cb00ca04cc005012e0024015404500880112023004700a5009400f001d80c401c8029807b80c6019403f00808143021c044808500f2021203fc07f00fd0296051805a015200b203a40ac00a3013a027804d009b020605080b0817302f8009009f8051003a05f805d802d02e003940290144⟩, ⟨0x22008003e01e20d806483181820be05b0280130040,8,0x1ac03b8074007d00f804a40918121⟩, ⟨0x1b0b10e83801860a004001f40f2061,66,0x2e0077011402c406f80b7029a04d8096818000fc00680220036003200dc01a803300d4054c07000f1021603d805c810402fe04d006300ca01f003f0080810f021403f807e80b302a202d40a300b402a4016407481580146027404f009a0136040c0a1016102f800900a0813f00a200740bf00bb005a05c00728052⟩, ⟨0x6c2c4ba1f40ea07003280ff07483601aa0c306082a014009803c81a0030008,36,0xe0178000000901d60010038807d00e6035c03f80f701f801d8079010901fe02cc0a880e90282015c032800a00aa043808500fe01fa016409f8051003a02ec0728052⟩, ⟨0xd8583801860a004001f40f2061,47,0x1140a7004b00b001f80c1001200aa03e405f00e8027004c80940122022c060407c010f0224042807f00fd0296051805a01580146026804d8103028405840b9810502f805480a0813f00a200740bf00bb005a05c00728052⟩, ⟨0x6c2c1c00c304001f40f2061,23,0x35005c80d002fe04d009400be0184060c0bf010502f8027404f00a302e005080b08152017603e007e0103⟩, ⟨0x8741fc0f806f03601ae0c3,9,0xef01aa034008200f801f803f809a013a⟩, ⟨0x6182600c2021,6,0x188024006a00f00138101⟩, ⟨0xd8588741f00e006c034018608003f81840b0020,30,0x648039012a02480a1009d030a010404f80a60092011c07c00fa020601480a0013e02040448085007601e4042407f80fe01fa052c05b0130⟩, ⟨0xdeb87c03ac10007883b01b00d7068030c10007f02f00bc04001f,12,0x15e017c05580780164034400e0016007a005c07c00fc⟩]
def os : List (Nat × Nat) := [(343,0x1b0bd63836418609903b81a00c205f02c0150038008), (344,0xd8589701c00c304001f40f2061), (345,0x6c2f58d9ba07883801860ad04001f40c2058), (346,0x358c21d07f83c41bc0d8068030c0ac04e), (347,0xd85ea6846222107c03801b00d006182c015a09904401f40c205602a00b403c018), (348,0x6b1843a0ff07883601a00c3030817c0ac01f), (349,0x1b0bd636a681f00f107003241860ad04c82000fa06102b015005a018), (350,0x1b0bd636a681c00c304001f40f2061), (351,0x1b0bd4d038018608003e81e40c2059), (352,0x1b0bd6383fc1f80f807883801bc0dc064830c10005802b015004001f), (353,0xd85ea681c00c304001f40f2061), (354,0x6c2f5379ba07883801860ad04001f40c2058), (355,0xd85ea6c1e20e006182b410007d030817c0b001f), (356,0xd4de6ec2f0100078830c15a09804001f40f206803081740b001e), (357,0x6c2c1c00c304c02000fa07903401840b001e), (358,0x6c2f5360f1070030c15a08003e81840b001f), (359,0x6a6f42a178078835c1860ad04c82000fa07903401840ba058), (360,0x7002000ff06183041700ad050010003c01c), (361,0x342a17806082e413207d03c81a00c2058), (362,0xd85ea6c3e01cc08003fc1e20cd06182b410006802c0124060008), (363,0x36160e006182000fa07903081600ac049), (364,0x6c2f537a15078830c15a09903e81e40c205802b812404201e), (365,0x1b0b070030c10007d03c81840b0049), (366,0x1b0b070030c10007d03c81840b0020), (367,0x1b0b070030c10007d03c81a00c2058), (368,0xd85838018608003e81e40c2058), (369,0x10007f83c41d00d806b8324186070), (370,0xd1f85802800e0064030017408003e81e40c205002400e8070020), (371,0xd85838018608003e81e40d2061), (372,0x33210007f830c1820ba05c02b4140040), (373,0x1b0bd2009741fe0f107403801b00d706a830c1820b803c81c00d0018), (374,0xd85e9004ba0ff07883a01c00d806b83541860c103c81c00d0018), (375,0x36160e807003201860c004001f40f2061), (376,0x6c2f4800ee070030c1820b804001f40f2061), (377,0x1b0b07403801900c304001f40f2061), (378,0x3480128074830c1820b904c81e40d002d), (379,0x1b0b07003201860c104001f40f2061), (380,0xd8583801900c304001f40f2061), (381,0x6c2c3920de06e83601ae0d5068032418609904001e40d0018), (382,0xd85838018609904001f40f2061), (383,0x1b0b10e83801be0c304001f40f2061), (384,0x22008003e01e20d806483181820be05b0280130040), (385,0x1b0b10e83801860a004001f40f2061), (386,0x6c2c4ba1f40ea07003280ff07483601aa0c306082a014009803c81a0030008), (387,0xd8583801860a004001f40f2061), (388,0x6c2c1c00c304001f40f2061), (389,0x8741fc0f806f03601ae0c3), (390,0x6182600c2021), (391,0xd8588741f00e006c034018608003f81840b0020), (392,0xdeb87c03ac10007883b01b00d7068030c10007f02f00bc04001f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 343 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2bd95e0ade5672b09580aa65512a514c4a565242911484a2a51228814389e04e8266931097e4b024e126490e47d23a91d08dc46022f116086e4071f98f4470c37919c8c505ec2e41598a444f827613889a84c425d12c092048c2230f106e42c2118085008002600d else (if page<2 then 0x549a9854aca53529291d484a1e505a8113189684b025712b694e49da4d926490c485a4152088ff47f23b11a48d1466a2650d286242420ccfc67d93dd1eccf5672537b9bd0dde6d63689820bf05e32f11784b985c22e016dcb6c5b52d796b8b385972cb1610b0257f else 0x7a1bd01e44f1377c3a55d28e8f73db9b5ccce657303929c8ae1c709383dc08deb6e3b6adb2ad9069fb29d940c9d64a320d904c8063c31d58e0c65631b1758aec5560c2fd57dabeb5f42f717a4bb25d62e4570eb855bdadb56d6b4b592abf15d8ade56dab41592aa7)) else (if page<4 then 0x93ac9d24e726d93649ae4d1264931c93649924b922c8d63ff1fc8fb47963bf1d68e1c69a34b18a8a5c4ce22b0e086cc2de1650af856427613509984542060ef06d832c18a0a504582140fa065031808403a0110047f7bf8df86fbf7d13e01ee2f707b6bd71eb6f5a else (if page<5 then 0xac2d612b03563aaed52ea8d545aa15472a2150fa865426a014fda7e53ea9f14f7a7853be9d94eba6f53769b94dba6d53669934bea5c528a925491a48523e91d48da4452068f5472a32d13283140b9fc4ede7493979c0cd6a6b334e97e4bd65952a393d49e64f1277 else 0x6002fff7fcbf95fa6fd17e5bf0df7afb77d9be05ee6f6171bb85dc12dab6b9ac5d626b0f586))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 4, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 324) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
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
theorem origin6Pg324 : ∀ k : Fin 1, 5775 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 5825 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (324+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 325) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg325 : ∀ k : Fin 2, 5825 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 5898 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (325+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 327) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg327 : ∀ k : Fin 2, 5898 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 5952 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (327+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 329) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg329 : ∀ k : Fin 3, 6044 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6094 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (329+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 332) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg332 : ∀ k : Fin 11, 6094 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 6145 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (332+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 343) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6145, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs327 : i < 327
  · by_cases hs324 : i < 324
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs325 : i < 325
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs329 : i < 329
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs332 : i < 332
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13]
  by_cases h : i<6145
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6145 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6145) hj
    change Sat f (wantedMask (i-6145))
    rw [q]
    exact outGood f good _ hj
