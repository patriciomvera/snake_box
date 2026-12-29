import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x13401a006, 0x3280a404a006, 0x6f5c08c02600b0038010007, 0x13c01e007, 0x2b80dc02e007, 0x10e007, 0x6f5c0a00300100038018008, 0x6f5c0e204f0178080018008, 0x37ae0f005682000e204f01780b4040008, 0xdeb897410c0800280104070008, 0x32009, 0x52009, 0x26010c009, 0x112009, 0xa603300d8050026812808800c, 0xa603300d805c028013408800c, 0xa603300d206502e014009a00c, 0x13405a00d, 0x4b815c06e01780a804c00e, 0xa703380dc05e028013c08c00e, 0xa703380fe07102b813c08c00e, 0x13c03e00f, 0x4200f, 0x13c05e00f, 0x5802980e0066021810006c030813c09a00f, 0x11e00f, 0x26010c018, 0x8b41f20d505c026410e018, 0x6601b00a004c824c110018, 0xcc036014009904b0250110018, 0x6630130018, 0x384142018, 0x492018, 0x184042019, 0x218042019, 0x3c80e406a019, 0x3c8104072019, 0x1800a804301e4072019, 0xb0038010006102f015c0a0019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x86403c01c, 0x663403c01c, 0x663413801c, 0x30817409a01d, 0x69042800c003080e005a01f, 0xd7a850018007c030810407001f, 0xb0038010006102c015c09e020, 0xb00380100079030815c09e020, 0xb003800fe079030815c0a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x6bd42c00e003881700b0020, 0x1a9d0b003801ac0ce04001840b0020, 0x1bd7d7a83c01c008003881a00b0020, 0xd7aea741c00d606701f40b0020, 0x6a742c00f106882000b0020, 0x62021, 0x184082021, 0x2180c2021, 0x66340c2021, 0x142021, 0x6f5c0e806c0340194088024, 0x5480a404e025, 0x14a025, 0x1a40ce027, 0x34820f905c82d4080028, 0x4b2028, 0x35ea170078018405a029, 0x6f5c0f206c032811006a029, 0x5c01e0080038819409a029, 0x1af515005c010007c03881900a0029, 0x25c0bc038010007903b01d00d0029, 0xd2081c40d2029, 0x9740da02b, 0x19e705702b005c02c, 0x4ba02c, 0xa0030010006102080e006a02d, 0x69042800c003e818407002d, 0xa603300ca05c028013408802d, 0x6a7419807d032818408802d, 0xb803c010007f038813c09a02d, 0x6bd42e00f0032018409a02d, 0x36819409a02d, 0x6d9c2e00f004001a009a02d, 0x3881b409a02d, 0x5c01e008003881b809a02d, 0x35ea0f003401940c202d, 0x3e81c40da02d, 0x6bd42e00ff07803981c002d, 0xa804c8258124033809802e, 0xa804c8258124033009c02e, 0xa804c8258124033819802e, 0x3881bc09e02f, 0x6782bc09e02f, 0x3f81c40de02f, 0xb803c0100071034019409a030, 0x82031, 0xa804c824806703300c0031, 0x4ca034, 0x5001800710308104078038, 0x23009804301840ae038, 0x23009804301e40ae038, 0x172039, 0x1f40ba03d, 0x1a4107c82e4132040, 0x36ce1c007903c41820b805782b4140040, 0x6904180040, 0x6f5c1e00cd04001f40e205f02e013c09a044, 0x36ce0f207801940c2045, 0x18a045, 0x18e047, 0x6904190048, 0xd2083c41d2048, 0x52809c04b, 0x1d80e806c033819a0c9062023011004c, 0x1d80e806e03601aa0cd064823011004c, 0xe603701a00cd065031011804c, 0xe603b01b80d0066831011804c, 0x7301e20dc066831015a04c, 0x6a7419804c, 0x14409e04d, 0x5c01e0080038819c09e04d, 0xd7a89602e00f004001900a004d, 0x1840a204d, 0x3e81840ba04d, 0x3e81b40ca04d, 0x6d9c2e00f004001a00ce04d, 0x2e00cd04001c40d004d, 0x6681c40da04d, 0x96419a04d, 0x97019a04d, 0xa8419a04d, 0x8003c41ce0cf06603240e004e, 0xe703b81bc0d0067831811c04e, 0x6a7419c04e, 0x30817c0ae04f, 0x3f81840be04f, 0x3881bc0ce04f, 0x35ea0f004001c40d004f, 0x3f81c40de04f, 0x5c01e008003881b80ca050, 0x36ce0f004001b80d0050, 0x5c01e008003881b80d8050, 0x35ea0f004001e40d8050, 0x2e00ef07682000e2050, 0x1c40c2051, 0x359210007c83a01a00c905c02200ac054, 0x1ac906c83240ac054, 0x1aa055, 0x6b241ac056, 0x30817c0b2057, 0x3c81840b2057, 0x3f81840be057, 0x1ae057, 0x510218100058, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x10007e83a01ca0e106a8324140060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0x25c12403e4172060, 0x2210f0039c1c20dc06c0340182060, 0x1e00e404001d00e106a8334192060, 0x6bd41c0060, 0xa802e007903881b80d0061, 0x36ce0f204081c80e2061, 0xd7a83e0102061, 0x6f5c4620e0068028011c061, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0x3e81e40ea065, 0x1ca065, 0x6bd41cc065, 0x6bd41cc066, 0x1bc0d2067, 0x3f81c40de067, 0x1dc0de067, 0x1ce067, 0x3617a41d1f83e00e2069, 0xd2089700f2069, 0x1d2069, 0x1f40ea06d, 0x1da06d, 0x1de06f, 0x6d9c162070, 0xd63e9041e0070, 0x542070, 0x1af50bc05c01e00e407002a40f2071, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x6bd40fc07c, 0xfe07d, 0x1fa07d, 0x6bd41fc07e, 0xd7a83e01c0081, 0x2310510248114086, 0xcc60248114086, 0x11083d01b80d806a8288114086, 0x6581f20c105c827812e086, 0x110828813a086, 0x10e828813e086, 0x38c0e606b033818e086, 0x324112087, 0x116087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x126087, 0x29c12e087, 0x1108278138087, 0x1140304142087, 0x5421c908003c41ca0d0064830415a087, 0x67832418e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x8881d00e706a8340192087, 0x7201f20e706c0340192087, 0x4620d00580280116088, 0xd403a01700b00548298148088, 0x7201b00d00648318188088, 0x7201d00d00648318188088, 0x7201ce0d80680324188088, 0x7201d00d80680324188088, 0x11103a01c80d0066032418c088, 0x7201ca0d8068032418c088, 0x7201d00d8068032418c088, 0x11a089, 0x11e089, 0x324132089, 0x142089, 0x924172089, 0x64831c18a089, 0x970192089, 0x22207403601a00c9063028812408a, 0x11e08b, 0xe603b01b80d0066832818808c, 0x14208d, 0x33415a08d, 0x7201f20f106c032418c08f, 0x1a6093, 0x7501e80d806a8348188094, 0x19405a0270130095, 0x6a8274132095, 0x7583a40ff073835c19e096, 0x492098, 0x6bd4142099, 0xd403a016a0b00548298148099, 0x5c82dc152099, 0x7c82e4152099, 0x7c8304172099, 0x7201f20e80680324188099, 0x3900f9078832418c099, 0x6c8354192099, 0x663413c09c, 0x24807e838017a09d, 0x7f830417e09f, 0x12e87802000e106e03601a00a0, 0x9703e20f207503a01cc0d806a83401920a2, 0x34820a3, 0x8741ec0ee074039c18c0a6, 0x39c18e0a7, 0x4b20a8, 0x25c07c83801720a9, 0x7201d00d806803241880a9, 0x4ba0ac, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0xa804c825812403381980ae, 0xdb389201e20b1, 0x4ca0b4, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x6bd43f010007c83541920b8, 0x88c2000fd07a03b01b80bc, 0x8a02000ff07b03b81bc0be, 0x3900e806c032418c0c4, 0x9703900e806c03401920c4, 0x8841e80dc06c03581aa0c4, 0x6a83341920c5, 0x6c83541920c5, 0x7283541920c5, 0x7a83741aa0c5, 0x6b833c1920c7, 0x73833c1920c7, 0x73835c1920c7, 0x7b835c1a60c7, 0x3dc1ce0c7, 0x7201d00d706a833c19a0c9, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x6c835c1aa0c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0xd7a83c41d20c9, 0xd7a83e41d20c9, 0x72819c0cb, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7481ac0d3, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x1af512c03e01e00e0, 0x6bd41cc0e4, 0x35ea0eb, 0x5420f0, 0x35ea0f3, 0xd85e9041fc0fc, 0x37ae119, 0x37ae12f, 0x37ae141, 0x43014b, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x462199, 0x4621a9, 0x4621c1, 0x43a1c7, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4461cb, 0x4421cd, 0x4461cd, 0x43a1cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x4581f9, 0x4601f9, 0xa844b8248, 0xa804b8258, 0x34839e6, 0x34259e7, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x7201d00e506c03541920a1, 0x11083b01d00e506a831016a0ad, 0x198d050818403c018, 0x5b02d006c034, 0x5482180f2039, 0x6f5c4620e0068033c0c2021, 0x3482049, 0x1a410f804001aa070, 0x348210007e83e01ce0dc06c03540e004f]
def ts : List Step := [⟨0x1a4108003f41f00e706c03540e004f,30,0x1a803d011601f803d00ce015404e809f80a0030c05440bc00e500e604c8060817902ec05a80c280720308031406600c702fa05f00bd0177⟩, ⟨0x69042000e706c03540e004e,15,0x48c093012b010e02240bb807200e603040bc8176030805740b60185⟩, ⟨0xd2087303941c8078839c1b00d506682180fa079,25,0x390050008809c801a01f2045c04c013801e403c008b012c025603ac0920123024c05f00bd017700e604c80390184⟩, ⟨0x1a4115007203800f1073836019c0cc06202180f2057,28,0x23601b00328069004a008c01200680034040808980f201e6045808a80eb0248052c0bc014902fa05f00bd017700e604c80390184⟩, ⟨0x34821e007f83601a00cc04301f40f206502b814008802d,16,0x50007c052809d0154027c050005200a204400a7817802f805e803d0177⟩, ⟨0x34822a00f007203801a807f83c41b00ce066031c16008603e81e40ca04f,42,0xc08004020a0008001810401d001a0020800100840608023800b0080044c02280bb02e401380c580f500e0062804c012c022401c40a5817800e604c80390184016805f00bd00b2010001ec03d0177⟩, ⟨0x1a41111078039010007403601a00cc06301f40ca050,20,0x14c02a8050005200a2013803800f601e6048c076814f02f005f00bd0072030802cc03d0177⟩, ⟨0x69042000f806c03540e0065,40,0x31804ac0c6807b00f40624063014a030e062007280b4018e05ec0a480c2018001cc09900c102f205d8039018402d4057c0b0816902ba059c0b6015802ae05b40c280c902fa05f00bd0177⟩, ⟨0x348210007c03601aa070,41,0xd50278052805180a4014402b4067009d0054006807900d601d8048c0bf0128017202c4057818e019204400bd817d02f805e80bb8073026403040bc817600e406100ac816802ba059c0b60185⟩, ⟨0x348210007303601aa070,40,0x25a04f807f00ff01a605fc06b0119021003b00918144022c04a00a0010f028c04400a3814902f805e80bb8073026403040bc817600e406100b2815402c805a40ae816c02dc05ac0c2818f⟩, ⟨0x69042000d806a831c188070,52,0xc005c03d801100bc01e803200a901540088033801a022603d0006804e021004540758124029605e0061015d02ce05b0034812002f80394099016a031004ac04c012c00e405e80bb811d023e04b80c80073018205e40bb0184031e05b80b58185⟩, ⟨0xd2088843c00f907383701b00d006602e413008603e815c0a0044,21,0x9013e01b402880a8009c02a80538067001804080a5814f02f001a405800b902f805e803d0177⟩, ⟨0x348210006c035418e070,49,0xaa00a40438027017202260418081819200f601e8094812600e00644063014102880260097012c018e05240be80c202d2059c0b60120031e05b80b580e500e604c8060817902ec05a80c280720308062005800b9032005f00bd0177⟩, ⟨0x1a4108003601aa070,40,0x15c02a808700a0001e01ec008805500f40138093007001ec03cc07e012301de064c0580188017206400c7814f02f005f00bd017700e604c8060817902ec01c80c2016d02ba059c0b60185⟩, ⟨0xd2084001aa070,33,0x3f006e02b807100db01d4035804e80ce0154049c09a8134026602780ca015d02da05b00c2813200e60304088015102f005e40bb017c02f405dc0390184⟩, ⟨0xd2083801ac0c704001c40b0057,22,0x980160118022801b8089016a0388071807102a005440bc007203080250055017c02f405dc04e8110⟩, ⟨0x2600c2021,3,0x78010803e⟩, ⟨0x3b81d00de068033c1920c6062023811004e,4,0x110058c0ad00ea⟩, ⟨0xd2083641aa071,44,0x33001cc01d013d014203700668034006e00cc0188038032e065806b009d012802e806480ce0154049c09a810a02680258099809e022005440bc017b02f205d80ba817402e605f40be017a02ee01c80c20097⟩, ⟨0xd2083801ac0d506781c40b0020,43,0x1e004980fa011002b80b1816102bc05680ad80e9024c01e803f80ca0136028405000dc01ac00d00188036032c0274088015102a405e00cc8094015802a80a4817d02f8031c04c017a02ee04c40390184⟩, ⟨0x348210007c83801aa0cf063021c0ba018,29,0x6a006001980c0006900da007809000e0020605b8057015c02bc03bc06e00d6029a05e00cc8195015404c409b8072030805f00bd0177⟩, ⟨0x1a4108003e41c00d506783180ba018,28,0x1a003e000e010b015c055806a00d302bc05680ad80ef01e4040c00d019b02f004400cc8195015404c409b8072030805f00bd0177⟩, ⟨0x69042000e006b035419e020,38,0xad8125021004a00a00146003404ac071019c014004dc01a80c8004e026404d019a02a205e00bd817902ec066404a00ac015405240ca817d02f8031c04c017a02ee04c40390184⟩, ⟨0x348210007003581aa0cf,31,0x18803d01360178049805880ef01d203b807100d602bc00f40c1803b033a04c40a9017800e406100cc80ac015405240ca817d02f805e80bb80c7⟩, ⟨0x1a410e403541a00c604402000e2030,17,0x6200f404d805e0126016203bc07480ee02a405e00be017a02ee01c80c20199⟩, ⟨0xd2083801aa0d006301c4042018,27,0x40006f801d01b20360057015602bc056c0cf8178033202b00a4817d018e00ec01f819701ac00f4055017c02f405dc0390184⟩, ⟨0xd2084001f20d504c821c080018,9,0x16f00360480035817c02f405dc0390184⟩, ⟨0x348210007003581aa021,36,0x34004c80cb008d013402e806481a1032e00f001e817b02f205d80ba817402e601c80c20026011402240cf015102f002b00a4817d018e02500ca80aa02f802600bd0177⟩, ⟨0xdeb87241c00d806a8340140099044021c0c2018,9,0x10001be007406c80d8015c05580af015b⟩, ⟨0x1a4107c83801b00d5068026410e018,15,0x51809400e60210068c0bc00aa026e03580390184020605f00bd0177⟩, ⟨0x34820d103881840ba04f,21,0x8e011e0314058007f00f801e8098013202a405e00390184012802b00a4817d02f805e80bb80c7⟩, ⟨0x69041e0071030817409e04d,18,0x62805300fe05480bc004e02e40114025808d015805240be817c02f405dc0638148⟩, ⟨0x1a4107803a01aa0ce04381c40c205d,29,0x13800ee05800b100fb01c8049803d01a6022c05c8022804b011a05200a3807203080664056014902fa05f00bd00c7014006940448177⟩, ⟨0x34822a107883a01b80d806a833415a087,12,0x2c401e40720126010c051c0a4817c02f405dc0390184⟩, ⟨0x348210007003581aa087,57,0xf700e2048400a011a0282005408600c5018c00b0016807f005c01e80d4011602e203100d3801e0348037406b811002a006640100026014004dc064003202f605e40bb00720308069401a81a2015805240be80c7012805440bc008a013002240cf00aa02f805e80bb8195⟩, ⟨0x69041f20f1070035419c0cc04301c40ba057,44,0x1ce03440af015b021201c400a014100300314063005700fe01e8088014f02a0066405001a5020603c800d007203080470027017101880080013008a011205440bc00ac029205f40638094015405f00bd0177⟩, ⟨0x34820f907883801aa0ce04301c40ba057,30,0x3b011701f602180d5011602e203100cc8020014004dc079001a004c0228044815102f002b00a4817d018e0250055017c02f405dc0390184⟩, ⟨0x1a4108003801ac0d5,48,0xee04e00b0815f01f6056c08b010802e40498022807a009606980468148035600680d481a5026e0280064003500640688013008a0112067804c015102f005ec0bc817600e4061004a00ac015405240ca817d02f805e80bb80c7⟩, ⟨0xd2084001f20e8070035419c0cd056826409802d,27,0x3180280118020e01a403a809501e4031c0a68178029205f404b8199032a02a80be017a02ee02700d60130024c01c80c200fb⟩, ⟨0xd2089941f20b9040018405a028,8,0x9e04780220069029a05e0032811d⟩, ⟨0x69042000e006a8340170069,25,0xae01e603c40b80095024005e00390184012e02a80be017a02ee02700d600bc017405d40ba0173032a05ec0bc8176⟩, ⟨0xd2084001e00e006a833819a04c,46,0x5f00750122003402f800800b806b80cb81af020406b407d8116009c05c8022804b017402f0046808902a405e00bd817902ec05d40ba01730332025005600aa029206540be817c02f405dc0638148026004980390184⟩, ⟨0xd2083c019e071034818409e02f,24,0x24010c02600af0122023c00b806000be05300a90178012802b00a4817d02f805e80bb80c702e401140258148⟩, ⟨0x1a4112e83a01aa0cd04401c40da04c,17,0x13a018c01d802d00be018e05240be817c02f405dc03901840332013807d8116⟩, ⟨0x348222810e87482000f907803b81c00d706782e40fc02d,26,0x6900de021a0404091011100a004ec02d8143019403340a6815202f002a8095013700e406100be017a02ee05980aa8069⟩, ⟨0xd2088a043a1d208003e41e00e006a833c0de069,28,0x28205100630142019602d40d980b6017e031c0a4817d033206b009b812002dc01c80c2017c02f405dc0270172008a012c0ca8148⟩, ⟨0x1a4108003e41e00e006a83340d204c,39,0x4e8063007800b402f804881b401f604580270172008a012c0a90178012802b00550149032a05f40638148026004980ad015c02c205900ad812f026e05f00bd017700e406100d801ac⟩, ⟨0x348222810e87482000f907803801ae0cf05c81c40d002d,15,0x2dc05781b300b202fc0480094015802a80a4817d02f805e80bb80c7⟩, ⟨0xd2084001f20f0070035419a04c,23,0x44c08a0172009c06d80da812002dc05900ae015a02b604bc09b817c02f405dc0390184032a06b00a401b0⟩, ⟨0x1a4107c03c01c0071,35,0x12805e80b8009202bc059804e018601180898045015602480a280ba019205480a9817802f605e40bb017502e805cc04a00ac015405240be817c02f405dc0638148⟩, ⟨0x348210007803801aa0cd,53,0x197006a041c0370050018c06980a08089028806d00b7016402b805680ad8123028404b0034806f0168024402701af00fa020c0428082010806dc0930130029a05440a901780332025005600aa029205f406381ac026e06e00ca8072030805f00bd0177⟩, ⟨0x348210007803801aa02d,47,0x408083805d005e06b8034802b035e0538030813100e80314044800e00fe00b80d3006f0020011402b80540022015802c0046029a053c0a9017800e4061004a00ac015405240be817c02f4031c0a401b8032a01e80dc8177⟩, ⟨0x1a4108003c01c00d5,22,0x5780810090012c0228172009c06e803d01b9029005480bc00ac015405240ca817d02f805e80bb80c7⟩, ⟨0xd2088c43a80e506c035412808a04302000c2019,18,0xa000fe019003f401480cf013a04400bd817902ec05240be017a02ee04a00390184⟩, ⟨0xd2087242000f1072823c10e0710280134058020,23,0x1b40708063009a001800380890000036806e000502f005dc0b9813200e40610005002002e201380620019⟩]
def os : List (Nat × Nat) := [(391,0x1a4108003f41f00e706c03540e004f), (392,0x69042000e706c03540e004e), (393,0xd2087303941c8078839c1b00d506682180fa079), (394,0x1a4115007203800f1073836019c0cc06202180f2057), (395,0x34821e007f83601a00cc04301f40f206502b814008802d), (396,0x34822a00f007203801a807f83c41b00ce066031c16008603e81e40ca04f), (397,0x1a41111078039010007403601a00cc06301f40ca050), (398,0x69042000f806c03540e0065), (399,0x348210007c03601aa070), (400,0x348210007303601aa070), (401,0x69042000d806a831c188070), (402,0xd2088843c00f907383701b00d006602e413008603e815c0a0044), (403,0x348210006c035418e070), (404,0x1a4108003601aa070), (405,0xd2084001aa070), (406,0xd2083801ac0c704001c40b0057), (407,0x2600c2021), (408,0x3b81d00de068033c1920c6062023811004e), (409,0xd2083641aa071), (410,0xd2083801ac0d506781c40b0020), (411,0x348210007c83801aa0cf063021c0ba018), (412,0x1a4108003e41c00d506783180ba018), (413,0x69042000e006b035419e020), (414,0x348210007003581aa0cf), (415,0x1a410e403541a00c604402000e2030), (416,0xd2083801aa0d006301c4042018), (417,0xd2084001f20d504c821c080018), (418,0x348210007003581aa021), (419,0xdeb87241c00d806a8340140099044021c0c2018), (420,0x1a4107c83801b00d5068026410e018), (421,0x34820d103881840ba04f), (422,0x69041e0071030817409e04d), (423,0x1a4107803a01aa0ce04381c40c205d), (424,0x34822a107883a01b80d806a833415a087), (425,0x348210007003581aa087), (426,0x69041f20f1070035419c0cc04301c40ba057), (427,0x34820f907883801aa0ce04301c40ba057), (428,0x1a4108003801ac0d5), (429,0xd2084001f20e8070035419c0cd056826409802d), (430,0xd2089941f20b9040018405a028), (431,0x69042000e006a8340170069), (432,0xd2084001e00e006a833819a04c), (433,0xd2083c019e071034818409e02f), (434,0x1a4112e83a01aa0cd04401c40da04c), (435,0x348222810e87482000f907803b81c00d706782e40fc02d), (436,0xd2088a043a1d208003e41e00e006a833c0de069), (437,0x1a4108003e41e00e006a83340d204c), (438,0x348222810e87482000f907803801ae0cf05c81c40d002d), (439,0xd2084001f20f0070035419a04c), (440,0x1a4107c03c01c0071), (441,0x348210007803801aa0cd), (442,0x348210007803801aa02d), (443,0x1a4108003c01c00d5), (444,0xd2088c43a80e506c035412808a04302000c2019), (445,0xd2087242000f1072823c10e0710280134058020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 391 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x28093e89ee4e9270936c9b44d926c13589a24d0265131c98c45922790987f63ee1f68f147863be1de8ed872838d1b90cdc66c3031800bdc5b62d81648a8435a1a60c886042fa16e0b6857027e12b09004741c60e006b835419e0c0054025411406502d0138060011 else (if page<2 then 0x5dd2ed1762bae5d5aea572ab7d5bd2db56d8b335612b0153ca8053da95d3c09b24d0a4e52488ea474a32d0de7ed3f59f84fa47cf3e69eecef27743b39d48e8a73f39e1cece6a7343991cace527173831bdcd786ba34b9a38cec67130897e4bac59e2c41544a6652c else 0x7643af1d72e97749ba39cece6d7363999cbee52728b931c78e2c715b7b1bd0dc56e136c1b48da06ce3621b0ed856c23601a34d14689b4259d2ce066db3659aecd5667b2c994cc72632b1898c0c5a627b0e5868c3261730b1848c165f72f717b4bd95e62f1d780bbe)) else (if page<5 then (if page<4 then 0x901c7ba3c71cb8c946222ef1628b045522a31508a5452628314089cc4e226d134899c4c626111b87d43ba1d50e8870c37e1ad0ba856424e10307f83ec1ee0ef07682b4152057015809c02e00d0038013fc9fd4fe67f23f81f9cfc77ce3e3df1cf8d7b83da1ec2f2c else 0xaad553ea7f53ca9dd4b2a5751da8d5466a1b50ca85d42aa0d505a8253f69ed4eea7653ae9c74d4a69d34298f4c4a61d28e92b46ba27d12287b42fa09d04281b40ba054fde7a93cf9da4ea6727350993cc165e72d795e4abe55d2ab953ca5a52728f940c9c2489208) else (if page<6 then 0xca3650ef877c0bdfdefaf7b7bcbdddeeaf6f7b5bda5ea6f4979cbcdde6af1778abc4de22f0f786bb9dd66ea974eba3dd0ee8573db9e5ceae73738b9b5cd6e5f728b78db86dad6d1b64dad6d39670b35598ec9561eafbd782bb55ceae2563aaf9569ab35592abd55b else 0x6d3b695b34d676a8353da17))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 62, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 382) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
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
theorem origin7Pg382 : ∀ k : Fin 2, 6455 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 6521 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (382+k.val)-6455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 384) : 6455 ≤ seedRef (i) ∧ seedRef (i) < 6521 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6455) := by
  have h := origin7Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6455 ≤ i) (hi : i < 6521) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6455) := by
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
theorem origin10Pg384 : ∀ k : Fin 1, 6630 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6700 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (384+k.val)-6630) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 385) : 6630 ≤ seedRef (i) ∧ seedRef (i) < 6700 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6630) := by
  have h := origin10Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6630 ≤ i) (hi : i < 6700) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6630) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6630+(i-6630)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6630) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg385 : ∀ k : Fin 2, 6770 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 6840 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (385+k.val)-6770) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 387) : 6770 ≤ seedRef (i) ∧ seedRef (i) < 6840 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6770) := by
  have h := origin12Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6770 ≤ i) (hi : i < 6840) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6770) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6770+(i-6770)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6770) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg387 : ∀ k : Fin 1, 6840 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 6882 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (387+k.val)-6840) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 388) : 6840 ≤ seedRef (i) ∧ seedRef (i) < 6882 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6840) := by
  have h := origin13Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6840 ≤ i) (hi : i < 6882) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6840) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 6840+(i-6840)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6840) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg388 : ∀ k : Fin 3, 6939 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 6991 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (388+k.val)-6939) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 391) : 6939 ≤ seedRef (i) ∧ seedRef (i) < 6991 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-6939) := by
  have h := origin15Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6939 ≤ i) (hi : i < 6991) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-6939) := by
  simpa only [show 6939+(i-6939)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-6939) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6991, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs385 : i < 385
  · by_cases hs382 : i < 382
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs384 : i < 384
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin12Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs388 : i < 388
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<55) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<55) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16]
  by_cases h : i<6991
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6991 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6991) hj
    change Sat f (wantedMask (i-6991))
    rw [q]
    exact outGood f good _ hj
