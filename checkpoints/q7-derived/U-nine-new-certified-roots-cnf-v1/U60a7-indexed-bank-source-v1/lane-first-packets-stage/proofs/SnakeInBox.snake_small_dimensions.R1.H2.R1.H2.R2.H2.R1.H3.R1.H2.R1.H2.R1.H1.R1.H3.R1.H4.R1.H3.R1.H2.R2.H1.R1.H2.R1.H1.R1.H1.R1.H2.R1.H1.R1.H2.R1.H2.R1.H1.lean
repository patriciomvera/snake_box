import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9402a00f206801a80b4052008, 0xcdd89202500a803c8194070008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x42009, 0x970092009, 0x112009, 0x6f5c0bc03e010007c02c00e, 0x67a415c06e01f00c004c00e, 0x4b815c06e01f00bc05400e, 0xbc03e00f, 0x4200f, 0x11e00f, 0x12e017, 0xcdd026010c018, 0xe483681ae0d505d02e01400990490228110018, 0xcc036014009904b0250110018, 0x19bacc686601ae0d505c0264110018, 0x19ba0548270112018, 0xcc7030c130018, 0x492018, 0x184042019, 0x3c80e4052019, 0x3c81840b2019, 0xcdd021803c01c, 0xcde663c03c01c, 0xcdd663413801c, 0x3e01d, 0x17407a01d, 0x30817409a01d, 0x3081740aa01d, 0x1ac60e603f41e20ca06201840ba01d, 0x6a6b47e0ba04f00e804401e, 0xcdd663413c01e, 0x3f80fc05e01f, 0x3f81840be01f, 0x13e01f, 0x50018007f02080f0070020, 0x50018008002080f8078020, 0xb003800fe079030815409a020, 0xb0038010007f030816009e020, 0xb0038010006102f01540a0020, 0xb003800fe06102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x1800a20430184044021, 0x62021, 0x184082021, 0xcdd66340c2021, 0x142021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x19c08e027, 0x66ec150028, 0x4b2028, 0xbc02000f207603a01a006a029, 0x3c8104072029, 0x5680f405a02b, 0x4ba02c, 0x17007802000e2068032814006002d, 0x1a1506002e816808003c818407402d, 0x5c010007103701a009a02d, 0xd0a679c15c02e, 0x67a415c02e, 0xb803c010007103601a00a0030, 0xa800e2031, 0x3535a4005d02d0074034, 0x6854168034, 0x4ca034, 0x3c81d4072035, 0x3c81d40ca035, 0x685416c036, 0x3f81e40ee037, 0x5e010007903b01a00b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x4c825c12403800f2039, 0x172039, 0x34821c008002e81700b5056828008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x1fc0be03f, 0x7002000c105e02e0140040, 0x6904180040, 0x26412e09201c0040, 0x974182041, 0x328154092045, 0x3a81740aa045, 0x1d40ca045, 0x33813c092047, 0x1bc0ce047, 0x6a68190048, 0x1ac8067033009c04c, 0xe603701a00cd065031011804c, 0x7301d80d0066830c15a04c, 0xd20833018604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0x8b41d80dc067033418804c, 0xd646a6c19804c, 0x3081740aa04d, 0xe703781a00cf065031811c04e, 0xd6307381bc0d0065031811c04e, 0x39c0f1067830c15e04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x3f81840be04f, 0x6f833c11e04f, 0x97019e04f, 0xa8419e04f, 0x12c05c01e008003c81c40ca050, 0x35e9ac706c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3f81840be057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0xd916c2c2c00e004001780b8058, 0x5e010007903b01d00d0058, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0x1fc0ee05f, 0x1be05f, 0xa802e007903881b80d0061, 0xd85830c0cc064, 0x36160c303e01c40de064, 0x1d40da065, 0x3f81e40ee067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x1fc0ee06f, 0x1de06f, 0x4001e20ec064830c152070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x1b0b07803981c8070, 0x542070, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1f2079, 0x1fe07f, 0x11083d01b80d806a8288114086, 0x186087, 0x88c1a00b00500238118088, 0x12406601b00b8050026412c088, 0x3900d80680324186088, 0x3900e80680324186088, 0x7201d00d00648318188088, 0x11e089, 0x324132089, 0x324152089, 0x970192089, 0x8741b40ba04f027012408a, 0x8841b40ba04f027012408a, 0x18608b, 0x11e08d, 0x2b413a08d, 0x33c13e08f, 0x14208f, 0x186093, 0x3a80fd06c0354186094, 0x5c826412e095, 0x19405a0270130095, 0x6a8274132095, 0x5c82d4132095, 0x6a82d4132095, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x6b827c132097, 0x6b82dc132097, 0x7b835c16e097, 0x492098, 0x28413e099, 0xcdd6634142099, 0x5c82dc152099, 0x6082e4152099, 0x6082e416e099, 0x6c8354192099, 0x6c835c192099, 0x6c835c1aa099, 0xcdd663413c09c, 0x13e09d, 0x30414209d, 0x3bc0fe070037c19c09e, 0x30414209f, 0x6f835c19e09f, 0x1860a3, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x4ba0ac, 0x3c41620ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7e83c41da0ad, 0x1620af, 0x7883bc19e0af, 0xf804001e20ee07603a01a00b0, 0x4ca0b4, 0x7e83d41aa0b5, 0x3ec0fe07c03dc1cc0b6, 0x36ce0bb, 0x10007e83d01d80dc06c03541860bc, 0x8702000fd07a03b01b80bc, 0x8842000fd07a03b01b80bc, 0x8b02000fd07a03b01b80bc, 0x3f41ea0bd, 0x26412e09201c00c0, 0x18a0c3, 0x18e0c3, 0x1c807403601920c3, 0x1960c3, 0x1a60c3, 0x3a80f406e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x3bc1d607f03d81c00d806b834819c0c6, 0x7581ec0de06c035c1a40c6, 0x3c41a20c9, 0x7e83c41da0cd, 0x3c41a20cf, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x5420f0, 0xdb383f81f80f2, 0x37ae129, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x462199, 0x4621a9, 0x4401c1, 0x4501c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4381d5, 0x4421d5, 0x43a1d7, 0x4401d7, 0x4501d7, 0x43a1df, 0x4381f1, 0x4461f1, 0x4581f1, 0x43a1f7, 0x4501f7, 0xa804b8258, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xdb, 0xd2066343500e805c02c015a0a204400d0050022, 0xd4d030008003a, 0x1b0b06181e40d2029, 0x25c07001e4072029, 0x1b0b06181e40d2049, 0x1b0b06181e40e2069, 0x6c2c186051, 0x7501b80d806a830c13a099, 0xd85830c0fc07c, 0x3900f106c0324186099, 0xd858404186079, 0x6c2c1c00c304001f40f2061, 0x8741fc0f806f03601ae0c3, 0x6182600c2021, 0xd8588741f00e006c034018608003f81840b0020, 0xdeb87c03ac10007883b01b00d7068030c10007f02f00bc04001f]
def ts : List Step := [⟨0x37af9e9cc787783ac1ce0e484001fa0f1070037c1b00d706a834018609804001fc0c205d,36,0x12201c0047006a0198010409580c0003402f800f00ab00c8033c07680960152043c08180f7021203fc07f009701b0028c06180db0234039404a81290228038c040807e⟩, ⟨0x6c2c43a0f107003601920c304c02000f2061,58,0x6900c8019e01140650000018c00f004380a0000e00dc06d009a018804b003f002d010204a003a0076022c046401a0114001e005003a8077003004a8086810a0208025c06180d901ca038c01a80f001e803b00910094024c03bc04a8124024e038407580e001be03780740129⟩, ⟨0x36161d407003601860a804c02000f2068030817805a008,36,0x19e037402280740000045808c803700680450007801400fc0060015002d0058025c06180e501c600d407800f401d8048807780950248049c07080eb01c0037c06f0129⟩, ⟨0x8a01fc0f806f03601ae0c3,9,0xd0016602bc07381120218036406e00df⟩, ⟨0x3617a9a06182a013008003c81d80d0061,21,0x170066012c08b0018023000500290114012e030c071803501ec03b002980d101d6038006f80de⟩, ⟨0x36160f107003601920c304c02000f2061,32,0x20c04bc034007600d60464098006d00f00200040812e0078021c050009d000e036804d00c4021003f409680d901b604680728094012a049009380e8⟩, ⟨0x1b6710e83e01b00d006181fc0c205f,22,0x53002100d801a408c8076025001b401200780102036406d80e5006a045c08a80e400a6034404a8104⟩, ⟨0x6f5f3741f60f807583a819808003f41f00f107003701b00d0061826411008003f81780ac0540178080038018,28,0x1ae02e406700c601a002b406500b000220264095800e00e6002009180230016006c00c809701b2037006f80e5012a02d80710015⟩, ⟨0x6c2f53421d0f8075039819807883801b00d0067830c13208804001e40c204e,49,0x128018401d80108020003804cc020006a01b0036c0728117022a039009300ef012a0384082010a022200a800c0077025401f801680310068045808c005201a2014c061803501c4048807a00ec02640490093809401d6038006f80de⟩, ⟨0x3617a9a0e483c41c00d8068030c13208804001e40c204e,63,0x478019804d016e02480680093009e0374073001000e801d80360134012e028c05400d901b8039407b00950212040c07f010a021a044407c0101021e03fc05b002a003001dc095007e005a00c401a0116023001480688053018600d4071012201e803b009900fd0248049c04a00eb01c0037c06f011b⟩, ⟨0x6c2f58fa9a0e483e01b00c304c82200fe05d02b0150040018,45,0x26023a02e4068001d0160006c055004f024602a4008007400ec028c05400d901b8039407900ec01de0254070810901fc042808880fd016c00d008b011800a4034402980eb01c0037c06f00c3006a038803f011b⟩, ⟨0x1b0bd4d07241e20e006c034018609904402000f2061,66,0x528098018c01b803780c00250032c039804002460094099801b0032008009b013500fc01dc00c002a005a04a805b00310068045808c0052012e036006180db01c80388072803501e803b002980d102440498077809501c2042408180fe0214043408880f80202043c07f813201fa0490093809401d6038006f80de⟩, ⟨0xd85ea6c3920f107003601ae0d5061826411008003c81840bc018,59,0x6401a001e022c0190065003e00fc031801e002d01ae00b805c80d00160004005880b5004a028806700ac015c02a404b80d8014602a006180d901b6037001a811a01ca03d0076005301a2048804a00ef012a049009380e101d6038006f80de0212040c07f010a022203f400a811b⟩, ⟨0xd4d87302c00fd078838018608003c81840bc055,11,0x3a4032006600ce01f803d007501b0036c08d00e5⟩, ⟨0x361621d07003601a00c304001e40c2019,6,0x950016003002500920127⟩, ⟨0x1b0b07883801b00c906182000f2061,57,0x4f00aa013006b009201ba01f8018002e00f404a803c807700ec04e005a813a014402b005480740272046409b813201f8040c084810101fa03f8092809e026203a004b80a30150030c072803501e803d807600d10128049807780950248049c07080eb01c0037c06f011b⟩, ⟨0x6c2c1e00e006182000f2061,23,0x47c026803c0070021401e80710108022802100820242010c04780ee01ea03d807600df01bc04880920127⟩, ⟨0xd8583801920c304001e40d2061,54,0x35806800a4020404e8118005200b004d8116006204000820033006e0440087008c011a03280630113012000e0090811e010e025c06180d901b6038801a811a01ca03d0076005301a2048809300ef012a049009380e101d6038006f80de01d001f409d813c⟩, ⟨0x36160e006c83241860a804001fc0c2028,29,0x72003e046400c8052004801e008c002b005804580188033006e025c06180e201ca00d407a00ec00a6034407580e001be0378091007d⟩, ⟨0x6c2c4ba10007883801b20c906182e010007f0340184068028,36,0xc4018401f808b019a047008780f9020603fc08080fe01380230062809f027c036006180d901c400d407a80ec01d000f006380ca018c03bc04a80e101d6038006f80de⟩, ⟨0x3617ac707003641920c304001fc0c205c,15,0x1d805d8078025201ec01580e50110022407a00ec01be0378091007d⟩, ⟨0x6c2f48210007a03b01c00d9064830c1700ad04001fc0c2040,25,0xa1017e030402a80fa01a6035003f01400192046402b0052014602a002980d101de025407080eb01c0037c06f011b⟩, ⟨0x361625d070032418608003c81d40c2039,45,0x1f003201cc0120078017602e8015802c001e00c401a01160230050401d0017027e0328063009701860388072803501e803b0091012601de0254092012701c203ac07000df01bc01f409d813c027a013c0490047⟩, ⟨0x1b0b070032418608003c81d40c2039,49,0xa6004201a40360119020801d807e802400f0020404e00290058031405d8016027c02d000a811f009c02800a10046008e036006c80db01ca00d408b811501c803d0076005301a203ac07000df01bc0488092012701d001f409d813c⟩, ⟨0xd8583801920c304001e40ee061,30,0x290119023001d808b00bb006804a4018802c010001e406180e201ca00d407a00ec00a6034407580e001be03780910124024e01f409d813c⟩, ⟨0x6c2c1c00c906182000f2061,12,0x28601f00258144027a01f409d80f601d8037c06f013c⟩, ⟨0x6c2c2000f107003201860b804001fc0ea0680308160068021,60,0x1201a802a006b00f6017002e803600fc020c08300d400b603ec07d0003000401400288052019203280228118018c045802b8015006800c000b0031005c00c8002800c005e025c06180e2006a0220044811a01ca03cc07a00ec00a6034409100ef012a038407580e001be03780490046⟩, ⟨0x6c2f4839e912e84001fa0f407883781b80cf06182e016a080037013807c020,29,0x2700b000ec028000a014e0034020806800d4041407d00d401900328063003c01b2036c07880f201d8014c06880eb01c0037c06f00ea⟩, ⟨0x35e9ac712e05201c00d906b81e40ea06802e8140092039,10,0x3a005a0178000805a0006009c01f40230047⟩, ⟨0x6c2f4839e912e84001fa0f407883781b80cf06182e010006e02700f8068020,3,0x1140a38116⟩, ⟨0xd85ea6f4820e006c830c10007903a81a00c2039,59,0x40c082806400d000780530019004400d00a480ca018c0520028809701b0030c06c80db01c400d4079805301a203bc04a80e101d60380049008100a8009003f807e005601d808c807800580488075006b00520518023804f028a0498092012701e803b006f80de00fa0468072813c⟩, ⟨0x6c2f5360e006c830c10007903a81a00c2039,50,0x81806301d204140330068003c029800c80220068045808c014a01d401ac04b80d80186036406d80e2006a046807280ef012a038407580e000520204012002c00fc00ac0a30047009e051409e01260244049009380f401d8037c06f007d⟩, ⟨0x6c2c4420e006c830c10007903a81a00c2039,50,0x6a00c8019403180a400760040040c06c00db01ca03cc077809501c2024803c007e0056011002f00190068045808c00520296034402980eb01c0030c01a802400580518023804f028a04f0093012201e803b006f80de00fa04900938097⟩, ⟨0x7381e20de067830c13e04e,5,0x68014c03a806c80db⟩, ⟨0x36160e006c830c10007903a81a00c2039,61,0xd500ca03a406400c6029001d802f806c029a04140a6001e003200d008b011800bc00840220052029601f80120078010200ac014802c028c011c027809701b0030c01a811a01ca045c08a80e401e603d0076005301a2048809300ef012a049009380e101d6038006f80de0278051403e8092⟩, ⟨0x1b0b070036418608003c81d40d0061,33,0xb80002051800a804802520058018802e000a020c01600860100012c0a700970186038801a80f001e803d807600df01bc04880930124024e04f00a2807d⟩, ⟨0xd85838018608003c81a40c2058,48,0x220041c046814d01d400880358024010200a40160031019400d0063011602260460048005100bc00e00908120023c021c06180e2006a046807280f401d8014c0688122024c03bc04a8124024e038407580e001be037809e0145⟩, ⟨0x6c2c1c00d906182000f2061,41,0x740178016403b0002023201440290118022c00d00948031000a020c0160086010001e403e014f02a001f406180e201ca00d407980f401ec03b002980d101d6038006f80de024404900938145⟩, ⟨0x3617a1507883701b00c304c81fc0f20770340160092008,34,0x81806301d2042c03100b0000802c8041804900ec021802500790126036006c80db01b8039407980ec01de0254070811900a40460068805301d6038006f80de⟩, ⟨0x1b0b070030c10007903b01840b0021,15,0x518023804f009601f007b00ec01be03780930124024e04f00a28150⟩, ⟨0xd85838018608003c81840b0021,29,0x7e00f40548040015300a2046008b0034025200c400280c301c400d407a00ec00a6034407580e001be03780920127027805140a88150⟩, ⟨0xd85e9041c00c304001e40c2058,49,0x6200c000a0052007400d003740830108020404bc09400ea00ec01ac08c805201b0036406d811a01ca014c06880eb01c0025004a813c02a200a4040807800fc00ac049007c010000b00aa012201e8049009380f601d8037c06f0150⟩, ⟨0x21c07e83d01e20d806181840ba01d,10,0x3a00dd0040042008100d801b6039403f001f⟩, ⟨0x6c2c1c00c304001e40c2058,44,0xd801d80a681280208055800c80220068045808c0155012401f00120078010002040158029005805500a8009701860388072803501e803d80760122012803bc04a8124024e038407580e001be037809e0151⟩, ⟨0x6a6c39c0f106f030c13e04e,4,0x29a01ac08d00e5⟩, ⟨0x6c2f5379ba07c03c41c00de06c035c1aa0c304c82000fe061,33,0xed00c8055800f007e005a01b40ac001b017a02b0054810602100408097812801b0036c08d00e501e803b009100ef012a038407580e001be037801880e2⟩, ⟨0x33d01980bc035c1aa0c304e02000f207603a01a006a018,12,0x24004c0278033009a00e4071000f0068030c01a8097⟩]
def os : List (Nat × Nat) := [(300,0x37af9e9cc787783ac1ce0e484001fa0f1070037c1b00d706a834018609804001fc0c205d), (301,0x6c2c43a0f107003601920c304c02000f2061), (302,0x36161d407003601860a804c02000f2068030817805a008), (303,0x8a01fc0f806f03601ae0c3), (304,0x3617a9a06182a013008003c81d80d0061), (305,0x36160f107003601920c304c02000f2061), (306,0x1b6710e83e01b00d006181fc0c205f), (307,0x6f5f3741f60f807583a819808003f41f00f107003701b00d0061826411008003f81780ac0540178080038018), (308,0x6c2f53421d0f8075039819807883801b00d0067830c13208804001e40c204e), (309,0x3617a9a0e483c41c00d8068030c13208804001e40c204e), (310,0x6c2f58fa9a0e483e01b00c304c82200fe05d02b0150040018), (311,0x1b0bd4d07241e20e006c034018609904402000f2061), (312,0xd85ea6c3920f107003601ae0d5061826411008003c81840bc018), (313,0xd4d87302c00fd078838018608003c81840bc055), (314,0x361621d07003601a00c304001e40c2019), (315,0x1b0b07883801b00c906182000f2061), (316,0x6c2c1e00e006182000f2061), (317,0xd8583801920c304001e40d2061), (318,0x36160e006c83241860a804001fc0c2028), (319,0x6c2c4ba10007883801b20c906182e010007f0340184068028), (320,0x3617ac707003641920c304001fc0c205c), (321,0x6c2f48210007a03b01c00d9064830c1700ad04001fc0c2040), (322,0x361625d070032418608003c81d40c2039), (323,0x1b0b070032418608003c81d40c2039), (324,0xd8583801920c304001e40ee061), (325,0x6c2c1c00c906182000f2061), (326,0x6c2c2000f107003201860b804001fc0ea0680308160068021), (327,0x6c2f4839e912e84001fa0f407883781b80cf06182e016a080037013807c020), (328,0x35e9ac712e05201c00d906b81e40ea06802e8140092039), (329,0x6c2f4839e912e84001fa0f407883781b80cf06182e010006e02700f8068020), (330,0xd85ea6f4820e006c830c10007903a81a00c2039), (331,0x6c2f5360e006c830c10007903a81a00c2039), (332,0x6c2c4420e006c830c10007903a81a00c2039), (333,0x7381e20de067830c13e04e), (334,0x36160e006c830c10007903a81a00c2039), (335,0x1b0b070036418608003c81d40d0061), (336,0xd85838018608003c81a40c2058), (337,0x6c2c1c00d906182000f2061), (338,0x3617a1507883701b00c304c81fc0f20770340160092008), (339,0x1b0b070030c10007903b01840b0021), (340,0xd85838018608003c81840b0021), (341,0xd85e9041c00c304001e40c2058), (342,0x21c07e83d01e20d806181840ba01d), (343,0x6c2c1c00c304001e40c2058), (344,0x6a6c39c0f106f030c13e04e), (345,0x6c2f5379ba07c03c41c00de06c035c1aa0c304c82000fe061), (346,0x33d01980bc035c1aa0c304e02000f207603a01a006a018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 300 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3eb9f14f5e7ab3b99c94e2e6f43779a28c105f82f19788bc25cc2e11700b6e5b62da16c4b5e5aa2d1166cb085812b79580aa654b2a3950ca765242909454a1c4f0258127090e47d23891b88bc45821b901c6ce33f19c8c8463c3141488a344f826212e896049e248 else 0x6523281928c8364031fd8fac7863ab1c18c6c5d62bb155828c12608300d7f2bed5f5af997b8bd85c7ae15706b815bfaded6d8b535942bb15baac95602af5558a9353129854a4a2550226312d09604ada56927693849ba45d20a8ea46fa3511a4894441a1ad066832) else (if page<3 then 0x858c2be14909d84d426611b08184041de0e106d829410a07d032818c02200f0048003ff5fdcfe37e2bf0df2cf8e7c03dc5ee0f6c7b03d6dea2f437a0bd01e4cf1077c3a19cdae607253915c5ee1c709b849c1ede56e3b711b56d956c835f1aaed4669fb40994eca5 else (if page<4 then 0xa76d3b29d74dea6e536a949492a4151ea8cb44ca05cfe27973b79c44e0e6ff35a9accbd65e12ca951ca8a4f527993c49de4ed27593a49ce4df26d935c9a24c9263929490e47d23b91d48e246b1f68f747823971c58e046e235d1a98d3469632318a88ac37219f0cc else 0xc1960c706182fc175fa2fb37d6beadf02f737b0b8ddc2edab6c9b5cd62eb13587ac35616b09581ab1d53aa97543aa0d4fea43512a88543ea15509a80d4029fd4fda7c53de9e14ef))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 27, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 283) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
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
theorem origin6Pg283 : ∀ k : Fin 1, 5775 ≤ seedRef (283+k.val) ∧ seedRef (283+k.val) < 5825 ∧ seedMask (283+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (283+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 283 ≤ i) (hi : i < 284) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg283 ⟨i-283,by omega⟩
  rw [show 283+(i-283)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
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
theorem origin7Pg284 : ∀ k : Fin 2, 5825 ≤ seedRef (284+k.val) ∧ seedRef (284+k.val) < 5898 ∧ seedMask (284+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (284+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 284 ≤ i) (hi : i < 286) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg284 ⟨i-284,by omega⟩
  rw [show 284+(i-284)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg286 : ∀ k : Fin 2, 5898 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 5952 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (286+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 288) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg288 : ∀ k : Fin 3, 6044 ≤ seedRef (288+k.val) ∧ seedRef (288+k.val) < 6094 ∧ seedMask (288+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (288+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 288 ≤ i) (hi : i < 291) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg288 ⟨i-288,by omega⟩
  rw [show 288+(i-288)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg291 : ∀ k : Fin 4, 6094 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 6145 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (291+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 295) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg295 : ∀ k : Fin 5, 6145 ≤ seedRef (295+k.val) ∧ seedRef (295+k.val) < 6195 ∧ seedMask (295+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (295+k.val)-6145) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 295 ≤ i) (hi : i < 300) : 6145 ≤ seedRef (i) ∧ seedRef (i) < 6195 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6145) := by
  have h := origin13Pg295 ⟨i-295,by omega⟩
  rw [show 295+(i-295)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6145 ≤ i) (hi : i < 6195) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (i-6145) := by
  simpa only [show 6145+(i-6145)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt13 (i-6145) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6195, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs286 : i < 286
  · by_cases hs283 : i < 283
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs284 : i < 284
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
  · by_cases hs291 : i < 291
    · by_cases hs288 : i < 288
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs295 : i < 295
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14]
  by_cases h : i<6195
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6195 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6195) hj
    change Sat f (wantedMask (i-6195))
    rw [q]
    exact outGood f good _ hj
