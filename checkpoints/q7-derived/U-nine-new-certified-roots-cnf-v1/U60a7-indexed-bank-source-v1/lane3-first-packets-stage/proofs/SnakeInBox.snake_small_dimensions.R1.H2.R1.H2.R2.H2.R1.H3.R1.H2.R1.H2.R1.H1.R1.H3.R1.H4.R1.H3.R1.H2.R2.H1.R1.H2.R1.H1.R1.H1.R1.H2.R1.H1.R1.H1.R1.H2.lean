import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x34280ae05100a404e004, 0x288054026012008a004, 0x97025806c01e00b4052005, 0xdeb8a804c825812403300c2050018007c018008, 0x9401a00700300148098048008, 0x5200d0058028012408c008, 0x1a009, 0x4c80e4032009, 0x112009, 0x97025806c01e00b404800c, 0x13405a00d, 0x37ae07d03080b403a014, 0x12a015, 0x8003a01b00d006483041700b505802b41520a204c8218080018, 0xcdd026010c018, 0xcc036014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0xcc7030c130018, 0x492018, 0x4c80e4042019, 0x184042019, 0x3c80e406e019, 0x3c8104072019, 0xb0038010007d03081540a0019, 0x3c81840b2019, 0xcdd021803c01c, 0xcde663c03c01c, 0xcdd663413801c, 0xcde663c13801c, 0x18404201d, 0x2080f405a01d, 0x3e810407a01d, 0x30817409a01d, 0x3e81840ba01d, 0x1ac60e603f41e20ca06201840ba01d, 0xcdd663413c01e, 0x18404201f, 0x3f810407e01f, 0x17c07e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x3f81840be01f, 0x3535a3f0a0030010007901f00e806e020, 0x50010004101f00f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0xb003800fa06102c014007a020, 0xb003800fe079030815409a020, 0xb0038010006102c015c09e020, 0xb0038010006102f01540a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x16008083f41e206102f01700a0020, 0x1800a20430184044021, 0x184082021, 0x3081740b2021, 0xcdd66340c2021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x9602b00d803c01800b4054024, 0x6f5c0e806c0340194088024, 0x1a80b4052025, 0x1dc0ce027, 0x4b2028, 0xc405a029, 0xbc02000f207603a01a006a029, 0x3c8104072029, 0x4a805c02b, 0xd0a679c15802c, 0x67a415802c, 0x4ba02c, 0x3e80f406a02d, 0x500180079030810406a02d, 0xdeb82000fa074030813406a02d, 0x1a1506002e816808003c818407402d, 0x3e810407a02d, 0x19ba0a0030010c07f030817c08202d, 0x3e81b409a02d, 0x3e81c40da02d, 0x97015a02d, 0x97015e02f, 0xb802000e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0x2580b803c010007d03881a00a0030, 0x82031, 0x4040e2031, 0xa800e2031, 0x3535a4005d02d0074034, 0xd20684c168034, 0x4ca034, 0x3c8104072035, 0x3e810407a035, 0x3e81e40ea035, 0x6c2c1fe0f807303900ea035, 0x3535a4005d02d8074036, 0xd20684c16c036, 0x685416c036, 0x50018007f0308104070037, 0x3c8104072037, 0x5001800710308104078038, 0xbc01f40f207403401840b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x3c81d40b2039, 0x4c825c12403800f2039, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x1f40ea03d, 0x1fc0be03f, 0x7002000c105f02e0140040, 0x4b80e006082e4152040, 0x6904180040, 0x26412e09201c0040, 0xb0030410006102f01700a0041, 0x3b817c0ae047, 0x6a68190048, 0x3c81840b2049, 0x192049, 0xa804c825812402b809c04c, 0xe603701a00cd065031011804c, 0x3980f1066830c15a04c, 0xd646a6c3980ec06e032818804c, 0x6b183980ec06e032818804c, 0xd646a6c19804c, 0x3e81840ba04d, 0xe703781a00cf065031811c04e, 0x39c0f1067830c15e04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd646a6c19c04e, 0x3f81840be04f, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3e81840ba055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3f81840be057, 0x5e010007903b01d00d0058, 0x1b2059, 0x1f40da05d, 0x1f40ea05d, 0x1ba05d, 0x1be05f, 0xd916c2c1c0060, 0x4b217003e81c40ca061, 0xd85830c0cc064, 0x1b0b07301f80f8065, 0x1dc0de067, 0xe6067, 0x6c8c18606a, 0x18606b, 0x1f40ea06d, 0x1da06d, 0x4001e20ec064830c152070, 0x7c02000f1077033415a070, 0x8003c41dc0e806c0324186070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0x8083c4162071, 0x8083c41a2071, 0x7883b41d2071, 0x8083c41d2071, 0x7883bc1da071, 0x8083c41de071, 0xa801e2071, 0x1b6707e03c80f8072, 0xfe073, 0x1ea075, 0x1ee077, 0x1f2079, 0xfe07d, 0x1fa07d, 0x202081, 0x11083d01b80d806a8288114086, 0x186087, 0x3900d80680324186088, 0x11a089, 0x4460dc05e0274128089, 0x2a4132089, 0x324132089, 0x18608b, 0x88c1b80bc050027412808c, 0xe603b01b80d0066832818808c, 0x33413a08d, 0x1a208d, 0x33c13e08f, 0x7501b80d806a8348188094, 0x7501e80d806a8348188094, 0x6a8274132095, 0x6a82d4132095, 0x37413a095, 0x7a835416a095, 0x7581bc0d806b834818c096, 0x6b827c132097, 0x6b82dc132097, 0x492098, 0x304142099, 0xcdd6634142099, 0x4b824807002e4152099, 0x3900d80680324186099, 0x6c835c1aa099, 0x3b80fc070037419809c, 0x1860a3, 0x4b20a8, 0x6082e416a0a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x4ba0ac, 0x7883b419a0ad, 0xa801e20b1, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7f830417e0b7, 0x36ce0bb, 0x4041fa0bd, 0x8b02000ff07b03b81bc0be, 0x26412e09201c00c0, 0x8083f41e20c1, 0x8083fc1e20c1, 0x18a0c3, 0x18e0c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1a60c3, 0x3a80f406e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7581ec0de06c035c1a40c6, 0x3c41a20c9, 0x3c41a20cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0x4041fa0dd, 0x3fc1de0df, 0x4041fe0df, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x4041fa0ed, 0x3fc1ee0ef, 0x4041fe0ef, 0x5420f0, 0x4041fa0f5, 0x4041fe0f7, 0x1fe0fd, 0x37ae129, 0x43212b, 0x37ae12d, 0x37ae141, 0x430145, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x462199, 0x4381c1, 0x4401c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x4421d5, 0x4441d5, 0x4501d5, 0x43a1d7, 0x4401d7, 0x4501d7, 0x4601d7, 0x4421dd, 0x4401f1, 0x4421f5, 0x9704b0248, 0xa804b8258, 0x542259, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xd4d030008003a, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x25c07001e4072029, 0x1b0b06181e40e2069, 0x6c2c186051, 0x1b0b0808384186079, 0x6c2c2020f006181fc0f2071, 0x36ce0f407403701b00c30600150090040, 0x6c2c2020c303f81e40e206f, 0xdb3ea681d00d806182e01600ad02400d0050018, 0xd858a842020fd074030c1800b003c81c40dc05e, 0x2580a00300100079036810407c020]
def ts : List Step := [⟨0x361610106181fc0f2071,67,0x25405c8035011a0088019001b010600f808d812e023c04c0044813100f204cc09f808b005601d804c813e00ac04f009580390160039405780ad015402ac09d005b026e02e807380c001ac03a0075003f026403d0085010d021c03fc03981380170026809c80a00142040007d8104016202d807800fe01de03b807680b2⟩, ⟨0x6c2c2020c303f81e40be040,58,0x4a80b9006a023401100320106046c08f0087018a009400d803e025c03e0098008a026201e409980e7018003a007500f1026403d008680ff00e604e005c010001f6041001c80e50150050005880b601e003f807780ee01da02c805d00d6007e0264015808b013404e405000a1⟩, ⟨0x6a6c54026412c09201e20ec06e030c09c04c,10,0x8e80880234020004180e701d4022809900f4⟩, ⟨0x361610106181fc0f205f,70,0x9180cc01720350046803202840338048813100e401980980013025c007001f002000a2012c03700440028017c0238068003000c0030002f0282022c015809300ec026406000e801d603d0079010a021a03fc03980e10170040007d8104015200e407280a8028002c405b00f001fc03bc07700ed016402e806b009a02720280050803f⟩, ⟨0x1b0bd208a803981c807883b01b80d806183000f20610268120038018,33,0x5f00060308005004d003802f000400d70096004c05d80d901d2034c07b005a00e201e407380e801d403c808500ff00e6038407f00ef01dc03b409c0014⟩, ⟨0x6c2f5362a007a03c41d80dc06c030c1800bc03f81e40c205d02b0150090018,51,0x1c003380bb00ca031003780ce0182004000780bd0190034400e800e007c04b809801440044020c08e01200242045808880ec0172023404881310174039c06000d601d403c401f813201e804bc09680f3021403fc03980e101fc03bc07700ed⟩, ⟨0x1b0b080830c0fe079,77,0xce00220194037802c005e009c00d80240118023406881120172046c01f0119022c04b805d8130017e03d8009813300e401f40960145012401f800d0095006c00d001c01430072039405400a90280041007d80e2020002c405900b60174039c06000d601d403c007880f401e400fc097812d01e6042808680ff00e6038407f00ef01dc03b409c00b8013404e405000a1⟩, ⟨0x7501b80d806a830c13a099,4,0x190031807380eb⟩, ⟨0xd85830c0fc07c,11,0x27004f809d016203c007f00ef01dc03b40830134⟩, ⟨0xe603b01b80d406181f40c205d,7,0x234042008f010c039c07500f4⟩, ⟨0x3617a9a15004041e20d806181e403a018,43,0x4f406d80da025401f401e804400fc0180023806f006a00b801180210214043407f81380170052001c80ba01ac026809c80a0014200fc09980e602680518097013000e4038403980fe01de03b807680dd⟩, ⟨0x3900f106c0324186099,2,0x6980f6⟩, ⟨0x19ba0b005001c00c004302000fa06102c0140082020,7,0xa000d8030004600c401a8036⟩, ⟨0x8841f80f806e03601aa0c3,12,0x196037806300b901da02e807380c001ac03ac08f8128⟩, ⟨0x6c2f534101078830c12a079,58,0x3480a900c000840a5005d003a032406400f1011803d40910115029601f403f0013003404b007900fd020a03a00758095011c02480a6003e025c04c003900e1026601cc07f00ef0072035801f80e6026805200a300b80270043408500ff01dc03b405d009a0272028005080f4⟩, ⟨0x3617a9a08083c4186079,67,0x6c0108028005c00bc0378010029c00dc04c014d011803d408901220232045408b014b017e034403e8013011c024803f001a012a053001f012e026004cc039012c01d003ac07880f401e4042808680ff00e6038407f00ef01dc03b409c00b50170041807e8105029000e40730134028c02e806b009a02720280050803f⟩, ⟨0x2c00e006001f40f2061028010407a020,8,0x1c80050025805f003401400308031⟩, ⟨0x37afa9b07e03d81e20de06c03541860ad04001f40f206102c80f007202d,18,0x41008500a401d004c014d0236048c07a809100da024807400eb026403d005a8131⟩, ⟨0x1b0b08083c41b00d506182500f2041,45,0x11c0104048404280c6010c026001a815101b6012c09480440028011c00c002e02a0039c075813201e8042808680ff01dc03b409c00b8020c03f408281480072039809a01460174035804d01390140028401f814f⟩, ⟨0x3617ac707e03e01ec0e006f03601aa0c3040016004001f,19,0x48c07a814d012202600150035006c03a007580f4021a03fc07700ed0270026805000a1⟩, ⟨0xdb3eb1c1ec0f106f03601860c003c81840b2040,25,0x122022a03d40a5809100e00038049007e003402e807400eb01e804bc09680f300e6038401f012e026001e406b003f⟩, ⟨0xd8584041e20d806a830c0f2040,35,0x6c0118153006a055001f012e026001e407f00ef021a03fc07700ed027002d405c010601fa04140a4003901cc04d00a300ba01ac026809c80a0014200fc098814f⟩, ⟨0x6c2c2020f106c0354186079,52,0x192013c009812e003800f80a9814c02a2002c06d804b0252011000a004700300030017015202a00554079010a021a03fc03980e101fc03bc07700ed027002d405c010601fa04140a4003901cc04d00a300ba01ac026809c80a0014200fc098814f⟩, ⟨0x16007002000fa07903081540a0020,3,0xd4047808e⟩, ⟨0x37afa9b07883b81c00de06c83541860c004001e40c205f026010407801c,33,0x89023a00cc08d00910104035006d80130252007002200140050011c00c0030005c03a007500f20214043401c80ba01ac00fc098809501ee021409900f4⟩, ⟨0x1b0b08083c4186079,53,0x11b023c020404480c30052007400d803e025c04c003c815801ee02140430023013000c401a8036012a055804681570262053c01c80e60174039c06b00e801d403c401f813201e8043407f80ee01da04e005c009a0272028005080fd020404d00a40146⟩, ⟨0xd858404186079,30,0x360136013c012c04e00a200a6026c022005800ae016409b805c014e040c0ac8148028c026809c80b801400284087010f01fe03b80768138⟩, ⟨0xd8583c01c00c304001f40f2061,22,0x360136013c012c04e00a200a6026c022005800ae016409b805c014e040c087010f01fe03b80768138⟩, ⟨0x6c2c4b8259070030c10007d03c81b40c2038,55,0x48808800f50024026406900be006e003801e003e025c02340488130026201c403e801401680238049007e00340254036006b0148028804b00a30174035807400eb01e203d001f810d021e03fc03980e101fc03bc07700ed0270056806b80b00256056c09a8044⟩, ⟨0xdb389703ae0f107003601ae0d506182a4090018,21,0x1201a402f8007003e025c04c003880d90224045c09281240174035807400f1007e01cc0708014⟩, ⟨0x1b0b12c83801be0d506182000fa0790308164058020,39,0x1240528130010a01c403e80d9024e04580a68086013000dc07e009901d003cc09900f4021a03fc03980e101fc03bc07700ed027002d40ad00b7026802d806b80b00256056c04a807e⟩, ⟨0x1b6712e03d81e20e006f03601ae0d506182a4090018,4,0x1ea057407400eb⟩, ⟨0x342825c07e03e01e20ed07003601aa0c906182a4058018,23,0x32800800d50224053409300dc023204580a580d2017c0344007003e009204b805d00d601e603c401f8014⟩, ⟨0x361625c12c83d81c00d506182000fa0790308164058020,27,0x4c00390160014801f4098809102be057807a007301c203f807780ee01da02d40ad00b701ae02c0095815b012a006803f0092⟩, ⟨0x9642000ff07b03c41b00d406181580a8048,17,0xf501f80488053011501b4036403e81310118023407400eb01e8035c058012b⟩, ⟨0xd8589704b20e006182000fa07903a018407002c,51,0x3406d00f600e204c006f8013009404b803d001c007c01e001d001f004c00f001c816102c4005005a008e012401f800d009500d801ac05d00d601e203c801f810f01fe01cc07080fe01de03b8076815a026802d806b80dd0256056c09a8044⟩, ⟨0x9642000f107703601920c3,5,0xa601b4035c058012b⟩, ⟨0x6c2c4b825907003781aa0c304001f40f206102c80b004001e,37,0xcd004a0038066003e02ba04b80488130026201c403e81640202058405d00d601d003ac07880f4007e01cc07080fe01de03b8076815a026802d80ad80d7012a006803f0092⟩, ⟨0xd8589704b20e006182000fa079030816407002c,36,0x2c801f4080813102c402340b28028013200b401d007b00f4039000a009200fc006804a80f40214043407f80ee01da04e00ad0134016c056c048009700ea017c0310163⟩, ⟨0x6c2c4b8259070030c10007d03c818407002c,15,0x1e800a003a002c00d40b3005f00c4025c0b1810d01fe03b80768138⟩, ⟨0x12e05e02c00e004001f40f206803081600a0038,9,0x7a002800e800b005f006a018804b806a⟩, ⟨0x1b0b12e09201f00e006182000fa06c030816405a021,12,0xe80130031805f00f400ec01d00ff01dc03b409a00b6⟩, ⟨0x1b0b12e09641e20d806182000fa07903601840ac05402400e006a02d,50,0x24010800aa042c000000102600104038809c01b2010c08b0004029a0588003009801680100004800200e8013802300420098018c06b00e8020e042408780ff00e6038407f00ef01dc03b405a815a016e04d005b00d7026a01140220054⟩, ⟨0xd8589641e20d8061830410007d03c81740ac05402400e0068018,45,0xbe0024003801f00d8025c024402f0130026201c403e80d9022c04440a68162016801b004b80980174035807400f101e800fc09680f3021e03fc03980e101fc03bc07700ed016a056805b8134016c035c09a8044⟩, ⟨0x36ce25c07883801bc0d8064030c15205602a012003c018,22,0x668025001c00f8066015d025c02340488130026201c403e80ba01ac03a007580f101e800fc03980e1⟩, ⟨0x361625c12c838018608003e81e40c2038,68,0x192017403900130262007800580910194003007a80c701d80588091011f0202045408b016401b205b00598028013201d001b816b005a014003d00e400be05a80b48014011c024803f001a012a05a00b3815c026a035c02200e701d003ac07a00f20214043408780ff00e6038407f00ef01dc03b409c00b502b404d005b015b⟩, ⟨0x1b0b12e038018608003e81e40c2038,14,0xb40137003402a400a012a025205b4086810f01fe03b80768138⟩, ⟨0x36ce10007f83e01ec0f106f03601920c304c81f40e206102e8150080036,24,0x1c00190039013b01c604c405600ae011a03e80a4814d0250046c08c0116029601fc07680f400e6038405b8098⟩, ⟨0x1b0b08003fc1b00d4064030c17009903b81a00be05802a010006c008,29,0x12201ea044c046007700f80380068000500c804cc03e80720262023407400eb01e8043007f807301c203f807780ee01da04e004c80b4⟩, ⟨0x1b67d4d07002000ff05c0264080036,8,0xee03800680064026601c803980e1⟩, ⟨0x1b0b12e03801b00c304001f40f2061,59,0x3e4044808a006603dc0488085026205c407a8123023c04500a6817002de03a007500eb026403d007f00ef016a056805b8134016c056c03780190030001c00b8098010c026401b00b40128025c01a8015019e04e0086810f01fe03b80768137015204a800d00140252011009b016e⟩]
def os : List (Nat × Nat) := [(320,0x361610106181fc0f2071), (321,0x6c2c2020c303f81e40be040), (322,0x6a6c54026412c09201e20ec06e030c09c04c), (323,0x361610106181fc0f205f), (324,0x1b0bd208a803981c807883b01b80d806183000f20610268120038018), (325,0x6c2f5362a007a03c41d80dc06c030c1800bc03f81e40c205d02b0150090018), (326,0x1b0b080830c0fe079), (327,0x7501b80d806a830c13a099), (328,0xd85830c0fc07c), (329,0xe603b01b80d406181f40c205d), (330,0x3617a9a15004041e20d806181e403a018), (331,0x3900f106c0324186099), (332,0x19ba0b005001c00c004302000fa06102c0140082020), (333,0x8841f80f806e03601aa0c3), (334,0x6c2f534101078830c12a079), (335,0x3617a9a08083c4186079), (336,0x2c00e006001f40f2061028010407a020), (337,0x37afa9b07e03d81e20de06c03541860ad04001f40f206102c80f007202d), (338,0x1b0b08083c41b00d506182500f2041), (339,0x3617ac707e03e01ec0e006f03601aa0c3040016004001f), (340,0xdb3eb1c1ec0f106f03601860c003c81840b2040), (341,0xd8584041e20d806a830c0f2040), (342,0x6c2c2020f106c0354186079), (343,0x16007002000fa07903081540a0020), (344,0x37afa9b07883b81c00de06c83541860c004001e40c205f026010407801c), (345,0x1b0b08083c4186079), (346,0xd858404186079), (347,0xd8583c01c00c304001f40f2061), (348,0x6c2c4b8259070030c10007d03c81b40c2038), (349,0xdb389703ae0f107003601ae0d506182a4090018), (350,0x1b0b12c83801be0d506182000fa0790308164058020), (351,0x1b6712e03d81e20e006f03601ae0d506182a4090018), (352,0x342825c07e03e01e20ed07003601aa0c906182a4058018), (353,0x361625c12c83d81c00d506182000fa0790308164058020), (354,0x9642000ff07b03c41b00d406181580a8048), (355,0xd8589704b20e006182000fa07903a018407002c), (356,0x9642000f107703601920c3), (357,0x6c2c4b825907003781aa0c304001f40f206102c80b004001e), (358,0xd8589704b20e006182000fa079030816407002c), (359,0x6c2c4b8259070030c10007d03c818407002c), (360,0x12e05e02c00e004001f40f206803081600a0038), (361,0x1b0b12e09201f00e006182000fa06c030816405a021), (362,0x1b0b12e09641e20d806182000fa07903601840ac05402400e006a02d), (363,0xd8589641e20d8061830410007d03c81740ac05402400e0068018), (364,0x36ce25c07883801bc0d8064030c15205602a012003c018), (365,0x361625c12c838018608003e81e40c2038), (366,0x1b0b12e038018608003e81e40c2038), (367,0x36ce10007f83e01ec0f106f03601920c304c81f40e206102e8150080036), (368,0x1b0b08003fc1b00d4064030c17009903b81a00be05802a010006c008), (369,0x1b67d4d07002000ff05c0264080036), (370,0x1b0b12e03801b00c304001f40f2061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 320 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x30417e0bc65e12eb9730b805b82db96d8b6a5b12d716a8b485a22cf1670b305962c095fcaf65782bb159cac054b2a5150ca7452f2959488a4251528713c09d04cd262127093248723e91b88d446022f10dc8523d11c30c005a629113b09c84ba23d10c844c06202b else 0x5862bf15d8adb53229894c2a59529a89542aa0b50226312d095c4ada56929e93b49b24c924e90b48424152088fe476a3b11c28dd46a234512888344121ed0dc86d435a1a50a87f53f19f64fa47cb3e29eecf747b93d59e9cf4c7753929c5cdee6f434698d8c58618) else (if page<3 then 0x7adbd69ea4f507a03be1d0ce717333995cc0e4a722b8e9c62e2f71738b1c56e297143891c38e1b709b811bd6de56dfb6f1b56d956bdb5d1abcd3f680b3fd94eca064eb271928c8363c31d58e0c6b632b18d8bac575fcafad7d2be65ec2e4570ab825c0adb56a6b26 else (if page<4 then 0x9ad4d666a134e9a6cc465f92f5973cb2a54727a93cc9e24ef27693ac9d24e726f936c9ae4d5264931c97a4bb252924c91246b1fc8f0477e39f1b38d2c6463151778b8445615909d84b420a0ef075836c10a07d03180d40420110047f83fbdf86fac7cc3e35f0cf80 else 0xbe6df32f977cabe3df1af8b7c0bdcdc6ee17704b6ad62eb13587ac35616b09581ab2d58eabb546aa05472a29512a88543ea1950ba8553fa9fb4faa7c53de9e14efa7753b29d74daa6cd24a91d48da3d519689940b9ff4fe27893bd9dbce4672138f9c1ce0a703380))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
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
theorem origin7Pg307 : ∀ k : Fin 2, 5825 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5898 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (307+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg309 : ∀ k : Fin 2, 5898 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5952 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (309+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 311) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg311 : ∀ k : Fin 9, 6044 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 6094 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (311+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 320) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6094, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs309 : i < 309
  · by_cases hs307 : i < 307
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
  · by_cases hs311 : i < 311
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12]
  by_cases h : i<6094
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6094 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6094) hj
    change Sat f (wantedMask (i-6094))
    rw [q]
    exact outGood f good _ hj
