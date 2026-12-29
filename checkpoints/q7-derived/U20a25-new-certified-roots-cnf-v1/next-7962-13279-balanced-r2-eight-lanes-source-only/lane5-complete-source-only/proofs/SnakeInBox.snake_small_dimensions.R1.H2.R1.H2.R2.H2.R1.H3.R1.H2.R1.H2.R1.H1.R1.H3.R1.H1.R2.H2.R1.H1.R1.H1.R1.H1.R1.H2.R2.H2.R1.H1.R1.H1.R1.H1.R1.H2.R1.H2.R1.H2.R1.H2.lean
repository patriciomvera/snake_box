import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xcd1046013005801c0080010005, 0x248064012005, 0x668823003700f8064022005, 0x6402a005, 0x19a208c02600f2057020807c02c005, 0x4600f204901c0080032005, 0x8003a81c00d80300104032005, 0x21c04e017004001e006, 0x46007002000c8058028008, 0x19a208c026008203801b807c028008, 0x112009, 0xa603300d805c028013409400c, 0xc405a00d, 0x33a024a10280f807402000f807002c00e, 0xc405e00f, 0x65d8120010, 0x1a6c02080e8062011, 0x388104062011, 0x8140f207202d0164032012, 0x32ec013, 0x4600b0038010006402c014, 0x11902d80f807802000f807402c014, 0xd3603c00e607001e00e0048014, 0x37ae07301e00e0048014, 0x4780ba05b01f008003e016, 0x5b80dc066017, 0x12e017, 0x1a6c08c03cc15204101b808003e019, 0x104072019, 0x1a6c0a0024010004101f00f0074019, 0x3c8164092019, 0x6b2758e0f802d01640a8019, 0x3c81640aa019, 0x36400da06401680b2019, 0xdd503e01e60ea06d01680b2019, 0x3c81840b2019, 0x1af4d6381e40b2019, 0x132019, 0x6f5c0f403e01e00ec06401a, 0x92813601b, 0x668813801c, 0x674013c01e, 0x37560fe035818408201f, 0x30817c0b601f, 0xb0038010006102f01700a0020, 0x14a025, 0xd3606a01ca0b80580298110028, 0x152029, 0xd3600e805c02c, 0x1b406202d, 0x1a6c0388104074031, 0x60810407a031, 0x60810407e031, 0x608204082031, 0x162031, 0x5e0100079034019c0b0037, 0x1bd6d9085e01f80790340160082038, 0x5e01000790328160092038, 0x17603b, 0x494040, 0x5e010007903a01a00b0041, 0xd4e69b4190048, 0x6a68190048, 0x2d813c09a04b, 0x6b1819804c, 0x1a2051, 0x1b22d6381680ac054, 0x1b2059, 0xd916bd41b405a, 0xe605b, 0x1b605b, 0x20503901a80cc064, 0x1e40ea065, 0x1ce067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b7a07803a80e006a, 0x36460f807501e00e406a, 0x34d806b, 0xdbe6c841e0070, 0x1b7d07c03c80f0072, 0x1baadbd83e00f0072, 0xdd56df41e4072, 0x6eab592072, 0xf6073, 0x1e6073, 0x6c8b58e073, 0x369c073, 0x1b2307c03c81d4078, 0x6b241f0078, 0xdd56c841f0078, 0x6dfc1f0078, 0x1c107b034017c0b805b82c81600a60500244110087, 0x23c112087, 0x548244112087, 0x25c112087, 0x116087, 0x25c11e087, 0x6b82dc12e087, 0x1b607b03041700b7059029813e087, 0x5b82a414e087, 0xe082c01580a004e024411c088, 0x64019a0b0050024411c088, 0x6a01700b00548298148088, 0x67817c0a004f826812c08e, 0x6781bc0be050027c12c08e, 0x2210ff07782000ff07d03801b40d606a02f813c092, 0x43a0f206d03581a8092, 0x6701b80bc0500274134094, 0x8941e80dc06c0354188094, 0x14a095, 0xdb03d817c0b805b82c814c096, 0x3ec17609b, 0x37c1b609b, 0x7083741aa09d, 0x7e83741aa09d, 0xe004001820be05e02e01600a0, 0x2b41520a5, 0x3941520a5, 0x1660a5, 0x1ea0a5, 0x4520f207503a41920a9, 0x43a0f207883a81d20a9, 0x1e60b3, 0x3041720b7, 0x1c407203301900c5, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x21d07903a81cc0e4, 0x1e60e5, 0x1e60e7, 0xdbf6c8c1e60ea, 0x6eab6460ea, 0x1f60f3, 0x6c8b58e0f3, 0x40a10f, 0x408119, 0x410119, 0x42a119, 0x37ae119, 0x40a11f, 0x428141, 0x41214d, 0x428179, 0x45a191, 0x44219d, 0x43a19f, 0x44a1a9, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4601df, 0x4601e9, 0x4601fd, 0x4601ff, 0x3345977, 0x33a19a3, 0x3535a6d, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b7f, 0x37adbab, 0xfe04001fa0fa07a035417809d, 0xcd1046013005701c0080010005, 0xce808c01ec0c105f02f016e0a90500248062021, 0x36c1a807b03a017c0b805b82c0152087, 0xce807a038211807c03d81cc0e4070830417c0b705802a414008804380dc032005, 0x23011488741ec0f207503a41c80be05d02e016e0b00548294114087, 0x3755b2107c03a819005a02c81580a8019, 0x36c1a807b02f81700b705802a410e036, 0x69b42320c802d0164032012, 0x19d012588c01ec0c105f02f016e0a90500248062019, 0xce8088436c1a808c84001f00f607983a81820be05e02dc15208702080c4040019, 0x32ec2300e084641f00f607903a817c0b805b82a414008704001680b004101f00f0062019]
def ts : List Step := [⟨0x3755a6c11808143820f807b03c81d40be05c02dc15208804381680b204101e00c4032012,25,0x1400aa00600280034007802c4017803000d600c400f006400d00014000009d00fc02bc04c009c0132026801c0052⟩, ⟨0x197611807042320f807b03c81d40be05c02dc1520a004382000b404101f00f0062019,26,0xa005500b6014002780130022018805c0052016802dc00a808d015402ac048007d013a01f805780980138026404d0038⟩, ⟨0x6eab4d82050bc03e01e00ea04001c80d006602c0104074031,7,0x12801f005500a0012401a0052⟩, ⟨0x674046011908003e01ec0ea06082f81780b705482941400920438160062019,62,0x38007400ee02b001d005e0150029805280ba005401bc00b804b00cc0070015803c010a01cc03380b100f401c803e007b014200780320068000a000004e80960098023405580900128023c03f00af008e012005c80b60130027004c809a013602b803c0038006c00d401b803d016a020005180a4⟩, ⟨0x33a023008c84001f00f6075030417c0bc05b82a41400920438160062019,49,0x49007600e402a805000a4010005280a60150014c009801100c401ac05d801e00d002cc026008d0128023c03e809d00fc02bc02b0047017200d801a80370146029005b00980138026404d009b00f000e0040003d016a02b80558090⟩, ⟨0x36f9a6c0e0853028010e07b03c017c0b805b82c814c0a0044021c10005c02d810407c03c01d00c403200f,25,0xd0082010802180a800660038035006000a60024019001f0068004801c00010000025404f006500e6026404d0010⟩, ⟨0x6eab539a6d07c03200b2019,6,0x2f00a80040029801f80a5⟩, ⟨0xd3667404942300e084641ec0f2075030417c0b7054828011008702d80c4040019,42,0x5e800f0034005c00e002b007801cc03380b100f600c00358031006e00d401b003d00c801a00028000013a0244046008d01260238049008f00fc02bc04c009c0132026801c008000ac011c0558090⟩, ⟨0x19d011804642000f807b03a81820be05e02dc1520a0049021c062019,43,0x10001000a600aa02a002800530026004403100bf00a402f805e0056008e02e403f007d016c029c05480890156024005180a4015c00dc01a8036007a02d404d809d015e026004e0099013401e001c0080⟩, ⟨0x19d0118070423010007c03d81e60ea06082f816e0b0054828012408702d0104040019,40,0xa2022c0160025014c00200370024008a02940580016003a018c00e002b00e6019c03f808a010e0218041808400b2020804f80a00144007803400050000026c05980980138026404d0080⟩, ⟨0x668836c1a808c03d817c0b805b82c015208702c00e0040019,11,0x1ec0358073001800700010016004e01a00028000⟩, ⟨0x3755b21cd104601f00ea06401680b204100f806402c005,5,0xb20044001802f0027⟩, ⟨0x1ac7d3666882300f807803a80e405a02c810407403100f806402c005,9,0x4400440018026804e0068014801380a8⟩, ⟨0x33a023011488742300f807b03c81d40e906082f816e0a9052821c0b405902080dc062019,36,0x44008402e80a7007e031000c80ab018602a005300400006002c00e002b007801cc03380b100f400bc03d80a4010000e0013801e006a019003400050000026403e807e⟩, ⟨0x1baad9083e01d40c802d01640ac019,3,0x88059005e⟩, ⟨0xdebe9b02300f807803a81b40c802d016408203e01e00c806202000d0064022005,14,0x530040004c001c023004d009c0160014001200a400780098023⟩, ⟨0x69b42300f806401e40b405901c0080032005,7,0x29c010803f0044001c05300a5⟩, ⟨0xce809284601c108c04001f00f6075030417c0b7054828012408702d00c4040019,52,0xb4017002a00c8014c029406380ab018c014c011802900ea01b003680130056006c008800b015a0028031006100c6003003580c500fc01f406080a3004e00d401b0068000a000004e8097015e02cc06100980138026404d001e007a00e004000a4⟩, ⟨0x67403d01c108c04001f00f607983a81820be05b82c01520a00438104040019,28,0x110017c0458025014c002005280b0003a018c015807300ce01fc0438086000001a005980450184026004e00990134007804000a4⟩, ⟨0xdbe69b33a0230114887435011807b03c81d40c105f02dc1520880438104062019,29,0xa6008002a00018053001600d0015803c00ce02c403d803000d602900188027003c01900340005000002cc03e807e015e026401c0080⟩, ⟨0x1baace808c045221d0d404601f00f607903a81820be05b82a410e07202080c4040019,27,0x10000380a600aa02a002800530026004403100cb00a402f8053805700ac028c00000c2003c029003e807e015e026401c0080⟩, ⟨0x19d00e207042c011e08c04001ec0f2075030417c0b705802a4140092044021c10005b02080f8040019,45,0x2e005a002003b00710102010c034806a00c00044037801a00080198032801c005601cc033807900f401c803e007b00d6028c0000068012a0278059804501840078052004800fa027405780980138026404d0080⟩]
def os : List (Nat × Nat) := [(184,0x3755a6c11808143820f807b03c81d40be05c02dc15208804381680b204101e00c4032012), (185,0x197611807042320f807b03c81d40be05c02dc1520a004382000b404101f00f0062019), (186,0x6eab4d82050bc03e01e00ea04001c80d006602c0104074031), (187,0x674046011908003e01ec0ea06082f81780b705482941400920438160062019), (188,0x33a023008c84001f00f6075030417c0bc05b82a41400920438160062019), (189,0x36f9a6c0e0853028010e07b03c017c0b805b82c814c0a0044021c10005c02d810407c03c01d00c403200f), (190,0x6eab539a6d07c03200b2019), (191,0xd3667404942300e084641ec0f2075030417c0b7054828011008702d80c4040019), (192,0x19d011804642000f807b03a81820be05e02dc1520a0049021c062019), (193,0x19d0118070423010007c03d81e60ea06082f816e0b0054828012408702d0104040019), (194,0x668836c1a808c03d817c0b805b82c015208702c00e0040019), (195,0x3755b21cd104601f00ea06401680b204100f806402c005), (196,0x1ac7d3666882300f807803a80e405a02c810407403100f806402c005), (197,0x33a023011488742300f807b03c81d40e906082f816e0a9052821c0b405902080dc062019), (198,0x1baad9083e01d40c802d01640ac019), (199,0xdebe9b02300f807803a81b40c802d016408203e01e00c806202000d0064022005), (200,0x69b42300f806401e40b405901c0080032005), (201,0xce809284601c108c04001f00f6075030417c0b7054828012408702d00c4040019), (202,0x67403d01c108c04001f00f607983a81820be05b82c01520a00438104040019), (203,0xdbe69b33a0230114887435011807b03c81d40c105f02dc1520880438104062019), (204,0x1baace808c045221d0d404601f00f607903a81820be05b82a410e07202080c4040019), (205,0x19d00e207042c011e08c04001ec0f2075030417c0b705802a4140092044021c10005b02080f8040019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 184 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<3 then (if page<1 then 0x41f1f3cf907653901c74dfc69b3479a30d126853141820c065c52b494789c64dc261121c8c8428210107883041720b10388184082000ff07ce3bf1da0e286c23601a30d1468432a18a8c4c5c02a513f89bc4b01fe0cf062c2320d506382e816408102c812c04001e else (if page<2 then 0x771b9e1cd2e2770fb861c2cde96e0b701b54da56a134cda3ad1366933318bac595d9ae75736b7b5b9ada9674b31594ac95646b065552aa154eaa65492a31512a8453fa9f14f0a775352969482a3e51e28e546ea35512a8153c09784b8a5a52ba90047da2410d2840 else 0xa70d3769b54d6a67d31e94349da4e524e90d47093b49d64cb263930497e4b724f926c90e47b213903c72e3951c98e4471e3771b18cec66230915188243a216f0a9853c29214709083d41de0b905b828411a067016801bfd9eaceec)) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4727 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4727 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 44, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4727 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 172) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
  by_cases hh64 : i<64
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg172 : ∀ k : Fin 5, 5184 ≤ seedRef (172+k.val) ∧ seedRef (172+k.val) < 5280 ∧ seedMask (172+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (172+k.val)-5184) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 172 ≤ i) (hi : i < 177) : 5184 ≤ seedRef (i) ∧ seedRef (i) < 5280 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5184) := by
  have h := origin10Pg172 ⟨i-172,by omega⟩
  rw [show 172+(i-172)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5184 ≤ i) (hi : i < 5280) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-5184) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5184+(i-5184)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-5184) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg177 : ∀ k : Fin 7, 5280 ≤ seedRef (177+k.val) ∧ seedRef (177+k.val) < 5346 ∧ seedMask (177+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (177+k.val)-5280) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 177 ≤ i) (hi : i < 184) : 5280 ≤ seedRef (i) ∧ seedRef (i) < 5346 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5280) := by
  have h := origin11Pg177 ⟨i-177,by omega⟩
  rw [show 177+(i-177)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5280 ≤ i) (hi : i < 5346) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-5280) := by
  simpa only [show 5280+(i-5280)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-5280) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5346, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs172 : i < 172
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs177 : i < 177
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 22 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 22, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<22) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<22) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12]
  by_cases h : i<5346
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5346 < 22 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5346) hj
    change Sat f (wantedMask (i-5346))
    rw [q]
    exact outGood f good _ hj
