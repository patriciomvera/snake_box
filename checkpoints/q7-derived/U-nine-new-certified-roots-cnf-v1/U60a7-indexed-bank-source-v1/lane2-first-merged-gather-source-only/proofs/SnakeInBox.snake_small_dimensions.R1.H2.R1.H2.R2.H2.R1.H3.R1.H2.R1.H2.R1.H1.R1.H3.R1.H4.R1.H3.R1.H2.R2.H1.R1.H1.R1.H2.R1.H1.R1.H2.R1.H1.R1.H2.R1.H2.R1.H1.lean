import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x6702d80a404e004, 0x28806402a013008a004, 0x1a40d0986d01e80b8051806402a005, 0x11402a005, 0x2a805b02a8124032005, 0x11404a005, 0x9401a007003001680a404c005, 0x9401a007003501800a404c005, 0x690342612805b02d00d006701c00c0052005, 0x32812408a005, 0x35e9ac70a403841b20680338140092005, 0xdeb821808c02600b0038010007, 0x1b806402e007, 0x11c04e007, 0xa4019c0b60580280124052007, 0x2b812408e007, 0x33812408e007, 0x8c02600b002000c8058028008, 0x8c02600b00380100064028008, 0x12803c819c06a0300148098048008, 0x9401a00700300148098048008, 0x97049012807001e40ce0300148098048008, 0x9401e40ce03701800a4048008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x198e0248048014009, 0xb600b, 0x1ac8d4d853019806c02e014009400c, 0x53019806502d814009a00c, 0x13405a00d, 0x11a00d, 0xa200f, 0xb6013, 0x12a015, 0x5580bc05802b814808c016, 0x12e017, 0x4c02180b6018, 0xcc03601700a004c8250110018, 0xcc03841b00b804c8250110018, 0xcc03541700a004c8258110018, 0x492018, 0x184042019, 0x3c80e4052019, 0x3c8164092019, 0x2c00e0030816c092019, 0x920132019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x50018004101f00f0070020, 0xb003800c205e02e01600a0020, 0xa2021, 0x142021, 0x146023, 0x1a80b4052025, 0x19408a025, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x19c08e027, 0x34017a0b805682a414c0a0047022005a028, 0xd402e01600a90530290110028, 0x4b2028, 0xc405a029, 0x3c80e406e029, 0x198e0a4019c0b6055028012408a029, 0x7482e4152029, 0x960152029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0x4ba02c, 0x2080f406a02d, 0x7682f415a02d, 0xa804fc26412c092009802e, 0x2b80b602e, 0x35c0f106782bc14602e, 0x6202f, 0x2080fc06e02f, 0xa2031, 0x1b93d0b66ec1e20e907001840b6031, 0xd20684c4900e006082f4080034, 0x2e807c03a81900a8034, 0x2d00b6034, 0xda02f01700b50590290128034, 0xda03d01700b50590290128034, 0x3c81d40aa035, 0xd20684c16c036, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x16e037, 0x5e00f207603a01a00b0038, 0x172039, 0x34dda3f0e0040017c0ba05c028008003a, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x1c008003fc1700ad05182800b6040, 0xd3703000b6040, 0x4001d80da06082f01740b8056828c118040, 0x7002000c105e02e0140040, 0x328154092045, 0x18a045, 0x5580ec05e02c015c0a4046, 0x33813c092047, 0x1a9cd3683200b6048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0xd6e8358146079033816c0b0049, 0x3c81840b2049, 0x3940ea06d033819604a, 0xb604b, 0xe603b01b80d0066831011804c, 0x8003f41e80f207603701aa0d0066831013a04c, 0x3981c407883901c20cd065032015a04c, 0xd646a6c19804c, 0x96419a04d, 0xa8419a04d, 0xf007382000ee07083781b80d006783180c004e, 0xd646a6c19c04e, 0x4fe04e, 0x3591a6d06603200b6051, 0xb6053, 0xd7a6b1c1a8054, 0x1aa055, 0xd7a6b741ac056, 0x1b2059, 0xba05b, 0xbe05b, 0x9704b016007001e40c205b, 0xd605b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0x9241c2061, 0x9601c2061, 0x36cc0ea05181a80cc064, 0xce065, 0x1d2069, 0x1da06d, 0x1de06f, 0xf804001e20ee0760340160070, 0x542070, 0xa801e2071, 0x1ea075, 0x1ee077, 0xde06e4c1f807c, 0x6f041fc07e, 0x32c0d605b027812e086, 0x146087, 0x8b41a00b00500238118088, 0x114834019a0ad054828011c088, 0x12406601b00b8050026412c088, 0x8b41b40ba04f027012408a, 0x14608b, 0xd603b01780b005682a814808c, 0xe603b01b80d0066832818808c, 0x33415a08d, 0x27c12e08f, 0x33c13e08f, 0x67832c18e08f, 0x6f833c19608f, 0x77833c19608f, 0x146093, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x2f413a095, 0x6d817c0b805b82c814c096, 0x6d81ec0b805b82c814c096, 0x7581ec0de06c035c1a4096, 0x6b827c132097, 0x6b82dc132097, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x6c835c1aa099, 0x7083641aa099, 0x7083641ae099, 0x3780fc06002f416809c, 0x6b01fa0ec05802b414609d, 0x37417a09d, 0x70837419a09d, 0x6082fc16e09f, 0xf004001c20de06e03601a00a0, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x6d81ec0be05c02dc1640a6, 0x3c41620a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x7e830417a0ad, 0x7883b419a0ad, 0x7883bc19e0af, 0x4ca0b4, 0x7f830417e0b7, 0x8841fc0fc07903a81b40ba, 0x8b01fc0fc07903a81b40ba, 0x8c01fc0fc07903a81b40ba, 0x3f41ea0bd, 0x3fc1be0bf, 0x3fc1ee0bf, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x70837c1ae0cf, 0x3c41c20d1, 0xe903c81a80d3, 0x3e80fc07c03d41c80d4, 0x7083641ae0d5, 0x3fc1ee0df, 0x37ae119, 0x37ae141, 0x42a145, 0x37ae149, 0x37ae14d, 0x37ae155, 0x37ae157, 0x37ae161, 0x428175, 0x37ae179, 0x43a197, 0x438199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4581ad, 0x4521af, 0x4421b5, 0x43a1b7, 0x4401b7, 0x4421bd, 0x4461c1, 0x45a1c5, 0x4421cb, 0x4421cd, 0x45a1cd, 0x45a1cf, 0x4421d3, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521f1, 0x4581f1, 0x4421f5, 0x9704b0248, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0x6e501da0cd05681c00ce05b, 0xdc9e6f331a1e007883a81cc0e406c03340c005b, 0x53019805b0280134092005, 0x19c0a302d8140092007, 0x2c0079030816c092041, 0x2020f105181840b6058, 0x7883a014605b, 0xdca05200d005702a8140092008, 0xd703c414606702d8118052027, 0x7882a014605b, 0xf1066028c0b6029, 0x3c414606002d8164052018, 0x1e20a3033016c088029, 0x1e20a3033016c052019, 0x3c414609f04c825c0b6007]
def ts : List Step := [⟨0xcc03c41aa0b8051816c030007,43,0x980088087018c022001480bb00680504013802b0114021004800fd01a8024c0930128025401980698130025c0258096809800e0037809e0139006400f40338038006e04bc09880da012200a005580d9⟩, ⟨0xdb03c41700a302d81600ae007,39,0x2fc013805d014e009802f006e002202280420127012a034006900fd01a8024c03300d3026004b804b012d013001c006f0032007a019c01c0037025e04c406d013201be04f009c80db⟩, ⟨0x3c416e0a3033016c0b0029,79,0x1ec07480ee01e000d007400cd01ca0360076007e009401b4083006300d601900948127012a04e00488113026e04d0063008702860440081002801560474081814202800000005801e010a01b009f809e0118025c0248126025004a803300d3025a026006c80d701ac035409e813201be036c03800de027804e4019003d00ce00e001b812f0262036807f00d4012604c00970096⟩, ⟨0x1e20a3033016c0b0029,79,0x1480288053002c011c02e8144001e006c09b0073026803180438143024e025406a80d601b20194047008d011e03e806a00a00264037c06d801d004800d80930128025401980698130027a00fc01400ab021c04100880102023a040c0a101400000002c049812d01300078042806c027e01c006f0032007a019c01c0037025e04c404f00d70118025c06d012e012c012409e0139⟩, ⟨0xf105181980b6029,19,0x4f803b8145028001c006f0032007a019c01c0037025e04c406d013201be04f009c80db⟩, ⟨0xf1051816c0b2029,18,0x9f0077005e01c006f0032007a019c01c0037025e04c406d013201be04f009c80db⟩, ⟨0x1e20a3030016c052018,66,0x2e0059010a018405d00bb00be011c01a005d01820308057002a020c048009a00c8005000b009380950156024008000d401260498094012a00cc034c09680980140012409e8076028e051803800de006400f40338038006e04bc09880da026004b804b013201be04f009c80db0124026406a808c01ac035c04b80d9⟩, ⟨0xa3033816c0b004901b80a4032007,27,0x34011800e0024004005580fa01a8024c00e801e004800d80930128025401980698130025c0258033812d013000e001b8041⟩, ⟨0x52025006802c012408c0380148098010005,5,0x16000e015400c801b⟩, ⟨0x3481a130da04a02300f406a82e016c0b205201a00ce05802880e005202600c8050010005,7,0x16c05e00140012002801d8055⟩, ⟨0x1e20a3030016c06e029,89,0x5200a2014c00c00070034052c040806f02940010087010f023c047004d00f501da0214003000102920298030805f008201800938095019e034803280ab011c023404780f701f403f008000d40126028000e801e004800d8093012802540198069812d01300124076013d00ec051c0a3007001bc00c801e8067007000dc097813101b404c009700960124036404a009901aa023006b00d7012e00b80a4013201be04f009c80db⟩, ⟨0x35c0f1067828c0b602e,2,0x290051⟩, ⟨0xd603341600a3038019c0b602c,16,0x9604cc059804c012a033c068812a00cc034c098012e012c019c0968098⟩, ⟨0x1e20a3030016c052005,63,0x4ec0210008008c0538087010c023c047004d00f501da02140030065015602380968098011a023c07e00d40126028006e80a5024a0128076013d00ec051c0a3007001bc00c801e8067007000dc097813101b404c009700960124036404a009901aa023006b00d7012e00b80a4013201be04f009c80db⟩, ⟨0xbc04001c20d706a834019a0b805b82c814c0a004b01f00f206803201800b004c02280e0068004,13,0xa700c202fc02c011001fe046c07c809a000603d40768086⟩, ⟨0xf803c41b00d205181800b6029,84,0x14603c005100e7008003ac05380be0180044008d011f023604d006800d201b0036405000dd00920294092804a01d804f404a005d0298049c04a8027001a008c00e8024006c0498094012a00cc034c00900ab000403c40408072002000000a7812d0130007807d00d4012601d80a3814600e00378019003d00ce00e001b812f02620368098012e012c04c806f813c0272036c04c80d50118035806b8097⟩, ⟨0x1f40da03e01a80b805a828c128034,7,0x3a407a005a00b6035406780d2⟩, ⟨0x4420f105181800b6029,99,0x48408f01510268032000a002502a403cc0a80059007c05380918119021e043006800d201b003dc08000dd0092029409280ec00fc04f4025009f00ec024806c80940132035406b00d7012e01740a60127012a00ec00c801600aa028001701480264037c06d8065011c0234046008f004e00340118010028e03e800e8024006c0498094012a00cc034c0090000025a026000f007001bc04f009c8032007a019c01c0037025e04c406d00d4012604c00970096015600080a78146⟩, ⟨0xf105181800b6029,77,0xa8015203bc075809b017c02fc08e011102a603c40138081001a01c8011801200200008000014f00ba053004a009201320238047808c012e049c04a80d50156034006900d601ae036407d00d40126007400f0024006c0498094012a00cc034c0968098009203b009e8076028e051803800de006400f40338038006e04bc09880da026004b804b013201be04f009c80db⟩, ⟨0x1e20e105182580b6029,85,0x2e001000a002300ae029c041808601200238033807880ed00180270048006501560238046808c011e037402480a5024a0128076013d00ec04e00210001002000d403201370264037c06d80fe0252049c04a80d9010a012000d008100de006c03981540140051c00e801e004800d8093012802540198069812d013003e806a0093026004b803800de027804e4019003d00ce00e001b812f028c04c406d0096⟩, ⟨0xf1070028c0b6029,74,0x3501330166015c0700015002e00b002b0030025604b0019806501560238046808c011e01240528125009404f409c0064026e04c806f80db01fc04a409380950084006c00380010020051800d007302a8028000e807001bc04f009c8032007a04bc09880da003c009001b0126025004a803300d300ce04b404c0038006e03e806a0093026004b804b0147⟩, ⟨0x5182600c205b02c0058028008,10,0x9802d005002ac07b80d4012604c00970096⟩, ⟨0x78828c0b6029,76,0x17600a801a00310182055c0830120004e03380aa80f101da003004e0156000a02040428035000201bc02400640020006c00d0138026e01cc0aa0076028e0518076013d009204a4093809501b2024007d00fe01a8024c050013201be036c00e807001bc04f009c8032007a04bc09880da003c009001b0126025004a803300d3026004b804b0067025a026001c0037⟩, ⟨0x78828c0c205b,59,0x398070806800d6044c08481080088031401e00e00050019001d008b006004e009b807300ee02740450089025a02600948127012a02ac06780d001ae036004800d301fc03500498130025c025806e807001bc00c801e8067007000dc097813101b404c806f813c0272036c0228158⟩, ⟨0x8b436c19608003fc1c20da06802f41740b8059029814009904b824811e08a04402180c0018,13,0xdc015403a807b00c8013600a406580bd015e02d008f8105⟩, ⟨0x10007083681a00bd05d02e01600a905182801320970440180050018,27,0x32807300af02b402d0021804f015602c005c80d201ae036002680e0024800b0022810b021804200808110020e011006800cf⟩, ⟨0x25d07883b414605b,26,0x10801f010601f407100a1011201e4019003d00ce00e001b813101b403ec06a0093026004b804b00de027804e402680e0⟩, ⟨0x1e20ad05182340b6058,44,0x24000004f001b026a0080041807d01660088046009701ae03e807d80d40126028000e807001bc04f009c8032007a04bc09880da003c009001b0126025004a803300d3026004b804b0067025a026001c0037⟩, ⟨0x1e20cc051816c0b0050,41,0x12013c000000e013500fa023004b80d701f6006c050001d00e0037809e0139006400f4097813101b400780120036024c04a0095006601a6019c0968098007000dc07d00d4012604c00970096⟩, ⟨0x7801e20a304c816c0b0050,46,0x9d0087010a0320063813402bc036406d80fa01a8024c050001d00e0037809e0139006400f4097813101b400780120036024c04a0095006601a604c0097009600ce04b404c0038006e02640ac80d50118035806b8097⟩, ⟨0x35a0f1051816c0b0018,59,0x14002a00a4010400e403a007100e400ec0af804e00d2017402c80e4018a031006180620088042008f810c021a049c04a80cf01a0024007c00d4012601980698130025c0258096809801ba01c006f013c027200c801e8067007000dc097813101b400a0055804d024800b00228158⟩, ⟨0x22d08003c41c80e106d033c19a0c805e82e81600ad050024811808a044018009c04c,14,0x658080015e02dc05b00b8016a01f005601180228045c08f80f2⟩, ⟨0x1e20a302d81600a2018,62,0x3a80e401c6030c05180440244042c0b080a4010201d0041807100e4024c05800b901a002400698130025c025803800de027200c801e8067007000dc097813101b4024806c809401b603c804c815901aa023006b00d7012e00a005580b102c003440ae015d01c00490016004502b0033c06e813c⟩, ⟨0x6f01c20dd066830017a0b4,3,0x32406600ef⟩, ⟨0xf1051816c0b0018,83,0x28c05280b800f001fc059007a02c603140618044015a04840850116022a044808f011c00da057c0af001a02c402c40b0015d00f2033c06800d1012003e806a00930140037400e807001bc04f009c8032007a04bc09880da003c009001b0126025004a803300d3026004b804b0067025a026001c00370124036404a00db01e402640ac80d50118035806b8097005002ac070015c024800b00228158⟩]
def os : List (Nat × Nat) := [(322,0xcc03c41aa0b8051816c030007), (323,0xdb03c41700a302d81600ae007), (324,0x3c416e0a3033016c0b0029), (325,0x1e20a3033016c0b0029), (326,0xf105181980b6029), (327,0xf1051816c0b2029), (328,0x1e20a3030016c052018), (329,0xa3033816c0b004901b80a4032007), (330,0x52025006802c012408c0380148098010005), (331,0x3481a130da04a02300f406a82e016c0b205201a00ce05802880e005202600c8050010005), (332,0x1e20a3030016c06e029), (333,0x35c0f1067828c0b602e), (334,0xd603341600a3038019c0b602c), (335,0x1e20a3030016c052005), (336,0xbc04001c20d706a834019a0b805b82c814c0a004b01f00f206803201800b004c02280e0068004), (337,0xf803c41b00d205181800b6029), (338,0x1f40da03e01a80b805a828c128034), (339,0x4420f105181800b6029), (340,0xf105181800b6029), (341,0x1e20e105182580b6029), (342,0xf1070028c0b6029), (343,0x5182600c205b02c0058028008), (344,0x78828c0b6029), (345,0x78828c0c205b), (346,0x8b436c19608003fc1c20da06802f41740b8059029814009904b824811e08a04402180c0018), (347,0x10007083681a00bd05d02e01600a905182801320970440180050018), (348,0x25d07883b414605b), (349,0x1e20ad05182340b6058), (350,0x1e20cc051816c0b0050), (351,0x7801e20a304c816c0b0050), (352,0x35a0f1051816c0b0018), (353,0x22d08003c41c80e106d033c19a0c805e82e81600ad050024811808a044018009c04c), (354,0x1e20a302d81600a2018), (355,0x6f01c20dd066830017a0b4), (356,0xf1051816c0b0018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 322 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x30417b0b7456c2af14d4a3a4fa266127c93849a24b924c92246a234911887042a20890348183e21df8e5470e3361900b4458e2b515a09e846a230115889c44620a10408144081e90f306ec3741ae0d606502f612f08e83e41d20e7071030013a09401c00b402e009 else (if page<2 then 0x581abfd5c0acf564aaf5516a8253329954bca5c52da9654b0a4e515a881438a074d6a67d31c98d48823ed1ee8d4469a33514c89944aa24d10c86941f20f5058829413a01900a7c33e11ee0f367963c59d28e787363959c04e006ce3581a60d2867332618f4c4e621 else 0x7dd3ee5f42f9a7cb3e55ed4f5d7ae3d65e9cf4b796bc5de28f0577ebacdd58ea574138e1c28e0d6fa37b9baadc06cf35edae6d50686b38d9bacdc656b2a590ac6162fb1698b2c53629311d888c4362030fd878c336133069832bee5e52ef9760ba15bb2d15684b11)) else (if page<4 then 0xa0dcff67c93dd9e4cef275d3a99aacbde5772ba9594aae54129894aca525272918f547a23c11c48e1c70233517c8afc52a28913b897449a2130de85842ba1570a9854429a14b0a4851428213d09d84e41de0cb04f826c11607502f816c0b202100f8073f49f9cfca else (if page<5 then 0xbe1def2f757b8bd95e9af2f756ba55d26e776ffb7f5be6aa3550aa7d53aa97546aa15506a8153fa9f54f2a3350fa7c53d69e94dea6ed3729b74daa6cd30696d4b3a56d2aa949495a46d2028eb474a37d1968c145da2a514e8a5451a28510e885441a2050fa87142b else 0x2f9d7cd))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 50, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 306) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg306 : ∀ k : Fin 3, 5841 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 5899 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (306+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 309) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg309 : ∀ k : Fin 4, 5945 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5983 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (309+k.val)-5945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 313) : 5945 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5945) := by
  have h := origin10Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5945 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5945+(i-5945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg313 : ∀ k : Fin 2, 6021 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 6059 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (313+k.val)-6021) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 315) : 6021 ≤ seedRef (i) ∧ seedRef (i) < 6059 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-6021) := by
  have h := origin12Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6021 ≤ i) (hi : i < 6059) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-6021) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6021+(i-6021)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-6021) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg315 : ∀ k : Fin 7, 6059 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 6095 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (315+k.val)-6059) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 322) : 6059 ≤ seedRef (i) ∧ seedRef (i) < 6095 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-6059) := by
  have h := origin13Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6059 ≤ i) (hi : i < 6095) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (i-6059) := by
  simpa only [show 6059+(i-6059)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt13 (i-6059) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6095, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs309 : i < 309
  · by_cases hs306 : i < 306
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs313 : i < 313
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs315 : i < 315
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
theorem osLen : os.length = 35 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 35, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<35) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<35) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State14]
  by_cases h : i<6095
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6095 < 35 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6095) hj
    change Sat f (wantedMask (i-6095))
    rw [q]
    exact outGood f good _ hj
