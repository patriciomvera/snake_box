import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010005, 0xdeb892008803500a0030010005, 0x1bd703281600920290120050010005, 0x6f5c0d0050024811007202d0148064010005, 0x13401a005, 0x6f5c10207d0100074028005, 0x37ae04401680a4028005, 0xe806402a005, 0xd63e8f83680f9051806402a005, 0x3280a404a005, 0x4a00d003801680a404c005, 0x49012806001a00c003801800a404c005, 0x68482580ac03600f0052005, 0x32812408a005, 0x290068026812408c005, 0x5200d0065028012408c005, 0x2900710328160092005, 0x6f5c0a002f0100030010007, 0xdeb821808c02600b0038010007, 0x1b0b07303900a002f0148080018007, 0xfe024806401e007, 0xbc01e007, 0x11c01e007, 0xf806402e007, 0x1780a404e007, 0x11c04e007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x6f5c0a00300100038018008, 0x8c02600b002000c8058028008, 0x9401a00700300148098048008, 0x5200d00500248118088008, 0x5200e206802c0124088008, 0x5200d0058028012408c008, 0x35e9a9b0a403f41c20dd0340160092008, 0x6f5c10207d010007402800c, 0x4b015806c01e00b404800c, 0x97025806c01e00b404800c, 0x1e00d, 0x13403a00d, 0x13405a00d, 0x5681b405a00d, 0xa200d, 0x11a00d, 0xd0904b815c06e01f00c004c00e, 0xa200f, 0x11e00f, 0x1a8074032015, 0x2a8074032015, 0x1c80d4032015, 0x12a015, 0x37ae05c01a80b403a019, 0xaa01f40e805802a811003a019, 0x3e414605702480e4040019, 0x1c80d4052019, 0x3c80e4052019, 0x3c8164072019, 0x2c8154092019, 0x2c815c092019, 0x3c8164092019, 0xd7a6a6c2900d606701a0092019, 0x1af4d4d85201fe0e106f81a0092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x6c826412a019, 0x9602b00fa06501800b404801d, 0x13a01d, 0x6f5c10207d0340194088024, 0x5480a404e025, 0x3280b4052025, 0x964072025, 0x19408a025, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x5781bc05e027, 0x19c08e027, 0x6a01700b0054828c110028, 0x6a01700a90530290110028, 0x33cc1a805c028c11a028, 0x33cc1a805c028c132028, 0x12e06a01700b00548298148028, 0x4b2028, 0x6f5c0fa079032811005a029, 0xb803c00e206e032814005a029, 0x7482a4112029, 0x960152029, 0x6b01780ad055029011802c, 0x684815802c, 0x4ba02c, 0x97006202d, 0x5c01e007f038819409202d, 0x6d9c2e00f004001a009a02d, 0x3881b40ca02d, 0x34241ae077028c11c02e, 0x684835c0be055029811c02e, 0x34241ae077033c14602e, 0x684815c02e, 0x5c01e007103601a009e02f, 0x3881bc0ce02f, 0xb803c00fa071034019c09e030, 0xa2031, 0xa800e2031, 0x68f83680bc05c028c128034, 0x68f82000fd07c83d01d80dc05c02b4146034, 0xd1f08841f80f805e02e0146034, 0x4ca034, 0x5e82d412a035, 0x5e00fa079033815c092038, 0x2f007903981a00b0038, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x2f008003c81cc0d0038, 0x2040fa03d, 0x2040fe03f, 0x1f20e906002a4090040, 0x1a9c0640300090040, 0xfc06002180fe040, 0xfc06002a40fe040, 0x29006802c012408c044, 0x53019806c02e0134094044, 0x328134092045, 0x328154092045, 0x36ce0f003f81940a0045, 0x1d40ca045, 0x18a045, 0x33813c092047, 0x1bc0ce047, 0x1dc0ce047, 0x18e047, 0xdeb83c019c071033813c09a049, 0x14409e049, 0x1c40a2049, 0x3c81840b2049, 0x6d9c1fa0ed06681fc0ce049, 0x19604b, 0xa804c825812402b809c04c, 0x4001c20dc06c03341940c405002300c004c, 0x4001d80e106e036019a0c405002300c004c, 0x8003b01c20dc06c034019c0cd05002300c004c, 0x3920e106c035c1aa0d006683100c004c, 0xe603b01b80d0066831011804c, 0x11687301d80dc066831011804c, 0x3981c407603901a00cd065032011804c, 0x11083b01b80d0067033411804c, 0x2000fd07a03b01aa0d0066831013a04c, 0xd646a6c3980ec06e032818804c, 0x2a013209604900f1077833c19604c, 0xd646a6c19804c, 0x3881b40ca04d, 0xa804b017003881b80d004d, 0x96419a04d, 0x35e9a9b070837c0ac04e, 0x10e83781a00cf066031811c04e, 0xe703b81bc0d0067831811c04e, 0x1ce07f83c41c20d0067831811c04e, 0xd646a6c39c0ee06f032818c04e, 0xd646a6c19c04e, 0xdb389602e00f003c81c80d004f, 0x96419e04f, 0x5c01e007103701b00d0050, 0x5c01e007f03881b00d0050, 0x6d9c1e007d03881b80d0050, 0xd7a6b1c1a8054, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x600218100058, 0x1b2059, 0x2040fa05d, 0x22d08003841b80d80680248114060, 0x8b42000f807083701a80d00640280130060, 0x4b824805e82b413a060, 0x4001fa0f407603841b80d806802f0140060, 0x33cc1e008003841b00d706a8340140060, 0xf004001c20de06a8340140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1b67d8588b42000d806a8340146060, 0xd858380146060, 0x26412e0920180060, 0x1b0b05182040e2061, 0x36160e607202040f2061, 0xd85828c0cc064, 0x36160f907482a40cc064, 0xe6065, 0xe6067, 0x1d2069, 0x2040fa06d, 0x1da06d, 0x2040fe06f, 0x1de06f, 0x6c2c1d20e607202a40f0070, 0x7c02000f1077033415a070, 0x7c02000f107703b01a0070, 0x6d9c1e0070, 0x542070, 0x36160e607202040f2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x2040fa075, 0x2040fe077, 0x6c2c1d20b8054828c132078, 0x1b0b07883a4152078, 0x1b0b07c03981c8078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0xd8583f414607e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x6082e0152086, 0xd4d02e0152086, 0xd8502e0152086, 0x146087, 0x8c41a00b00500238118088, 0x114838419a0ad054828011c088, 0x7201b00d00648318188088, 0x11e089, 0x2a4132089, 0x324152089, 0x14608b, 0x8a01b80bc050027412808c, 0x11e08d, 0x33413a08d, 0x33415a08d, 0x97417a08d, 0x33c13e08f, 0x77833c19608f, 0x146093, 0x7501e80dc06c0354188094, 0x7a83641aa095, 0x22107a03701b00d506202d0138098, 0x492098, 0x7083641aa099, 0x7083641ae099, 0x110828c13c09c, 0x679813c09c, 0x3780fc06002f415809c, 0x6b01fa0ec05802b414609d, 0x3580fd07882b414609d, 0x7e82f415a09d, 0x70837419a09d, 0x70837c19e09f, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1ca0a3, 0x1ce0a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x6d9b6160a3, 0xd603f419a0b505802b41540a4, 0x3a41620a9, 0x7883a41920a9, 0x3d80fc07803b41c80ac, 0x4ba0ac, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7883bc19e0af, 0x4ca0b4, 0x7c83d41aa0b5, 0x7e02000f907b03d01b00b8, 0x8a02000fd07a03b01b80bc, 0x9741da0bd, 0x3fc1de0bf, 0x1c407203501900c5, 0x6a83341920c5, 0x6b833c1920c7, 0x72819c0cb, 0x3841a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x3841a20cf, 0x70837c1ae0cf, 0x7f83c41de0cf, 0x7e83e41ea0d5, 0x70837c1b20d7, 0x7c83841b20d7, 0x7f83e41ee0d7, 0xdeb6c2c1cc0e4, 0x5420f0, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae149, 0x37ae14d, 0x37ae155, 0x37ae171, 0x37ae179, 0x4401a9, 0x4521a9, 0x4581a9, 0x4521ad, 0x4581ad, 0x4581af, 0x4581b5, 0x4421bd, 0x4421c5, 0x4521c5, 0x4421cb, 0x4421cd, 0x4521cd, 0x4521cf, 0x4421d5, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4581ed, 0x4401f1, 0x4521f1, 0x4581f1, 0x4581f9, 0x9704b0248, 0xa804b8258, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0xc004, 0x663413801c, 0x21803c01c, 0xc004, 0x26010c018, 0x663413c09c, 0x92009, 0x32811c02e004, 0x218082021, 0x218042019, 0xb403c00d, 0xd4e68fc180040, 0x66341c20a1, 0x26010c009, 0x5200de068027813409200f, 0xc005a0218080034, 0xc80600218090040, 0x6f5c0a0030016807c032017, 0x23009804301e40b0035, 0x6f5c13008602c0140070030, 0x1bd703281600a004901c00c0052020, 0x12e04601300860300160080019, 0x5200d00670268124052027, 0x96014602c, 0x1700a605201e00cc03881a00ca0500278134092008, 0x1b0b0a403981c806802c0134092008, 0x3a41700a904c82180e2068, 0x6c2c1d20c00548218082020, 0xf905c02a4146080, 0x3617a9b0708344146079, 0xe805c02a4146080, 0x2e01520a30400180080018, 0xd8583c01520a304001a009e029, 0x6c2c1e00a304001a009a029]
def ts : List Step := [⟨0x6a01700a905182000c0040,36,0x11a0374088009502d6044404f016a009e038008180a4014c056801f8040007805a407c00f9029203fc0a380a8014e035c05e816802ce02d406781660200036006c80da⟩, ⟨0x36160e906002a410c041,2,0xb28152⟩, ⟨0x3617a9b0f003c01b00d506802a414608003401800ac029,11,0x4500580095013205ac0b5014901fe055805a80fe⟩, ⟨0xb8054828c100060,45,0x1140160025404c805d013e0584029816e020604f0052015a00e204b001f8040007800e40b6016902ce055805a80fe029203fc0a380d8025004a408f00fc01f602a005380cf02cc040005e816d02d0035c06c80da⟩, ⟨0x5c02a4146080,18,0x62810302c805680a70086008205bc0b680bd02d0033c0b300a701ae040006c80da⟩, ⟨0x36160e9054828c102061,5,0xc2016e02e007d80fc⟩, ⟨0x6d9c44210007c83841b00d506683101800a004c02180fe0670300130092040,17,0xb600d60398036008e015a03a80760092010e046803b00ed0226045009c0135⟩, ⟨0xd8588842000f907803601aa0cf06683101800a304c01c40d00670300130092040,20,0xc2019006080a301a205c806d014602aa05200a480ff02ac03f8042812f0168044c05a8100⟩, ⟨0x6c2f4241ae078033c14608103881a00ca04901c00b4052008,19,0x52800c000d00c2007c02280c101a2011c02a805c024404a008f00fc01f6019c08f8085⟩, ⟨0x1b0b11084001f20f006c035419e0cd060028c130071034019c0c004c0248100070029,18,0xa5000b00380134010007e02e60488092811e01f803ec076815701b4019c08f8085⟩, ⟨0x1a1212408a44421ac070833c19a0a905182200c002c,12,0x1e002b0073805801b8039402c805a01f003e80ab00fe⟩, ⟨0x8b01d20cf05c02a4146078032816405a029,44,0x216042808e815901a800dc064805c02e802ec07e81000250047806b0170017a05180aa81480292033406101570150029001d00a6007601d006700fb01f805b406b814e0198036407f814701b003680978142⟩, ⟨0xe906783341700a905181e00b2029,57,0x14a0038000c010007e02ea05cc05d017702ec049408f00bd019a03b40ab80850184015804c0057025c02d0080013a027602b808980a802ac03f805a8171014c00ec0a2814602aa05200a480d602e0029001d014e019801d006700fb01f805b406c80d7028e036006d00ff⟩, ⟨0x6c2c44210007c83c01b00d5066830014609803881a00ce0600278130092040,20,0xfc05c801000d200fe019408001250250047807e00fb02ac02d407f015701b4019c08f8085⟩, ⟨0xd85ea6c3d81cc08003c01b80d806683281460650300140098045,14,0x8200e501a6024c045007c00fc03ec0a480ff0200055805a80fe⟩, ⟨0x7483341700a905181e00b2029,69,0x10701180164064002c000c011400000080012053400d002002f402ec05c8179022402780bc0135026804e809f0130015c02d008a0113013003f40800125023c035805e8145028c05540a4014902ac02d40b8817001fc03340ab8085018402a0052003a014c00ec03a00ce01f603f00b680d7029c033006c80ff028e036006d0057⟩, ⟨0x3617a9b07803601980a304081c40d00650300158092008,33,0x9d011004dc03c813b015202c808b80d10182020804c809e014402840100162012c01e809281260250047807e00fb01ac055805a80fe010a02540a480ff⟩, ⟨0x6f5c43a0de068033c198067028013809a04902380c0040008,7,0x74002002f029a026800e0082⟩, ⟨0xdeb826010c04d023009801a007,7,0x5c0a600120050009c0ab814e⟩, ⟨0x6c2f42425908003601ae0d50678330146098034019c0c00500268124060029,34,0x87006100c000500178013003a05f80a6800e02fa04e409780ae0168046008b80a001f203e8080014502ac02d407f015702a6053806d0160024a047807e00fb⟩, ⟨0x3a41700a905181e00b2029,41,0x83013c05fc05d017c012a05ec02b811e01ac02f40a30155029005240b8817002ae019c08f80cd010a030805400a40074029801d8074019c03ec07e016d01ae053806600d901fe051c06c00da⟩, ⟨0x6c2f5360f907803a41b00ce06602a41460810388158092008,12,0x174020c0be0095023c03f007d80bd02e202780a480ff⟩, ⟨0x6f5c54025803881a009e04d02480b4040008,8,0x3a05600148097024a04a00338085⟩, ⟨0x3a419c0b8054828c0f0059,61,0x5f0182018c05080bf0118060806f004e025e04b005a00e50228044c0c0809e020004a008f00d6017a04080a30155029005240ab00b502e205c007f0157023e033404280c202a602a001d80a40074053803a00ce01f603f00b680d7028e036007f8161020a050c029818001da033006c80da⟩, ⟨0xd8588842000f907803601aa0cf066830014609803881a00c004f026012408002d,22,0x3080c100c6028402f00b902f204a008f00fc01f605180aa8148029203fc042812f0168045c05a8100⟩, ⟨0x7482e01520a303c01bc0b204c,83,0x130009008902b604240aa010a002a0044085814d023a003c05c812001040190069809b00c2030006080fd024a0478076815700ce047c0428153023004bc0a1013702760378027012c016804000810184012a04e8057011702ac03f805a80a6007605140a30155029005240c1816100a60600052003a029c051c06c00ff015001d006100cd0198033807d80fc02e205b405e80d602e0035c06c80da⟩, ⟨0x3a41700a905181e00b204c,77,0x1029a00c0034801400fc052c08d001d011c03cc03b00d5005402fc06900a10146061408a00950250047805e810202ae019c08f80cd010a03080a98161020a050c02980ed025c014009600b40200060009a813a015c045c0c180a802ac03f805a8171014c00ec0a2814602aa05200a480d602e0029001d014e019801d006700fb01f805b406c80d7028e036006d00ff⟩, ⟨0x1d20b8054828c0f0059,68,0x1c053404100150136018400e80c1030400a404b818601bc04dc027013b025e04b005700b40230045c0c1816100a6060005300a4007600e80540100028e03600928128023c035805e8102028a05180aa8148029203fc0ab00b502e205c007f015700ce047c0668085018401d006700fb01f805b406b8153029c033006c80da⟩, ⟨0x1d20b8054828c0f0065,61,0x68021a00c801981300116007805a011402a20290008007b020003580aa814802ac03f8011007e0042044c072809502c602f40ab8125029204140af81210238029801b015d030e021403380c2023e033408f007402da035c0a9814e019803fc0a380d8019c03ec07e00b502e205c006c80da⟩, ⟨0xe905c02a4146078,57,0x8b022a02fc06400a10146020005e00ba0310047007280a6012a01f801b01050044058c010815d02be061c0a9808500ce047c0a7015700e8030806680cc019c03f40a480ff0200051c06c0121024a04a008f00fc01f6035805e816d01ae055805a817102e0036406d00fe⟩, ⟨0x23010007883b01d20e106e03601a00cd054828c11807903801800b004c,28,0xd602500ae00ed00a6037c02b00db01d0024004600c401f6036808100c6020604f40a080aa01c203a40990135027402c40ab00fe⟩, ⟨0x3a41b80d805c02a414608c02c013008e019,60,0x92015000f80b9003202040a6806f001800e0065007200a4016c0688059020a01dc0830116017e062809600aa01c203a407c00f9024404840918129023c035805e8102028c05540b380b502e2054003a8103018a031c0c4817001f803ec080014802da036406b809501b003680a480ff⟩, ⟨0x1b0bd4d83841ba0cd06002a414608103c81a00b00490238100040019,24,0x172007003d814d006a0294002803101a202900a58077022803d801180fe01fe051c0928127023c03f007d8150⟩, ⟨0x1b0b05181a00b0050024811c07003001680a404000c,12,0x1405340268016017200740af0122023c03f007d8150⟩, ⟨0x1d20d805c02a4146058026011c040019,77,0x7000402e40a6804b003001180168062021001cc060009b01a803dc04e009e010800b80c680c900dc016c01c014b00b20414028013701e0039007280e3005804b009d813a031602a8058818c0104038407480fd024804a408f00d6017a05140a3015502ac03f80b380b502e2054003a8103018a031c0c4817001f803ec080014802da036406b809501b003680a480ff⟩, ⟨0xd8582b014607903401940b004501c00c005a01d,10,0x690070008601f402481230252047807e00fb⟩, ⟨0x22107482e01580a905182700fc019,25,0x6a006803c805480d301a2047807e00fb02e003400c48059028c05540b680d901ae03680a4014901fe052c07f0131⟩, ⟨0x1d20d806682e01520a3046816008c019,62,0x3101080096031002501160196030003b01900172063c0a0013b027400e0059005301ee05100a580f100b2041407200e501ac05140a3015502ac03f80b380b502e2031803c0066013c02100110150017a049408f007502060314063818902e003f007d8100029005b406c80d7029203fc06c00da⟩, ⟨0x11808003f41e20e907083601a00cd054828c11807903801800b004c,3,0x62808b0115⟩, ⟨0x4420fc07482e01580a9051816008c019,48,0x298005c022001203200534023000c004a02f803900c800dc00e0029814400b2041407e8123025205180aa80c6005c00ac011015000ea040c06280c7031205c00800148029203fc05e8125023c03f007d807702da036406b80da⟩, ⟨0xe906c02e01520a302c0130040019,45,0xc30326050009d813a0164046401f01200324064404f00840044063807e8121024a047806b00bd02ac03f80b380b502e2054003a8103018a031c0c4817001f803ec080014802da036406b809501b003680a480ff⟩, ⟨0xdebeb1c1e20ee07083781a00cd06202b414608c04081f40e0060026008003200c,17,0x240062052c05200f6015e023c09e0135028204fc061810601fe03580ab00fe⟩, ⟨0x3f01d20b8054828c1180580260118040019,63,0x1b405c80a6008e012002880ef025400980a2015f0326016408281950232027803f0084005601e001101470242048c0948145028c05540b380c602a002540ca003e024003f405a817101b001d408180c5018e062408001480292049408f00fc01f603fc05e8072017c034403b816d01ae036406d0170⟩, ⟨0xd403a41b20b805602a414606c02c011c078019,36,0x360534053000c01de01480af810501f003e40a380d80242048c08f0102028c055405a817100ea040c06280c7031205c007e00fb020005200a480ff02da036406b80da⟩, ⟨0x1f80e905c02a414608c02c0130040019,47,0x46404880c3020c065c0a0012b027604e8059818c032c02f803900d1007c01dc09000fd024a047806b00bd02ac03f80b380b502e201d408180c5018e06240b800fc01f604000a4016d01b2035c04a80d801b4052407f8194⟩, ⟨0x45211807e83b01c20d906803341900c005802b414608c03c8160098040,14,0x77015c021e05640470101026c04cc09680fb01b403e007d0115⟩, ⟨0x353614808c04001fa0f107083641a00c806002c015a0a304601e40d006002c0130080019,25,0xab01d60108097010c01c403d007a814f01ee00f408d80b3027606640ab00fe01a001d40a40115022c02540a480ff⟩]
def os : List (Nat × Nat) := [(364,0x6a01700a905182000c0040), (365,0x36160e906002a410c041), (366,0x3617a9b0f003c01b00d506802a414608003401800ac029), (367,0xb8054828c100060), (368,0x5c02a4146080), (369,0x36160e9054828c102061), (370,0x6d9c44210007c83841b00d506683101800a004c02180fe0670300130092040), (371,0xd8588842000f907803601aa0cf06683101800a304c01c40d00670300130092040), (372,0x6c2f4241ae078033c14608103881a00ca04901c00b4052008), (373,0x1b0b11084001f20f006c035419e0cd060028c130071034019c0c004c0248100070029), (374,0x1a1212408a44421ac070833c19a0a905182200c002c), (375,0x8b01d20cf05c02a4146078032816405a029), (376,0xe906783341700a905181e00b2029), (377,0x6c2c44210007c83c01b00d5066830014609803881a00ce0600278130092040), (378,0xd85ea6c3d81cc08003c01b80d806683281460650300140098045), (379,0x7483341700a905181e00b2029), (380,0x3617a9b07803601980a304081c40d00650300158092008), (381,0x6f5c43a0de068033c198067028013809a04902380c0040008), (382,0xdeb826010c04d023009801a007), (383,0x6c2f42425908003601ae0d50678330146098034019c0c00500268124060029), (384,0x3a41700a905181e00b2029), (385,0x6c2f5360f907803a41b00ce06602a41460810388158092008), (386,0x6f5c54025803881a009e04d02480b4040008), (387,0x3a419c0b8054828c0f0059), (388,0xd8588842000f907803601aa0cf066830014609803881a00c004f026012408002d), (389,0x7482e01520a303c01bc0b204c), (390,0x3a41700a905181e00b204c), (391,0x1d20b8054828c0f0059), (392,0x1d20b8054828c0f0065), (393,0xe905c02a4146078), (394,0x23010007883b01d20e106e03601a00cd054828c11807903801800b004c), (395,0x3a41b80d805c02a414608c02c013008e019), (396,0x1b0bd4d83841ba0cd06002a414608103c81a00b00490238100040019), (397,0x1b0b05181a00b0050024811c07003001680a404000c), (398,0x1d20d805c02a4146058026011c040019), (399,0xd8582b014607903401940b004501c00c005a01d), (400,0x22107482e01580a905182700fc019), (401,0x1d20d806682e01520a3046816008c019), (402,0x11808003f41e20e907083601a00cd054828c11807903801800b004c), (403,0x4420fc07482e01580a9051816008c019), (404,0xe906c02e01520a302c0130040019), (405,0xdebeb1c1e20ee07083781a00cd06202b414608c04081f40e0060026008003200c), (406,0x3f01d20b8054828c1180580260118040019), (407,0xd403a41b20b805602a414606c02c011c078019), (408,0x1f80e905c02a414608c02c0130040019), (409,0x45211807e83b01c20d906803341900c005802b414608c03c8160098040), (410,0x353614808c04001fa0f107083641a00c806002c015a0a304601e40d006002c0130080019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 364 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1260490123c48a121c48611ac43410a040b0fcc3ef0c482ed0ba42e80aac2a8098424e0934242090023308b421208441f806d81930640186056811f03e00dc036c0da03500cd03000bc02ec0b602d00b302b807a01d007301bc068018005e015c045010803e00ec0380098021006c01a else (if page<2 then 0x2cfcb392cdcb2d2c84b1c2c38b0a298ca6228f4a3c28d8a1f2620981260097f25cc932244090323fc8d12278897223487921d48642178848210c8021fb07df1edc7ac1ea078d1d9075a1b1c6c51ab86a21a646971a28689198c65e191c64518b862b185c614183850513704b4128049a else 0x3c40f0e3bb8ece3a9ce823a04e4238dce0e3808e0037f4dfb37e4df737d8df437b0dd63734dc83604d773578d493510d333348cd0333ccc132c4c9d326cc913240c8e3188c583110c3d309cc243084c0c3028bfe2ff4bfc2f44bcd2f30bcb2ef0bb52e6cb832dd8b712db4b532d48b51)) else (if page<4 then 0x4df537a4de53764dd53654d853604c8d3054bf92fb4be92ed4ba52e64b892e04a9d29b495d225483120247e11ca471d1b946bd1a0466118045ed174458d13b44c50f04195064418d03540b502c40a501d4069018405500b4008ffe3fc0fed3f70fd93eecfb63ed0fa53d78f203c64f17 else (if page<5 then 0x5ecd7aa5e7d79e5e7579b5e6977f5dd576f5db57675d5d7555d117395cb57275c9971b5c697185bd16e05a9d6955a21648590563458855fe57e55bb564158b562958855a5564558555e5561555554954754514f953dd4d053154bf52a9475519944850d1433508942150353e54e0937e else 0x6a01a7f69f9a7d69f1a70678d9a0666598f6551952651d917645990263ed8e0636d8c8627d890622987861d986a619d8666195861615584f60d982a5fbd7ed5fb17e85f997d55f3d7c75ed97b5))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 10, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 330) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg330 : ∀ k : Fin 27, 6176 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 6576 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (330+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 357) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg357 : ∀ k : Fin 1, 6576 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6658 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (357+k.val)-6576) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 358) : 6576 ≤ seedRef (i) ∧ seedRef (i) < 6658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6576) := by
  have h := origin3Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6576 ≤ i) (hi : i < 6658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6576) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6576+(i-6576)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6576) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg358 : ∀ k : Fin 6, 6733 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 6785 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (358+k.val)-6733) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 364) : 6733 ≤ seedRef (i) ∧ seedRef (i) < 6785 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6733) := by
  have h := origin5Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6733 ≤ i) (hi : i < 6785) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6733) := by
  simpa only [show 6733+(i-6733)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6733) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6785, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs357 : i < 357
  · by_cases hs330 : i < 330
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs358 : i < 358
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<6785
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6785 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6785) hj
    change Sat f (wantedMask (i-6785))
    rw [q]
    exact outGood f good _ hj
