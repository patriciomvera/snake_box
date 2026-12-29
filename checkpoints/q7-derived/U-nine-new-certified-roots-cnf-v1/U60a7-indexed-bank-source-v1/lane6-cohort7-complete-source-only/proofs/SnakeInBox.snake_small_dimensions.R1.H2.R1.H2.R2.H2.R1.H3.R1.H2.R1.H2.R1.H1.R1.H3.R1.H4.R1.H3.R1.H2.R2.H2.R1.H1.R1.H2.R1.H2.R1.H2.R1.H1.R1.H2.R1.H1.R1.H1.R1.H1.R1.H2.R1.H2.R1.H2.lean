import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x198e009002800c004, 0x10e004, 0xcc60248114004, 0xe005, 0x82408802400a0030010005, 0x29012805401a00920390148098010005, 0xd406402c01540a00490120050018005, 0x6f5c0aa0490120064018005, 0xb401a005, 0x37ae04401680a4028005, 0x2a80d402a005, 0xd4d69002680b401d80a4032005, 0x4a015006701c00a4048005, 0x1680a404a005, 0x4a015006701c00b4052005, 0x3981c806c01d80b4052005, 0x25806c01d80b4052005, 0x4a015006701c00d4052005, 0x66e84b81b709a030417c0b8056825811004001d80e0052005, 0x37afa9a12c04001f20f607403601700b704380ec052005, 0x342812c05600ec052005, 0x5200ce04f0268124052005, 0x4b017009403c01000710338140052005, 0xa802500a803380ec070005, 0x26812408a005, 0x2a813408a005, 0x290068026812408c005, 0x1b0a0688130090005, 0x29006702c0134092005, 0xd6305201a20680338160092005, 0xd6305201c20d1034019c092005, 0xd850330098005, 0xd8505201f20d904c819c0c2005, 0x34018c0b0053028012c08e046022010e006, 0x25c06e01d80bc04c007, 0x3380a404e007, 0x1a9acdd82b8052007, 0x9402a00d006701b80a4032008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x9402a00d003801800a404c008, 0x9402a00ce04101a80b4052008, 0xcdd85200d00580278124076008, 0x5200d00500248118088008, 0x5200d0055028012408c008, 0x5200e206802a812408c008, 0x5200d006102c012408c008, 0x290110048014009, 0x7600b, 0xa703380dc050027812808c00e, 0x4200f, 0x76013, 0x4c80e4032015, 0x12a015, 0x331a10007f83841b00d006002f41700a004c824811408803000ec05a018, 0x1b0a11682e01400880438164092018, 0x1e40f107503a01c20d805c028013209604401c00c0018, 0x4440e806c03401920b8050026410e018, 0x10007c83a01ca0d505c026410e018, 0xd4d06601b00b805b828010e018, 0x3601a00b805802801320940470230110018, 0xcc02e014009904b0250110018, 0xcc03541700a004c8258110018, 0x492018, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x28009902080ec052019, 0x4c8164072019, 0x920132019, 0x19ba050826403c01c, 0x7601d, 0x7601f, 0x6a682800c004000f8078020, 0x184082021, 0xcf466ec144022, 0x76023, 0x4b00e204d01e00b4054024, 0x14a025, 0x3380bc052027, 0x4b80c002080e4052027, 0x3480e4052027, 0xcdd05200d00670268124052027, 0xd0a679c35c0eb043819c052027, 0x19c08e027, 0x1bc0ce027, 0x14e027, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x685025c08f043819c076029, 0x29006702a813c092029, 0x34819c092029, 0x36cc0a303501a4092029, 0x3881a40ce029, 0x7602b, 0x1ac07582d41600ad052010007602c, 0x4ba02c, 0x97015a02d, 0x4001820be05c02bc1580a6050023808002e, 0xa804c8258124013809802e, 0xa804c8258124033809802e, 0x2000f107703b016e0af05502240e002e, 0x35c0be057828c13e02e, 0x6a6815c02e, 0xa804c825812403c41a202e, 0xd4d03f41f20c105c028c080034, 0x11082f01700b605a8290128034, 0x6a683680f906a828c132034, 0x1a9a0da03d01820b805902b4148034, 0xd20684c168034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x16e037, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x198d0e004001820b8056828008003b, 0x2800c0040018408203b, 0x64021809003b, 0x337614006002000c203b, 0x2e40ce03b, 0xdeb03900ce03b, 0xd603b, 0xdb283c00e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0x6d9010c03b, 0x51827813803b, 0xcc6827813803b, 0xcf4030414203b, 0x6e4f53598d12c07001f20c105c02b414603b, 0xcdd84001fa0c105c02b414603b, 0x1b9308083e418203b, 0x1bd608083e418203b, 0x7c836419203b, 0x8083e419203b, 0x1b9308083e41c203b, 0x6e4c1d603b, 0x8083e41e203b, 0xcc683f81f803b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x361603b, 0x36ce03b, 0x6f5b72603b, 0xe004001f20c105a82b4140040, 0xd4d07002000fd05c02b4140040, 0x7002000c105e02e0140040, 0x1fe0f906082dc146040, 0x13207002000c105f02e016a040, 0x6a68180040, 0x5c01e007103701a00c2041, 0x960182041, 0x3e41e6041, 0x29006802c012408c044, 0x6681b409a045, 0x18a045, 0x53819c06e02f013c094046, 0x6a68190048, 0x1c40a2049, 0xf307803800a2049, 0x1b0acdd066017008804381840b2049, 0x5c01e008003881b80ce049, 0x52809804b, 0x4001d80e106e036019a0c405002300c004c, 0x2d807c03801b40c804c, 0x1d00e506683241600ad050023810e04c, 0x3b01a00cd06503101600a0047023011004c, 0x11083b01a00ce066831011804c, 0x6b1819c04e, 0x1c40a204f, 0x67832c18e04f, 0x7881c40da051, 0x1a2051, 0x6c281a8054, 0x600218100058, 0x4081840be059, 0x1b2059, 0x7303901c007e03e01c80d4060, 0x6cd81c0060, 0x6e481c0060, 0x2c40e0064, 0x37240f207503981c8064, 0xce065, 0x1bc0d2067, 0x1ce067, 0x1d2069, 0xdb26cdc1d406a, 0x7882040e206d, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x4ba22308003c41d00d00500238110070, 0x12c07c02000f10740334160070, 0x7c02000f107583a0160070, 0x7c02000f107703941a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x6e481e0070, 0x542070, 0xf807581f80f8078, 0x1b9307c01f80f8078, 0x1bc007e03e00f8078, 0x6f041fc07e, 0x202081, 0x6a68144086, 0xdb303501a2086, 0x6a681ca086, 0x3724086, 0x88818c0a604b0238110087, 0x264112087, 0xf883401600ad04f026411c087, 0x2bc11e087, 0x5b826412e087, 0x146087, 0x5b82bc14e087, 0x6a6b376087, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x3b01a00cd05e02c015a0aa052028011c088, 0x11483c419a0b0056828011c088, 0xcc03e41aa0b5050026412c088, 0x324132089, 0x353408b, 0x33415a08d, 0x6b81dc0be05782a814c08e, 0x2bc13e08f, 0x33c15e08f, 0x3534093, 0x5a8274132095, 0x6a82d4132095, 0x36c0f305c02dc14c096, 0x28413a099, 0x28413e099, 0xd4d66e8142099, 0x2000fd07c83b01d00b505802b4146099, 0x3f00f90798384182099, 0x708364192099, 0x7c83841b2099, 0x5f82dc15e09f, 0x3f81f80f207503981c80a2, 0x4420f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x6a6b3760a2, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x3fc1f20f107603a01b00d005c02dc1600a3, 0x1ca0a3, 0x33180a3, 0x124039416a0a5, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7883b41ca0ad, 0x1620af, 0x6082fc16e0af, 0x7f830417e0af, 0x7883bc19e0af, 0x1820b1, 0x6c816c0b3, 0x7c83d41ca0b5, 0x7f83e41ee0b7, 0x7e01fe0f907783a01b00b8, 0x8083e41c20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x9703900e806c03401920c4, 0x1c407203501980c5, 0x3a41ca0c5, 0x7483641920c7, 0x3c41a20c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7c83c41d20c9, 0x34419e0cd, 0x3c41a20cd, 0x7083741aa0cd, 0x3c41a20cf, 0x45810107903c41d40e1, 0x7c83c41d20e5, 0x1d60e5, 0x1e60e5, 0x21d07f03f01e40ea, 0x22107f03f01e40ea, 0x5420f0, 0x1fa0f3, 0x1fe0f3, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae141, 0x410149, 0x41a149, 0x37ae149, 0x42a14b, 0x37ae14f, 0x42816d, 0x418171, 0x37ae171, 0x440199, 0x450199, 0x45a199, 0x4421ad, 0x43a1af, 0x4521af, 0x4421b3, 0x4421b5, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0x4ca249, 0xa804b8258, 0x37259bb, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x6f584ba1ae05b823407602e, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0x97030417e0b7038819c076029, 0x1e40ce03b, 0x2210fc04001f20e807283601700b7, 0x14006000ec052019, 0x9202500a803380e0052005, 0xe004a01780b7054019c08003b01800a4048008, 0x132096049022911108842000ec07403941980c405a81e00e003b, 0x1bd70da039418a0bc05c02d41480340120030010005, 0x19c076028, 0x12e05701b8076026, 0xf007303900e003b, 0x2600ce03b, 0x50016e06701d80d0032004, 0x37ae0a803380ec070004, 0xdeb82dc15a06701d80e4030004]
def ts : List Step := [⟨0x6f5c4b006701d80e4030004,55,0x32001100ee00d003bc04480f2028201b008801460288042c04a008b00de01ac050005800b401c80b7010a02a800fc0ac009702b601f00b58131000403b00788024010c008c0000030012c00cc0b400d301b402100b080850204040c08200d7000205700ae8098⟩, ⟨0x1bd7054019c076004,13,0x16c00e60100020816f02da056c0ae015d013005a00848133⟩, ⟨0x30416e0a30338100076034,14,0x4a006b013c034c06d010701c00210042815c02ba026003e0161⟩, ⟨0x1bd707c82dc15006701d80b4032014,50,0x7280ed0036007c00c8007017003a809f0147028c0594004800d001000bc02600300066015c084812f022402280ac810b002804c002d815a0262037006f80d702e201c40aa80450016056c0b8013202c6010c0b4013302b8057404c016b⟩, ⟨0x7c839016e0a803380ec072019,57,0x1210234023c054011b003803a800f813e01d205280a48147028c051004f809302c0020009600d102ac01880b9007c021204d800a0130022402280ac805b02b404c406e00df01ae05c40388155008a002c0ad81700264058c0218168026601f40ae015d0130011001a016b⟩, ⟨0x7c03900ce03b,12,0x1a80354096812e018003480410084010a03040618161⟩, ⟨0x1c80b7054019c076019,58,0x7e806101e803fc080013f0024051002b00df01b8027c01400d70202024c0b0005f02e2013809600d100c400440060017001c04480aa81730016058c0218045018601f00b5802f009800c00198057021204bc0988132026600500b8013000fa05680ad815c02ba02600b40174⟩, ⟨0x3820f307202dc14008703380ec030005,23,0x2f001000f90076054c09f0148028e0210042807e0102030c03e016b026c01f405000a302e805700ae8098⟩, ⟨0x3374258079839016e08703380ec030005,30,0x55001602d402a008b80930120035803b81760140028c061807c025e04ec00a013000fa05680ad815c02ba02600b40174008c05ac0240047⟩, ⟨0x4b0101072019c076005,16,0x15200580b500a80126024006b015c02ba02600618168025e04ec03e8174⟩, ⟨0x12c07002000c105c02dc15a03b,13,0x107009601e003b80a2011401300ac815a02b605700ae8098⟩, ⟨0x33760e405b82a01400700338124076034,63,0x3cc01e0067017002ec08880f000b800a8076806600ca007c00d006a00d20150027800500bc01f804c807c02d600bc0180033026c0050098017802c804bc063800f00c4055001f8175021205a0061817000fa01c00378158012e0410025815902b4056c02600d1017e030403f808701c405700ae8098⟩, ⟨0x19bb07202dc1500a0038019c076034,42,0x4a810501f00478090808f015005e803f80bf018201f00b58014026005d00bc00c7001e01880aa003f02ea04240b400c302e001f40378158012e055c025815902b4056c026008701c405700ae8098⟩, ⟨0x337610007c83c41d80e806c034016e0b505802b40ce03b,14,0x4a810501f001f00b58157009605640ad015b02b8057404c004c⟩, ⟨0x19bb08003c41c80cd06002dc16a0b005682800e206d033813008c03b,37,0xae0248029805c002b005a01e8090817c017602f005c807b018c02d8042008500fc0204061802f009800c00198133026c01f40ba00c701c405700ae80980100017c0b400ed⟩, ⟨0x1b0a0a404001d80e106c033414008c03881a00c0050026012408c008,6,0x570124014c02e0015802d⟩, ⟨0xcdd83901800b705402800ce03b,82,0x95010c006c038c07400eb015005f807d80f0016802f00330065014204b00be810e00d203b402a0055009e007c013004d00be02000bd8084010a01f8040807500c003b0078807c02d6015c09b013b002804c00bc000d018e003c0618170014605d0038006f00520280097807d005e00c0019806202a800fc0ba810902d0056004b809202ae04080820107009605640ad015b02b8057404c004c⟩, ⟨0x66ec1c80c005b82a00ce03b,14,0x4480f501ec05fc083804b009805640ad015b02b8057404c016b⟩, ⟨0xcc83c81c80a8043819c076024,35,0x33006800bf00be03100130053012a05340a080fe01fe040009e813c012e05680ad815c02ba026006080c3005e0130018003300ae05a0097817802e001f408480e0⟩, ⟨0xe406c819c076005,13,0xbc01f60080042008500fc020404c00c302d604d803e8174⟩, ⟨0x39016e0a8050021c0ce03b,18,0xc08177007603880ae015d013001f00c1000d00c4055001f8175021205c003e8168⟩, ⟨0x1c80b705402180ce03b,22,0x4a809e011802880c0008601ae036803e0014026005680ad815c02ba02600b4017402f005c003e8109⟩, ⟨0xe405b82a00ce03b,10,0x23018301c40610023804802b8057404c016b⟩, ⟨0x28413203b,12,0x110012c07a80f601ee01300ac815a02b605700ae8098⟩, ⟨0xe4054019c08203b,18,0xb2003f00b4010c0b4016b025e04cc0b8007d00e406140ad815c02ba02600ac0097⟩, ⟨0x33760e4054019c07602d,58,0x67807f022c036002f80c400da031c0138058001e00340070099018600bc0180033025e05d00c10072030a056004b808701c402540460157028605100a6814602a6052003c0014026005a0083804b02b205680ad804c030c05ac050018702b8057404c007c02f005c003e8109⟩, ⟨0x9702500a803380dc052008,7,0x17c01280d1007e05580aa0109⟩, ⟨0x7202a00ce03b,48,0x7204780a280a802d4026c02e805f018801bc043002700b001040c4000d001c01880c480a0030e01c80c2818202f005d000a0170026004bc03e8158012e05680ad815c02ba0260061807c005e05a00260030006606180b58109⟩, ⟨0x37ae24808003a01920b605682a00e006702000ec06802d,46,0x5800a50012059801a816700d8050c0a281460288027403e0161005e01300180033030c05ac0848008001a01c005f80c10210042c0378158012e028002d813102b4056c0638010026005a000080d9031405700ae8098⟩, ⟨0x2020c906081e00e003b,9,0xd501a8046408c00d0010402400420085⟩, ⟨0x2500a803380ec06e02d,46,0x3701130228050c0a100830288062c04e818c02160420054006f014000fc02e805f0188042802c005a0082009c0c4807402b0025c0ad807c02c200bc0260030006606180b5800d001c000406c818a02b8057404c0168⟩, ⟨0xdeb039416e0ad03801a40ce03b,21,0x15102c405340a600ce023c0434047809001a0020c04d007c02c20310054005d02d005700ae8098⟩, ⟨0x11085002000fe07c83a01ca0d805b82b40ce03b,19,0x10c04e003b029004f80a981520256058803e0168030c05ac094012901b205700ae8098⟩, ⟨0x37ae10007c83a01920b705682a00ce03b,21,0x16302f200ec0a2013c031e0454009808f00f805a00c3016b0212000406c818a02b8057404c0133⟩, ⟨0x6f5c2000ec074032416e0af05401c00ce03b,35,0x57c07e00db01ba052c06500ce023c03400410190018601f00b0818601b8037c0b580bf018204280ab00d10212016c098816802b4056c07080d9031405700ae8098⟩, ⟨0x4a0150070034819c07602d,50,0x7d0038017c0340025016301400208024818c012003580c880c702d2004009981310260063805400c200a20174062007500ec01f00b08186025004a406e000e000205a006f8073031a056c06c818a02b8057404c016b021405580688109⟩, ⟨0x14008083a01ca0c904b01c00ce03b,23,0x3e801c00be00f203400b180a001040630048007c02c205a00c301280252037006c815c02ba02600b580d6⟩, ⟨0xdc96c2b37414808083c81d40cd05c02c015a0a0047022010e070034012408c008,10,0x55802e017c049809e80e601d2048c06800ed⟩, ⟨0x6e4c28010107281e00e003b,19,0x2f4062807901920280049808d0122034c042008500fc02040ae015d013004a009480d6⟩, ⟨0x6e4b6159ba0a404041e40ea05c02b414008804381c00d006702480a404e008,12,0x3e06500290001017e030402a00de00d2013c0ae015d⟩, ⟨0x37ae10107282b412c070034019c076027,26,0xc9811f01500658068019500f805840178168009800c00198186025004a4080810601b803640ae015d013005ac0998136⟩, ⟨0x6f5c2000f1076032416e0af05401c00ce03b,3,0x64408f818a⟩, ⟨0x37ae0f107602dc150070034019c076027,38,0x59011102380334065814f01c8039c09180ed003e01480540198030c0404083000101b802fc06080de00d2013c0b40136032e04280ab00d10212037c06c815c02ba02600b5818a⟩, ⟨0xa8028010007603401880b705802a014c06702600ec07202e,34,0x328070007e01640b180a0016a05e405901460162008407200e500f805a00c300dc0006037c0b580de00d203b400f800101b206280ae015d013004280ab0109⟩, ⟨0x366c14e0a405002000d106682dc15a0a803701a00ce04a0248118076039,28,0x9205e405d0032028e029c01880b3017a00dc0220122003c007405b807500ec01f00c301090002037006c818a02b8057404c016b⟩, ⟨0xd9b053829014008003e416e0a803801b40d006702480ec072027,44,0x17602900b1011c014c054c0cd00e401ce066c0568137027203b4057801f00a4021003e01860202041800080dc02d602fc060810a02ac0344084805600aa015006f0069009e05a006c818a02b8057404c00c7⟩, ⟨0x6f5c2500a8038019c07602d,50,0x9001910150067006980c501a003240cc8197018e004009c0136026604c0042008500fc02040b081280252003806f8073031a056c0b5810a02ac0344034804f004c0648017804c006000cc02b8109001a000406c818a02d005700ae8098⟩, ⟨0x4ba0f907883941920b704701c00ce03b,19,0x5880a8014c01940338047811e00f8061806e00d902b8057404c016b024e024c086810a⟩, ⟨0x37ac25d08003b01d00d005b82c014008e04401c007602e,8,0x2bc03980a0014e02960338068009a⟩, ⟨0x2500a8038019c07602d,59,0x2803800b800d400e801f8034000804d000c0015003e02cc0918125033e02a00cf010d0126049c06800830134067406f0069009e00980c9010a02ac02fc06880c100f80584017804c006000cc0c30057021203700b58008001a003800080d9031405a0039818d02b605700ae8098⟩, ⟨0x1a9a12e09602000b805b829814008e01c80b805a029,8,0xc8043c0500042007e05500318069⟩, ⟨0x37ac25d114834016e0a0047022007602e,8,0x2bc03940a0810e00d205700ae8098⟩, ⟨0x6f58250100054019c07602d,54,0x5c003e000c02a4054008f017600d401d803d008402800bc8146027a068808501a100fc030403e018601b8002000700df00e606340ad816b0100015806f0069009e009802f81a0005e0130018003300ae0424006800102d003640c5015c02ba02600418161⟩, ⟨0x37ac128054019c07602d,52,0x17000f8016013d026a068809d00a900a0010805600a80140024c048008e01ac068c041807c02c2061806e000e01be01cc0c6815b02d6020002a805401bc01a4027802600be0680017804c006000cc02b8109001a00040b400d9031405700ae8098⟩, ⟨0x36141980a4039418e0b805b82c015a0a004c82380e20680260118030008,14,0x8e80b0015000b405c003b007c037006f801f000203640ae015d⟩]
def os : List (Nat × Nat) := [(367,0x6f5c4b006701d80e4030004), (368,0x1bd7054019c076004), (369,0x30416e0a30338100076034), (370,0x1bd707c82dc15006701d80b4032014), (371,0x7c839016e0a803380ec072019), (372,0x7c03900ce03b), (373,0x1c80b7054019c076019), (374,0x3820f307202dc14008703380ec030005), (375,0x3374258079839016e08703380ec030005), (376,0x4b0101072019c076005), (377,0x12c07002000c105c02dc15a03b), (378,0x33760e405b82a01400700338124076034), (379,0x19bb07202dc1500a0038019c076034), (380,0x337610007c83c41d80e806c034016e0b505802b40ce03b), (381,0x19bb08003c41c80cd06002dc16a0b005682800e206d033813008c03b), (382,0x1b0a0a404001d80e106c033414008c03881a00c0050026012408c008), (383,0xcdd83901800b705402800ce03b), (384,0x66ec1c80c005b82a00ce03b), (385,0xcc83c81c80a8043819c076024), (386,0xe406c819c076005), (387,0x39016e0a8050021c0ce03b), (388,0x1c80b705402180ce03b), (389,0xe405b82a00ce03b), (390,0x28413203b), (391,0xe4054019c08203b), (392,0x33760e4054019c07602d), (393,0x9702500a803380dc052008), (394,0x7202a00ce03b), (395,0x37ae24808003a01920b605682a00e006702000ec06802d), (396,0x2020c906081e00e003b), (397,0x2500a803380ec06e02d), (398,0xdeb039416e0ad03801a40ce03b), (399,0x11085002000fe07c83a01ca0d805b82b40ce03b), (400,0x37ae10007c83a01920b705682a00ce03b), (401,0x6f5c2000ec074032416e0af05401c00ce03b), (402,0x4a0150070034819c07602d), (403,0x14008083a01ca0c904b01c00ce03b), (404,0xdc96c2b37414808083c81d40cd05c02c015a0a0047022010e070034012408c008), (405,0x6e4c28010107281e00e003b), (406,0x6e4b6159ba0a404041e40ea05c02b414008804381c00d006702480a404e008), (407,0x37ae10107282b412c070034019c076027), (408,0x6f5c2000f1076032416e0af05401c00ce03b), (409,0x37ae0f107602dc150070034019c076027), (410,0xa8028010007603401880b705802a014c06702600ec07202e), (411,0x366c14e0a405002000d106682dc15a0a803701a00ce04a0248118076039), (412,0xd9b053829014008003e416e0a803801b40d006702480ec072027), (413,0x6f5c2500a8038019c07602d), (414,0x4ba0f907883941920b704701c00ce03b), (415,0x37ac25d08003b01d00d005b82c014008e04401c007602e), (416,0x2500a8038019c07602d), (417,0x1a9a12e09602000b805b829814008e01c80b805a029), (418,0x37ac25d114834016e0a0047022007602e), (419,0x6f58250100054019c07602d), (420,0x37ac128054019c07602d), (421,0x36141980a4039418e0b805b82c015a0a004c82380e20680260118030008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26992c094c4a124e126091a46222e11047e63d21c48d646862b213a094049e24d11f88f445022610e88604021910c406142a212d093849824611a08c045421c10b07f83c41d60e907403841be0d806b835016e0b204b02280f806f031817409a0270120088042002 else (if page<2 then 0x5b82db56d8b6b5af2d516a6b4f5a72d29692a9453ea9e94dca4251f28e1450a094f4a6553249864ae25512a69514a4a38915c8a1439213d09c846418a004ff07f53f91df8ef67793b19d88ebe75e3ac9d08e0c6ef3751a8ccce61b2ef16c0b565572909464a2a512 else 0x80bbea1f4ef297803bbddd0ebf74cba19c80e2b713b601ad8d656abb545a68d2068534019f6cf266032fd962c8f646b22988cc36616b095836c146082e85740b9e5ceae71734b995cbae55728b905c7ae3971ab845c1ae05700b7f5beaded6f4b795bc2ddd6e4b71)) else (if page<4 then 0xa7153769b749ca32d17a8b1437a1a50a68513e99df4eee73337b9ba4da269131d97ecb2a58b2bc95acad25672b19584aaa501275926c8fe46321d906480e3f91f88f246e636317e8bdc5e6275139894c48e23b0fe87ac2f614f0a584e426210307882dc13a04901e else (if page<5 then 0xc50621f10d884c2e616309d817c04e0130017ffbf8df46f897bdbd85dfaefb775bb0dd82e8373db9ddc9edb96cfb66db26d796b7b5b5abad27688b3ed9a2cc5661b2d5886c195f7aee5756b8f5c4ae15706b6b5a7ad3568aac352fa7fd3ea9e74eca73d39a9cb4e3 else 0x6907475a39d1c68b7451a23d0ae8534199f6cf6e7a33c99bccc7e61f2d996acb4659f2cb964cb0e54b2a194cca2e513287942c99e4cb26392fc97637f1a38cfc6763371998cbc5962b31518a5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 30, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 350) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg350 : ∀ k : Fin 2, 6522 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 6565 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (350+k.val)-6522) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 352) : 6522 ≤ seedRef (i) ∧ seedRef (i) < 6565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6522) := by
  have h := origin1Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6522 ≤ i) (hi : i < 6565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6522+(i-6522)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6522) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg352 : ∀ k : Fin 1, 6565 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 6609 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (352+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 353) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg353 : ∀ k : Fin 5, 6609 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 6669 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (353+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 358) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg358 : ∀ k : Fin 9, 6669 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 6722 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (358+k.val)-6669) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 367) : 6669 ≤ seedRef (i) ∧ seedRef (i) < 6722 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-6669) := by
  have h := origin4Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6669 ≤ i) (hi : i < 6722) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-6669) := by
  simpa only [show 6669+(i-6669)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-6669) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6722, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs352 : i < 352
  · by_cases hs350 : i < 350
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs353 : i < 353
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
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5]
  by_cases h : i<6722
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6722 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6722) hj
    change Sat f (wantedMask (i-6722))
    rw [q]
    exact outGood f good _ hj
