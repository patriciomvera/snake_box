import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6e480ca004, 0x10e004, 0xe005, 0x6f5c0d0050024811007202d0148064010005, 0x4a01500790148098010005, 0x64012005, 0xb401a005, 0x2a80d402a005, 0x11402a005, 0xd4d69002680b401d80a4032005, 0x5200ca06102480a4032005, 0x5200e206802a8124032005, 0x1680a404a005, 0x2a001c80a404a005, 0x16806601d80a404a005, 0x1a80b404a005, 0x150019404a005, 0x12c04a00f206801a80b4052005, 0x25806c01d80b4052005, 0xa802500a803400e0052005, 0xdebea6819009803c8184052005, 0x25807103280ec05a005, 0xa802580710348194076005, 0x34282a009602b0076005, 0x32812408a005, 0x29006802b8134092005, 0x2900790388154092005, 0x2900710328160092005, 0xd850330098005, 0xd4d052019009803c81a009a005, 0x24c06601b00b804e006, 0x10e831814c096047022010e006, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x5200d00570280124088008, 0x5200e206802c0124088008, 0x290110048014009, 0x6a68130009, 0x7600b, 0x9601b007803001680a804800c, 0x36cbac60d604b01e00bc05802a814803b01800b404800c, 0x76013, 0x9a02d007803801a80c8048014, 0x4d016807901d80d4048014, 0x12a015, 0x1a9acdd06601b00b804b0220076018, 0xcf40260076018, 0x1ce0d806b82e014c0a004c823810e018, 0x1ce0d806b82e01520a004c823810e018, 0xd806302e014c0a004f826410e018, 0x11883601700b5050026410e018, 0x3601a00b805802801320940470230110018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0x6a68130018, 0x492018, 0x104042019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x608104072019, 0x2800790388104076019, 0x1400400104076019, 0x1c00a0030417c0b805a82b4076019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0x7601d, 0x7601f, 0xb8054821c050020, 0x50010004101f00f0070020, 0x408104072021, 0x184082021, 0xa2021, 0x40a07203501980c8022, 0x41207203501980c8022, 0x76023, 0x4b00e204d01e00b4054024, 0x5d02680b403e01e00c803c01c00d4064024, 0x9a02d00e803c01c00d4064024, 0xd2004d016809804381e4076024, 0x5781bc05e027, 0xd4d02a010e028, 0x5c02a410e028, 0xe405c02a410e028, 0x4b2028, 0x1c4062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x3c8104072029, 0x34800b605a0104072029, 0x2900790308124088029, 0x3881a4092029, 0xb802a410007103601940a0029, 0x5c015207903881b00c2029, 0x3c81c40d2029, 0x960152029, 0x7602b, 0x2d807c036819009802c, 0x6b01d80bc056829011802c, 0xd0a679c16202c, 0x4ba02c, 0x6a682800c005a020007002d, 0x56829411a02d, 0x5682ac11a02d, 0x97015a02d, 0x3881bc09e02f, 0xd63685025c08f04381c4076030, 0xb803c0100071034019409a030, 0x82031, 0xa800e2031, 0x76033, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0xd20684c16c036, 0xd4d690016c036, 0x9904b81400600104076038, 0x50018008002080f8078038, 0x172039, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x2800c0040018408203b, 0x1b93cdd07802000e106c03340c003b, 0x35340f803c01980c803b, 0x1b92d4d01980c803b, 0x1bd6d4d01980c803b, 0x1bd607801c00cc03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x690337413406082e415203b, 0x19ba07c82e415203b, 0x1b93080838418203b, 0x1b9308083e418203b, 0x1bd608083e418203b, 0x7c836419203b, 0x1b9308083e41c203b, 0x6f581d603b, 0xdeb03f81f803b, 0x33cc03b, 0x361603b, 0x367203b, 0x6f5b72603b, 0x2000e806082d415a0a90530280110040, 0xe004001820b505682a4140040, 0xe004001f20c105a82b4140040, 0x7001fe0c105e02e0140040, 0x6a6838010005e02e0140040, 0x6a68180040, 0x26412e09201c0040, 0x36ca0f004081c80c2041, 0x1b9307c02040e2041, 0x3e01e40f007002040f0041, 0x960182041, 0x974182041, 0x18a045, 0x6a68190048, 0x1c40a2049, 0xa804c825812402b809c04c, 0x11683b01c80d006683201600ad050022010e04c, 0x2000fd07a03b01aa0d0066831013a04c, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x6c281a8054, 0x6c281ac056, 0x1b2059, 0x1b3807203800c8060, 0x6cd81c0060, 0x6e481c0060, 0x1bd7cf407241c00d0051028011c061, 0xdebe6e84620e0068028011c061, 0x1b6407501a80cc064, 0x6b182900e7063821c0d0065, 0x1d40da065, 0x1b6407503980d4066, 0x1d2069, 0xdb26cdc1d406a, 0x7882040e206d, 0x1da06d, 0xa801e2071, 0xdc96d941e4072, 0x1ea075, 0x4041f00e106081f80f8078, 0x1f2079, 0x202081, 0x6a681ce086, 0x35c1aa0c605c02d414c0a004c8238110087, 0x1ec0f2070835c18c0a604f8238110087, 0x264112087, 0x2a4112087, 0x324112087, 0x970112087, 0x8a41a00b0050025c118087, 0x87418c0b7054826411c087, 0x4f826412e087, 0x5b826412e087, 0x43a0c6053027c132087, 0xdb03d81820b805b829813e087, 0x7382a414e087, 0x7382dc14e087, 0x37ae1a907802e0152087, 0x43a0ff07c83b81d00e705f02e016e087, 0x73832418e087, 0x1b80d005e02c014009d04a0238118088, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x114834019a0ad054828011c088, 0xd403a01700b00548298148088, 0x11803a01c80d0066032418c088, 0x221070833416a0ad04f026412408a, 0x353408b, 0x12e06b01780b505682a815208c, 0x2b413a08d, 0x33415a08d, 0x36c1b207b03c81820be05b829812c092, 0x3534093, 0x11083d01c80d806b0354190094, 0x5a8274132095, 0x6a82d413a095, 0x6a01d00b505682a414c099, 0x5c82d4152099, 0x7201d00d50668324152099, 0x6082e416a099, 0x7c82e416a099, 0x6c8354192099, 0x708364192099, 0x7c83841b2099, 0x6082f415a09d, 0x7083741aa09d, 0x6082fc16e09f, 0x6a6b3760a2, 0x1ce0a3, 0x26411404041d20bc05c02d41640a4, 0x5a82b41520a5, 0x4b20a8, 0x2c415a0a9, 0x6082e416a0a9, 0x74839c1920a9, 0x7c83a41ce0a9, 0x6a815c0ab, 0x6082f416a0ad, 0x6082fc16e0af, 0x1820b1, 0x6c816c0b3, 0x4ca0b4, 0x7c83041720b5, 0x7e83e41ea0b5, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000f907b03d01d00b8, 0x8083e41c20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x3a41ce0c7, 0x1ce0e5, 0x7c83c41d20e7, 0x3dc1d20e7, 0x1d60e7, 0x22107e03c41de0e7, 0x1e60e7, 0x23007f03f01e40ea, 0x22808083f81e40ed, 0x5420f0, 0x6f5b47e0f3, 0x410127, 0x37ae129, 0x43212d, 0x37ae12d, 0x43212f, 0x37ae12f, 0x37ae135, 0x37ae141, 0x430149, 0x37ae149, 0x40816d, 0x37ae171, 0x408175, 0x440199, 0x450199, 0x462199, 0x43a1ab, 0x4421ad, 0x4581ad, 0x43a1b3, 0x4581b3, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4601e1, 0x4601f9, 0xa804b8258, 0x9944ba259, 0x542265, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x70417c0b805b82d014c096, 0x14006000ec052019, 0x12c07002000c105c02dc15a03b, 0x28413203b, 0xce03b, 0x6f5815803b, 0x4d016807903280ec052024, 0x6f58076018, 0x6f581b003b, 0x6f5818003b, 0x6f5816803b, 0x6f58076028, 0x6f58076038]
def ts : List Step := [⟨0x6f581e203b,45,0xd1020204300490100020604240440077020401d001c80b6017802580418111026a04cc049813e012202040948128025c04b004c803a027e0238042803b028c05040a281440112050c09a0136026e04e009c8094⟩, ⟨0x37ac03b,64,0x18e0358032806b002a045808a011a003601540410080028e037802080cd024e04a009500a40204033c04c808e011e01d00428039007600e803b8146028a051004480fc028602b40a10141027e02d805e000000fe02440440096022204c802100430102020c09a8133012604d009b0137027004e404a013e⟩, ⟨0x2a010e84001f20f6073830416e0b503880ec072019,63,0x2a00518100003802e80558003021c0130009000d0016029402e010100ca014405200e0018e031406300c801ac04b009500990078001403c006101c2046c041010b021a01ac037011701f8022409a012501bc010406680cf024e03fc02180f001e2010800b8115029004d809b8001018204e009c8094⟩, ⟨0x6802e016e0b5058028013a08e046021c076018,13,0x1200068035807180cb018800b809a0136026e04e009c8094⟩, ⟨0x8b035410007c830416e0b50568230076019,21,0xf901ba03d007d80a2027800fc04c812b024804640a40089026804d809b81380272025007d00ff⟩, ⟨0xa8043a10007c83d81ce0c105b82d40e203b,39,0x17000980510148031406300d7029605240a500de0082033406780420086044c04100f001e2005c08a800100d601b808b8148018203f00448134026c04dc09c0139012803fc0910127⟩, ⟨0x11208703880ec06e019,17,0x21001800e402e006500a2029006380c5018c04e009c8094022605200028001⟩, ⟨0x54010007c830416a0a8044021c0e203b,30,0x6f801c01ac0130006012a00ca026409780a100a203d003c00610104005c08a800100d601b808b814801f8022409a0136026e04e009c8094⟩, ⟨0x10007c83c01ce0c105a82200e203b,19,0x36406800f801e603380a70017022004540a40136026e000406081380272025007e00ff⟩, ⟨0x8003e41e00e706082d40e203b,24,0x25005300810074029a026401b00a20188031c0a780890268005c0880115029004d809b8001018204e009c8094⟩, ⟨0xf90738300076019,19,0x22c0220040007004ec0210043026804d809b81190290030407800f1013804e009c8094⟩, ⟨0x1bd707c83c01ce0b505682a4132087,5,0xe501a003e006700e9⟩, ⟨0x10007c839c19a0b50320180076018,21,0x12d00f800c807600ae012a042006080f001e204f4074802e026804d809b807e027c04e009c8094⟩, ⟨0x4001f20f007382d40e203b,36,0xf602780a9801c0166013000a800c00ca04bc02880f402a400b80a8809c02a00204041807800c204d009f01190216005c0880115029004d809b8001018204e009c8094⟩, ⟨0x1f00e706001c40c803b,25,0x530080016403b8076013e01f403f0042008601e003c8134026c04dc09f01190290042007880c1013804e009c8094⟩, ⟨0x7c03c01ce0c005a82640e203b,42,0x1780ac015a008800d8018014a029007b80e501a00398067013b004803d002a012f00ca005400b01550052009802581190236005c08a800100d601b80880117029004d809b80c1027004e404a013d⟩, ⟨0xe706302e016a0a904c82380e20680328124076008,20,0x156002c0610030015802b4011001b0030046c0a40001027a031006700c1027004e404a00a5⟩, ⟨0x7c03c01ce0b504c81c407602c,63,0x36c06600ae01aa035002f00df00c4007000c80ac018402ac00d011c00fa01240ab80a4020e03dc05b80e501a0033801200f400a804bc0328086005200980408083012a012c06e00e1027c046c08e80820210005c08a800100d601b80880117029004d809b813d0188030409c0139012803f00740156⟩, ⟨0x4001e00e705a82640e203b,47,0x14c020000c005001a003380d6024604a8094809b0166028800a8069000c056007400fa01f80558062013d0084010c0408134027c020808400f10216005c08a800100d601b80880117029004d809b80c1027004e404a0154⟩, ⟨0x540100073830416a0a904c01e40e203b,32,0x38036000e812a01ee017c04c009700a403d806700c50236020800b8115000201ac0370117018200f408c8148006c022409a0136026e04e009c8094⟩, ⟨0x2a008003e01ce0b504c01c40c803b,16,0x2600ec02f805102b4055403e813e0226052000080c1006c04e009c8094⟩, ⟨0x2000f007382d40e203b,70,0x7700d301c8037802080c30158008805580af0030002800580a50170029005e010a01ee021006c815a01f4022406800f601e6033809d80f400a804bc063806400ca02d000a801602b6009401b015902a8010802180810106024c09a011902360208085810d01e003c400b8115000201ac0370110022e052009b0137018204e009c8094⟩, ⟨0x101079034016a0ad054823811808801d80b0052019,24,0x21e0268031812b0248035806b80f601f4022409d803e026804640a400c000c804d809b81380272025004980f3⟩, ⟨0x1e00e705a81c40ca03b,34,0xac0152005c057407a005401be04bc063801c00ca01b000a801602680474041010d002e0454000806b00dc044008b8148026c04dc060813802720250060015c⟩, ⟨0x78039c16a0a904c81c4076029,49,0xfd019203c806a012601b0037c053801c020e03dc05d004c02600364009000c00d2034007d015801cc05580a9013d00f00184041010800d601b808b815c018a033807a80f3002e044008a8148026c04dc00080c1027004e404a0060⟩, ⟨0x3c01ce0b505481c4076029,34,0x7b801401b201f405700d0011a023007b013b006c057c04a81190210057003f015e027c031406700f501e6005c0880115029004d809b8001018204e009c8094⟩, ⟨0x1e00e705a82a40e203b,17,0x9c00ec03d803b805302c001e003c811902900420060813802720250060015c⟩, ⟨0x2020e706001c40c803b,15,0x2b8048007b02aa027004a811902900420060007e027c04e009c8094⟩, ⟨0xf007382d40e203b,54,0x53006a00a000dc00f003b00e2008000980110152001002f80aa00fa02b8046808c02c401300060065004804bc02880f402c20448025007e02bc03000ae0029004c0204041807800c20254025813e0226045408e81480210000800080c1027004e404a0110⟩, ⟨0xa8015008703c81c4076035,10,0x9805f00b0014409c01390128044c0a40001⟩, ⟨0x8083e01e00e706081c40c803b,48,0x1b4039c07b80d2014802ac02d80070010013c015800e00a402280628164016402c4057008c00fa01f804a813e0230046c041010801e003c4000806b00dc044008b8148018201c00b181330126022409a0136026e04e009c8094⟩, ⟨0x8083e01e00e706082000e203b,57,0x47008a0168058009d019602f8042002e006e007c06701400012035007a005401be04bc063801c00ca02d00360010002a00580b28086010e01e003c81180232046c08e80820004005c08a800100d601b808801170290030407f016301f8022409a0136026e04e009c8094⟩, ⟨0x4041e00e706082000e203b,26,0x59010e016004180828104011a0598041010b021a03c0078806b00dc044008b81480182022409a0136026e04e009c8094⟩, ⟨0x4001ce0d006082d015a08e03c0190076029,46,0x6f004101ac03bc095013a00f4032c06780740188015c02b0077005c0134004800e010c0108021807800de04600a400f001e2000406080700266024c07e0089026804d809b81380272025008f0049010204f8041804b⟩, ⟨0x738304076028,16,0xa402280200042008604d009b01370230052006080f001e204e009c8094⟩, ⟨0x3c01ce0c104001c40ca03b,66,0x24005d008a02d404d804e01da0158020807302560330064808a019c035c06a00f401be04bc00e0065016801b000a80160084010c03c007900de046408d811d010403c00788017022a01ac0370110022e01c0099809301f80224007013e018800b8004816902c6000408c0148026804d809b80c1027004e404a0167⟩, ⟨0x6c83541320710340110076008,9,0xa4004603a805681380272025008d8148⟩, ⟨0x1e00e706081e40e203b,61,0xda01ee03480710121023e037c0178035006605ac05e80ab009c001c004002c0114033802f80580056059003c006f0104042007800f1002e0454035806e0220045c0380133012603f0044802400960098014800e027c0310017000902d2058c0008118029004d009b0137018204e009c8094⟩, ⟨0x1ce0d806803041700b4056825c11c03b,36,0x5800a8019805601bc01cc02080cb01940108021807800de03c007880700266024c07e0089001c04f8062002e001205a40008118029004d009b0137018204e009c8094⟩, ⟨0x3c01ce0d806082e00e203b,53,0x1900b8029006900ac006200c006700f4025e0194026001c0082037c06f00d6024000b40b68042008601e0030811b010403c00788017022a01ac0370110022e03f0044800e027c0310017000902d2058c0008118029004d009b0137018204e009c8094⟩, ⟨0xe706803041680ad04701e00c803b,9,0x8d02d001f403f01380272025009f0169⟩, ⟨0x1e00e706c83040e203b,37,0x9d014003ac04780a4003602b408d810d01fc00dc017000902d2046009a016a00ca00540b7816c02c601ac0370117002e044009b0137010404540a40001018204e009c8094⟩, ⟨0xf007383040e203b,28,0x2dc02280b800f4025e019400a816f02d8046004100f001e2005c08a800100d601b80880117029004d809b80c1027004e404a0163⟩, ⟨0x26412e0300076035,8,0xe401d408c8148013804e009c8094⟩, ⟨0xe702080ec072035,15,0x100029805700ee01080218134026c04dc08400f1018204e009c8094⟩, ⟨0x78039c0e203b,33,0xbf009a05540b9811e0092003c00a806502e402700b8807001fc058c0430081010601e0037804b0266024c09b813e022a04600a40001018204e009c8094⟩, ⟨0xe706002d00e203b,27,0x2e4013800f000c0198032817302e401c003c00610266024c09b81150232052000080c1026202ec0ba006d013804e009c8094⟩, ⟨0xe706001c4076038,31,0x22c0290155008000540090065017201d403b0042008601e003c8134026c04dc08a8119029003c00788001018204c405d8174013804e009c8094⟩, ⟨0x1ce0c004081c407602d,22,0x2000440024011805c8042008604d009b0137022a05200788001018205d004e01380272025003b8176⟩]
def os : List (Nat × Nat) := [(327,0x6f581e203b), (328,0x37ac03b), (329,0x2a010e84001f20f6073830416e0b503880ec072019), (330,0x6802e016e0b5058028013a08e046021c076018), (331,0x8b035410007c830416e0b50568230076019), (332,0xa8043a10007c83d81ce0c105b82d40e203b), (333,0x11208703880ec06e019), (334,0x54010007c830416a0a8044021c0e203b), (335,0x10007c83c01ce0c105a82200e203b), (336,0x8003e41e00e706082d40e203b), (337,0xf90738300076019), (338,0x1bd707c83c01ce0b505682a4132087), (339,0x10007c839c19a0b50320180076018), (340,0x4001f20f007382d40e203b), (341,0x1f00e706001c40c803b), (342,0x7c03c01ce0c005a82640e203b), (343,0xe706302e016a0a904c82380e20680328124076008), (344,0x7c03c01ce0b504c81c407602c), (345,0x4001e00e705a82640e203b), (346,0x540100073830416a0a904c01e40e203b), (347,0x2a008003e01ce0b504c01c40c803b), (348,0x2000f007382d40e203b), (349,0x101079034016a0ad054823811808801d80b0052019), (350,0x1e00e705a81c40ca03b), (351,0x78039c16a0a904c81c4076029), (352,0x3c01ce0b505481c4076029), (353,0x1e00e705a82a40e203b), (354,0x2020e706001c40c803b), (355,0xf007382d40e203b), (356,0xa8015008703c81c4076035), (357,0x8083e01e00e706081c40c803b), (358,0x8083e01e00e706082000e203b), (359,0x4041e00e706082000e203b), (360,0x4001ce0d006082d015a08e03c0190076029), (361,0x738304076028), (362,0x3c01ce0c104001c40ca03b), (363,0x6c83541320710340110076008), (364,0x1e00e706081e40e203b), (365,0x1ce0d806803041700b4056825c11c03b), (366,0x3c01ce0d806082e00e203b), (367,0xe706803041680ad04701e00c803b), (368,0x1e00e706c83040e203b), (369,0xf007383040e203b), (370,0x26412e0300076035), (371,0xe702080ec072035), (372,0x78039c0e203b), (373,0xe706002d00e203b), (374,0xe706001c4076038), (375,0x1ce0c004081c407602d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2b39598aca55528d9464a2a502269931c9524a6250923090847e23e114089c3f31d70e907122dd16b8ac852c274125891043c21d0a9050c250127091048023210d08404141ec0f207203601a20c405e82e81720b7051826012c08b04501bc0ac04e0208090042020 else (if page<2 then 0x5b1ad896beb5b5a9ad39694b495742a7d534a7d53d293d484a3e4eca73d38e9bb4dca68d29293c49da3fd1c48e046322d514289643d21b10c485142120750367f93fc1fd4fe07cb3d21e8cf4477238a1c30e167063779b84dc06b03519a50c9c62d30d9778b645ac else 0x8cec5e22e91608ae427213108183c40f605d0257fabf71fb6fa87d3bc7de00ed575fb9e1cbad916b1b5059f6cf265fb22d914c696333125870c3660e3069820c0c5fc2e8573eb9e5ceae6d72cb945c7ae3971ab8b5c3ae19702b7e5bd2de56f0b775b92dc56dab68)) else (if page<4 then 0xaf7d796bb95d5ae1569ab39594ac655aeac9561a8fd42a9f74e5a4fd22e903465a2f517289b44ca23510687f3c69ddceae7333869a44ce265531d985cbaa5a32bf95a4ace5632b0956ca5e51d28694149fe4df255926c92e469226911488643f21d908483a3fb1b9 else (if page<5 then 0xd6e6af34b3a4ccf6e76f2d996acb4659f2cd965cb2658b2ab953ca965172378cfc6763371978cac5be2bf1578a3c506267111886c4261770b984ac02600efe37d1be25f0ef7b7bcbd85e96eff775bb85d96e9b74aba45d1ee8d739b4fd99accb65ab14d826c0b5f9 else 0x6deb6d9b6adb36d7f651b12))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 58, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 314) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg314 : ∀ k : Fin 2, 6609 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 6669 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (314+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 316) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg316 : ∀ k : Fin 2, 6722 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 6777 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (316+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 318) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg318 : ∀ k : Fin 1, 6826 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 6867 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (318+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 319) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg319 : ∀ k : Fin 1, 6867 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 6912 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (319+k.val)-6867) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 320) : 6867 ≤ seedRef (i) ∧ seedRef (i) < 6912 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-6867) := by
  have h := origin8Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6867 ≤ i) (hi : i < 6912) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-6867) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6867+(i-6867)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-6867) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg320 : ∀ k : Fin 1, 6912 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6952 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (320+k.val)-6912) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 321) : 6912 ≤ seedRef (i) ∧ seedRef (i) < 6952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-6912) := by
  have h := origin9Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6912 ≤ i) (hi : i < 6952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-6912) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6912+(i-6912)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-6912) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg321 : ∀ k : Fin 1, 6952 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 6992 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (321+k.val)-6952) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 322) : 6952 ≤ seedRef (i) ∧ seedRef (i) < 6992 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-6952) := by
  have h := origin10Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6952 ≤ i) (hi : i < 6992) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-6952) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6952+(i-6952)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-6952) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg322 : ∀ k : Fin 5, 6992 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 7035 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (322+k.val)-6992) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 327) : 6992 ≤ seedRef (i) ∧ seedRef (i) < 7035 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-6992) := by
  have h := origin11Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6992 ≤ i) (hi : i < 7035) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-6992) := by
  simpa only [show 6992+(i-6992)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt11 (i-6992) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7035, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs319 : i < 319
  · by_cases hs316 : i < 316
    · by_cases hs314 : i < 314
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
    · by_cases hs318 : i < 318
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs321 : i < 321
    · by_cases hs320 : i < 320
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs322 : i < 322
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
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12]
  by_cases h : i<7035
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7035 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7035) hj
    change Sat f (wantedMask (i-7035))
    rw [q]
    exact outGood f good _ hj
