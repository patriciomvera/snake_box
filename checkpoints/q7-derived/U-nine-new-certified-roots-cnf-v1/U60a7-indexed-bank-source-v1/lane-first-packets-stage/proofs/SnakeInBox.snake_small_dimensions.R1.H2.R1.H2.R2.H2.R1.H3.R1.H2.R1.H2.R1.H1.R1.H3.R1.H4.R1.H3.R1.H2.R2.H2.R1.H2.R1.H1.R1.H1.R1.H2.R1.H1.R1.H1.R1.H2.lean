import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xb401a006, 0x1680a404a006, 0xbc01e007, 0x6b1b4241ae078828c01e007, 0x37ae06702b80a403e007, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x6f5c0e204f0178080018008, 0x52009, 0x6f5c10207d010007402800c, 0x37ae04f02480bc04000c, 0xb403a00d, 0xb403c00d, 0x5680b404a00d, 0x5681b405a00d, 0x10007802e016a0ad051820408200d, 0x4b80dc03e01780a804c00e, 0x6a6825c0ae01f00a804c00e, 0x13c03e00f, 0x13c05e00f, 0x4c80e4032015, 0x7e83841b00d005b82d415a0a304c8220068018, 0x1a9a07c83241700ad0518274068018, 0x26010c018, 0xcc686601b00b705a8264110018, 0xcf306601b00b805b82d4110018, 0x22d06f036017c0b804f826412c018, 0x6798130018, 0x6798142018, 0x492018, 0xdeb04001680a805182640e806802000d403a019, 0xdeb6c281f20e106c828c040019, 0x6798042019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0xd4d03e415a0a303800e4052019, 0x3c80e4052019, 0x1bd605180e4052019, 0x68f82500b4054019c05a019, 0x4c8164072019, 0x308164092019, 0x3c8164092019, 0x20c07001c80e206a0308170092019, 0xb0038010007f030815c0a0019, 0x3c81640aa019, 0x3c81640ae019, 0x348017805b02d010007903b01a00b0019, 0x3c81840b2019, 0x2b807c02e815009801c, 0x679813801c, 0x663413c01e, 0x13e01f, 0xa804001a008203c01c00a4048020, 0x6f5c1800b4051810407003701a80b4052020, 0x17105682a00d005001c00b4052020, 0x347c2480a003801800b40400104052020, 0xd4d05001800b403f80e005a020, 0x37afa9a060026010c07d01c00dc06a020, 0x6a682800a904c8218100020, 0x6798082021, 0x2180c2021, 0x6798130021, 0x6a68180021, 0x4a015006801800a404c024, 0x1c80d4052025, 0x5680b4056025, 0x5681b405a025, 0x3380bc052027, 0x1bc0ce027, 0xdb302a010c028, 0xcf302e010c028, 0x6798150028, 0x6798162028, 0x4b2028, 0x4a015006702080d405a029, 0xdeb04041820b8051810005a029, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x3c8104072029, 0x1a9c0588180080029, 0x6c2c1e00a9051820009e029, 0x15005c010007f038819c0a0029, 0x28c0d2029, 0x96014602c, 0x4ba02c, 0x6a682800c001b80d405e02d, 0x1b67cc68500180080039010407002d, 0xdeb0500180086040010407002d, 0x6a682800c005a020007002d, 0x3e810407a02d, 0x10007f03f01500a3050018008002d, 0xb803c00e2068033813c09a02d, 0x5c01e0080038819c09a02d, 0x3881b409a02d, 0x372617007f03f01e0071034019c0c202d, 0x2480b802000fa07103701a00c202d, 0x3e81c40da02d, 0x2000c105f02f015e0a3050023808002e, 0xa804c8258124013809802e, 0xa804c8258124033809802e, 0x54026412c09202e008003881a009c02e, 0xa804c8258124033009c02e, 0x2e016e0af051827c13202e, 0x6a681700b7051827c13202e, 0x7f83e41e20b805b82bc14602e, 0x6a6835c0ff078830414602e, 0x684815c02e, 0x6a6815c02e, 0x37819c09e02f, 0x5c01e007103601a009e02f, 0x3881bc0ce02f, 0xb803c00fa071034019c09e030, 0x2580b803c010007d03881a00a0030, 0xa800e2031, 0x6d828010007f83e41c20d006002e016e0b5056828c1320800300104078034, 0xc005a0218080034, 0x6a681fa0f905c028c080034, 0x353424811083f81f20c005c028c0c0034, 0x4420f805e02e016a0b0056828c130034, 0xd1f06d01700ad0518274132034, 0x6a683680f906a828c132034, 0x11083f81f20b805a82b4146034, 0x6a68168034, 0x4ca034, 0x3e81e40ea035, 0x99016a035, 0xdeb02d810c036, 0xd20684c16c036, 0x68f816c036, 0x6a6816c036, 0x3c81dc0ce037, 0x5e010007903b01d00d0038, 0x40810407e039, 0x37ac0b705181f0082039, 0x37ac0fe05b828c082039, 0x9240b2039, 0x6002180f2039, 0x172039, 0x3534140060020007c03c, 0xa002e016a0ad05181f408203d, 0x9740da03d, 0xd4d08741fe0b8051826408203f, 0xd4d08b01f80f905c028c08203f, 0x2040fe03f, 0x17e03f, 0x26412e09200c0040, 0x35380fe07e030010c040, 0x10007603041780b8056828c118040, 0x37adb6507c83c81e20c90630304132040, 0x10007e83341820b8056828c140040, 0xe004001f20c105a82b4140040, 0xd4d07002000fd05c02b4140040, 0x6a6838010005e02e0140040, 0x1fe0f906082dc146040, 0xd6384601f20e106c8300146040, 0x1b67cf307002000f206082e015a040, 0xcf307002000ff06082e015a040, 0x4900fd070030417a040, 0xd4e68fc180040, 0x6a68180040, 0x2c0140070030010c07d03081600a0041, 0x36ca0f004081c80c2041, 0x1b6704081c80e2041, 0x1b0b05182040e2041, 0x1bd6dc982040e2041, 0x1b0b078028c102041, 0x1bd605c826010c041, 0x960182041, 0x2900710340160092044, 0x2e807c03c01d40a8045, 0x1b0acc683200ce048, 0xdeb032010c048, 0x6a68190048, 0x14409e049, 0x1c40a2049, 0xdb3052014606a03401840aa049, 0xa804c825812402b809c04c, 0xdeb033010c04c, 0xd646a6c19804c, 0x6b1819804c, 0x1c40a204d, 0x9602e00f003881b80d004d, 0x33411a04d, 0x76837419a04d, 0xd646a6c19c04e, 0x6b1819c04e, 0x6c2819c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x5c01e007103701b00d0050, 0x5c01e007f03881b00d0050, 0x5c41ac0d406402180d0050, 0x1c40c2051, 0x6c281a8054, 0xdeb035810c056, 0x6c281ac056, 0x600218100058, 0x1b2059, 0x73039014207e03e01c80d4060, 0x7303901c007e03e01c80d4060, 0xdeb034410c060, 0xdeb038010c060, 0x100070836019a0b004e8238110060, 0x45a10007f83841b00d004e0248114060, 0x22d08003841b80d80680248114060, 0x1fa0f907a03841b00cd05e02b4140060, 0x6f5b6ca1e008003c81c20d80678334140060, 0xf004001c20de06c0340140060, 0xd858380146060, 0xdb30380146060, 0x1b0b05182040e2061, 0x1bd6dc982040e2061, 0x6a682300c1054828c0f2061, 0xd8567982c00f906c8264100061, 0x9601c2061, 0xdeb6e4f66e0fe07301c40de064, 0x2c40e0064, 0x6cd8146064, 0xce065, 0x3c81c40d2067, 0xd6067, 0x1ac707803900e0067, 0xe6067, 0x1ce067, 0x5c01e008003881b80d8068, 0xdb367a01d408603c81c40d4069, 0x1b6407503981c806a, 0x6d941e40f003f01f00e4070, 0x1f00f007303900f0070, 0x36ca0f807903c00f0070, 0x1b0b07803981c8070, 0xdeb6cdc1e0070, 0x6d9c1e0070, 0x1b6704081e40e4071, 0x37ac0f80730390102071, 0x1bd6dc983e0102071, 0xa801e2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0xdeb02a4146078, 0x1b930808384182078, 0x1b0b07c03981c8078, 0xdeb03f8146079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xfe07d, 0xd4d09202800c005b021810007d, 0x1fa07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0xcc60248114086, 0x6798144086, 0x6082dc152086, 0x1bd607c82e4152086, 0x3724086, 0x8a41a00b00500238118088, 0x2a4132089, 0x324132089, 0x221070833416a0ad04f026412408a, 0x33cc08b, 0x8b41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x2b413a08d, 0x33415a08d, 0xde05f02e016e0a3050027c12c08e, 0x6b81dc0be05782a814c08e, 0x33c13e08f, 0x33c15e08f, 0x33cc093, 0x5a8274132095, 0x5b827c132097, 0x492098, 0x36c0c105b828c13e099, 0xdb02f81700b7059029813e099, 0x6798142099, 0x7c82a4146099, 0x36c0f906b82dc146099, 0x5c82d4152099, 0x5c82dc152099, 0x708364192099, 0x7c83841b2099, 0x679813c09c, 0x5e82d415a09d, 0x70837419a09d, 0x5f82dc15e09f, 0x7f837c19e09f, 0x7f837c1ae09f, 0x12c07001fe0f106082e015e0a0, 0x67981820a1, 0x67981c20a1, 0x14a0a3, 0x14e0a3, 0x1bd607c03001500a3, 0x2e01520a3, 0x1560a3, 0x1660a3, 0x10007f83e41d00d805f02e016e0a3, 0x6d81fe0f905f02e016e0a3, 0x3c41c20a3, 0x1ca0a3, 0x1d60a3, 0x1e60a3, 0xdeb03f81f00a3, 0x6f5b47e0a3, 0x35ea0a3, 0x6d9b6160a3, 0x6b81fe0cf05b82bc1540a6, 0x3c01580a8, 0x4b20a8, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0x7f830417e0af, 0x7f83bc19e0af, 0x1820b1, 0x4ca0b4, 0x7e83e41ea0b5, 0xcc6892438010007e83041700b7, 0x7c83041720b7, 0x7f83e41ee0b7, 0x8c02000ff07b03b81bc0be, 0x37adb6508083c81c20c1, 0x8083f41e20c1, 0x34419a0c9, 0x7c83c41d20c9, 0x3841a20cd, 0x7e83841ba0cd, 0x3841a20cf, 0x7f83841be0cf, 0x1b6708083e41e40e1, 0x1bd6dc984041f20e1, 0xdeb6c2c1cc0e4, 0xa841de0e9, 0x5420f0, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x42a119, 0x37ae119, 0x41a129, 0x422129, 0x37ae129, 0x37ae12f, 0x418141, 0x420141, 0x432141, 0x37ae141, 0x42a161, 0x418171, 0x428171, 0x430171, 0x37ae171, 0x41a179, 0x420179, 0x428179, 0x45a199, 0x4421ad, 0x4521ad, 0x4581ad, 0x4401af, 0x4521af, 0x4581af, 0x4381b5, 0x4421b5, 0x4501b5, 0x4581b5, 0x43a1b7, 0x4401b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542265, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x37adbc1, 0x1a41, 0x19e9, 0x37ae0f005402000e206803380c005e029, 0x974280086040010406a029, 0x640300090040, 0xdeb89601e00c004c8184080029, 0x1a9c12c05c01e00c0058026410c07203701a00c005002000e406c02e, 0x33cc0f0060826410c067, 0x6798540128054028c0ce038, 0x684835c0cf05181c40de067, 0x6c2b3cc10007803841b00ce05802a414008603881a40ce060, 0x8c02d81520a304c02180b0038, 0x6f5c09e04d0178080018008, 0x6f5f3cc0f006082e410c067, 0x37afa9a15003e41800b9054828c10c02c, 0xdebea6b3cc0f807802e410c067, 0x3841b00d706a834019e0cd06482200c004c, 0x9401c40ce03801b80d405a029, 0x6f5f3cc0f006782e410c067, 0xdebeb1c1f20f006703001720a905182180ce040]
def ts : List Step := [⟨0x6f5f58e0f006703001720a905182180ce040,16,0x180038007700f6034e02f005180e301c8064409b816d01c404c809c0190⟩, ⟨0x6f5f58f9e607802e410c067,27,0x6880d180bc00a8012c02b805a014e06a009c00e20320038c080810a022604c80c8813702d00670046816302b404080d081a6⟩, ⟨0x37af9e607802e410c067,49,0x5f033c019c074004a0096033006580a50152040002c803b006e032801d005c00fc0520042819f022c068809e813e0234068c02000a3017a06380d481a60342067004680e30268039c099013302040384072015a02c605800b4016d⟩, ⟨0x6f5f58c26412403c019c0b805a828c0e20680338104040008,13,0x800ce0040080005f018002f40ad016d0274015c09d812c⟩, ⟨0x1bd7d4d66341e00b805b82d414609903881a00ce04f02080c0040008,12,0x6801ac0098008000c004008000bf018005b409d012c⟩, ⟨0x6a684c82480b803c01c20cf05c02dc16a0a304c8248114071034019c09c02e,13,0x175033a042405c806900d601980ad013b027404b00c6018d⟩, ⟨0x353417009704a01e00cf05c028c13209204502040e20670270104072029,31,0x440010043000201040228072035a03580530088014a038c073813202660384072013a009c015802b813b025801fc03f0050003c00900428051⟩, ⟨0x6f5f58d98d07802e014609904902280e206702080e4052020,22,0x340196035c06b00d5815a02c605900b68009009c04ec096005600fe01f8028001e00480214028818e⟩, ⟨0x35359e615009201700b705802b41460a004c813806802e,21,0x10c017605cc085817b02f40450090807b01740480034806b00cc04a4096813b0258063403f807e⟩, ⟨0xdebec2b47d9e6cc683e41700b7056828c13c09903380d0052007,8,0x23605f00640178000801ec01a0120⟩, ⟨0xd4d04b817e0b704f80a804c00e,3,0x480918094⟩, ⟨0x6f5f615a9acf3663454024807c82e016e0b0056828c1400990338138068029,27,0x1f4092017d021e04600d90115022206c400100430002010402281b0017c04a8097016302c8013802b0057027604b00c6807e⟩, ⟨0x37afb66d856b1b3cd98d07c82e016e0ad051827c0ce04f02080d0052018,34,0xb88092002c006800881500210047802180d6016e02b8020800700e000500d0000b008a0034035803502c60590004804e00ac015c09d812c007a01f80c7001c⟩, ⟨0x37afac6cf366341e00b8051819c082029,45,0xb1000c02c00000013002e06c401a0120036806cc07500dd01d603b40d780850038007400f005100480148028003d01be044c085013401ce04c809980e101c804e80ce016302b400240270057027604b00c6818e⟩, ⟨0x1b93d4d05c01f20f005c028c14006702000e4052019,19,0x3d406b015d00bc018804e8078004a04d009d005600ae04ec09600a3004c00880428023⟩, ⟨0x37afac6cf303c010c067,42,0x3401960180040004e018101d201e80db014000fe00a00110026003004580cd8127028e028c0da818d031c041407201010214044c099016d027406700b1815a009c01580240057027604b00d50102⟩, ⟨0xdc9ec2f5359e60b803c01700a303380e4052019,8,0x36c049c07b00a3004c00900720132⟩, ⟨0x37afa9acf303c010c067,27,0x1a00cb00c000fe029c02800a30336007000f01b8020a05b40ce016302b4013809d812c00ac01200d5019001c406dc0990102⟩, ⟨0x37afb0b07802a01460710338104072029,13,0x68032c030000f007f014e0090028015a02da013809d8056⟩, ⟨0xde0e8484b017008003c01c20d8067828c140071034019c0c004d,12,0x1a806180aa817701fc067406180b90170018402b8154⟩, ⟨0x6f5f783a9b13209202000f007083601800a805182801320710338138080029,43,0x61406a010602aa042007f0198012602c800880c20004010c02200010082011403901960224043803300b4016c06ec0aa00bc02b4058c0b2016d0274013802b00570318028802981990276063c0c88137⟩, ⟨0x6f5f6cfa9b12403e41e00e106c03001500a3050026410c0710338100068029,23,0x3480a08149016c03c802f8073037801dc03f8191026e05b409d004e00ac015c07980e3033204ec0ab0134⟩, ⟨0x6f5f3cc0f004c82180ce035,54,0x6781080224066005e0120016402fc03500b6033401b805c8045008c0210020804f0084038c0b6804e00ac06e40c600a200a6063c0c8813702ac04d009c009e01aa066409d81600374038802400f60118066c0ce012c0354058c0ad0190036e03900990102⟩, ⟨0x68f82000e106c034019a0b8056828c13a09904902280c0034,4,0x1a205ec091007b⟩, ⟨0x37afb67d4de8fb3cc0f907803841b00cf05c02d414609904081c40d006703000d0040014,26,0x690141029203c8005000c006606fc05b01bb02a8044c0850191026e05b409d0057027604b007980e3023206300ab0134⟩, ⟨0x37af9e6078026410c067,52,0x1a405040a480b601e4017c03980bc0380032400a8021011600780de8077037c027806a8199014403d804601190336038c0720134031e064409b816002da04e8027005600ae04ec09c01b9037403880990190036e06700b1815a009004b00d50102⟩, ⟨0x6f5f591a9b13209604900f006702b40e206802600b4040008,7,0x3c038800800ce02f00ad016d⟩, ⟨0xfd07c83841b00cd05a82b4140060,3,0x3480a08149⟩, ⟨0x37afb67d4d89904b024807c83c01c20d806002dc16a0ad051828010c071034019c0c004c02000c0040008,24,0x2ec04e40c280b401a801cc0aa80f2012c070c0e10152016c038c095012d031e064409b815a02da015c0ab0134⟩, ⟨0x6f5f3cc0f006002180ce060,50,0x5e01bb00be071004f0156025003540b0016d02740024027005600ae04ec07981380268038c0dc8116007e03d801300e400fe01dc011018c010802880dd00e2026406400db818f032204dc011801803820670096016302b4040802401aa⟩, ⟨0x37ae26412403c015008003881a00ce029,7,0x1a00cb00c002b405b4027013b⟩, ⟨0xdb389904901ae0b804001f20f006783041700a305001c40d0067027010006c02e,14,0x41809d033a057405c809900cc01a409a015a027604e80960194⟩, ⟨0x1b67d4d89904901ae0b804b825010007c83c01820b805182800e2067027010006c029,30,0x880146012805740088002022402640218001016802d802080b9008a01c80e380bc025404b409a0191026e056809d004e00ac015c09d812c⟩, ⟨0x1bd7cf303c010c067,49,0x99016c03c802f8073039005d80c1009f0250071406a80d70200071803f80f6004600880130018022c07040dd01b9027003880c801b700ae0158027019c027404ec024012c035405b40b2016301c603900990134032204dc081015a⟩, ⟨0x19e612c05c01e0086034019c0c004f,44,0x1a200800ba0018007e04300cd8147021c054c0a18142014602d407c80f00150040002f807301800414089810a025204b40c9807501d8037806f818e0320056009900e4019a03380e48057020404fc0c5015a⟩, ⟨0x3580fd066830415a0a3,7,0x4300a18142025204b40a3810e⟩, ⟨0x1bd6db28a804b024808003e41b00cf060828c1400860300138098040,24,0x22005140a3015e0396044805a01480134060c0bb0172030e06140c200d3016a0414095012d0268033809f818a⟩, ⟨0x6f584b02480b803c01460a004302040d00670300138040019,31,0x61806a017702aa067406e00b90398008005180f00150040008280e7026603840ad00ec01bc037c0c60136031c064006680ce017c056009900e4⟩, ⟨0xdeb6d976142a012c09201f20a305002180c004e0260100040019,9,0x1cc004002f80a700a3031c064009a00ce⟩, ⟨0x6f584b02480b803c01460a004301a00ce0600270100040019,37,0x14000ca05200a2811200cc01bc03900e500c803e007f8135039c053805181050268039c09980e1031c0640067013f0314056805f01580264039003001cd00ae03b006f00df⟩, ⟨0x19e612c05c01e009804301a00ce060,21,0x16602c4016c0ce0027009004b005500ab039e073400c003f022c056809400ce0392015c08101ca⟩, ⟨0x33cc0f0067826410c067030013005a019,34,0xd200af018c031c015802e005e041c07a019c02c2059402d802902b4033406700b50194032405400a3031c06400ac013201c803b006f010201be04140e4819b⟩, ⟨0x1bd6054828c13208604001a00ce020,22,0x40008701f005b804300ff02ca01f804280f7011a00f008e011d01e804b0082818e0320056009900e4⟩, ⟨0xcf309602e00f004301a00ce060,55,0x1e4028008d01fe00d807c004400c80240072819d02ec06140c200d302ae04ac02481d2003c074406500b50192018005400400146066c0e800be0394041409a00e70266038407600de01be063009b018e0320056009900e4025003380e48057020404fc0c5015a⟩, ⟨0x37ac0a304301c40d4069,7,0x3d002380e600ac04cc0c90195⟩, ⟨0xdeb0960280086040010407002d,2,0x2d80ab⟩, ⟨0x1bd612c05e02800a905182180e2067,26,0x438080010c01f8042813c0206028c0ea80f801fe03bc07b8104011a03d00960105031c06400ac013201c807500708057⟩, ⟨0x33cc25807802180ce060,52,0xf603400bc817e02fa01d8047808a0112020803f011f02ae01440cb80a80256028c0cd801c004e02340ce004903ac059c0b7016102d805a809f81d303140414089810a02b404d80c7019002b004c807201d401d8037806f810201c2033406701c9⟩, ⟨0x33cc0f005482180ce041,15,0x748055003d03a8038407781040258039009900ec01bc040806f81c9⟩, ⟨0x19e607802180ce060,41,0x16202de0694043805801000254043007e0290021408b013c0206066c05181d801f003fc07780f70208023407a012c0276012c0eb8105031c06400ac013201c8075007600de01be072408100e1⟩, ⟨0x19e607802a410c067,32,0x6005c0043015f010a00c406c813c0206006005181d203b003d0096018e0320056009900e403a8038401f00d803b203b00e480de0204037c0828194⟩, ⟨0x6f5b7262580b803c0100071034019c0a0029,5,0xf800aa01d003a815a⟩, ⟨0xcf303c010c067,66,0xd8125022a0310090010800f801ec00c817802e202440490094011c017407e008a0112020806d0051009800e409580a30336007000f0027011a05a40b38161007005ac0b6016a03b6036c02b8049027404ec0ed00d8018a00f80ec81d4031c06400ac00ec026c072408280e101c8040408501130264037808100df⟩, ⟨0x1bd6cf309602e20a804302000fa071034019c082039,53,0x125024003100a6807c00f605fc0a8815902f004c00978091012805300ad808e019403ec095805d014801300558136031c06400ac013201c8015c07880c5019c04c40ee008d003804fc0c4001e004e012408100fd01f404140b0816a02ce05b00b4816b⟩, ⟨0xdeb67984b0171054021810007d03881a00ce039,41,0x5000600380008041008a01b40bb01820140013405181dd02c205b00b5018c026c00f80c7019002b004c807200570012013806280ce02620770046813f031000780138049020403f407d0105⟩, ⟨0x6f5b3cc258054021810007d03881a00ce039,35,0x20803600510256028c093018202ec067405f006f018201c803181de01fa03e808280ce026207700c60136031c06400ac013201c8015c046801e003a009c0248102⟩, ⟨0x6f5814608603e0104072029,3,0x2080448051⟩, ⟨0x37ad9e612c02a010c08003881a00ce039,38,0x8b8120010404340be004f012e060003c00a10136028c0f0015c026a051007f80f901f0077c09f81880038007400f0027011a041409881dc032606380c80158026404080720049⟩, ⟨0x1bd6cc68a842c010007e838019a0c105b828c14008604001fc0a0040,15,0x46c0be00c7030000b40a50116003c062409f80990296033809a80ff⟩, ⟨0x37ac20c0ba05702900fd07c83c419a0c605c02a01460a003e01e00e20680338184098040,32,0x3e00c805680b3015800b001500b00130045800f0189010204fc03c009901c604d0073813301c204c40c9018b01e2053c051818e0320056009900e4⟩]
def os : List (Nat × Nat) := [(424,0x6f5f58e0f006703001720a905182180ce040), (425,0x6f5f58f9e607802e410c067), (426,0x37af9e607802e410c067), (427,0x6f5f58c26412403c019c0b805a828c0e20680338104040008), (428,0x1bd7d4d66341e00b805b82d414609903881a00ce04f02080c0040008), (429,0x6a684c82480b803c01c20cf05c02dc16a0a304c8248114071034019c09c02e), (430,0x353417009704a01e00cf05c028c13209204502040e20670270104072029), (431,0x6f5f58d98d07802e014609904902280e206702080e4052020), (432,0x35359e615009201700b705802b41460a004c813806802e), (433,0xdebec2b47d9e6cc683e41700b7056828c13c09903380d0052007), (434,0xd4d04b817e0b704f80a804c00e), (435,0x6f5f615a9acf3663454024807c82e016e0b0056828c1400990338138068029), (436,0x37afb66d856b1b3cd98d07c82e016e0ad051827c0ce04f02080d0052018), (437,0x37afac6cf366341e00b8051819c082029), (438,0x1b93d4d05c01f20f005c028c14006702000e4052019), (439,0x37afac6cf303c010c067), (440,0xdc9ec2f5359e60b803c01700a303380e4052019), (441,0x37afa9acf303c010c067), (442,0x37afb0b07802a01460710338104072029), (443,0xde0e8484b017008003c01c20d8067828c140071034019c0c004d), (444,0x6f5f783a9b13209202000f007083601800a805182801320710338138080029), (445,0x6f5f6cfa9b12403e41e00e106c03001500a3050026410c0710338100068029), (446,0x6f5f3cc0f004c82180ce035), (447,0x68f82000e106c034019a0b8056828c13a09904902280c0034), (448,0x37afb67d4de8fb3cc0f907803841b00cf05c02d414609904081c40d006703000d0040014), (449,0x37af9e6078026410c067), (450,0x6f5f591a9b13209604900f006702b40e206802600b4040008), (451,0xfd07c83841b00cd05a82b4140060), (452,0x37afb67d4d89904b024807c83c01c20d806002dc16a0ad051828010c071034019c0c004c02000c0040008), (453,0x6f5f3cc0f006002180ce060), (454,0x37ae26412403c015008003881a00ce029), (455,0xdb389904901ae0b804001f20f006783041700a305001c40d0067027010006c02e), (456,0x1b67d4d89904901ae0b804b825010007c83c01820b805182800e2067027010006c029), (457,0x1bd7cf303c010c067), (458,0x19e612c05c01e0086034019c0c004f), (459,0x3580fd066830415a0a3), (460,0x1bd6db28a804b024808003e41b00cf060828c1400860300138098040), (461,0x6f584b02480b803c01460a004302040d00670300138040019), (462,0xdeb6d976142a012c09201f20a305002180c004e0260100040019), (463,0x6f584b02480b803c01460a004301a00ce0600270100040019), (464,0x19e612c05c01e009804301a00ce060), (465,0x33cc0f0067826410c067030013005a019), (466,0x1bd6054828c13208604001a00ce020), (467,0xcf309602e00f004301a00ce060), (468,0x37ac0a304301c40d4069), (469,0xdeb0960280086040010407002d), (470,0x1bd612c05e02800a905182180e2067), (471,0x33cc25807802180ce060), (472,0x33cc0f005482180ce041), (473,0x19e607802180ce060), (474,0x19e607802a410c067), (475,0x6f5b7262580b803c0100071034019c0a0029), (476,0xcf303c010c067), (477,0x1bd6cf309602e20a804302000fa071034019c082039), (478,0xdeb67984b0171054021810007d03881a00ce039), (479,0x6f5b3cc258054021810007d03881a00ce039), (480,0x6f5814608603e0104072029), (481,0x37ad9e612c02a010c08003881a00ce039), (482,0x1bd6cc68a842c010007e838019a0c105b828c14008604001fc0a0040), (483,0x37ac20c0ba05702900fd07c83c419a0c605c02a01460a003e01e00e20680338184098040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 424 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x28e1444a124f7256928c93248f244120c90445920a103c7b63d91eb0f4879c3c61e10f0074e3811b70db46d836a1b38d906ae34a18f8c6062c30d1858c085fe2b61480a304301a00c605ac2d01510a7852028413e087840c1c60af057026c1340700318180060011 else (if page<2 then 0x444221d0f0870435219907082c411a07d0188013fd9fa8fce7e63e99f48f967c83e21f0cf247903c69e30f1076d3b01d7ceaa7503a51d00e7a7373989cbce2a7123809af4d2e693333994cc6862b3141898c145f72f917c4bdc5c72e31690b0a55f2ad9554a4a520 else 0x6283135898c4a5ff2fd97d6bdb5e72f316fab5b5882c095e8ae356f2b4d532a75530294948ea3651628a142ea0a50027f53f89f54fa27b93da9e14ec27553989c54dca6bd33897a4bca5cd2e29614ad253129694349da4c125a92648da36d1928c8463230916c8a8)) else (if page<5 then (if page<4 then 0x80c405e02d012808c04201d00d800bfbdfd0fe17e0bef9f78fa77d1be5df28f927c4bbfddf8ef27663aa5d44ea174f3a71d28e917353985cb8e59712381dc0adfb6fa36fdb7cdb56d63661b04d806bfb5c5aded586abb4c1a24cff67db39d936c8463d31e58b2c58 else 0xa0c4fa27c33e09eb4f3e7573799bc4dda6e73729b84dba6db3699b44d9e6c33609af4d766b934499c4c8e64131e9894c025ef2e496fcb625732b8958caaa54b29e94eca524df22e906c7d23e31e38e6c6fe35f19f8cdc6563091778bb44b60bd04e825411205f01f) else (if page<6 then 0xb9b5cd6e65731b97dcbae5972bb91dc8ae4171db8e5c6ae036e8b73db9adad6d5b6a5b4ad7766bb3559a2ccf63fb15d8a2c4f618b0b5812beb5f4af9d7c2ba75b2ad756a6abb559aa8552ea77528a70535e991487a3f51ee8eb460a28510e87f434a17d0aa83d41d else 0xd426a034ffa74d36e9ab4cfa66d2de94f49fa41d2068774399d1c45e17706f835bf65faefc37e0befdf7afb57d8be6df2af8b7c4bcade52f27791ba4dd1ee8b744))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 20, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 404) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg404 : ∀ k : Fin 2, 6172 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 6226 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (404+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 406) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg406 : ∀ k : Fin 2, 6226 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6310 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (406+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 408) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg408 : ∀ k : Fin 1, 6560 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6619 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (408+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 409) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg409 : ∀ k : Fin 4, 6673 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 6732 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (409+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 413) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg413 : ∀ k : Fin 11, 6732 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 6789 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (413+k.val)-6732) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 424) : 6732 ≤ seedRef (i) ∧ seedRef (i) < 6789 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6732) := by
  have h := origin11Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6732 ≤ i) (hi : i < 6789) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6732) := by
  simpa only [show 6732+(i-6732)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6732) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6789, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs408 : i < 408
  · by_cases hs404 : i < 404
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs406 : i < 406
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs409 : i < 409
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs413 : i < 413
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
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12]
  by_cases h : i<6789
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6789 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6789) hj
    change Sat f (wantedMask (i-6789))
    rw [q]
    exact outGood f good _ hj
