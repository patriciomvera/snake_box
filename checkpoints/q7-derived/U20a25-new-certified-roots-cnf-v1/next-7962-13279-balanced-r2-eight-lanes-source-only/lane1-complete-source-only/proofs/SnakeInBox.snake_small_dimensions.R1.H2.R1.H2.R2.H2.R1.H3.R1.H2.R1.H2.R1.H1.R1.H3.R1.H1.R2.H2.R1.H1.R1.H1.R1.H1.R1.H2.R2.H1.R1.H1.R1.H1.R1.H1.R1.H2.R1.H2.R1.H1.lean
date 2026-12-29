import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x82408802400a0030010005, 0x83408802400a0030010005, 0x69b022004101f80e804001f00d8044010005, 0x119035012008203c01d00c005c02d00e8044010005, 0x4640e406a03401680b00500248048010005, 0x4640f807001e00c005a02000e8050010005, 0x334409c04c02400b80580208080010005, 0x19a2088027012006102480c0010005, 0xc8044012005, 0x248044012005, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0x11401a005, 0x23805c0208074022005, 0x4a00ce03701800a4022005, 0x19d008c03841820a101c00dc022005, 0x26005, 0xcd1026007c03b01c00dc04001f00e8058028005, 0x8e018409a03c0100074028005, 0x10a01e40ca03c01c00c8028005, 0x6402a005, 0x7402a005, 0x35e99a208c03cc0920410100074032005, 0xcd104601300580248104040005, 0xa404a005, 0xb404a005, 0x19404a005, 0x26812408a005, 0x32812408a005, 0x21c04e017007801e006, 0x4400600200088038018008, 0x4400a00200088038018008, 0x44008202f00f8044018008, 0x4400a00300100044018008, 0x8801c40920410100044018008, 0x880140082029010004401c008, 0x4400a0030010004401c008, 0x8c00e003e01b00c805001e008, 0x4600b002000c8058028008, 0x4600b00380100064028008, 0x4600c20490208064028008, 0x19a2125046013006001c007c028008, 0x4a00700300148098048008, 0x4a00d003801800a4048008, 0xa403200ce0580280124088008, 0x5200d0058028012408c008, 0x41806a01d00b805800a, 0x34d800b, 0x4700b803c010007402800c, 0x4700b6041010007402800c, 0x8300d803c01800b404800c, 0x8500d803c01800b404800c, 0x33a024a10280f807402000f807002c00e, 0x17807c02200f, 0x28813c02200f, 0xc405e00f, 0xfc05e00f, 0x65d8120010, 0x19d0125047814209d030813c032011, 0x3880c405a011, 0x3880c405e011, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x288134092011, 0x28813c092011, 0x308144092011, 0x388144092011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x8140e405a02c8124032012, 0x40a07202d01580a8012, 0x23208003c819c0b003e01c00dc064016, 0x8140ec05e02c015c08c016, 0x1b807c032017, 0x2b807c032017, 0x12e017, 0x6688130018, 0xe4052019, 0xe406e019, 0x104072019, 0x1e4072019, 0x1a6c0a0024010004101f00f0074019, 0x308164092019, 0xdd503e01e60ea06d01680b2019, 0x3c81840b2019, 0x132019, 0x49601a, 0x19d0060828403c01c, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x1f407a01d, 0x3081740aa01d, 0x3081740b601d, 0x3e81840ba01d, 0x13a01d, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x12505001c008001d80e0060020, 0xa0030008203e01e00e0060020, 0x50018008002080f8060020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x142021, 0x1a40ce027, 0x1a3e053821c05c028, 0x34d80c105d02c4074028, 0x69b0150028, 0x104072029, 0x348194092029, 0x34819c092029, 0xd3600e805c02c, 0x67f015802c, 0x5e02d, 0x10407a02d, 0x3e81b409a02d, 0xd36010407a02e, 0x68f815c02e, 0xd1f06d81e60a9043810407e02f, 0x60810407a031, 0xec06e033, 0x68f816c036, 0x4ce036, 0xfc076037, 0x5e00f20650308124082038, 0x5e010007903a019c0b0038, 0x5e010007903a01a00b0038, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x10407a03b, 0xd2002b815803b, 0x674049603b, 0x17a03d, 0xd360284132040, 0xe004001820be05e02e0160040, 0x494040, 0x36a1b21d7a05e01e608003c81a00b0041, 0x4081e40c2041, 0x4081fc0c2041, 0x6082c4142041, 0x6082e4142041, 0x6082f4142041, 0x6082fc142041, 0x808304142041, 0x92c182041, 0x2c8144092045, 0x1a40ca045, 0x33815c092047, 0x1a40ce047, 0x1dc0ce047, 0x6a68190048, 0x3081640ae049, 0x5e010007903b019c0c2049, 0x3c81a40ca049, 0x3881a40ce049, 0x3c81a40ce049, 0x192049, 0x27e13303e80c004c, 0x2d807c03801b40c804c, 0x1ac60e607281d80dc06d031011804c, 0x6b1819804c, 0x27e133092c1f404c, 0x6b1819c04e, 0x4fe04e, 0x3f81840be04f, 0x19d00b0038013008003c81840bc050, 0x1ac606702400c2051, 0x1a2051, 0x1af406b03500ac054, 0xd7a03cc0ac054, 0x3e81840ba055, 0x1e40ea055, 0x3f81840be057, 0x1dc0be057, 0x5e0100079034019c0c2057, 0x3c81dc0ce057, 0x2f008003c81d80d0058, 0x1b2059, 0xd916bd41b405a, 0x674049605b, 0x4081f40c205d, 0x4081f40da05d, 0x1ba05d, 0x1be05f, 0xd9103cc1c0060, 0x998494060, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0fa061, 0x708364142061, 0x92c1c2061, 0x36a1b2107303900cc064, 0x3c81c40d2065, 0x1e40ea065, 0x1d2069, 0xdbf6c841d40e906482a40e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x34d806b, 0x1da06d, 0x6ea3642072, 0x6eab646072, 0x1e6073, 0xdd56df41f0078, 0x1f2079, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x202081, 0x69b0124086, 0x23c112087, 0x25c112087, 0x6482a4112087, 0x1f908003e41d40e806c02f81700b705802a412c087, 0x13306d81ec0b705902a412c087, 0x26610e83a81cc0e405b82a412c087, 0x6a01d00b805802a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0x3500e805802a414c088, 0x11883a01700b0054829012408a, 0x11883a01920b0054829812408a, 0x34d808b, 0x8901d80bc05802b414808c, 0x50827413608d, 0x8741dc0be05802bc14c08e, 0x3400e00600284130090, 0x2210ff07782000ff07d03801b40d606a02f813c092, 0x1e6093, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x4380d4050826c130095, 0x22506a0270130095, 0x274132095, 0x508274136095, 0x7601c00d906b0350190098, 0x7601f00e006c83581a8098, 0x60828413a099, 0xce80384142099, 0x49609a, 0x5e828413a09b, 0x6e828413a09b, 0x5f828413e09b, 0x7701c00dd06d035019809c, 0x60828413e09d, 0x70830414209d, 0x30417a09d, 0x70830414209f, 0x7f830417e09f, 0x80830417a0a1, 0x2b41520a5, 0x17a0a5, 0x21c07c83d81d00d805c02c01520a6, 0x7882c415a0a9, 0xd1f03041620a9, 0x69b01720a9, 0x7c83c41d20a9, 0x68f815c0ac, 0x3f417a0ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7c02000f107603a017e0af, 0x3bc17e0af, 0x7883bc19e0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x1e60b3, 0x4ce0b6, 0x7e01fa0f907b03601820b8, 0x7e02000f907b03d01920b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x3e41820b9, 0x67404960bb, 0x7f01fa0fa07a03b01b80bc, 0x7f02000fd07d03d01b80bc, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x3fc10007f83cc1bc0be, 0x4940c0, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x1c407203501900c5, 0x7c83a41b20c9, 0x7883b41a20cd, 0x7e83b41ba0cd, 0x7f83c41de0cf, 0x1e60d5, 0x1e60d7, 0x3f010007c83d81d00d8, 0x1e60db, 0x7f82000ff07d03d81dc0de, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x1e60eb, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6d3b6420f3, 0x40a10f, 0x41810f, 0x408111, 0x410111, 0x418111, 0x422111, 0x42a111, 0x408119, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x41211d, 0x41811d, 0x40a11f, 0x408129, 0x41a129, 0x428129, 0x418141, 0x428141, 0x41a149, 0x422149, 0x418161, 0x41216d, 0x428179, 0x4481a1, 0x4381a9, 0x44a1a9, 0x4621a9, 0x4401b7, 0x4621b7, 0x4481c1, 0x4621c1, 0x4601c5, 0x4601cb, 0x4601cd, 0x4381d9, 0x45a1d9, 0x4601d9, 0x4421dd, 0x43a1df, 0x4521f1, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x4481fd, 0x4601fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x3755b7f, 0x7c83cc1d00d805802a414c088, 0x36400f3, 0x33f82310a003cc1800ba05c02a414209b02080dc06001f, 0xce808c41ec0da06c03001740b805b82c81520a604d8264120087, 0x34d8140040010406e030010007c02200f, 0x47007602000f8074022005, 0xd3602e816c036, 0x11104001fc0fa07203881a00a0030, 0xd1f03c41820b1, 0xd36099c4960f304c0104052020, 0x8941e60e806c032418c088, 0xdd569b01e60d805081e0090011, 0x6eab4d80f305081e4052011, 0xd36092c28008002080e0060020, 0x82408802400e8044010005, 0x69b04940f306c02a4142099, 0x1bd6dd569b01e60d80508264120048, 0x7f02000fd079828413a09b, 0x1976125850022010e04801040700300100074010005, 0x37adbaad36092c1e60d80508240090041, 0x37adb7ed3603cc1b00c905802a414209d04d82040f2061, 0xdbf69b347c22508803cc1920bc05802a41280610180080022008]
def ts : List Step := [⟨0x6eab4d99fc11208242f00f305e02c015208c04001e40e805801c0050022008,29,0xea021c0414055007a001c003400100ce0138032800e80c90110021c09a0135027605e000000db01de03400bb00d1026c04e806a00d5⟩, ⟨0xda86bd040a17807982000f2075030816003e019,15,0x13404f00b80172013c03500c90164032c05a812e025e04d009a8178⟩, ⟨0x1bd6dd569b04960f306c03241820a104e81e4032011,48,0x1ca03980c0815701980634044018e0316030802e80eb0200040403280d002ec034406f00fa0178035006a8173028605100aa01470054016005e813101ae04d8038801700aa002800000db01de042403a8183011404740468172⟩, ⟨0x6dfb4d9a3e11284401e60c905e02c01520940308080022008,20,0x1cc0334071803e021801e8082818c01e204d809b811502f0034408500de01b603bc0b98157⟩, ⟨0x37adba908e030417a061010007402800c,5,0x6401b000cc090808e⟩, ⟨0x6dfb4d9a3e11284401e60c905e02c015209c04c0184040011,10,0xc800f3025c0028028817102e4000006d80ef⟩, ⟨0x4700fa061010007402800c,3,0xcc0320061⟩, ⟨0x1bd6dd569b04960f306c0284120048,75,0x2b8010003f015e0088012004901b20338094012501b0064c06d009002b606480c880c2020403f4033005f001801780c78109011206280a90141029004f00a281460288050c015008a00b0047404680bd01f404d8098813b01a605e0068800102ec01c405001750274035006a80d7021401d40c180550304005c0050051030e000006d80ef007805c00b88172⟩, ⟨0x1bd6dd569b02000f306c03241780b0054827013009003c8184082020,44,0x1ca03a00c0816d02dc033008f809201b002f00aa006400c603000a38008005401640498131026e04e4069817801d2035006a80d002ec034409b00de00aa005c00500510000036c077803c02e001780b88172⟩, ⟨0x1bd6dd569b01e60d80508270120048,49,0x5006201000118014028201a00270145028c0198009010201080308061819500c0003002f00d1006401c405001750274035006a8075030601540c10017001401440c3800001b603bc01e017002e205c804c8097012a048c0488194⟩, ⟨0x36a1a6c08c83cc12008003c816008203e01e00dc032016,15,0x32402600160104015809a013502f0015400b800001b603bc0a78147⟩, ⟨0xdeb6eab4d80f306c0284120048,43,0x5ec01b80810116065c0a78147028601a0027002a010801640498133018401700800065032c048c04881940014005c02a8051030e060800000db01de035006a80d002ec034409b0071007805c00b88172⟩, ⟨0xda805e02900f303c81840b00500248104070008,10,0x4f8030014402940648086012604d009a8178⟩, ⟨0x36a1a6c07981e40c20500248080032008,25,0xc90146029400300bd012206640aa0151028e0518015005501aa04d009a817802e4034400980170000036c0778057⟩, ⟨0xd36092c4121a806082e010e0690328124028011,18,0x82807a01c4003403a0075000401dc04e001d001600000b9808a023a02340b900cc⟩, ⟨0x3755a6c12584641f20f306c01600a00490200080028011,61,0x12b02280440088809000fe041801d00e20248008801200aa00e801d4067000f003c01e0052002f0192066c0b2815c02b005a40b58119019805040a88006028c051009a0135026e04e009d8178002603400bb00d1026c04e806a00d5014c002c00000db01de02f4045011c011204740468172⟩, ⟨0x37adbaad36092c1f20f306c02840b00500248100032011,62,0xbf0024007c003403d010501e0036406700d80208049c06d010b0198045c08d015901e4041c0b300e001c20390041808400e801d4028005300a400a4015019c0238022409b012e026804d409b8138022a04ec069817801aa03440bb00710016016800b800001b603bc07d0173011404740468172⟩, ⟨0x37adbaad36092c1e60d805082400c2019,44,0x1b404c00c201680198053c0aa8006028e03b4020002b013401500ce80c8011a02f406a81380026016800b805701ac0668022800b007805c00b881720000036c077819800e203400bb00cf01a204d809d8178⟩, ⟨0x69b041811006082840a004101d0044010005,12,0x700170018800c001a009c012004002e403440190071⟩, ⟨0xdeb69b04942210ff0778280110079828412006102480ec070030,27,0x25006c806b01dc040007f8009025c04c4097813901a605e006a8071001600f00b8017102e4000006d80ef013202600918091⟩, ⟨0xd6369b049411e08e03e41e60f107403601520a103080ec032011,38,0xbe006600bc040801e81330158045808900df01d8037406e017701c6023008280e7026c05d0074817102e4000006d80ef00e2026004a816b02cc046804c8137027002580918091⟩, ⟨0x6b1b4d824a08f04701f20f307883601520a103080ec032011,2,0x8581a1⟩, ⟨0x1bd6dd569b01e60d805082400c2019,54,0xd100ce008401040d0019f02de05900b38166029e05040a4014a023405140a381460288050c04b0099005601500918091033c03580cd0017026e04e00ba00cf027605e0068017601a204d809d00d401aa01c4005800001b603bc0228198007805c00b88172⟩, ⟨0x36a1a6c12503cc1b00a104c82400c2049,33,0xc90022007c0a60002028004fc00600180012006c02f0084008401d407c0133030c048c09a013502f005d0005803c02e005c400000db01de03e40b9008f⟩, ⟨0x1b5009403cc09203801800a4048008,8,0x19201dc039002e005a04d009a8178⟩, ⟨0x36a1a6c12583cc1200500248104052020,28,0x7000c402e800d03120090013014e028404f00a6014d0296069403b001b01a200c8005800001b603bc020008d007805c00b88172⟩, ⟨0x674049620c04801a80c20490180080014005,15,0xe0018805d001a01940138024001205000058045007805c00b8808d⟩, ⟨0x1a6c125844012006102480c0040005,15,0xe003c805d001a019401380240012002c022803c02e005c40468172⟩, ⟨0x1baad3667f02800f306c03001780a904a018408203a01800b004001f,20,0x23403580b3809301b403c0036810500ce01e803c81370270045406780d1026c04ec0bc010a⟩, ⟨0xd3667f046214007983601800ba054829814209b04c824006001f,11,0x5f40bc817a026204e008a817201b603bc047810a⟩, ⟨0x1bd6dd569b01e60d805082400c201c,65,0xd800fa0478054812902dc057c0af015d03540348039803600f8003400e007b035203f007580fb01e8017802e812e026204d009b813901a605e009d00d401aa029807d009a02e6022808e8075034c01140a7814203500100046808f007805c00d20051034605c40b900d002ec034409b019800e2000006d80ef⟩, ⟨0x1b5010a08242900f303e01600ae05002601240780300168074022005,15,0xc0052009d0150032400f8185006c007009a013502f0002c0a9800c⟩, ⟨0xdeb6eab4d80f306c0284120061,77,0xd60234024c06d006d010005a00ad016d02dc0478087810d00f401e40d600a10096036005500620180064c00a801000c0003000c01ab029e05200a1013f027c06a00a801a7021401d40d301730114010004d011d011a02f40d2008f00a2068c0228137027004e40698032019e04ec0bc00130000036c07780d002ec034409b013a01a80354038803c02e005c40b90198⟩, ⟨0x3645a6c08883cc092041010007403200c,14,0x5e0019006805140a40140027e04c40b88172002e000006d80ef⟩, ⟨0x6c8b4d80f3070828409204101800bc03a011,26,0xc81450178053805e806c0246040801d8066004604c402a0060004206b802880f902e205c8005800c0000036c0778071⟩, ⟨0x41a05102480e004802000c8030010005,5,0x9b0054000c0a28017⟩, ⟨0x6c8b4d80f305082400c004902080e806001d,42,0x5f800702f600b00100189002000d409e8149029c06c000e008400f2029c0d780ad008600e40108025004806b8030000c02720004038800b007805c000b800001b603bc02a005101f203080b88172⟩, ⟨0x1a6c088030008203a018008003e0190088030010005,12,0x29e051c036002800fc00100108023002e015002d8123⟩, ⟨0x19a208882600e405a0248104040005,7,0x680a2804a028004f80098051⟩, ⟨0x3755a6c07982841200600248104074030,58,0x7500f10210041408500750300043805380ce015a01180220027007002a803d0079001c00340d901b302e6022807a80eb01f6017408e80bd01f4048c080005e036204d809b8139022a04ec0bc00d102ec04e8038800b007805c000000db01de014407c80c201a803540b88172⟩, ⟨0x67401c20a103000ec070005,16,0x280138042805e00cc021008001020186048c0468071002e014407c8171⟩, ⟨0xdd569b01e60a10480180092041,16,0x36801000da80540000036c077803c02e0014407c80c201a803540b88172⟩, ⟨0x6f5b755a6c0798360142090,17,0x5f00bc01980800102011204740468091036c03080d6819802e205c806a00d5⟩, ⟨0x19d012583841820a1,6,0x2f805e00cc04000810171⟩, ⟨0x6dfb4d824b0fc06a02320f907983040b00500248050022008,26,0x6700a40248032408d819b019800180a200d5026804d409b8138027605e0009800001b603bc06800d1026c02f40b9011c⟩, ⟨0x6eab4d824b07983801b20c104c0124040011,46,0x708083010801d4028005300a400a401501b901ac05a80ac019a02c205800b1004501ec0298097012f026804d4067813b02f003400bb00d1026c02ec045011d011a005c005005102e205c800000db01de030806a00d5⟩, ⟨0xdd569b02300f306c83241820ba01d0080032008,30,0x73015601c8038406f012a0106021003a007501ac0140029805200aa00a40150134026a033c0688136027605e005d808a002e000006d80ef⟩, ⟨0x6f5b6fdaf410e05801e60e006c83241820980350184040011,29,0xb3016802d803780700092033806c00d90248049809380da0236047009500f702cc058009b012e025e04dc09c013b01a605e006a80bb⟩, ⟨0xdeb6bd02c010107c83cc1c00c103081600a0020,13,0xb3016802d806c00d900de01c0093012701b4034c0bc00d5⟩, ⟨0x33a02050b003801820a104001f40e406102d01600a0012,8,0xd4012c02e00b400c801bc0380071⟩, ⟨0x6f5b755a6c10287f82c010007983801820a103e81680b0050,33,0x690158019809681030264048806080ce01b201b806280c6017c06f809b0138027204ec069817802e40344009800001b603bc0bb013a00e2030806a00d5⟩, ⟨0xdeb6eab4d82050ff05801f20f307003241820a104d81680b0050,26,0x9600fe0240047c090818801b006fc0b6016302ce04600de812e026e04e009c80d302f001c405e01310184035006a811c⟩, ⟨0xdeb6eab4d80f90798284120040,62,0x86010e0224044c08a016502d20460092017f019c02a80580049008e02c40e0011c025404d809b8138027605e005d80fa0114050c0b781bc02a405140dd800a0000036c0778051014006e80ba813a018406e0044808d023a02f005e809101a80354098808f036e00f00b8017102e401c40bb00d1⟩, ⟨0x6dfb4d824b11883cc1920b005481840a2011,16,0x1c8045807400ab019a02b40248047009004d809c817801d2034406d80ef⟩, ⟨0xd3668f84620e806482c0152092,9,0x10c01c6041407400e201d2036c0ac010a⟩, ⟨0x6f5b755a6c0798284120040,61,0x4b016e02d405d0088015e031006680cc0386070803a007502c401540c180f701ac07040a90154028a051c0a181bb014006e806101b8001402280448051023a023405e808f012204b809780cf01a204d809d81780026000006d80ef02ec05d409d00d401aa01c401e017002e205c805d81b7⟩, ⟨0x13309281b20a1,3,0x31c0618133⟩]
def os : List (Nat × Nat) := [(397,0x6eab4d99fc11208242f00f305e02c015208c04001e40e805801c0050022008), (398,0xda86bd040a17807982000f2075030816003e019), (399,0x1bd6dd569b04960f306c03241820a104e81e4032011), (400,0x6dfb4d9a3e11284401e60c905e02c01520940308080022008), (401,0x37adba908e030417a061010007402800c), (402,0x6dfb4d9a3e11284401e60c905e02c015209c04c0184040011), (403,0x4700fa061010007402800c), (404,0x1bd6dd569b04960f306c0284120048), (405,0x1bd6dd569b02000f306c03241780b0054827013009003c8184082020), (406,0x1bd6dd569b01e60d80508270120048), (407,0x36a1a6c08c83cc12008003c816008203e01e00dc032016), (408,0xdeb6eab4d80f306c0284120048), (409,0xda805e02900f303c81840b00500248104070008), (410,0x36a1a6c07981e40c20500248080032008), (411,0xd36092c4121a806082e010e0690328124028011), (412,0x3755a6c12584641f20f306c01600a00490200080028011), (413,0x37adbaad36092c1f20f306c02840b00500248100032011), (414,0x37adbaad36092c1e60d805082400c2019), (415,0x69b041811006082840a004101d0044010005), (416,0xdeb69b04942210ff0778280110079828412006102480ec070030), (417,0xd6369b049411e08e03e41e60f107403601520a103080ec032011), (418,0x6b1b4d824a08f04701f20f307883601520a103080ec032011), (419,0x1bd6dd569b01e60d805082400c2019), (420,0x36a1a6c12503cc1b00a104c82400c2049), (421,0x1b5009403cc09203801800a4048008), (422,0x36a1a6c12583cc1200500248104052020), (423,0x674049620c04801a80c20490180080014005), (424,0x1a6c125844012006102480c0040005), (425,0x1baad3667f02800f306c03001780a904a018408203a01800b004001f), (426,0xd3667f046214007983601800ba054829814209b04c824006001f), (427,0x1bd6dd569b01e60d805082400c201c), (428,0x1b5010a08242900f303e01600ae05002601240780300168074022005), (429,0xdeb6eab4d80f306c0284120061), (430,0x3645a6c08883cc092041010007403200c), (431,0x6c8b4d80f3070828409204101800bc03a011), (432,0x41a05102480e004802000c8030010005), (433,0x6c8b4d80f305082400c004902080e806001d), (434,0x1a6c088030008203a018008003e0190088030010005), (435,0x19a208882600e405a0248104040005), (436,0x3755a6c07982841200600248104074030), (437,0x67401c20a103000ec070005), (438,0xdd569b01e60a10480180092041), (439,0x6f5b755a6c0798360142090), (440,0x19d012583841820a1), (441,0x6dfb4d824b0fc06a02320f907983040b00500248050022008), (442,0x6eab4d824b07983801b20c104c0124040011), (443,0xdd569b02300f306c83241820ba01d0080032008), (444,0x6f5b6fdaf410e05801e60e006c83241820980350184040011), (445,0xdeb6bd02c010107c83cc1c00c103081600a0020), (446,0x33a02050b003801820a104001f40e406102d01600a0012), (447,0x6f5b755a6c10287f82c010007983801820a103e81680b0050), (448,0xdeb6eab4d82050ff05801f20f307003241820a104d81680b0050), (449,0xdeb6eab4d80f90798284120040), (450,0x6dfb4d824b11883cc1920b005481840a2011), (451,0xd3668f84620e806482c0152092), (452,0x6f5b755a6c0798284120040), (453,0x13309281b20a1)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 397 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1678b305622a913909c44ca25e125084842020710307e43c01a70d2864c31e1850c185f82ea16f0b685b02ce1650b185802be10b07983c41b40d806b83501680a9054029414009a04c024811808303801980ca064028813c09404701d80e807003601500a4048022 else (if page<2 then 0x2ec973cb7e5b72d696a8b2e5842c19604ad85482a094989c04b925c12dc94c4a024f123091447f23e11d88bc45b22c91588a245022491148524281f78f707ac3d51e20ef47743b91db8ed073837e1b10d846b23541798ba05ca2e31708b785ba2dc16d8b585aa2d3 else 0x46aa3451908b7455a26111888a444a2210e486d42aa14909083f41820750248113f01f7cfaa7ca3e49eccf607af3d71eacf4078f3c01df8ee07653ab1d1ce7a73c39d9ce8e7272b3949c84e307123821b6cd966c735b9ad0d526943481a0ccb065332918a0c0c5e1)) else (if page<5 then (if page<4 then 0x659b2b9936c9864bb2498eac6c635b1a1866c30615b0a1834c19607afb575cb865b42d45688b235912bb1574ab2558aab9534a9954c29b54d2a63515284941ca0a4f6a7a13949c44e1a6a134298e4c6a61130297b4a6a51126292348b244d21e90e48624111c68d9 else 0x7c3be19f04f807b73daded0f677b33d45e82f3678e3c4de0cef47793b95d84eae7543a21c90e4172038fdc7ae3c71ab889c2ee15709b845c1cdfd6fdb7e9becdf36f9377dbb2dbe6deb6b5b56daa6c7b639b16d7a6b9b571aaad48692b471a22cf366c333d970cb5) else (if page<6 then 0x929c92e3a31cd8dc469a34919b8b8c5a22a314b8a4451a28113e897c4ba25712a891448624111f88f44762290f387743b21d70e786d43521850bc85cc2c21590a4850c27e12b041812c065fd2fe87ec3f59f7cfbc7dd3e9df44fa17cbbe59f2af947c9be29f12f88 else 0x136f9b74db66d936b9b54d926c33609ae4d5a655315))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4458 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4458 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4458 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4458 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4458 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 55, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 375) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg375 : ∀ k : Fin 2, 4458 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 4515 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (375+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 377) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg377 : ∀ k : Fin 5, 4515 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 4582 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (377+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 382) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg382 : ∀ k : Fin 1, 4631 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 4684 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (382+k.val)-4631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 383) : 4631 ≤ seedRef (i) ∧ seedRef (i) < 4684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4631) := by
  have h := origin4Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4631 ≤ i) (hi : i < 4684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4631) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4631+(i-4631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg383 : ∀ k : Fin 1, 4684 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 4738 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (383+k.val)-4684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 384) : 4684 ≤ seedRef (i) ∧ seedRef (i) < 4738 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4684) := by
  have h := origin5Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4684 ≤ i) (hi : i < 4738) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4684) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4684+(i-4684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg384 : ∀ k : Fin 2, 4868 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4918 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (384+k.val)-4868) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 386) : 4868 ≤ seedRef (i) ∧ seedRef (i) < 4918 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4868) := by
  have h := origin8Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4868 ≤ i) (hi : i < 4918) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4868) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4868+(i-4868)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4868) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg386 : ∀ k : Fin 11, 4918 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 4976 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (386+k.val)-4918) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 397) : 4918 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-4918) := by
  have h := origin9Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4918 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-4918) := by
  simpa only [show 4918+(i-4918)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-4918) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4976, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs382 : i < 382
  · by_cases hs375 : i < 375
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs377 : i < 377
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs384 : i < 384
    · by_cases hs383 : i < 383
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs386 : i < 386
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10]
  by_cases h : i<4976
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4976 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4976) hj
    change Sat f (wantedMask (i-4976))
    rw [q]
    exact outGood f good _ hj
