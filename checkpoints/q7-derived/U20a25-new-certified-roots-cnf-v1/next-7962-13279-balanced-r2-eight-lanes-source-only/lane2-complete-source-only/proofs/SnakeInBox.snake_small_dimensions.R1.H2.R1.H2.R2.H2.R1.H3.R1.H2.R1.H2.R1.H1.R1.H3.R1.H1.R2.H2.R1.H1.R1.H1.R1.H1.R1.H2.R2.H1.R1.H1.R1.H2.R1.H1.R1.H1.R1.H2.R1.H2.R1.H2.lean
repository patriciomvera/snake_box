import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x4400600200088038018008, 0x334411804c024c0b004901c008002800a, 0x5a00b, 0x34d800b, 0x16807402200d, 0x88014008202d010007402200e, 0xa703380dc05e028013c08c00e, 0xa703380dc05e028013c09400e, 0x11e00f, 0x69081820b101700b0050010, 0x65d8120010, 0x28813c092011, 0x38814409e011, 0x3881840a2011, 0x4600b0038010006402c014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0xea015, 0x37afa6c03b01a00ce04101b80b8052016, 0x99c07e017, 0x6688130018, 0x334410006082f81700b0050027c13409604a024010c01c, 0x668813801c, 0x3e81840ba01d, 0x674013c01e, 0x2080fc06e01f, 0x60810407e021, 0x1b405a025, 0x5b80fc06e027, 0x34800c105880b8058028, 0x6c901c00a80430180074028, 0x1a6e05401ac074028, 0x69b0150028, 0xbc04a010007903380dc060029, 0x3c81a40ce029, 0x3c81c40d2029, 0x1a6ece880e805c02c, 0xcff674415802c, 0x67f015802c, 0x3881b409a02d, 0xd602d, 0x3e81c40da02d, 0x15a02d, 0x34859fd05b02b806c02e, 0x2080fc06e02f, 0x3f810407e02f, 0xd602f, 0xb801c40d80680308124082030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0x5c010007103701b00d0030, 0x60810407e031, 0x5b80fc06e033, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0xd2167fc16c036, 0x4ce036, 0x104072037, 0xfc076037, 0x3f810407e037, 0x6eac2fc0fe03c81ac082037, 0x99816e037, 0x5e00fa0790340160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x60810407e039, 0xd3668fc17403a, 0xd37690417403a, 0x3f810407e03b, 0xd603b, 0x17603b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x60820408203f, 0x3f81dc0de03f, 0x3f81ec0de03f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x5e00f207403881a00b0041, 0x2f007903b01c40ca041, 0x37560fc04001d00d6041, 0xda76c842f007903b01d00e2041, 0x6082c4142041, 0x6082e4162041, 0x5200d0058028012408c044, 0x18a045, 0x1bc0ce047, 0x1dc0ce047, 0xd4e69b4190048, 0x6a68190048, 0x38814409a049, 0x3881840a2049, 0x3881a40a2049, 0x3881a40ca049, 0x3881a40ce049, 0x1ca06d033019604a, 0xd604b, 0x19604b, 0xe603b01b80d0066831011804c, 0xd646a6c19804c, 0x38814409e04d, 0x3881840a204d, 0x3e81840ba04d, 0x3e81c40da04d, 0x92819a04d, 0xe703b81bc0d0067831811c04e, 0xe703b81bc0d0067832811c04e, 0xe703b81bc0d0067832818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x3881840a204f, 0x3881bc0a204f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x7081840b2051, 0x7081840ba051, 0x1a2051, 0x2f008003c81d80d0058, 0x7081840ba059, 0x1b2059, 0xd926bdc1b405a, 0x3f81f40f605b, 0x13309280be05d, 0x1ba05d, 0x5f810007f03d01d80dc05e, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xf004001c20de06e0360140060, 0x998494060, 0x7083641a2061, 0x7083741b2061, 0x70837c1b2061, 0x70837c1ba061, 0x6d4b6460ea03901a80cc064, 0xda86c8c1c8064, 0x1b40d2065, 0x3c81c40d2065, 0x3e81c40da065, 0x1d40da065, 0x1ca065, 0xda86c8c1cc066, 0x1bc0d2067, 0x3c81c40d2067, 0x1dc0d2067, 0x3f81c40de067, 0x1dc0de067, 0x1ce067, 0x1b50d9181e40e2069, 0x3c81dc0ea069, 0x36f9b4d07803a80e006a, 0x1b5107803a80e006a, 0x36460f807501e00e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0xda06b, 0xde06b, 0x34d806b, 0x3757ac8d4d86701c20a004e824c0e206d, 0x3e81ec0ea06d, 0x1da06d, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x6dfc1e4072, 0x6ea3642072, 0xd926b1c126073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x3f40fc07d836817407a, 0x3f40fe07d836817407a, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x34c0e605702a014e086, 0x38c0e606b032018e086, 0x126087, 0x4420ea05d02b815808a, 0x4620ea05d02b815808a, 0x12608b, 0x18c056027012008d, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x67827c12208f, 0x6782bc13e08f, 0x2bc14e08f, 0x2c415e08f, 0x3bc15e08f, 0x788304162091, 0x12a093, 0x12e093, 0x3300f90708280132093, 0x136093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x4420e907282f0170093, 0x358e0f907503a4192093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x60828413e099, 0x7c83841b2099, 0x8c41f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x70837419a09d, 0x70830414209f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x8841e80ec07403941880a4, 0x5882a414e0a5, 0x22107202b01500a5, 0x22c07202b01500a5, 0x7482c41520a5, 0x3941520a5, 0x2c415a0a5, 0x39415a0a5, 0x3b415a0a5, 0x39418a0a5, 0x7e01fa0f907403841920a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1ea0a5, 0x2c415e0a7, 0x3bc1ce0a7, 0x6082c415e0a9, 0x3041720a9, 0x3d80f007683901ba0ac, 0x15e0ad, 0x7883041620ad, 0x1760ad, 0x30417a0ad, 0x7883041620af, 0x3bc1620af, 0x1760af, 0x7f83c41de0af, 0x45210007f83f41e40f107503a01a00b0, 0x6dfb6461f008003fc1fa0f107503a01a00b0, 0x7c02000f107603a01a00b0, 0x7c02000f107703b01d00b0, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x3041720b7, 0xff04001fe0fa07c837817c0b7, 0x7c83dc1ce0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01920b8, 0x12507e01f20f4074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x9283f81fa08003f81fa0f907603041780ba, 0x30417a0bb, 0x7f83f41f60bb, 0xfe04001fa0f4078838419a0bc, 0x7f02000fd07a03b01b80bc, 0x7f02000fd07d03d01b80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07b03b81bc0be, 0x7f82000ff07d03b81bc0be, 0x7f82000ff07d03d81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083fc1c20c1, 0x8083f41e20c1, 0x7c83841b20c9, 0x43a0f207883a81d20c9, 0xe503681980cb, 0x7883841a20cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x3f010007c83d81d00d8, 0x7c83dc1d20d9, 0x22107903a81cc0e4, 0x36a5b2307903a81cc0e4, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x3dc1d20e7, 0x7f83e41ee0e7, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x34d80eb, 0x3f41f20f5, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae149, 0x37ae14f, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x44218d, 0x46218d, 0x44a199, 0x44219d, 0x45a19d, 0x46219d, 0x43a19f, 0x44019f, 0x44819f, 0x45019f, 0x45a19f, 0x46219f, 0x44a1a7, 0x44a1b7, 0x4381c1, 0x4581c1, 0x4621c1, 0x44a1c7, 0x4421cb, 0x4421cd, 0x4521cd, 0x4521cf, 0x4381e1, 0x4421ed, 0x4521f1, 0x44a1f7, 0x44a1f9, 0x4421fb, 0x4601fb, 0x4381fd, 0x4421fd, 0x4501fd, 0x4601fd, 0x43a1ff, 0x4581ff, 0x3345977, 0x33a19a3, 0x33f99d1, 0x34d99d1, 0x347d9fd, 0x34819ff, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36f9b23, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x36a5b2303c81d40d4066, 0x21d075030417c0ba058828013e093, 0x12804980e006002d014809803200a, 0x2000ff07d03b81c20be050027c134096, 0x19fccd104a02000f107703a01c20d006482e01600a605202801260300130044014009, 0x3841820bd04f824c0f603f, 0x6bdb58f9a204c024c0c205c01e00e004001d, 0x353610007503841820ae04f824c0f603f, 0x1ba9d36099c2000fa07083041780ae04f824c07e03a, 0x7d03a81c20dc06082f81780b104f8274126061, 0x1a6c02080fc06e02c, 0x8003fc1f40ea070830417c0bc05c02b013e093, 0x1c107082f81700a004f8264126061, 0x7d03a81b00c105f02f01700b1050027c132093, 0xfc04001f20f407283841920b8, 0x2000ff07d039c1c20be057828013e093, 0x11084001fa0e506e02f0170093, 0x6d40126073, 0x69b01c20c104f824c0c203f, 0xdd56df74d8093, 0x69b01e80e1060827c12603f, 0x37ada6c07a83841820be05b827c12608003f01d807803801800b805a026, 0xd20668843812807883841820b1050024c07003001700b404c00a, 0x1b7cd3603ec1ea0e106082f813e09304001f80ec06001e00e807003201800b805a026, 0x34d8128070830417c0b1057827c12603a01c00c005a026]
def ts : List Step := [⟨0xdbe69b02000e1060827c12603f,72,0x2f20490055805e0000003000580790008001400a800a00e4031c06100c4018a00200608146029c039c0c68167008804040be80bc01920328069801a01c804d4001816302c80598084811901ea04dc09c818a015e06180b900d702da03500b8818c031200d400e010802fe00b001d803c0072014004501870068010c026004d00a403840660051⟩, ⟨0x6df34d80e1060827c12603f,34,0x5a00560172027c0908120023e0638051016f01ae04d405300b2027a06280c4801c02fe00b001e003900a0042004501870068010c026004d00a403840660051⟩, ⟨0x34d80e1060827c12603f,78,0x6580ad002801080c3001000f80058050000f01120364014801b0100012c02500b8022802f40c5818d01ce05580a78142028605180a50148028e02dc06e818001cc048405c8188031e04f809e8139031404640590189005400d400e010902fe00b001d803c00a0042001c808a030e059000180a602cc04d40b48051017e032406500d3009a0130021803400a4038406600e4⟩, ⟨0x11088703fc1b60d304001fe0f9075037817c0bc05c02dc162093,14,0x6d012f01da02e809580f701ec0468066810c0178032406700d3⟩, ⟨0x4001fe0ea07083041780b805b02b815809f04981d00e203f,44,0x7000b0012802402c800580538029002e012c02500b80228012005e8180017e01340260052027c05d006a816a02d805b806b017001a805b40a1814701ba039806500e400a2022808400e1019805f00b58190⟩, ⟨0x10007f83e41d40e106082f015c09f04981d00e203f,41,0x132023804b005a812f026c036807700fd032405f006900c9019c05cc05700b002e003500b6816b0320034c0ad819101ce053c0b1014a029805340a40146028e037406600ca01c803980888051⟩, ⟨0x8003fc1f20ea070830417809f04981d00e203f,42,0x46010f030a03cc06d812b026c04c805a80b702340600080010101f6064c04501080322039c06900c9019c034c0708111028c056c0a3814d029805680a4014f02c4052806e80e6019803280720051⟩, ⟨0x4001fe0f9075038418209f04981d00e203f,61,0x8f00aa018c018805d00f0060c0450093025602a8084004b009406100bc010a017a02e005a817a022603f808c0119032805880ad015b029405200a380dd01cc014406900bf01940134026003400a4038406600e4027804f80ba00d502dc03580b980ae016005c006a016d02d606400698111⟩, ⟨0xe106082f413e09303f81d00e203f,35,0x59000b00250052005c0b4004b0094011405c017a0226038807f0118009a013009f017401aa05b00b700d602e003500b6816b0320011804500390078014807080cc⟩, ⟨0x1b52d91899849417e0be03a810007f03e81e80ec07403901c40d403c,7,0x2680478081012601fc025804a⟩, ⟨0x10007d03a81c20cd06082f81780b804f8274126061,9,0xe7029e05f80a200e301b0033006480e4⟩, ⟨0x8003e81f20ea070830417c0bc04f8264126061,6,0xc100e701be06040720111⟩, ⟨0x6bdb58f9a204c024c0fa06101e00e004001d,2,0xbd8017⟩, ⟨0xbe02000fa074038818409a03c,3,0x124036006b⟩, ⟨0x6bdb58f9a204e026012607d03080f0070020,2,0xb019a⟩, ⟨0x8003f01f20ea070830413e09303b01d00e203f,54,0x3c0049006400a4012016403380660034019b033201f403f004f016e065c05c005500a2034800d004d0098010c01a013c027c04fc0ba016c02dc03580b980ae016005c006a00d302220118016808a007200f002900e10198065805c819501aa05b40b58190⟩, ⟨0x7f42000ea06082f81780ba05c028013e093,5,0xe702ec05400ae8160⟩, ⟨0xdb03e41ce0be05c02dc126036,4,0x6e042c06500ce⟩, ⟨0x2000fe07e83d01d40dc06082f81780ba05c028013e093,21,0xc601ce02f807800c101b805400a5815c016c02dc08b011701a402fc06480ca019c0384066019e⟩, ⟨0x2000fe07e83e41e00ea070830417c0bc05d027c126061,20,0x1f403c007a011201b6056c0ab814701ba02380d0019e0192032806700e1019803900888136⟩, ⟨0x6d4b64610007c83d01d40e106e82f81780b8050027c126061,14,0x960131019e0440087815a0290051c06e808e0118033006500d3⟩, ⟨0x69b433e10007e83e41d40e106e030417c0bc05702b014009301c00d805c020,51,0x4000b0014000200080b2005d00f800980b280f2021c00ac076019f01ce032c075012c01b2053c0ad014d0284061406d8143029405200a380c9019c0384066013802e803540b980ae0160034c0b5016c02dc03580b800d402da05ac0888136⟩, ⟨0x4001f20f0075038418209f04981d80e803f,45,0x7600e20204072808201ba068c0d1017c01fa04040d08136033a06580450039005a00f005c819502220144065001a009a010c02900e10198039006b013f02e803540b980ac015c02c00b800d402da05ac0c800d3⟩, ⟨0x2000f0075038418209f04981d80e803f,43,0x5580a3008701ba039801e8039011401dc03c8032014a0290051807c0080010805681a400a2032802680430068014807080cc01c805c409e013d027e05d006a80ac015c02c00b800d402da05ac0c800d3⟩, ⟨0x36fdb230b803a810007903881b80a0030,5,0xa3013a02900188032⟩, ⟨0x3591a9b0e703b81bc0ca04701c40a204d,4,0xde01c40348079⟩, ⟨0x4ce19f08003f41e80ea070830413e09303c81c40c803f,68,0x4e00740180021013a023c05180a5034c069c0928068024e06140758100018c03e005e80450228060007700e601ce036c05c8109005800ec01e01080072014406900bf01920338026803400a4038406600e4027204f009e817401aa05b00b700d602e602b8058017001a805b40b5819001a604600a9014702aa05240a7814a⟩, ⟨0x6eaf64626611087f83ec1c00db06982000f807a03a81c20c105f02f013e09303901c40de064,26,0x5d00e901ec039c06d8036007c0424083811a01cc02e404d009c011e02a805280bc01a2032406500ce01c805cc05700d3⟩, ⟨0xcf84001f00ea070830413e09303b01d40e203f,56,0x1ce03e4004801f005c00a002381750046026003d000d00ee06980d4808a035005880a78159029805340a50148028e0144026803401c804f00b980ae02d405b00b700d60164015009e817400a403840660118017002c405680d3016005c00b880d401aa05b40b58190⟩, ⟨0x4001f00ea070830413e09303b01d40e203f,34,0x39808a034c00e403b003c017201c407300e501ba06a805680510194013401a005201c20330072017101ac04f00ba00d5015c02c00b800d402da05ac0c800d3⟩, ⟨0x8003a81c20df060827c12607603a81c40dc03f,42,0x5400b8006406800398101034402280be017a0072020401e00b900e20398072808200a2013401a005201c2033007200d6027804fc0ba00d502e602b8058017001a805b40b5819001a602c808881ab⟩, ⟨0x36fdb23d4e69b43f017008003e41d40e105c02000ea07203881b80a0030,12,0xba060c0318090011e028c04a00a4006200c80b980b2⟩, ⟨0x358e1f808003e41e80ea0708324170093,3,0x43c0680123⟩, ⟨0x4001d40e1060827c12607603a81c40dc03f,61,0x2402c800a400a00b8001c00b001d807c024e004c01c803300d0021c044008a00c2017c030005d035c01e40d680cb02ac05680a10146029003740d600510194006802680430068014807080cc01c804e009e017401aa02b805800d302d805b806b017001a805b40b58190002202c808881ab⟩, ⟨0xd4d84001f20e1050027c126071037814409203f,25,0x11a0218058805c814a00780374084003901ca0228038806000e80144065005201c2033006a80d602e003500b680aa⟩, ⟨0x37562670ff04001f20ee070827c08203f,8,0x234043007300b90078042001c8051⟩, ⟨0x6a6c4421fe0e707182000ff07c83d01d40e106c832017c0a004f824c0e206f0308140092030,53,0xc000ce01b407780c300c80198074006e00e0016805380a900e20164017807500b6025c05d8096025604a8099011a01780348068805201c2033006b013a027805d006a80aa0146029405700b002e003500b680d300f805000a1815202a60234046008b⟩, ⟨0x35361c60cf84001f20ea07083641900a004f824c0ea071037812407e030,32,0x5e0250031008f013402e40d9008a036205880aa814a0292051c028805201c2033009e017401aa05cc05700b002e003500b680d30164029405501b0⟩, ⟨0xdd5eb235360e106f827c0e206f,5,0x76017201c407300e5⟩, ⟨0x11284001f20ea070830413e09303a81c40de03f,46,0xbc00b5017205e808981180134033c04b012b0262043c08801b300ba06b80ad015101a400d002900e102dc02c808880aa0146029405700b001a6056c0a380dd036803580b800d401aa05b40b58190019803280720051⟩, ⟨0x10007803a81c20c104f824c0ec03f,22,0xa401b501ba06d00d781ab034a014406600ca01c8035406b00ac015c02c00b800d402da05ac0c800d3⟩, ⟨0x2000f0075038418209f04981d40de03f,26,0xda8148015a03740ba81b40136029402880cc0194039006a817101ac05cc05600ae016005c006a016d02d6064006981b6⟩, ⟨0x6dfb647a9cd3687e02e010007c83d81d40e106082000ea07203881b80c2030,6,0x30005d035a043408880b2⟩, ⟨0x3757b23d6469b433e10007903a81c20c104001dc0ea07203881b80c2030,25,0x127022c01a0054811800d400cc05c01a6013c02c405681b802b405780a4014702d605c409e017402dc02b805980b2⟩, ⟨0x10007803a81c20c104f824c0ea03f,42,0x47809400b801940190006000e01cc03880e50104002006e80c1037206dc02880ca009a00d002900e401ac04ec09e017401aa05cc05600ae016005c006a016d02d60640069808a00a006d807080cc⟩, ⟨0x6d4b64617007502000ee07203881b80a0030,6,0x478099012202900188032⟩, ⟨0x1ac70fc04001f20f60750384192093,3,0x4a40680123⟩, ⟨0x69b42000f607503841820be04f824c10007403881840a2038,49,0xe7023003e40048055003e00b80140047011e0248011804100a602b40de014f02b405280a400dd01ca01c402e800d00e601dc03000ca00a4038406600e402e204f40ba00d502e602b805800d302d405b00b700d602e003500b6816b⟩, ⟨0x8003c01d40e1060827c12603f,38,0xb1014a0234037405c81b4009c02a80dd81bd0374022802800b3036c02b002880ca009a010c01a005201c2033007200d6027805d006a8173015c02c00b800d402da05ac0c800d3⟩, ⟨0x67c2000ff07e03d81e20ea06082f817a093,15,0x2d405b811d020402f408980fe01a402fc07080cc02b6051c0b1014a⟩, ⟨0x1fa07e03ec174093,5,0xb5016e034807080cc⟩, ⟨0x1ac707e03e01d40e104982000f40740390184078038,22,0x48808f007e010403d804a009604f809e80ad00aa02e00ba017101aa035002900e1019805cc05700d3⟩, ⟨0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c,11,0x12403580b100d002e009400a90208041409f0174⟩, ⟨0x6eaf6460fc07502000f20720320160082038,8,0x11e010402a80b1017004d009e8174⟩, ⟨0x7e83c41d00e50708334182093,29,0x6701e2030006e00d8019003f002c0057020a05600aa0141028a057c0b00115024e049806480ce00a404600980122025c01b407080cc⟩, ⟨0x7f41fe0fd07883a01ca0d006082f8170093,18,0x8a00e0017c03fc077810301b8057c0b000cc017e032406700d3025a04600980122⟩, ⟨0x8c43fc1f007f83f41e20ee07603a81d00de06082f815808a,6,0x5f00ff0228041808d8122⟩, ⟨0x7f41fe0fd07883a01ca0de06082f8170093,20,0x228038005f0102038c03bc0ac016101b8057c0ae8160019802fc06480ce025a0460098012e⟩, ⟨0xd3604a01500a104980fc06e026,16,0x1bc00500bb801802c805fc010000302cc00e801a011e0032014807080cc⟩, ⟨0x7c03941c00a804981d80c003f,26,0x9002202d60284047816d026805d000f0084010602180998170010a02f00968095002600ec01600390114014807080cc⟩]
def os : List (Nat × Nat) := [(398,0xdbe69b02000e1060827c12603f), (399,0x6df34d80e1060827c12603f), (400,0x34d80e1060827c12603f), (401,0x11088703fc1b60d304001fe0f9075037817c0bc05c02dc162093), (402,0x4001fe0ea07083041780b805b02b815809f04981d00e203f), (403,0x10007f83e41d40e106082f015c09f04981d00e203f), (404,0x8003fc1f20ea070830417809f04981d00e203f), (405,0x4001fe0f9075038418209f04981d00e203f), (406,0xe106082f413e09303f81d00e203f), (407,0x1b52d91899849417e0be03a810007f03e81e80ec07403901c40d403c), (408,0x10007d03a81c20cd06082f81780b804f8274126061), (409,0x8003e81f20ea070830417c0bc04f8264126061), (410,0x6bdb58f9a204c024c0fa06101e00e004001d), (411,0xbe02000fa074038818409a03c), (412,0x6bdb58f9a204e026012607d03080f0070020), (413,0x8003f01f20ea070830413e09303b01d00e203f), (414,0x7f42000ea06082f81780ba05c028013e093), (415,0xdb03e41ce0be05c02dc126036), (416,0x2000fe07e83d01d40dc06082f81780ba05c028013e093), (417,0x2000fe07e83e41e00ea070830417c0bc05d027c126061), (418,0x6d4b64610007c83d01d40e106e82f81780b8050027c126061), (419,0x69b433e10007e83e41d40e106e030417c0bc05702b014009301c00d805c020), (420,0x4001f20f0075038418209f04981d80e803f), (421,0x2000f0075038418209f04981d80e803f), (422,0x36fdb230b803a810007903881b80a0030), (423,0x3591a9b0e703b81bc0ca04701c40a204d), (424,0x4ce19f08003f41e80ea070830413e09303c81c40c803f), (425,0x6eaf64626611087f83ec1c00db06982000f807a03a81c20c105f02f013e09303901c40de064), (426,0xcf84001f00ea070830413e09303b01d40e203f), (427,0x4001f00ea070830413e09303b01d40e203f), (428,0x8003a81c20df060827c12607603a81c40dc03f), (429,0x36fdb23d4e69b43f017008003e41d40e105c02000ea07203881b80a0030), (430,0x358e1f808003e41e80ea0708324170093), (431,0x4001d40e1060827c12607603a81c40dc03f), (432,0xd4d84001f20e1050027c126071037814409203f), (433,0x37562670ff04001f20ee070827c08203f), (434,0x6a6c4421fe0e707182000ff07c83d01d40e106c832017c0a004f824c0e206f0308140092030), (435,0x35361c60cf84001f20ea07083641900a004f824c0ea071037812407e030), (436,0xdd5eb235360e106f827c0e206f), (437,0x11284001f20ea070830413e09303a81c40de03f), (438,0x10007803a81c20c104f824c0ec03f), (439,0x2000f0075038418209f04981d40de03f), (440,0x6dfb647a9cd3687e02e010007c83d81d40e106082000ea07203881b80c2030), (441,0x3757b23d6469b433e10007903a81c20c104001dc0ea07203881b80c2030), (442,0x10007803a81c20c104f824c0ea03f), (443,0x6d4b64617007502000ee07203881b80a0030), (444,0x1ac70fc04001f20f60750384192093), (445,0x69b42000f607503841820be04f824c10007403881840a2038), (446,0x8003c01d40e1060827c12603f), (447,0x67c2000ff07e03d81e20ea06082f817a093), (448,0x1fa07e03ec174093), (449,0x1ac707e03e01d40e104982000f40740390184078038), (450,0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c), (451,0x6eaf6460fc07502000f20720320160082038), (452,0x7e83c41d00e50708334182093), (453,0x7f41fe0fd07883a01ca0d006082f8170093), (454,0x8c43fc1f007f83f41e20ee07603a81d00de06082f815808a), (455,0x7f41fe0fd07883a01ca0de06082f8170093), (456,0xd3604a01500a104980fc06e026), (457,0x7c03941c00a804981d80c003f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 398 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x35e1ae0d326903469a2cd1068533d19d4cb463a31698b0c546283109864c1e60c2fd17d8be65f22f61760bae5c42de16ecb405982b895c0ac254f29213d894649923f11a08c03c01ce8ddc6c23531a10ca861630a1810b205662a013c89dc4c824510a88283e4174 else (if page<2 then 0x48423e51e28e446ba345104872437a1710b4851428212d092848423a11907682d414208503a8174069ff8ff87ef3f49f9cfaa7d23e69f24f8e7b73db1e7cefe7753b81d94ec87633ab1d3ce507263921c8ce3e7093839c18e0a6ff37a1bbcdd66ea3691b30d8c6bd else 0x5c12de96ecad0537a9ad492a4551a28a5450a2050e2865426a034ff27ed3ec9ea4f4a7953c29de4eea7693969ca4e3a7193829be4de26c535e9a44cfa67933899b4cd26493109834c125f52f89774afa5652ae9564a9251527293849b24b524c92048ea46d226911)) else (if page<5 then (if page<4 then 0x6fc377dbbcdda6ec3759b60da16ca362daeed766bab5d1ae6d6d6b635adad0d676b23585abcd5969c34cda5ad1f686b4259c2cd9668b2f9922c6d634b1a18cec66631b1898c2c6062fb1758b8c5a62cb1618a6c4f626312588ec2a5f62fa97d2be65edaf69792ba5 else 0x857c2a213708e82c4112030ff17f23f21f5cfa57d23e65f28f8f7c73e2df14f807bdbd4de98f077823bf9dd6ee576f3a4dd20e8e746ba2dcf4e7973bb9d9ce0e6d734b9a1ccae6272db961ca6e50726b92dc92e4772238f9c70e35718b861c24e10707b81dbf8df9) else (if page<6 then 0x948ca2250d285939c9ca4d925892448f24511c18dec6f23711b68dac6aa3531a78d2c6923471a18d0467a33b1988cb462e30f1868c2460a3031808be45de2e316c8af454626d13089744a223b114889c43e20b0f387543a61d10e787343961c90e387043561830bd else 0x260f306980cbfe5f72ea9704b0257d2a8950ca66531297))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4546 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4546 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4546 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4546 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4546 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg373 : ∀ k : Fin 4, 4599 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 4698 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (373+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 377) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg377 : ∀ k : Fin 4, 4698 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 4742 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (377+k.val)-4698) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 381) : 4698 ≤ seedRef (i) ∧ seedRef (i) < 4742 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4698) := by
  have h := origin3Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4698 ≤ i) (hi : i < 4742) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4698) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4698+(i-4698)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4698) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg381 : ∀ k : Fin 10, 4742 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 4809 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (381+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 391) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg391 : ∀ k : Fin 7, 4809 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 4872 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (391+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 398) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4872 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-4809) := by
  have h := origin5Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4872) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-4809) := by
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4872, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs377 : i < 377
  · by_cases hs373 : i < 373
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
  · by_cases hs381 : i < 381
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs391 : i < 391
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6]
  by_cases h : i<4872
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4872 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4872) hj
    change Sat f (wantedMask (i-4872))
    rw [q]
    exact outGood f good _ hj
