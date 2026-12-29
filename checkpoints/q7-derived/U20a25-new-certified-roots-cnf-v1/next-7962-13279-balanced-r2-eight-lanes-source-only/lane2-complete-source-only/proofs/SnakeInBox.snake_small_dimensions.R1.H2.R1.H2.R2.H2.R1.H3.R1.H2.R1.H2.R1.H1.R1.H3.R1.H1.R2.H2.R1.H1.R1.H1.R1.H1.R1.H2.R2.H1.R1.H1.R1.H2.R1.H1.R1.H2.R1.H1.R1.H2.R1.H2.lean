import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x2500300148098032005, 0x6eaf4d824a05e82dc0c203701800a4040005, 0x25011801c00dc0600290100064010007, 0x148044012007, 0x46007002000c8058028008, 0x8c00fc07001f00d8064028008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x4a00d004101800a4048008, 0x1bd7075024c0f206802c00c0052008, 0x930148064014009, 0x9302480a4014009, 0x112009, 0x334411804c024c0b004901c00dc04000a, 0xd3702a005000b, 0xd600b, 0x34d800b, 0x37adba908e030417a061010007402800c, 0x4700b803c010007403400c, 0x16807402200d, 0x1b405a00d, 0xcbb6524120010, 0x65d8120010, 0x126013, 0x4700b803c0100074034014, 0x74032015, 0xea015, 0x37afa6c03b01a00ce04101b80b8052016, 0x5b80fc06e017, 0x99c07e017, 0x6688130018, 0x3c81840b2019, 0x2d807c03a01b, 0x5f010007d03a016c07801b, 0x668813801c, 0x3e81840ba01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0x375610107c830408203c01c00dc060020, 0xb0038010006102e01600a0020, 0x60810407e021, 0x4a00d003801800a404c024, 0x4a00d006701b80c0052024, 0xb4052025, 0x5b80fc06e027, 0x1a40ce027, 0x14e027, 0x34dc0a801d00b8058028, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0xd376744150028, 0x69b0150028, 0x34819c092029, 0x3c81a4092029, 0x6dfb6460f003c81a40cc029, 0x3881a40ce029, 0x3c81a40ce029, 0xd3600e805c02c, 0x3e81c40da02d, 0x15a02d, 0x68f815c02e, 0x2080fc06e02f, 0xb801c40d80680308124082030, 0x60810407e031, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x5b81dc07e037, 0x6eac2fc0fe03c81ac082037, 0x99816e037, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903b01d00d0038, 0x60810407e039, 0x2f40fa03f01ec0b403a, 0xd3668fc17403a, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60810407e03d, 0x60820408203f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x37560fc04001d00d6041, 0x6082f4142041, 0x6082f4162041, 0x80830417a041, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x5e010007903b019c0c2049, 0x3c81a40ce049, 0x1ac606702400c2051, 0x2f008003c81d80d0058, 0x35edac704981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1af6d6383581a805b, 0x1bab07e02000d605c, 0x2f808003e81e80d805c, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20de06c0340140060, 0xd926bdc1c0060, 0x998494060, 0x70837c1a2061, 0x7083741b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0xda76c841cc066, 0x3c81c40d2067, 0xd6067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0x36f9b4d07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0xe606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xd926b1c126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ee077, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6520114086, 0x38c0e606b033818e086, 0x126087, 0x3300b80500264126088, 0x7201d00d8068032418c088, 0x6c8324132089, 0x49421d05f02e814009f04e025811c08a, 0x43a0ea05d02b815808a, 0x43a0ea06082f415c08a, 0x12608b, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6782bc13e08f, 0x2bc14e08f, 0x708304142091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xce80384142099, 0x708364192099, 0x7c8364192099, 0x7c83841b2099, 0x8841f40be05e02ec16409a, 0x49609a, 0x70830414209d, 0x30417a09d, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x2c415e0a7, 0x3bc15e0a7, 0x7f83c41de0af, 0xf804001e20ee07603941920b0, 0x3041720b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01920b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03b81bc0be, 0x4940c0, 0x8083e41c20c1, 0x8083fc1c20c1, 0x8083e41e20c1, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x7883841a20c9, 0x7f83841be0cf, 0x8083fc1f60df, 0x9984940e0, 0x1ce0e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0x42a111, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x408129, 0x410129, 0x422129, 0x428129, 0x37ae129, 0x42a161, 0x37ae171, 0x420179, 0x37ae179, 0x40a17b, 0x41217d, 0x37ae17d, 0x37ae17f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x44019f, 0x44819f, 0x45a19f, 0x43a1b7, 0x4401b7, 0x4581b7, 0x4621b7, 0x4401c1, 0x43a1c7, 0x4521c9, 0x4381d9, 0x45a1d9, 0x4381e1, 0x4521f1, 0x4381f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4601fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x347d9fd, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36f9b23, 0x37adbab, 0x1bd6d9085e01f80790340160082038, 0x21c080030417c0b0050026412c088, 0x19fccd108742200ea06082f413e08f0450140082020, 0x21d075030417c0ba058828013e093, 0x12804980e006002d014809803200a, 0x1a6c02080fc06e02c, 0xfc04001f20f407283841920b8, 0x11084001fa0e506e02f0170093, 0x69b01c20c104f824c0c203f, 0x34d80e1060827c12603f, 0x8003c01d40e1060827c12603f, 0x67c2000ff07e03d81e20ea06082f817a093, 0x1fa07e03ec174093, 0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c, 0x6eaf6460fc07502000f20720320160082038, 0x7c03941c00a804981d80c003f, 0x3a816e0a8050824c0c003f, 0x69b01500a104980fc06e026, 0x19a2070826012006703080e00600290100030010005, 0x33a00ea070824c0c203f00e8064022007, 0xce806781c20b7050024c07e037, 0x67401cc0e105e02dc1500a004c824c12003f, 0x10e839817c0b705702a0126036, 0x6c88126073, 0x19a208c024c0b003f00f8064014008, 0x2500b7050026412606801f80d8052024, 0x6642000e605f02f016e0a8050024c122036, 0xce806642000e507002f81780b7054028012601e, 0x11003d81cc0be05b82b8150093, 0xec06601f00e005c0280132093, 0x1fc0a804981f807e03a017009803200a, 0x66881f0098049818407e037014809804800a, 0x2f011804001e40ec06101c0080032016, 0xce806641ca0e005f02f016e0a8050024c12001e, 0xdeb824c0ce03f014809003200a, 0xe505b829412603f, 0x33a20e505b824c07e029, 0x10e839817c0b7054027c126036, 0x37afb24ce803a816e0a8050824c07e037, 0x1bd70db02dc12607903400fc06c029, 0x37af9d0133028412603f, 0x37af9a205b828012607903380fc06c029, 0x1b2307c03a80f006a, 0x1babd91839416e0a804981a807e029]
def ts : List Step := [⟨0xdebe9b43300ea07082e014009904981e4060029,10,0x5803b001c01780330099014e02a008c80b0⟩, ⟨0x3757b2307f039416e0a804981e407e029,39,0x2d807200d102580084010014a01f2050c0a300de00e2009c024002b0098025405280ac0190038403b80df00b00158028004500b2035005f80aa028204500a100f8023a02100428149⟩, ⟨0x6eaf64626607282dc15009303c80fc052019,32,0x28602d801380e401a204d8096000c0042029405600c801c201dc06f805800ac014002c80d4028204500a100e9023a0210008814900e202fc055004d⟩, ⟨0xdd5ec8c4cc0e507082dc1500a004981e407e029,46,0x6d805e025600f001d807b01880514023010c0268040807e00f9029400800a6004d00e2029805600c801be046405800e100b0015802a804500b204500a1011d00f4022804200b1022c02140a480d60296035005f80aa⟩, ⟨0x6eaf6460e507082dc1500a004981e407e029,31,0x20002001800800a500fb020004c80190048029a006404f80c801c200b8028004500b2035005f80aa0228050807480f0023a00440428149⟩, ⟨0x37560fc04001e40d6041,3,0x23002d0093⟩, ⟨0x3757b23133039416e0a804981e407e029,7,0x5380a300de017e02a80a1011d⟩, ⟨0x1babd91839416e0a804981e407e029,40,0x4004f809d806e0264051002b801f0090054008500fd020202e007200d1029e024005280ac01900384017005600a0016406a00bf0154050408a014201d203d008e811b023004580428149⟩, ⟨0x8003fc1f20f407302f81780b70540290140093,14,0x6200c3015604e80830103016e029405600c801a802fc05500c9⟩, ⟨0x6eaf6499d007c839416e0a804981ac07e037,37,0x129025004c80370025004801ac04980c101a205480648027012a051001600290094038406f8058005c015802a8050008a016406a00bf0154050408a011d0230045804280e3⟩, ⟨0x6eaf3440c105e82000d6061,6,0x12802400d6024c06080d1⟩, ⟨0xdd5ec8c1ca0b7054024c07e029,38,0x6200c3008c04d00830103016c02dc0aa00d5028c0378038804802a6038c04401510108052408d811c014a029805600b10190037c02c005600b2035005f80aa028204500a1011d⟩, ⟨0x2000ff07c83941780b7054028012603f,5,0x15201c6037c02c0141⟩, ⟨0xdebea6b3a010007303841780b7054028012606701f80d8052024,17,0x5f014e00e809c0137026600800a000c801a802fc0550058022803c00090116⟩, ⟨0x1a9ace804a02000e607082f016e0a8050026412607901f80d8052024,11,0x17c053803b027004dc09980c801a802fc0550058⟩, ⟨0x1bab13303941780b7054024c07e029,43,0x4d8006002100400560044007f00f0055c0ab003101ac00fc04a8028005400ac0138126028c013406f0071016202d002c80d4017e02a807080df0228050807480f0023a04d40428012022c04600590155⟩, ⟨0xdd583941780b7054024c07e029,55,0x27405f00a101ba028001300fe027e04e407d00f9013200380040020024e00c40208122004e02540918144006400a4025004802b2027c05300ac0190038402c002e00ac0140022805901a802fc0550114028403c008e80e5011404d40588012022c04600590155⟩, ⟨0x1babd91674017a0b704980fc06e029,49,0x170142001404e0000023e000c007006d001000800938042006204880138052024600c80218029009200640530096013e026002c002e00ac01400228113022803c008e8012022c046005900c1019c017402d805c01a8016405f80aa⟩, ⟨0x1a9a08003fc1f80e807302f81740b705802bc14009904980d8052009,33,0x9a012e01c806e00d3018a04a80230108017604480880107020403f002f811f013200340070098015c029805600c801a8004808b007101bc012005f80aa⟩, ⟨0xd4d04a02000ff07e03941740b7058028013209303900fc06c029,43,0xec02f8088014e02a407e807f020801e00230033006800240ae007b026e029805600b10168032007080df00b00140022808500840148018803f005000a8013812701bc012008b00d40284016405f80aa⟩, ⟨0x6eac1ca0b7054024c07e029,43,0x68003801b001800800ae80950056009c093802501bc01c4024015b0048024c02e005b00ba033806080d102b4004808b0118026a02c80aa80f001d603a408e802e00aa014002c80d4017e02a808a0142⟩, ⟨0x94024c0ce03f01680a403200a,11,0xcc005012200a0011402c80d4017e02a8018800c⟩, ⟨0x6ea41f809303380fc05a02900f807403200a,23,0x1c00d00e801d403bc076815f004a024800d8140001800b802a805001a801c4024002900b202fc0550031⟩, ⟨0x1ba912504a417a03f016807c03a014,26,0x28809100d8008800b001a002600b802b0055005600a807a80ec01d403d80768025012403c006880d400e201200148059⟩, ⟨0xdd489282520bd01f80b403e01d,28,0x46005002880160122014c02a001c02c2009407b00ea01ea024807680ec01e000b802b005501a20350015802a00e201200148059⟩, ⟨0x94019c08203801800a4048008,3,0xcc004800a⟩, ⟨0xdd503941c20bd05b824c07e029,53,0x10e024803f4047805f013200f8006800e026e058c0b1002002c000c401f8028005400a401381270190014002280b50024045808c00b300ec01fc04480b1010604d407300e10130044c05a007701a4034402e805b00b2009006080d4017e02a808a0142⟩, ⟨0x1baacd104a02000f405c028012606701f80b4052026,27,0x43806580bc01fa023c02f8099007c01ec006800e004000bc004812201680140022805901a802fc0550012022c04600598031⟩, ⟨0xd6367f334421d08803a817a0af04f824c0c203f,16,0xc6048005100a10138027c0530058005c0304067005b00b2035005f80aa⟩, ⟨0xdd507e03b01980b004001fe0f4072838016e0a004c824c0b803f,29,0x8701c00180066802d00be0324033009b027602a004c80b4019000b802b005901a802fc05501180166022409a80b100da026007300e1⟩, ⟨0x6ea81ca0bd05b824c07e029,66,0x3001b001800800b3810d021203e40b3002501ce03a00788092012803bc0780165008404540138052024600c802180290092012800f804800da03780b2002400b6017406700c101a20348064002e00a0016406a00bf015402d40090116023002cc03b007f011202c4041813501cc038404c01130228050805a0077⟩, ⟨0x2000e507002dc1500a004c024c07e029,27,0x4f40ab00310278048c019004300920128024006d01bc026002c80bf015403980708012022c0460059816802bc008008a0142⟩, ⟨0x10007282dc1500a004c024c07e029,48,0x42023c09b015601d00250077815702be00c4038803f009000a0015002b0052009c093816900b2035005f80aa01be02d403b007f011202c4041813501cc038404c0113016801dc0b4000c004004500a10012022c0460059815e⟩, ⟨0x37559d0080838416e0a0049819c07e029,19,0x2500a3802b0052023c01380d501ac049c05a005901a802fc0550114016a045808c00b3⟩, ⟨0x7282dc1500a004c024c07e029,38,0x9e80d9006204f0091803200860124025004800da03780b5816a00b2035005f80aa0024045808c00b300ec01fc04480b1010604d407300e10130057808980b400ee008008a0142⟩, ⟨0x69b016e0a8050824c07e037,2,0x978032⟩, ⟨0x39416e0a804c024c07e029,46,0x980015000200fc09880280054009000c00270180029009380de009005b4097016c001800800170050008a016406a00bf0154004808b0118016601d803f80890162020c09a80e601c202600af01130228050805a0077⟩, ⟨0xd36674016e0a8050826412603f,6,0x2400de02da02e805f80aa⟩, ⟨0x39416e0a804980fc06c029,62,0x238103011c0494030811e01e603b801f0158028e00c402f808f00e6019801f80a7015202a0014002a0270009c099816b024e03780388048014c02b006400df00b00158028005901a802fc055007600fe02240588083026a039807080980226045005a007702d005bc0b70116023002cc0af0142⟩, ⟨0x4001ca0b7054024c07e029,56,0x11e01840ab00f3012803b802f80080012026c00700a8013204e40640058005c01580280045016a01d803f80890162020c09a8113022802d003b816802de05b8025004b006400c4091806d024e009c014817000b2050808b01180166035005f80aa013003980af00e1⟩, ⟨0x6eab6f610107c024c0ec06701f80dc052016,28,0x11a024802780da01e60250077001d006000f804780b101680158028004501a802d402500430062048c08b01180166016405f80aa⟩, ⟨0x1ca0b7054024c07e029,38,0x1e801d00fc025006b80d902e405c4025801e008601280b8007600fe02080448083022c04d408c00e6016a02cc0af01130228050804c00b1023402d002c80d4017e02a80708077⟩, ⟨0x6eaf6a1b2312504041d407603901a807e037,18,0x46004e012601f40a400da01b000b0017005500a0011406a00f4023a02540250059⟩, ⟨0x78039416e0a804981e407e037,53,0x13901a202a0049806600400230032013e009c01e4037007d0250032002c002e00ac014006a011401d203d003a8077010200780a2011d004e00a402c803802e8012c040008a0162022c08d80b30164046008b0039006c05cc08b81190160038405f80aa⟩, ⟨0x4001fe0fd078839417c0b8052028013e093,18,0x9080cf018603400830111016c02dc05c80e201c8034405280ac01a802fc05500e1⟩, ⟨0x358f9d0110036016e0a004981e407e037,24,0x27c008003700a8026403e807f80c8005c0158028005901a802fc0550114023602c807480f4023a02cc00f004b⟩, ⟨0x7c039416e0a8049818007e037,55,0x42c03780fe01b60308099012d00cc04b002f0062009e0230049817602ea05d0040008a0162009c01480950094051001c014100b0032007a011d01660158025805000b2035005f80aa029001d4045811b0164046008b0077010200d808b803902e6046405800e1⟩, ⟨0x3e01ca0b7054024c07e037,75,0x31c063008600b8043004f0053027203f007c8069015001a00100065027c01d00bc005e00c4013c033008c0258024c0bb0175029002bc04f80c800b000b802b005500a003500a0811401d203d007b807500ee0204026801e0288047404a804a004e00a402c803802e8012c040008a0162022c08d80b30164046008b0039006c05cc08b81190160038405f80aa⟩, ⟨0x7e41fe0f905f02e816e0af050027c138093,12,0x14602ac04e0105021a043c04f80a60190035005f80aa⟩, ⟨0x1ca0b7054024c07e037,69,0x70017a0110007804000d4017803e006700f6019806500cd019805e801b8093019c030406880c902ac038c048017902e8010401a8027012a051002580430052012402500ad015c032002c002e00a0011402c80d4017e02a80080114007003a4079011d01660200045008b023602c808c0116007202c401b0173022e046405800e1⟩]
def os : List (Nat × Nat) := [(330,0xdebe9b43300ea07082e014009904981e4060029), (331,0x3757b2307f039416e0a804981e407e029), (332,0x6eaf64626607282dc15009303c80fc052019), (333,0xdd5ec8c4cc0e507082dc1500a004981e407e029), (334,0x6eaf6460e507082dc1500a004981e407e029), (335,0x37560fc04001e40d6041), (336,0x3757b23133039416e0a804981e407e029), (337,0x1babd91839416e0a804981e407e029), (338,0x8003fc1f20f407302f81780b70540290140093), (339,0x6eaf6499d007c839416e0a804981ac07e037), (340,0x6eaf3440c105e82000d6061), (341,0xdd5ec8c1ca0b7054024c07e029), (342,0x2000ff07c83941780b7054028012603f), (343,0xdebea6b3a010007303841780b7054028012606701f80d8052024), (344,0x1a9ace804a02000e607082f016e0a8050026412607901f80d8052024), (345,0x1bab13303941780b7054024c07e029), (346,0xdd583941780b7054024c07e029), (347,0x1babd91674017a0b704980fc06e029), (348,0x1a9a08003fc1f80e807302f81740b705802bc14009904980d8052009), (349,0xd4d04a02000ff07e03941740b7058028013209303900fc06c029), (350,0x6eac1ca0b7054024c07e029), (351,0x94024c0ce03f01680a403200a), (352,0x6ea41f809303380fc05a02900f807403200a), (353,0x1ba912504a417a03f016807c03a014), (354,0xdd489282520bd01f80b403e01d), (355,0x94019c08203801800a4048008), (356,0xdd503941c20bd05b824c07e029), (357,0x1baacd104a02000f405c028012606701f80b4052026), (358,0xd6367f334421d08803a817a0af04f824c0c203f), (359,0xdd507e03b01980b004001fe0f4072838016e0a004c824c0b803f), (360,0x6ea81ca0bd05b824c07e029), (361,0x2000e507002dc1500a004c024c07e029), (362,0x10007282dc1500a004c024c07e029), (363,0x37559d0080838416e0a0049819c07e029), (364,0x7282dc1500a004c024c07e029), (365,0x69b016e0a8050824c07e037), (366,0x39416e0a804c024c07e029), (367,0xd36674016e0a8050826412603f), (368,0x39416e0a804980fc06c029), (369,0x4001ca0b7054024c07e029), (370,0x6eab6f610107c024c0ec06701f80dc052016), (371,0x1ca0b7054024c07e029), (372,0x6eaf6a1b2312504041d407603901a807e037), (373,0x78039416e0a804981e407e037), (374,0x4001fe0fd078839417c0b8052028013e093), (375,0x358f9d0110036016e0a004981e407e037), (376,0x7c039416e0a8049818007e037), (377,0x3e01ca0b7054024c07e037), (378,0x7e41fe0f905f02e816e0af050027c138093), (379,0x1ca0b7054024c07e037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 330 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e296ecb745b92d996c4b305962c81608ab65582a9153ca3e50e28693d89c24c225512989464a024c92588fc46821a907c7f43c01ce8e686ee3611a98cbc64c2c8163896448a228112085441c2090fa87c438c1c50db86b83501a60c7062c28013c071033c00a003 else (if page<2 then 0x4e326f13729b64da26753369914c425bd2be95d4ab255128a94349b24b524c90348123f91e88f147723911b68d143c9fa8fca7d23e49f1cef87763b91d90e9e7283931c7ce127063829ba8dcc6d23681af4d706993491a40d1a68833d19d4c746213061820bec5f3 else 0x670b3559a2ccc665b3118dac6c634b1a18c8c63630b1818bec5e62eb1718b6c58629b13d898c4b625312588ec1b5f4af997b4bc95c12df16eab675ab2cf5638ad0538295d492a48522a911468a27510287142ca13501a7ed3f49f64f4a7853b49cd4e627253909c7)) else (if page<4 then 0x87343961af0d686ac3521a70af854428e13909b84c423a0e701880b40560270127ff3fe5fe2fef7f13e91f20f8f7c73e2df14f887c33dcdee2f1576b3a5dd2ce947493a41d1ce8b73bb9c1cdae6b731396dca2e50726b925c8ee38705b81db1cd8b69c34cda12d06 else (if page<5 then 0x9cb4e4a72138f9c54e227093779bacdc26dd3699adcd6a6a934f9a34d1668733d99e4cea6733389854b8257d2a1948c92247923b913c8863831b88db46d63551a98d3c6963411988cb461e30d17b8bd45e62eb16c8a8c50e27f12488dc442211107882440e1d30e7 else 0x277b3bc9dd4ee676d3b39d74eb674539e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 30, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 286) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg286 : ∀ k : Fin 5, 4599 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 4698 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (286+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 291) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg291 : ∀ k : Fin 3, 4742 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 4809 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (291+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 294) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg294 : ∀ k : Fin 1, 4809 ≤ seedRef (294+k.val) ∧ seedRef (294+k.val) < 4872 ∧ seedMask (294+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (294+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 294 ≤ i) (hi : i < 295) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4872 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-4809) := by
  have h := origin5Pg294 ⟨i-294,by omega⟩
  rw [show 294+(i-294)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4872) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg295 : ∀ k : Fin 7, 4872 ≤ seedRef (295+k.val) ∧ seedRef (295+k.val) < 4932 ∧ seedMask (295+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (295+k.val)-4872) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 295 ≤ i) (hi : i < 302) : 4872 ≤ seedRef (i) ∧ seedRef (i) < 4932 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-4872) := by
  have h := origin6Pg295 ⟨i-295,by omega⟩
  rw [show 295+(i-295)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4872 ≤ i) (hi : i < 4932) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-4872) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4872+(i-4872)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-4872) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg302 : ∀ k : Fin 11, 4932 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 4993 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (302+k.val)-4932) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 313) : 4932 ≤ seedRef (i) ∧ seedRef (i) < 4993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-4932) := by
  have h := origin7Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4932 ≤ i) (hi : i < 4993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-4932) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 4932+(i-4932)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-4932) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg313 : ∀ k : Fin 17, 4993 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 5054 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (313+k.val)-4993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 330) : 4993 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-4993) := by
  have h := origin8Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4993 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-4993) := by
  simpa only [show 4993+(i-4993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-4993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5054, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs294 : i < 294
  · by_cases hs286 : i < 286
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs291 : i < 291
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs302 : i < 302
    · by_cases hs295 : i < 295
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs313 : i < 313
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9]
  by_cases h : i<5054
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5054 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5054) hj
    change Sat f (wantedMask (i-5054))
    rw [q]
    exact outGood f good _ hj
