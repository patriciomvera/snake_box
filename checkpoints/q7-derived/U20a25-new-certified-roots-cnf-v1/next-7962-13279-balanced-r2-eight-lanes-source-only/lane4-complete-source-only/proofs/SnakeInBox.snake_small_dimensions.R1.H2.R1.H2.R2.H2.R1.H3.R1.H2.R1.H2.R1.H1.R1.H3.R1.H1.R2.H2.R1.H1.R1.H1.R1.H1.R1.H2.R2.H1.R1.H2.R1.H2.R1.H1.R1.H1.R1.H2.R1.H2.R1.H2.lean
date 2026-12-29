import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x49802800c004, 0xa404a005, 0x1b807c02e007, 0x4400a0030010004401c008, 0x4a00d00380148098048008, 0x9403a812606801b80c0052008, 0xd9267ab3760f807382a0060008, 0xcd106601700a004980a4014009, 0x112009, 0x34d800b, 0x8300dc03e01800bc04c00e, 0x34d8140040010406e030010007c02200f, 0x27807c02200f, 0x19eaca483241520920448060024010, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x2080c4052011, 0x1a6c02080e8062011, 0x388104062011, 0x1bd702d80f807803b019008003a014, 0x37ae0c103c81d80e806802080c8048014, 0x7a015, 0xea015, 0xdebe7ab34a09e02d80f807803201700b0040016, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x37afa6c03b01a00ce04101b80b8052016, 0x1b807c032017, 0x1640ae017, 0x17c0ae017, 0xcf565dc13609800f0070036018, 0x33d597704e0260038018, 0x334419806c02fc126018, 0x67ab2ee24b04f0270130018, 0xcf565e4130018, 0x6688130018, 0x20808403a019, 0x1a6c0a0024010004101f00f0074019, 0x5e010007903b019c092019, 0x3c81640aa019, 0x3c81640ae019, 0xce804001820bc05b82c0140096048021803c01c, 0xcd106701780a004d025011801c, 0xcd104001d00c105f02e01600a9052028013e09a04b025012201c, 0xcf565e413801c, 0x668813801c, 0x20808403e01d, 0x10407a01d, 0x5780c005f02d015809c01e, 0x69b01fe0be05e02b81580a004e824010c01e, 0xcf5669413c01e, 0x674013c01e, 0xbf02000fe07d03b016c07c01f, 0x6ea41f808003c819c08203e01b80c0052020, 0xa0020008203e01e00e0060020, 0x34d814003c81c408203e01e00e8070020, 0x608104062021, 0x608204082021, 0x7a025, 0x8440ec06e034019c08c026, 0x3380dc052027, 0x1a40ce027, 0x14e027, 0x34dc0ba05702b0150028, 0xcf566ec150028, 0x69b0150028, 0x6f5c10007903380dc060029, 0x1a6c02080e8062029, 0x388104062029, 0x3c81a4092029, 0x3c81a40ce029, 0xd36010407a02e, 0x3881bc0ce02f, 0x15e02f, 0x1a6c0388104074031, 0x608204082031, 0x162031, 0x8300be05b01f00f0076032, 0xec06e033, 0x7a033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x4001fa0e807282f016e0b00548280126037, 0x5f82dc14e037, 0x7b82dc14e037, 0x3753b4ed9085041f807903b01c4082038, 0x5e010007903b01a00aa038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0xbf02000fe07d03b017807c03b, 0x3f81f40f603b, 0x1a4006082c415203b, 0xd2002b815803b, 0x17603b, 0x5f010007d03d01d00b803c, 0x1f408203d, 0xea03d, 0x17a03d, 0x5f810007f03701640ae03e, 0x5f810007f03d01d80bc03e, 0x5f810007f03d01d80dc03e, 0x7282dc12603f, 0x494040, 0x37560fc04001e40d6041, 0xda76c842f007903b01d00e2041, 0x4081e40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x6f5b753b2107e03e0102041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x33813c092047, 0xd4e69b4190048, 0x6a68190048, 0x364409303c81680b2049, 0x3c81a40b2049, 0x3c81a40ce049, 0x6b1819c04e, 0x3f81bc0be04f, 0x1a2051, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x2f008003c81d80d0058, 0x1b2059, 0xd926bdc1b405a, 0x1ec0be05b, 0x1ba05d, 0x1be05f, 0x6eab63e10107903a818207803901c00d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0360140060, 0x998494060, 0xda66c7c0cc064, 0xda76c840cc064, 0xda66c7c1c8064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda66c7c1cc066, 0xda76c841cc066, 0x1bc0d2067, 0x3c81c40d2067, 0xd6067, 0xe6067, 0x36460f007501c80e006a, 0x36f5b1f07803a80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x3721b1f07903a80e406a, 0xdbe6d3c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0x1de06f, 0xdbe6c841e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xee073, 0x6c88126073, 0x6d40126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1f2079, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x3100c804c0240112086, 0x6520114086, 0x21d05f02b814009f04d0258120086, 0x126087, 0x3300b80500264126088, 0x1d00e506c03241780b805802a4126088, 0x1c80e303a01cc0d80648310126088, 0x4001d00c105f02f01700b00548290140088, 0x68824411a089, 0x6482a4122089, 0x5882a414e089, 0x8901d40c105d02c415208a, 0x12608b, 0x8841d80bc05802b414808c, 0x56827412208d, 0x6682b412208d, 0x3180cc06082c415208d, 0x1b00bc05c02c414009d04d026412c090, 0x7c03dc1d008003f81d80e8073034419c0cc06402c015c090, 0xce803941700a90500264126091, 0x10e83a817c0bd050027c126091, 0x4001e20ec07403841820be05e02e0140091, 0x6082c4152091, 0x7883841a2091, 0x12a093, 0x12e093, 0x10e866017c0ae054827c132093, 0xe806482e01600a90520280132093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x136093, 0x2000f405f02f01700a9052028013e093, 0x87417c0b1054828013e093, 0x33c0ff07082f813e093, 0x4380fd07282e0148093, 0x4420fd07282e0148093, 0x23107502f415c093, 0x166093, 0x1fa07e03ec174093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8941e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7601f00d906b0350190098, 0x8741f40be05e02ec16409a, 0x49609a, 0x19eacbc892c13c09c, 0x7701f80dd06d035019809c, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x5b82bc1520a7, 0x6082c415a0a9, 0x6082c415e0a9, 0x1a6c06082e81620a9, 0x7883041620a9, 0x30417a0ad, 0x3dc0f0077839819c0ae, 0x3dc0fe077839819c0ae, 0x6082fc16e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x30417a0bb, 0x7f83f41f60bb, 0x3f41820bd, 0x7f82000ff07d03d81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x7283341920c5, 0x7883841a20c9, 0x1b4cd8f83e41d20c9, 0x7883841a20cd, 0x7883b41ca0cd, 0x7883841a20cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x70837c1b20d1, 0x3ec0fe07c03dc1cc0d6, 0xda66c7c1cc0e4, 0x1ce0e5, 0x1d60e5, 0x3d41da0e5, 0x3f41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0x37ae111, 0x37ae119, 0x422129, 0x432129, 0x37ae129, 0x40a137, 0x41a137, 0x37ae137, 0x408141, 0x37ae141, 0x40a15f, 0x408179, 0x41a179, 0x420179, 0x430179, 0x37ae179, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x44a189, 0x43818d, 0x438199, 0x440199, 0x44a199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x43a19f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4581a9, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x43a1c7, 0x44a1c9, 0x45a1d1, 0x44a1d9, 0x4421dd, 0x4601dd, 0x4401e1, 0x45a1e1, 0x4601e1, 0x43a1ef, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x43a1fb, 0x43a1ff, 0x3345977, 0x33a19a3, 0x19eb, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x1b1e, 0x364bb23, 0x37adbab, 0xdd583c01ca0a804981a80cc031, 0x7282dc126061, 0xce803941700a9050024c04201f, 0x4001e80e805e02dc1600a90520280126037, 0x19a208c0260070037010007c03a008, 0xd3602e815c0ac, 0x2000ff07883a01c20be05c02dc1600af054829013c086, 0x4001fe0fc078838417c0ba057828013e093, 0x66882500ea05f02f41700a004f824c0d003701800a404c00a, 0x20c03f81f407c03c01d80dc03e01d, 0x33a00e505b8280126078, 0x67401d00e507002dc140093, 0x19d008003a01ca0bc05b82a0140093, 0x1e00a804981e40d2067, 0x6eac1f808003c81d80d0038, 0x197608083941c20a804981e407c037, 0xce804001f80f1075038417c0ba05602a014009304081e40c8037, 0x37579d007883a01ca0e105e82bc14009304000f8070030, 0x19d007883a01ca0b70540280126066, 0x6c934dc17e0be02a012608003f81f40ec074037016407c03c01880b805001d]
def ts : List Step := [⟨0x6eaf3a00f107403941c20bd05c02a014009303c819c0c003e,75,0x2e0083800801d4058404480cf028c050c0a0013f026205340a5014b0292053801a80fc02c803e80580170007404200b7004b010601e0020804300ba024c03e0048014e04a80940127023205ac057015c01b2036c089015702b20370029806800e800bc075816d00ec01b408000f6020404140b6015202a6023c089805600a4022c07400d0022c028804b00dd⟩, ⟨0x37559d007502f41700a004982000f206701f00dc060029,34,0x93011b00be05940540035015a00c0022003701ba014c055010200ec01b401780eb020a03a0068015300ac028c04b009d012a0380004815602b0037c024003e⟩, ⟨0x6f5f645a6c04982000f206701f00f007603701700a404001d,16,0x2a020000c001e00b8017c041001c024e014c03680e801a001580240050⟩, ⟨0x41817e0af02000fe07d03b018007c03c01d80dc03a017,9,0x32009e007c03f006b00c001840b30050⟩, ⟨0xce803c41d00e505b82a0140093,78,0x20001000e00000988002029c00d407e016401f402bc0ba001b0234048808e812902480494091805f015002b40b980c9001e0048022803a02e4012c01f004802c4010c004815602b0045c06f8171013a028c02b0095012c05bc0b680dd01c003f8089808f00a602a8034010201ec040003b007400da00bc075816902d805a00b3815200a4022c0af006c020a03a00680153⟩, ⟨0x1f80f0075024c102079,12,0x14a028408b80a0015c01c003880dd01c001b407400d0⟩, ⟨0x37579d007803941c20bd05c02a014009303c819807c037,38,0x238079000a0338003812d018c010c0048035001e00940ab0030002200980ac003801200574029815200d001d801780eb02a601b80bb0102020a044c03680e801a00470090815c⟩, ⟨0x1babce803c01ca0e105e82e01500a004981e407c037,12,0x2d605a802b017700a601b40bb0102020a03a00680113⟩, ⟨0x67401d00e505b82a0140093,37,0x172008c0234050009c0086028404f0156014a056008b80df02f005d80ba810202d205b005a80dd01c001b407f01050226023c03600520116057807400d002a4054c0b38168⟩, ⟨0x19d007883a01ca0bc05b8280126081,53,0xc000601f403f810e006a03ec07e80d3029804d0007013d0274002006380ee017203fc08c00ac00e6038406f80ae022801600b000e0016602f805a80fe00a4022c0af015202a602a8078010602d003d40bc807100e4059c01d804d020a01b407400d0⟩, ⟨0xce803c41d00e505b8280126081,28,0x2c8058c0b101560158056007080df015c01d808000f6020405e80390071016a01b407f016701e004180b400f5020a03a00680179⟩, ⟨0x6d301c8064,2,0x47015a⟩, ⟨0x65e413801c,2,0x170154⟩, ⟨0x669413c01e,2,0x1a0154⟩, ⟨0x6d301cc066,2,0x48815a⟩, ⟨0x197704e0260038018,2,0x108154⟩, ⟨0x65e4130018,2,0x120154⟩, ⟨0x66ec150028,2,0x210154⟩, ⟨0x6d300cc064,2,0x46015a⟩, ⟨0xda603e41d20c9,2,0x84815a⟩, ⟨0x1b9007903a80e406a,2,0x4d815a⟩, ⟨0x1b7a07803a80e006a,2,0x4c015a⟩, ⟨0x65dc13609800f0070036018,2,0x100154⟩, ⟨0x375410107903a818207803901c00d4060,2,0x44015a⟩, ⟨0xcbc892c13c09c,2,0x748154⟩, ⟨0xca483241520920448060024010,2,0x68154⟩, ⟨0x6f5f34a09e02d80f807803201700b0040016,2,0xc8154⟩, ⟨0x6c933760f807382a0060008,2,0x30154⟩, ⟨0x6d301cc0e4,2,0x88815a⟩, ⟨0x32ee24b04f0270130018,2,0x118154⟩, ⟨0x19d007883a01ca0bc05b8280126021,28,0x2200ac00700c701da00d40af80cb016602f805a806d01fc05480a9811402c003c0083016801ea04140bc80520116057807400d0⟩, ⟨0x1a6ccbb03c41d00e507082f81780b70548280126031,49,0x10f019e040c06200b201b00430084010a01e2016803200fb01de004c0a60141026e04ac097815102a00520007013d027c04f009d00c701dc02e405980be016a01b407f011200b004500b000f0020c03d408280520116057807400d0⟩, ⟨0x3757a9ace803c41d00e505e02dc140093,45,0x10800f203ec03d814b00bc05ac09b805701de02c002c80ff0320055807f015202a6059c054811402c003c00938038031e01980570058020c05a007a810502f205ec036012102b8014c029008b02bc01b407400d0⟩, ⟨0xdd5eb1f3a00e807282fc16e0b0054824c10007d03c81d80dc059,32,0x5200880408130010804e0034803601de02c001a805901fe03b406c80db01b403f8082806c00a4022c0af00e801a0054c078012a02b8056c06f0083⟩, ⟨0x1babce803c41d00e505e02dc140093,50,0x7d8108029801e009e819001dc0648049807b02d6017402b009002b0064401c0066024e048403700ae02b803f80ac80dc022601b0029806d02a4054c0b3817b00b002a408a016001e004180b400f5020a05e4029008b02bc03a0068018f⟩, ⟨0x1ac60e084001e20ec07403841700b0054829010007903b01d00ce038,19,0x49401e805f00ee01f003e80790218042004f804001f603f4077814c026e04f409e0158⟩, ⟨0xce803c41d00e505e02dc140093,50,0x8600f801f603f40a58148026e04d4077805901fe03e4077019400ac023404e00a1013c029408b80df032604500548160016a037407000fe0226023c089005300a4022c0af006d02a4054c0b380f0020c05a007a810501d003400bc817b⟩, ⟨0x3e01e20e8073038417c0b705782a4148093,20,0x2c6034c08800e5029e04e409a013501de03c405a80da0196035c07f010601ea041407400d0⟩, ⟨0x1babd3687c03c01dc07e03c41d00e507082c014009c04982000f2060,32,0x1d4042c04480fb021001e003d808302d6017402b0090014e049c03700ae02b8036406d815901b8044c0298052011601b4083010501d003400ac0156⟩, ⟨0x67401e20e807282dc140093,30,0x6f819702b005580a701470288058806b019600ec040007580f6020406540bd80f500da041407400d0022604480af00aa02ce05a00780179⟩, ⟨0x1e00e807282f016e0a9050024c102079,32,0x14a028408b80b00202039c05e807501c8035002c0115014005d80380072016202f806500d701ba038003680fe020a044c029008b02bc03a006800f0⟩, ⟨0x37579d008003f41d00e505e02dc140093,52,0x1d80228041802f010e0178018806700d4015c01c00b002be0404055803501ce051406900bd00ea013807200d501a8016008a80be0194035c07f0105022601b002980520116057803680e801a0054c0b400f0033206600bc81670242049c095015c⟩, ⟨0x33a021d0cc04001d00e505f02e01600ae0548280126021,16,0x4c009401680cc016800d40af80b50194032c036810501d003400a980f0⟩, ⟨0x6eaf5359d010e86601f80be05c02b81520a0049822410007903b00f806e026,28,0x3a00d400d80b4004e02ec0128079019e01ec041805e02d602d4065805302a6047c090812702b8019803680e801a0029c0570156⟩, ⟨0xdd5e7402000e807282f81780b70580280126066,58,0x8680f70206041006c00640098026405800a200ae02900ce0038033603c402d004001de04dc097815102a0052009e013a01dc02e406e80fe020a044c036005300a4022c0af016801e004840ae0066015c0248070011202ac0560048006e033406640cc017902ce01b407400d0⟩, ⟨0x6eaf3a0100074039417c0bc05b8280126066,51,0x15c02f00b0010600cc061802f004a00440af8027001c00e003100f2019003cc027019d02aa05580ac0090019602cc05f00b501fc0414036005300a4022c0af015202a60484093815c00dc06640cc017900cc01b407400d0014e02b80cd0167⟩, ⟨0x6eaf3a0100074039417c0bc05b82c0140093,36,0x1e203bc0ce0137025e04f009d00ee017203f8082806c01e000fc0ac00de012e02500b5805600a60148045815e00dc06680cc817902ce01b407400d0033002580cf0113⟩, ⟨0x37579d008003a01ca0be05e02dc140093,52,0x18600bc0128011004e003801c0062019001380cf815502ac056006f00970128020c0b5805d00ac02580cf00cb016602f805a80fe020a044c036005300a4022c0af015202a60484093815c00dc06640cc017900cc01b407400d0014e02b80cd0167⟩, ⟨0x1babce804001d00e505e02dc140093,70,0x43006501c60184017802702c202ec00400b700f205580ac00810108056c040002a00520088067807b010604c0099803600bc05ac09c013600ae057c07780b0006a016407f80ed00ea06800538066015c06680950128024e048408c815c01b2036c06d00ca01fc0414036005300a4022c0af006d01d003400a980f0033206600bc8167⟩, ⟨0x1ba90a083f810007a038819c07c037,5,0x55025202bc0900121⟩, ⟨0x33a010007e83a01ca0be05e02dc140093,77,0x11e0014012800d004900a2002c01381a2003a009405b00bc00800394088015f020202ac0070035025c039c0a7813900c403d0064004e01a2035406a0058022a036806580d7016602f807f0105022401b0029806d015403c00cc817901c205540ab015801be02800cc0056011a027005080dd013c029408b8113016a06840a9015301c0023c0b380520116057807400d0⟩, ⟨0x33a0100074039417c0bc05b82c0140093,78,0x75008901cc030406000ba0176031400780bf0028018c01c00390336019807880ad01de049c0a30143028404dc097806f027c04ec09e013a022802a407700b902c0036406d80da01fc041403600aa02d003c00cc817902aa05580ac00df00b6068c050019800ac023404e00a101ba02780528117022602d40a90153011e014c029008b02bc038003680e801a0059c07081a1⟩, ⟨0x6ea44940fc03c81d80d003d,9,0xad002c0198033803c00a2005c0368105⟩, ⟨0x19d008003a01ca0be05e02dc140093,55,0x308071002c026404b005a002f006a00440af8038034a003806400f3009c069002d81a30194032c05980be01fc0414036005300da06640bc80e100ac0148045815e01d0034004a008d0138027805a815202a6023c0b380a00142029408b811301ba06840cc00e0⟩, ⟨0xce804001d00e505e02dc140093,56,0xc2015409480af015a048c093803900de057c0d2805b015200d402c016001fe03b403a81a60128015804680a00138028404f0156014a056008b80e101be068405a80dd01c003f80828113011e01b002980520116057803680e801a005480a980f0033206600bc8167⟩, ⟨0x6eaf2ec0f007403941b00bc05c02c01520930350198090031,22,0x5100a60132026800a000e017602dc03c81580120024806e80e0016602f805a806d01d003400898112⟩, ⟨0x3757a6ccbb03c01d00e506c02f01700b0054824c10007f03e81e40ec06a034812007c031,20,0x17602dc00780790026056003080de00d6025c0498094012c06a003680e801a0044c095015c⟩, ⟨0xcd103a01ca0d806482f01700b00548280126021,14,0x8000e004a02ec05b80cd016602f805a806d01d003400a900f0⟩, ⟨0xdd5eb1c1e00e504981e40d4069,6,0x4b8094012c024006f0113⟩, ⟨0x1babcd103f81f80f007403941780b805802a414009304001e407c037,25,0x38035406a403c815602b006ac03d808302d60178053806600ae049c090806e015c02c00ae005300da03a00680152⟩, ⟨0xd4d05e01d00e505e02e01600a9049824410007903b01a00ce019,6,0x5d80b700f2020c0140082⟩, ⟨0x1ba9d4d67402800fe07e03a01ca0bc05c02c01520a004982000f207103380f806e020,24,0xc2015409480af015a048c09381ad004a03140078014007200e0029806d02a4054c0ab01a50128015807400d0⟩, ⟨0x37afba9da76c8b5359a207f03f01d00e505e02e01600a9050024c10007903880f806e021,21,0x8500f4015002a8079015806a8053808300de0208095012700da03a0068005601280234070008f⟩]
def os : List (Nat × Nat) := [(369,0x6eaf3a00f107403941c20bd05c02a014009303c819c0c003e), (370,0x37559d007502f41700a004982000f206701f00dc060029), (371,0x6f5f645a6c04982000f206701f00f007603701700a404001d), (372,0x41817e0af02000fe07d03b018007c03c01d80dc03a017), (373,0xce803c41d00e505b82a0140093), (374,0x1f80f0075024c102079), (375,0x37579d007803941c20bd05c02a014009303c819807c037), (376,0x1babce803c01ca0e105e82e01500a004981e407c037), (377,0x67401d00e505b82a0140093), (378,0x19d007883a01ca0bc05b8280126081), (379,0xce803c41d00e505b8280126081), (380,0x6d301c8064), (381,0x65e413801c), (382,0x669413c01e), (383,0x6d301cc066), (384,0x197704e0260038018), (385,0x65e4130018), (386,0x66ec150028), (387,0x6d300cc064), (388,0xda603e41d20c9), (389,0x1b9007903a80e406a), (390,0x1b7a07803a80e006a), (391,0x65dc13609800f0070036018), (392,0x375410107903a818207803901c00d4060), (393,0xcbc892c13c09c), (394,0xca483241520920448060024010), (395,0x6f5f34a09e02d80f807803201700b0040016), (396,0x6c933760f807382a0060008), (397,0x6d301cc0e4), (398,0x32ee24b04f0270130018), (399,0x19d007883a01ca0bc05b8280126021), (400,0x1a6ccbb03c41d00e507082f81780b70548280126031), (401,0x3757a9ace803c41d00e505e02dc140093), (402,0xdd5eb1f3a00e807282fc16e0b0054824c10007d03c81d80dc059), (403,0x1babce803c41d00e505e02dc140093), (404,0x1ac60e084001e20ec07403841700b0054829010007903b01d00ce038), (405,0xce803c41d00e505e02dc140093), (406,0x3e01e20e8073038417c0b705782a4148093), (407,0x1babd3687c03c01dc07e03c41d00e507082c014009c04982000f2060), (408,0x67401e20e807282dc140093), (409,0x1e00e807282f016e0a9050024c102079), (410,0x37579d008003f41d00e505e02dc140093), (411,0x33a021d0cc04001d00e505f02e01600ae0548280126021), (412,0x6eaf5359d010e86601f80be05c02b81520a0049822410007903b00f806e026), (413,0xdd5e7402000e807282f81780b70580280126066), (414,0x6eaf3a0100074039417c0bc05b8280126066), (415,0x6eaf3a0100074039417c0bc05b82c0140093), (416,0x37579d008003a01ca0be05e02dc140093), (417,0x1babce804001d00e505e02dc140093), (418,0x1ba90a083f810007a038819c07c037), (419,0x33a010007e83a01ca0be05e02dc140093), (420,0x33a0100074039417c0bc05b82c0140093), (421,0x6ea44940fc03c81d80d003d), (422,0x19d008003a01ca0be05e02dc140093), (423,0xce804001d00e505e02dc140093), (424,0x6eaf2ec0f007403941b00bc05c02c01520930350198090031), (425,0x3757a6ccbb03c01d00e506c02f01700b0054824c10007f03e81e40ec06a034812007c031), (426,0xcd103a01ca0d806482f01700b00548280126021), (427,0xdd5eb1c1e00e504981e40d4069), (428,0x1babcd103f81f80f007403941780b805802a414009304001e407c037), (429,0xd4d05e01d00e505e02e01600a9049824410007903b01a00ce019), (430,0x1ba9d4d67402800fe07e03a01ca0bc05c02c01520a004982000f207103380f806e020), (431,0x37afba9da76c8b5359a207f03f01d00e505e02e01600a9050024c10007903880f806e021)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 369 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2cd161caf856f2a094d4a2e50427913689884c325a92c0934488243121490448123290408184091ff0f787b43d91ea8f4c7843be1dd0ee473e3911c70e287123791bb0d686943121880c085d82e616f8b7856e2931480a0c4542020eb871c3841b40c285741d2005 else (if page<2 then 0x482236919a86a431a1750928474119fe8fec7f53f69fa8fd27e63f29f90f9e7a53c59e20f047803be9de4ee876b3b49da0ec075939c9cd0e5a7283929c58e2a70e3851c1cde06ee3759ba0d726b13521a88d2868a33699a4ca26072ff97c8be05ea2f01770bb05a0 else 0x61d3085822bf75f5af85786bb65daaed16caaf35762b8d5c2ade56eab695b2acd564aaf1558aa9552aa55528a915472a2d514a7853a29694aea545282931496a49523a8c1454a28513a87943aa18509a7fd3f29f84e426f137099f4cf26512f29734b32549218907)) else (if page<4 then 0x784bc09dc4edd76e3b45d88ebd75e3aa5ce0e6f734398dc96e2f70db805bdaddc6e93725b8ada96ce35fdab4d2e695b4a9a50d27692b491a44d21690347da3cd1b68c3459a16d0a68033ed9f0cf667833bd9dcced67633a99b2cc465d32ad950ca164ab17189cc4b else (if page<5 then 0x8f5478a3c31e08efc77a3a51ca8e4471e38d1b48d7c6ba34f1a68d2468e34518b8c3c5fa2f11778b545a62cf1668b244e62030fb87a43c21dd0e787343921810b3839c17e0bd05b82cc1560a300f7f63fa1fc8fde7eb3f35f70fa57b83d6deb0f477a33ce9e5ef26 else 0x13939c94e3e71d38d9c64e2e70d35a9a84d3a65b325982cc0e6012c99644ae653b290942ca0e4f327893b49d24e526e933c9964ad24a91f48f647923b91d48e6471232912c89244321990ac8424191f2))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4753 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4753 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4753 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4753 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4753 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 29, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 349) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg349 : ∀ k : Fin 2, 4753 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 4798 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (349+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 351) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg351 : ∀ k : Fin 2, 4798 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 4855 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (351+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 353) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg353 : ∀ k : Fin 4, 4855 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4908 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (353+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 357) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg357 : ∀ k : Fin 4, 4908 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 4957 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (357+k.val)-4908) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 361) : 4908 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4908) := by
  have h := origin4Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4908 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4908+(i-4908)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4908) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg361 : ∀ k : Fin 8, 4957 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 5012 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (361+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 369) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5012 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4957) := by
  have h := origin5Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5012) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4957) := by
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5012, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs353 : i < 353
  · by_cases hs349 : i < 349
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs351 : i < 351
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
  · by_cases hs357 : i < 357
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs361 : i < 361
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
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6]
  by_cases h : i<5012
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5012 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5012) hj
    change Sat f (wantedMask (i-5012))
    rw [q]
    exact outGood f good _ hj
