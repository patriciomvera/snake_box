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
def ws : List Nat := [0x8a009002800c004, 0x4a012606801680a4022004, 0x4a012606801780a4022004, 0x6eab2ec07201d00b8058004, 0x4a00ce03701800a4022005, 0x6f5f4d80c105b81d008203701900a4032005, 0x4a00d003801800a404c005, 0x4a00f206801800a404c005, 0x21c04e00f004001e006, 0x148044012007, 0x5c012007, 0x11c01e007, 0x1b806402e007, 0x1b807c02e007, 0x1b80a404e007, 0x334411804c024c0b003801b8080014008, 0x19a208c026008203801b807c028008, 0x9403a812606801b80c0052008, 0x930148064014009, 0xcd106601700a004980a4014009, 0x112009, 0x2500ea04981c40d004901b80c005200a, 0x34d800b, 0x4700b6041010007402800c, 0x4700aa04d01e008003a00c, 0x26807402200d, 0x8140dc03e01800bc04c00e, 0x28808402200f, 0x2f808403e00f, 0x2f813c08e00f, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x20808403e011, 0x388104062011, 0x1a400540104062011, 0x126013, 0x8c01e40ae03801b8080032014, 0x1bd702d80f807803b019008003a014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x154032015, 0x66015, 0xea015, 0x2f011804001e40ce05801c0080032016, 0x1bd702d80f807803b019008003e016, 0x9b01d807c03801b80c804c016, 0x37afa6c03b01a00ce04101b80b8052016, 0x1b807c032017, 0x1640ae017, 0x6688130018, 0x20808403a019, 0x20808403e019, 0x1bd706082dc0f206702080dc052019, 0x5e010007903b019c092019, 0x3c81640aa019, 0x3c81640ae019, 0x668813801c, 0x20808403e01d, 0x3e81740aa01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0xbf02000fe07d03b016c07c01f, 0x100079033810407c03c01b80c0052020, 0x6ea41f808003c819c08203e01b80c0052020, 0xa0020008203e01e00e0060020, 0x608104062021, 0x608204082021, 0x4a00d006701b80c0052024, 0x3480c4052025, 0x66025, 0x14a025, 0x8140ec06e034019c08c026, 0x3380dc052027, 0x34dc0a801d00b8058028, 0xd3702a00d6028, 0x69b0150028, 0x2080c405e029, 0xbc04a010007903380dc060029, 0x83410007903380dc060029, 0x6f5c10007903380dc060029, 0x34dc09002080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x17804001fc0fa07902480e006e029, 0x3c81a4092029, 0x6dfb6460f003c81a40cc029, 0x3c81a40ce029, 0x3c81c40d2029, 0xd3600e805c02c, 0x1b406202d, 0x3e81c40da02d, 0x15e02f, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x34dc0a80388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0xe6033, 0xea033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x6d4364617e0bc02000fe0790388178082037, 0x6eac2fc0fe03c81ac082037, 0x5e0100079034019c0b0037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x6eaf6460fc07502000f20720320160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903b01a00aa038, 0x5e010007903b01d00d0038, 0x364610007403941c20bc05b82c01480a004c824c12208003c81c80e0038, 0xd603b, 0x3f81f40f603b, 0x1a4008003f41e20e807282f016e0b0050024c12203b, 0xd2002b815803b, 0x1a40078830416203b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60820408203d, 0x17a03d, 0x5f810007f03701640ae03e, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80dc03e, 0x7282dc12603f, 0x494040, 0x37560fc04001e40d6041, 0x4081e40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x6f5b753b2107e03e0102041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0xd4e69b4190048, 0x6a68190048, 0x6bdb58e0f804981c80b2049, 0x3c81a40ce049, 0xd646a6c19804c, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x1b2059, 0xd926bdc1b405a, 0x3f81f40f605b, 0x1ba05d, 0x1be05f, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0x37afb2507503980cc064, 0xda76c840cc064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda76c841cc066, 0x36a1af6d63e7404ce17807a032414809303c81c40d0067, 0x1bc0d2067, 0x3c81c40d2067, 0xd6067, 0x3f81c40de067, 0xe6067, 0x6eaf64a067, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0xda06b, 0xde06b, 0x1baacbb02180e406b, 0xe606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1e2071, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0xee073, 0x6c88126073, 0x6d40126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0x1f2079, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x21c07083041500a004c824c120086, 0x21d05f02b814009f04d0258120086, 0x126087, 0x67401e80ea05c02c014e0a404c824c122088, 0x1c80e303a01cc0d80648310126088, 0x648264122089, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x4480ea05d02b815808a, 0x8b01e20ea06082e816208a, 0x12608b, 0x8841d80bc05802b414808c, 0x8c41d80bc05802b414808c, 0x56827412208d, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x4001e20ec07403841820be05e02e0140091, 0x6082c415e091, 0x788304162091, 0x7883841a2091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x136093, 0x8003c41d00e5070834017c0b8058029013a093, 0x8741f80fb07082f813e093, 0x33c0ff07082f813e093, 0x8003d01e20e807283401780b70580290140093, 0x4420fd07282e0148093, 0x166093, 0x1fa07e03ec174093, 0x7e83c41d00e50708334182093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x708364192099, 0x8741f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x39415a0a5, 0x17a0a5, 0x39418a0a5, 0x3b41ca0a5, 0x7883041620ad, 0x7f02000fd07d03941780ad, 0x30417a0ad, 0x4941fa07f03ec1b40ad, 0x7883b41ca0ad, 0x7883041620af, 0x6082fc16e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07d03b01ca0bc, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x3d41ca0c5, 0x7883841a20c9, 0x3ec0fe07c03dc1cc0d6, 0x7f83dc1de0df, 0x1ce0e5, 0x1d60e5, 0x7e83c41da0e5, 0x3d41da0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x41810f, 0x37ae119, 0x37ae11d, 0x422129, 0x37ae129, 0x40a137, 0x37ae137, 0x37ae141, 0x418171, 0x37ae171, 0x408179, 0x41a179, 0x420179, 0x37ae179, 0x37ae17d, 0x41817f, 0x37ae17f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x44019f, 0x45a19f, 0x43a1b7, 0x4381c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x43a1c7, 0x4521c9, 0x4481e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x43a1fb, 0x4421fd, 0x4481fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x37adbab, 0xdd583c01ca0a804981a80cc031, 0x7282dc126061, 0x10007e83941c20bc05c028013a093, 0x37ae0ea049819c06e030014807c02200a, 0x1a4008003c41d00e507083041780b7052828012203b, 0x1babcd103941c20bc05c028012603d, 0xd3602e815c0ac, 0xdeb899c126030014808003200a, 0x334412808003c41d00e507082f81780b8050024c12206701c00c005200a, 0x4001fe0fc078838417c0ba057828013e093, 0xdd5e5d81e20e8072838417c0bd057828013e09301f00e006001d, 0x1b22cd1026012606a033819007803701800a404802000e8044014008, 0x6f5b7539a208003941c20bc05c028012603d, 0x20c03f81f407c03c01d80dc03e01d, 0x33a00e505b8280126078, 0x67401d00e507002dc140093, 0x11283841700a80500264126090, 0x69b02000ff07e83c41d00e507082f81780b80540280132093]
def ts : List Step := [⟨0x1babce804001d00e505e02dc1500a004982040d4066,36,0x17a02e005500a902d400cc0878160019003180318044010a021c04300f00106043408b81200134056807d80e302a4059c0b40158014003cc08f8016009a05500ab009f⟩, ⟨0xce809282000f107603a01c20bc05b828004201d,11,0x3f406d803e003e00ec0108083021a045c0a88152⟩, ⟨0x3757a6cce804001fa0f107403941780b70540280126080,28,0xf0007c029802400c801080b6003a0242056c041006900d002680ad008302a205780b40152021a045c07d80e3025a05600a9804d⟩, ⟨0x8003c41d00e507082f81780b80500274126091,8,0x204039006d80dd022e03ec07180de⟩, ⟨0x1a6ccd104001e20e807283841780b7050024c04201f,22,0xa480d60216036008380ff02be0438084816e01bc037400f803a004400ec041810d022e03ec0718151⟩, ⟨0xd3607042000fc07883a01ca0e105f02f01700a8050027c132093,16,0x20e057c06d00db01f203640b480e5027a05080a080e001d2045c07d80e3⟩, ⟨0x34d810007e03c41d00e507082f016e0a8050027c132093,13,0xcc0196042006e80fe02e003f406680e0021a045c07d80e3⟩, ⟨0x3757a9ace804001e20e807282f016e0a80500264126080,44,0x11a038402a813c0190052c087810b01b6048807380de02ba007c029802400c801080b7803e02e20208034806801340568041815102ce05780b40152021a045c07d80e3025a04cc0ac0153009a03180b68154⟩, ⟨0xdd5ec8b4d99d008003c41d00e505e02dc140098049820005201f,31,0x244017003900a600a8015800f00840040018816f010401a4034009a02b4020c0b3815e02d0043408b80fb01c6049c0968158002400cc0a90016⟩, ⟨0x34d997608003c41d00e507082f81780b70540280126031,16,0x244039c06d80de02ba007c029802400c8020c086811701f6038c0a9804d⟩, ⟨0x3757b22d4d67402000f107403941780b70540280126080,26,0xb7001f0074008001a016002e803f401f0173006605c8041810d022e02680ad00fb01c605440a9016802b000580268154⟩, ⟨0x1babce804001d00e505e02dc1500a004981c80d4066,50,0x7a811b0202033c0a3014501f004e809c01370066004c0090014011a004400a805902b202a40ba809b0170037c07480f0021a045c04f00680134056807d80e302a4059c0b40125024004a80ac00a001e6047c00b004d02a8055804f816b⟩, ⟨0xdd5e7402000e807282f016e0a8050024c0d4066,38,0x17800c001c0000002803302e402a802c8074017a019805d80ba02ec05ac026801602a8055804f802501aa045c090008200d201a004d015a010603ec071815202ce04b00998158⟩, ⟨0x6f5f4d99a213384001fe0fd07883a01ca0e105f02f01700a8050024c060020,5,0x3302c005a80268016⟩, ⟨0x8902000ff07e83c41ca0be05e02e0140093,14,0x6981110206042008900fe029e050806a811701f6038c0900121⟩, ⟨0x1babd9267402000f107403941780b70540280126081,52,0x12402500130017005200cc0b4817900300064048015602a805e000f00db0074043c09080eb02b6032006300630088021c04300ec01dc03b406500d5019a03bc090006900d002680ad008302a2059c0af016802a4043408b80fb01c6049c0940158⟩, ⟨0x1babd4d67402000f107403941780b70540280126067,17,0x36006601340b901540106045c034009a02b403ec071815202ce05600bd00a7⟩, ⟨0x1babd3667402000f107403941780b70540280126067,19,0x2f803a00c600b005b40268069010604cc0ac006f02ce01a004d015a01f6038c0bd00a7⟩, ⟨0x67402000fd07883a01ca0bc05b8280126021,10,0xb6003a0242056c086811701f6038c0a90168⟩, ⟨0x3757b23d3684001f80f107403941c20bc05b828013209304001e40ce03c,51,0x3e806a010f0216032005980c3010001ec03e0097012c026404c011c028e05280460139027604e8051008f01c401d004980be00e2031806a80e9021a045c04f015701de04800410069010604cc09a013602b0029803780680134056807d80e3⟩, ⟨0x10007883b01d00e105f02f01700b00540280132093,7,0x5080b480fe01b6045c07d80e3⟩, ⟨0x6c8c2000f107603a01ca0e105e02e816e0b0057028013209304882000f2072,16,0x292034808580ff01bc01d406a812000d201a004d015a010603ec07180b6⟩, ⟨0x1babce804001e20e807282f016e0a80500264126067,44,0x20c04100a780d1029a05a40658180021c043c084817f00c801080be812102fc033407700d502400208034806801340568041816702bc05a00a9010d022e03ec071812d02b002980bd00a701e205580bd817c⟩, ⟨0x67402000f107403941780b7050024c042019,16,0x1fa05b801f001f007400d401000340106043408b80fb01c605440a90168⟩, ⟨0x4001e20ed07403941a00bc05b82c0140093,3,0x39c0810122⟩, ⟨0xdd5e7402000f107403941780b70540280126067,63,0x25001f8092018c00e001c80e8005a03fc01880c801a400f8087010f021203f407f01440292052c085818300c801080c1011c011800dc019818102f805580bd817a01d803b807680d502ae03bc090008200d2020c0af016802a4043408b8127025a04cc09b0158014e01bc0b380680134056807d80e3⟩, ⟨0x1babcd103c01ca0b8054028012608103c81a80ce037,25,0xe802700120009804500220160026801602a8055807880a8018c018c04280860106045c07d80e3024004a80ac00a6⟩, ⟨0x1babd3666882000f007283841780b80540280126079035019c07c037,35,0xe8013815b0122031801900a8017c00b0032803000c4010c039807400dc014c027004f00b001340a98117024001a404180fb01c60578095013302b002980378185⟩, ⟨0x6eaf6a1b23ce803841b00b7050024c10007903880dc04201d,23,0x1b004b80c8007a039809e813701fa038801f0033007600d00700083021a045c07d80e302a404cc09b0158⟩, ⟨0x6eaf3a010007403941780b7054028012606a,74,0x678146028a040409d0137014203400708033011800e404700920128009c00f8060004601080c3803a02b6031804980be0180019c016007300dc01c805180b501e205580aa0186030a061005600b800de029c053017701d803b807680f0023e05540ab80ef0240020803480680134056804181510184059c0af016802a4043408b80fb01c604b40998158⟩, ⟨0x6eaf3a010007883a01ca0bc05b82a0140093,37,0x520084036c0be8121010805e8041006902bc05a00a9010d025a01d8026015502ae03bc04e00a40240047c04f010f00da06200b38083026c0560034009a02b4045c07d80e3⟩, ⟨0x37579d008003a01ca0bc05b82a0140093,29,0x5f00c0021402b80b5031203c40ab01540170013005900af015c02900588076031004bc0ac00f0010603ec071815502ae03bc0900167⟩, ⟨0x6eab2ec10007e83c41d00e507082f81780b8054028013209303f01a006e030,34,0x800300040010095007a003c031c0bf80db02d4032806a811701f6038c07a0153009a05500ab00f2013a02ac05b80f0016002f00920120019a03cc04f0121⟩, ⟨0xdd4e9b33a010007a03c41d00e505f82f016e0a004982040ce029,28,0x1bc039c00f80ff02b8057c063803e021c043c08480fd01140480034009a02b405440a90168002c021c0b38063022e020c07d80e3⟩, ⟨0xce804001fa0f107403941780b70540280126081,55,0x3d8024017902c8031c0090036006600780c580db031800e8090815b0246037c07480ca01aa0434034009a02b405a007a001600b0027405580b701e002c005e0124024003340a8815201e60278026815402ac03c80c5008702ce01f40220063022e020c07d80e3⟩, ⟨0x67402000f107403941780b70540280126081,51,0x2400f000002c2001c008810f02540310044018d00c6021c043002501940354086811700d2020c061016801e8005802c01670094027405580b701e002c005e0124024003340a8815201e60278034009a02b403ec071804d02a80558079018a⟩, ⟨0x67402000f107403941780b70540280126021,12,0x2e200cc01f018202fa05bc0a9016802a80558079018a⟩, ⟨0x1ba9cd104001ca0e105e02e014009304001e40ce03e01b80c0052020,6,0xb2804000a2020c07d80e3⟩, ⟨0x33a010007883a01ca0bc05b82a0140093,65,0x1660074031406380d8026204cc06b80740296030008580e7020e01e006f003e00f2057400f810f021203f4029802402e801840320190031e06380868117010401a4041816801e8054c03780680134056807d80e300b0027405580b701e002c005e0124024003340a8815201e602780b3804d02a80558079018a⟩, ⟨0xce805f82e010007e83941780b7050024c0fe071034019c06001e,23,0x53809f0113007a02cc061809700be01ac03500a501c0045c041006801340568042808301f6038c0b38123⟩, ⟨0x6f5b753a6cce805f82e010007e83941c20bc05b8280126071034019c060021,29,0x15f0222037008900fe01fe04080a180e8029c04fc09f00e6018e064807e803e003e00ec010803a02b6020c086811701f6038c0a88152⟩, ⟨0x19d008003a01ca0bc05b82a0140093,63,0x280178000008e001c0228011025204ac099013000e802fc0628193025c04d40c8005000a2015004280b40322012802c006f013a02b4055804d002c02c005b81540178055809200f401e40628066802501aa03c0079810d022e048004f008200d201a004d015a010603ec071815102a403080b38168⟩, ⟨0x6eac1fc0fc078039415009304001e40cc037,26,0x5e80b8015402a402c804d02a8055803a009f017c01c00998084018c03200ac00f0024001a404180fb01c60280079811f⟩, ⟨0x65d81fc0fc078039415009304001e40cc037,12,0x15602c005b80bc0248065405000cd01e003cc090011f⟩, ⟨0x37560fc07802a012608003c819c06e030,20,0x1e202d40ab00a302a801d002680be00a204cc063015800d2020c07d80e300de02e005300f0⟩, ⟨0x3f81f80f0054024c10007903380f806e030,47,0x2000e800b00360070024801a0260016802e007400ee017c02f00bf00d601a805280c5018e0498097013500a201280208050009a028c0aa00b402ac02dc079019701e001a404180fb01c6030803780b9014c02b405200f3⟩, ⟨0x1e00a804981e40d2067,10,0xab00f102a802d402680a300b002e005300f0⟩, ⟨0x6eac1f808003c81d80d0038,5,0x74017c04cc0630158⟩, ⟨0x197608083941c20a804981e407c037,24,0x2a601880aa00b402ac02dc079019a0332066003780a6032c046408c011a019203c0079811700d2020c07d80e3⟩, ⟨0xce804001f80f1075038417c0ba05602a014009304081e40c8037,43,0x680060060012802c006f007c02740b1005d0156057c0268016016e02c00950154017803100440156024803d007900c600c6021c04300cd004a035407800f3022e01a404180fb01c605440a900c2⟩, ⟨0x37579d007883a01ca0e105e82bc14009304000f8070030,16,0x7c00ec0b1804202a201f80458083007403f008b80fb01c605480968158⟩, ⟨0x1bd7d4d67401e20e807282dc1500a004981d00d2031,59,0x47808e8099021803dc0a3814a029805000670139027404dc06800e101f000cc014808d0050015802300ed01c003a40868120023e01a4061007e022a04000458089007403f00ca019b02ce020808b806500a60134034009a02b4037800f802402a6055004180fb01c605440a90168⟩, ⟨0x37579d007883a01ca0b70540280126066,48,0x22c03a80a8014d0290043008500c800e003040cd019e01bc007c012019d02be054c0aa0156013e02f804200c602b001a4044819c0116020c08801050228065008b819b02a20548041016802ce01a004d015a01f6038c04f0120⟩, ⟨0x19d007883a01ca0b70540280126066,14,0x5580b7016002f0092019f0140033407800f30240047c0a88152⟩, ⟨0x6c934dc17e0be02a012608003f81f40ec074037016407c03c01880b805001d,16,0xf600f002d80920096025003b809500fe020407600ee01da05580aa004d⟩]
def os : List (Nat × Nat) := [(363,0x1babce804001d00e505e02dc1500a004982040d4066), (364,0xce809282000f107603a01c20bc05b828004201d), (365,0x3757a6cce804001fa0f107403941780b70540280126080), (366,0x8003c41d00e507082f81780b80500274126091), (367,0x1a6ccd104001e20e807283841780b7050024c04201f), (368,0xd3607042000fc07883a01ca0e105f02f01700a8050027c132093), (369,0x34d810007e03c41d00e507082f016e0a8050027c132093), (370,0x3757a9ace804001e20e807282f016e0a80500264126080), (371,0xdd5ec8b4d99d008003c41d00e505e02dc140098049820005201f), (372,0x34d997608003c41d00e507082f81780b70540280126031), (373,0x3757b22d4d67402000f107403941780b70540280126080), (374,0x1babce804001d00e505e02dc1500a004981c80d4066), (375,0xdd5e7402000e807282f016e0a8050024c0d4066), (376,0x6f5f4d99a213384001fe0fd07883a01ca0e105f02f01700a8050024c060020), (377,0x8902000ff07e83c41ca0be05e02e0140093), (378,0x1babd9267402000f107403941780b70540280126081), (379,0x1babd4d67402000f107403941780b70540280126067), (380,0x1babd3667402000f107403941780b70540280126067), (381,0x67402000fd07883a01ca0bc05b8280126021), (382,0x3757b23d3684001f80f107403941c20bc05b828013209304001e40ce03c), (383,0x10007883b01d00e105f02f01700b00540280132093), (384,0x6c8c2000f107603a01ca0e105e02e816e0b0057028013209304882000f2072), (385,0x1babce804001e20e807282f016e0a80500264126067), (386,0x67402000f107403941780b7050024c042019), (387,0x4001e20ed07403941a00bc05b82c0140093), (388,0xdd5e7402000f107403941780b70540280126067), (389,0x1babcd103c01ca0b8054028012608103c81a80ce037), (390,0x1babd3666882000f007283841780b80540280126079035019c07c037), (391,0x6eaf6a1b23ce803841b00b7050024c10007903880dc04201d), (392,0x6eaf3a010007403941780b7054028012606a), (393,0x6eaf3a010007883a01ca0bc05b82a0140093), (394,0x37579d008003a01ca0bc05b82a0140093), (395,0x6eab2ec10007e83c41d00e507082f81780b8054028013209303f01a006e030), (396,0xdd4e9b33a010007a03c41d00e505f82f016e0a004982040ce029), (397,0xce804001fa0f107403941780b70540280126081), (398,0x67402000f107403941780b70540280126081), (399,0x67402000f107403941780b70540280126021), (400,0x1ba9cd104001ca0e105e02e014009304001e40ce03e01b80c0052020), (401,0x33a010007883a01ca0bc05b82a0140093), (402,0xce805f82e010007e83941780b7050024c0fe071034019c06001e), (403,0x6f5b753a6cce805f82e010007e83941c20bc05b8280126071034019c060021), (404,0x19d008003a01ca0bc05b82a0140093), (405,0x6eac1fc0fc078039415009304001e40cc037), (406,0x65d81fc0fc078039415009304001e40cc037), (407,0x37560fc07802a012608003c819c06e030), (408,0x3f81f80f0054024c10007903380f806e030), (409,0x1e00a804981e40d2067), (410,0x6eac1f808003c81d80d0038), (411,0x197608083941c20a804981e407c037), (412,0xce804001f80f1075038417c0ba05602a014009304081e40c8037), (413,0x37579d007883a01ca0e105e82bc14009304000f8070030), (414,0x1bd7d4d67401e20e807282dc1500a004981d00d2031), (415,0x37579d007883a01ca0b70540280126066), (416,0x19d007883a01ca0b70540280126066), (417,0x6c934dc17e0be02a012608003f81f40ec074037016407c03c01880b805001d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 363 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26d13109804a1244121882040c2048fcc7ca3de1ed0ee473e3911c50e106fa3791ba0db46d63591a50d1867c3131890bc05d82e616f8b7855429f14a8a084b823f11c88a841a2020eb874c3841a10bb05982ba15b0a8050427e11c07903bc1ae09c00f005802a003 else (if page<2 then 0x3c11e00ef47743b99da8ed27653b01d7ce747393941c90e4270a3839c10dfc6fd3781bb8dd66e835d9ae8d626a234a1a4cd1c68834219f8cda6453189844c1060730297fcbee5f22f817b8bd45e92f4178cbc05ca2d1961caf45752b695a0aaa54129a94109e44f1 else 0x554aa9552aa94548aa4151ca8b5452a054f2a78537a9a14b6a5a52ca9614aea5552a2931496a4751aa8c1456a2a514289d44ca1e50c284d3f29f64f4a7213729b84cf26512f69734b3243120e89743521910928473fd1fd8fea7ed3f51fa4fcc7e43e79e94f16785)) else (if page<4 then 0x719b805bdadd26d4b679b38d926ad34b9a5ad28693b495a48d22690b481a3ed1e68e346da30d0b68134019fecf767b33c19decec6753365998cc965d31ed8d4c4b61f30e9842c1d60b3055828be75db2ebd6caaf3578abb15c2ade56eab695b2acd564aaf155eaac else (if page<5 then 0x8dc46d63691a78d346963491a38d145fa2f51778b5459e2cd1648aec5662030f4877439e1c90cd86042a60e907382f416e0b505982ac0ee01efa57c23d79ebaf5b7ac3d1de7af3a79c3cdde5ef26784bc11e04edd76e3b45d88ec1759bac5d52ea8751b8f5c74e38 else 0x4d726b735a9a84d3a6873409934c96637311981cbea5df2ec9744ae653b29093cc9e24ed274939499e4cb256929494649523e91ec8ee47323891147ce3d51e38f147823bd1d2))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 25, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 345) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg345 : ∀ k : Fin 2, 4753 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 4798 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (345+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 347) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg347 : ∀ k : Fin 3, 4798 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 4855 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (347+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 350) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg350 : ∀ k : Fin 6, 4855 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 4908 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (350+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 356) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg356 : ∀ k : Fin 7, 4908 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 4957 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (356+k.val)-4908) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 363) : 4908 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4908) := by
  have h := origin4Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4908 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) := by
  simpa only [show 4908+(i-4908)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4908) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4957, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs347 : i < 347
  · by_cases hs345 : i < 345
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
  · by_cases hs350 : i < 350
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs356 : i < 356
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5]
  by_cases h : i<4957
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4957 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4957) hj
    change Sat f (wantedMask (i-4957))
    rw [q]
    exact outGood f good _ hj
