import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0xe005, 0x6f5c08802400a0030010005, 0x19a2088027012006102480c0010005, 0x1a9a0a403200d006102a8140010005, 0x248044012005, 0x248064012005, 0x16005, 0x1ac6070836018209904b004401a005, 0x5401a005, 0x11401a005, 0x23004100c8058022005, 0x2300580208064022005, 0x23805c0208074022005, 0x19a208c0260070037010007c022005, 0x6402a005, 0x15402a005, 0x5200d00550248118032005, 0xcd104601300580248104040005, 0x19404a005, 0xce8046014209102c0124082005, 0x2a812408a005, 0x32812408a005, 0x37ae07d0388194092005, 0x28c06602b013808e006, 0x5c012007, 0x248064012007, 0x9c012007, 0x4600b00380100064028007, 0x1b806402e007, 0x2b812408e007, 0x4400a00300088038018008, 0x4400a00300100044018008, 0x8801c40920410100044018008, 0xcbb04401200500180080018008, 0x4600b003800c8058028008, 0x4600b0038010006402c008, 0x5200d00500248118088008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x112009, 0x11a00d, 0x11e00f, 0x19a20608284038010, 0x65d8120010, 0x20808403e011, 0x308104042011, 0x388104062011, 0x288134092011, 0x28813c092011, 0x308144092011, 0x388144092011, 0x3881840a2011, 0x122011, 0x126013, 0x154032015, 0x15403a015, 0x9b02d807c03801b80c804c016, 0x9b02d80ec03e01c00dc064016, 0x6f5c0ec05e02c015c08c016, 0x10807c032017, 0x2b80dc032017, 0x15c08e017, 0x1640ae017, 0x99c0ee017, 0x6688130018, 0x20808403e019, 0xce80184042019, 0x104072019, 0x2c8154092019, 0x2c815c092019, 0x132019, 0x668813801c, 0x3e81840ba01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0xb0038010006102f01700b0020, 0x608104072021, 0x608204082021, 0x142021, 0x6f5c0e806c0340194088024, 0x1a4006082c4122028, 0xd376744150028, 0x69b0150028, 0x104072029, 0x152029, 0x2d807c03801b409802c, 0x67f015802c, 0x38810406202d, 0x7602d, 0x3881b40ca02d, 0x15a02d, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608104072031, 0xec06e033, 0xdb03d81700b7059029812c036, 0xd2067f416c036, 0x68f816c036, 0x4ce036, 0x104072037, 0x3c81dc0ae037, 0x3f81dc0ae037, 0x5e01000790328160092038, 0x5e01000790328184092038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x1e4082039, 0xd3668fc17403a, 0x494040, 0x5e00f207403881a00b0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x28813c092047, 0x33815c092047, 0x1640ae047, 0x1dc0ae047, 0x1bc0ce047, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x6b1819804c, 0x3881b40ca04d, 0x6b1819c04e, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x3c81840b2055, 0xe6055, 0x1e40ea055, 0x3c81840b2057, 0x1dc0be057, 0x5e0100079034019c0c2057, 0x3c81dc0ce057, 0xe6057, 0x2f008003c81d80d0058, 0x1b2059, 0x3645af307003680c005a, 0xd926bdc1b405a, 0x1ba05d, 0x1be05f, 0x1b24d638380126060, 0x998494060, 0x7903a81cc0e403901a80cc064, 0x36a5b2307303900cc064, 0xda76c840cc064, 0xda76c841c8064, 0xda86c8c1c8064, 0xce065, 0x3e81c40da065, 0xe6065, 0x1e40ea065, 0x1b2107c03c01d407803901c00d4066, 0x36fdb2307503981c8066, 0xda86c8c1cc066, 0xd6067, 0xe6067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0xda06b, 0xe606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xea073, 0xee073, 0xd926b1c126073, 0x1f40f2075, 0x1ea075, 0xdd56c841f0078, 0x1f2079, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x3100c80540240112086, 0x126087, 0x3300b80500264126088, 0x6601b00b804c8258128088, 0x6a01700b00548298148088, 0x548264122089, 0x748324152089, 0x4620ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x67817c0a004f826812c08e, 0x6781bc0a004f826812c08e, 0x67827c12208f, 0xce80284132091, 0x708304142091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x35e4093, 0x3640093, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x7e036c10007c83d81b00be05c02dc14c096, 0x60828413a099, 0x708304142099, 0xce80384142099, 0x304172099, 0x7c83841b2099, 0x8841f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x7482a414e0a5, 0x7482c41520a5, 0x3a41ca0a5, 0x1ea0a5, 0x5b82bc1520a7, 0x3a41ce0a7, 0x3041720a9, 0x7483941920a9, 0x74839c1920a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1b4ed9083a41920a9, 0x7c83a41ca0a9, 0x7883a41ce0a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x1b4ed9083e41d20a9, 0x30417a0ad, 0x1d60ad, 0x6082fc16e0af, 0x1760af, 0x1d60af, 0x4ce0b6, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x30417a0bb, 0x1d60bb, 0x7f83f41f60bb, 0x7f02000fd07a03b01b80bc, 0x3f41820bd, 0x4940c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1b50d9183c41d20c9, 0x1b50d9183e41d20c9, 0x7e83841ba0cd, 0x9984940e0, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x23007903a81cc0e4, 0xda76c841cc0e4, 0xda86c8c1cc0e4, 0x3b41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3dc1d20e7, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3a20eb, 0x34d80eb, 0x3f41f20f5, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae129, 0x37ae137, 0x41a147, 0x37ae149, 0x37ae161, 0x41816d, 0x37ae171, 0x37ae179, 0x440189, 0x45a189, 0x462189, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x43a19f, 0x44019f, 0x4521a9, 0x43a1b7, 0x4401b7, 0x4381c1, 0x4621c1, 0x4381f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x36f9b23, 0x36fdb53, 0x6eab58e093, 0x1a4005b02b8158036, 0xb801c40d80680308124082030, 0xfc076037, 0x1b7ed9183a81cc0e4, 0x5200d0058028012408c005, 0x4600c20490208064028008, 0x2f007903b01a00aa019, 0x364a0eb, 0x6d4b6460ea03901a80cc064, 0x21c07083041500a004c824c120086, 0x364bb23, 0x34d800b, 0x6d4b6460f207503a41920a9, 0xd3702a00d6028, 0x1af6d63e7402f00ea07482a012609003c81c40d4066, 0x36a1af6d63e7404ce17807a032414809303c81c40d0067, 0x34dc0ba05702b0150028, 0xbc01e40e206802b8124082037, 0x6d81fe0f905c02dc14c093, 0x36fdb2307c83a81d20a9, 0x1ac70bc03a81d20c8054824c0c005a, 0x1babda86c8c4580e905c024c0f2075, 0x37afb7ed91e7401d40e9054824c0f206a0300168092011, 0x364409303c81680b2049, 0x1bd7dbf6df73a00ea074838416e0a904981e40e806a02c00dc014008, 0xdbfe7402f00ea07482a412607903501800b4049, 0x6df02f00ea07482a412607903a01a80b0037, 0x1b4ed9083c41d20a9, 0xda8024c0e605a, 0x19a208c026012605801b8044014008, 0x7c83a81d20e0054824c0c005a, 0xcd108703f01b60cc03e41d20e105b82a4132093, 0x36fdb2307503a4152070, 0x1b52d9183a81d20a903c01a80cc064, 0xd9183c81d40e905481e00e406a, 0x1bd707503a415209303081680b2049, 0x6c8c2f00ea04001e40e406f03501a00b0038, 0x36fdb23d3703e41d40e90540104062011, 0x36fdb2307c83c41d40e9, 0x1bd7dd5ec8c1f20ea07483941c20d805b82a012607201b8060022008, 0x8801900a80500264126090, 0x6eaf6a1b230db03a41700b704981e40ee037, 0x36a1af6d6385e012607903401840b0038, 0x6b1c2f00ea074824c0e006a03081680b0038, 0x37ae0e90498168022004, 0x4a00d004101c00a4022005, 0x6bdb58e0f804981c80b2049, 0x6f5f5ec0eb07482a41260650248044010005, 0x37afb51d926bdb58f9d007d03b81d80e9054824c0ce0580248044010005, 0x6f5f5ec0eb07483201520930180044010005, 0x3649af6d63e6882f00fa07703b01d20e60720324152093]
def ts : List Step := [⟨0xdebebd81d60e9054824c022005,35,0x3e40be80af02fe00c404b018002fc001803e818100de038c067812e023c047c090011801aa047408d814d016402d40a50148024403500a281210292052c06b0156⟩, ⟨0x25006802080a4022005,2,0xbe0056⟩, ⟨0x1af6d63e6883300b804982200b2049,10,0x4200470090010c060008e01a2034806600cd⟩, ⟨0x1af6d63e6882900f907a03a41900ad05402901260670248044010005,31,0x21000b0079005000a40c200bd006a04cc09780ae01b405d408280d1017c034806600d0014600dc05900b502b2035406a00fc01f6042c07180cf⟩, ⟨0xdebebd81d20c805682a012606701c0044010005,47,0x3680bb80e001bc010c049800d02f205f4058018500fa03300680125025404b801b814c028a015007d810b01d8046804c809a014e03f00ae01490296035805900b502b203540a5014800aa060c051812700de038c06780d4⟩, ⟨0x36a1af6d63e7402f00e9064824c0ce038,27,0x2140420179011402500af0073016002b8088811001a2034803780e3019e028c0a600b2016a056406a00ec0234026404d00d5⟩, ⟨0x37afaf607482b415009303380e0022005,26,0x3018600fa061c0970054014e03f00ae01490296035805900b502b203540a5014800aa060c051812700de038c06780d4⟩, ⟨0x37afaf6d63e7401f00e905682a012606a03301240880380120044010006,34,0x94812c0032016003d8033006401d8029006b0050009c034809d02ba05f4058006f01c6033c095012e014600dc0a6005d02ae053405900d401f802d40ac80d5⟩, ⟨0x37afaf6074832015a0a804980e0022005,54,0x5e8184026204d80a081040246043804700ba0050006001a80ae02ea04140c48017000c01f405f010b025400dc001014e028a015000a0157029a04700500188014e03f00ae01490296035805900b502b2035006a814a029001540c180a3024e01bc07180cf⟩, ⟨0x1bd7d7b03a415a0a804980e0022005,31,0x57405800ae022204400c50188025c00dc0a60054014e03f00ae01490296035805900b502b203540a5014800aa060c051812700de038c06780d4⟩, ⟨0xdebebd81d20ad054024c022005,51,0xac0630137004400100030177015c01f406f01750222044c04a00b000ca010c036804f00c00198023018b014e03ec07e00cc0216049001b814c016402d406a015c028a01500a4814b01ac056406a814a029001540c180a3024e01bc07180cf⟩, ⟨0x19a2088032015009302480e4022005,24,0x18c04dc01581770042039006f00340008044c04a00650086013c0300066008c0330037810b01c6033c01b8006⟩, ⟨0x668833811005e028012606102480c0022005,12,0x5603180108004019800dc003003000de038c0678034⟩, ⟨0x1ac70bc03a81d20a804981a80c205a02480e0062011,17,0x17d02f405d0018806f01c6033c04800d3016402d406a0149029603580ac80d5⟩, ⟨0xcd104401900a8050026412606102480c0022005,10,0xbb8137031c03900020006006e042c07180cf⟩, ⟨0x1bd707503a41900a804981840b4011,36,0x1ba0640021815400140084002018f006800c00858125025c00dc0ae0006031a01f40a280540292052c06b015901aa05280a400550306028c093806f01c6033c0bd8124⟩, ⟨0x19d008c03841820a101c00dc022005,6,0x26800f01cc037c0288145⟩, ⟨0x6bdb58f9a208c026012604901b8044014008,7,0x210023804802d8010c06880d2⟩, ⟨0x1bd7d7b6b1c1d40e907082f816e0a8050026412605902480dc022008,27,0x37008e00ef0280054809a8176021803380be808e019a053805900b502b2035406a0101009204ec0ac010b01c6033c05f0037⟩, ⟨0x37ae0f907503a41c20b7054026412605802480dc022005,31,0xa000b8035013202b80bb00e102ea04a80a700a702b805240a580d6016402d40ac80d50294052002a81830146049c03780e3019e03500030049⟩, ⟨0xdeb83a41900af054024c0b4011,58,0x5e80bf026004d40b2006b02f002c00ca8194027605600c9819201fa04040800065012602500c8818d000c01f405f010b024804940970037001005380a6009001a6051402a00a701fe05700a4814b01ac02c805a815901aa05280a40055030605ec051812700de038c06780d4⟩, ⟨0x6f5c1d20af054024c0b4011,35,0x61c036815d016002b80888110032c029c07f812e006e053004800d3016402d406a005402b805240a580d602b203540a5014800aa060c0bd80a3024e01bc07180cf⟩, ⟨0x6bdb58f9d00bc03a81d20c9054024c12006a,17,0x18700da057405800ae0222044003780e3019e053005380b2016a056406a80d4⟩, ⟨0x37ae0e9054024c0b4011,66,0x8400ba017601d803b808d02f002c00ca813b01c406500bb8158020404040c98192020001940498094031a00180c8807d0330029c083010702be065c0c6014502b801500a480b2029602d404800d602b205300a700d50294052002a80be01a6034006a010b0248049409700370010060c0bd80a3024e01bc07180cf⟩, ⟨0x6f5f58e0e9064024c0b4011,34,0x420088010a05cc054805f00bc01b401b0073006202c00b1816f02c402c80c100b5012005640a600d501a2034c06900d400de038c067812d025c028c0bd8199⟩, ⟨0x1bd7d9183e01d20c804981c80b4011,27,0x5cc02f8172006a00c4039016500da05bc05800b201a801bc07180cf025a04b8051819900fc04880a300ab029005280cd014c⟩, ⟨0xdebec8c1f00e9064024c0b4011,26,0xb9006b02d001b4053817002d602d005980a20138066c03780e3019e04b8051819900fc051805400ab024405200a5019a⟩, ⟨0xd91024c0e605a,3,0x20c0460086⟩, ⟨0x37afb22074832012607902d0154070011,31,0x59c0b4810000ca023c04a007200d8021c0b300d301ae01bc07180cf025c028c0040199024405180558148000c01f80a5019a02f602c80ce80d4⟩, ⟨0x1bd7dbe6c881d20c804981680aa011,47,0x1f004b805f0028014000180230012010c023808e011e00980140005006a00c4056816a014c034c06680d801ae01bc08580e3019e0490095012d014600dc0cc8122015600180a20145028c0520008801602f601f80a5019a⟩, ⟨0xdeb83e01d20c804981680aa011,10,0xcf006d0160067c06a006f01c6033c0ce819c⟩, ⟨0x23108003d01d20be05e02a4140093,10,0x7580e901b604f806600d001e0042c07180cf⟩, ⟨0x1b7ed3608c01d20e4054824c0e0064,8,0x1ee029408b009801a8036009100ab⟩, ⟨0x37afb7d07c03a419009303c81800b4011,59,0x12800700e50122042408c81a202860684081810a017602e803b80bc013a02d805b808d02ce019c0b000de02000194047809401a6035c0858126025c028c0040199024402ac00300b201060680021800d02cc01f803780e3019e04940bd8145028c05200a5019a016203500ce819c⟩, ⟨0x37ae07903401840b00570248104022008,7,0x1ec046802900e400d0095012e⟩, ⟨0xdeb83e01d20c804981e40b4011,27,0x2b40b50160014c01940d180940348059806c006f01c6033c09700a3033204880558148000c01f80a5019a02f6020c0d0019c⟩, ⟨0x369db210a401a00b00570280124010005,5,0x9700f2005c0148028⟩, ⟨0x6f5c1f00e9064024c0b4011,59,0x31c073804d027000b001781320040008c067000b01bc04000218026011e0250024007a02e402380d30035006202b40b500a60160069404181a0033a067006980cd01a8036006b806f024804a8051803701e0066408580e3019e0488055800600fc05ec0a20145028c05200a5019a⟩, ⟨0x6f5f3440f907503a415209302d01640ae049,17,0x16e0200010c0b68094009005c807180cf026404fc08a013c022a03e007b00d4⟩, ⟨0x6f5c1d20c804981680ae011,30,0x4a8079002e00a401401a8006a0294059008c01a804a805181220156001803f017b028a05180a4014a033403e007c80fa01b003d80d38199⟩, ⟨0x3a81d20a904981e00d405a02b012408a005,8,0x14405c40b80083002e005806a00a8⟩, ⟨0x6f5c1d20c804981680b0011,37,0x16e020005b404a0034008600a0006806f01c6033c092812a014600180a28146026404fc08a013c022a03e007b00d4035406a405c81a7015604880a4007e029406680cc817b⟩, ⟨0x37ae0e9064024c0b4011,36,0x2e0028804e01710106011c021816e020005b404a0172035606a409e013f0264045408a00f601f002e40d380a8028a02ac0a3012200fc05200a5019a01a8038c0678199⟩, ⟨0x5e01d40e906482a412607603501680ac019,12,0x2aa02c0041819d02b6029805400d4014603d007a80d8⟩, ⟨0xea073039012606b,9,0x14a01aa052004f80b20156028405500d4⟩, ⟨0xdeb83a81d209302d0164032011,27,0x21404a00b00106010805a01ad0082003003780e3019e0494097017b01e8029807a80d802b602a00d700f101e406640d600d4⟩, ⟨0x6f5c1d40e904981680b2011,26,0xa28146008605200d7814a01aa056c05401ae018004c808a00cc019a0350078010b01c6033c06180f201e206b00cc808e⟩, ⟨0x37ae0eb074824c0b4011,6,0x48018202ac034c0bd8199⟩, ⟨0x1bd7074824c0b4011,32,0x1160254041808d013a021c0398070014a02c0059019d02b6029805401b0035c06c407a80f101e403cc07a01ac0332035006c006f01c6033c09700a3⟩, ⟨0xbc03a81d20c9054824c0b4058,27,0x22c04a8083011a0274043807300e0029405800b2033a056c05300a8035c03d407880f201e603d006a00d800de038c06780a3⟩, ⟨0xbc03a81cc0e404981e40ee07203501600ae049,12,0xe402500348065012a019c045806d01a801bc07180cf⟩, ⟨0x6eac4620f907503a415209304882040e205a,18,0xd08103024604280658100017602e80b6809400ea01d003880bc00de042c07180cf⟩, ⟨0x23107502f415c093,7,0x31007d8106018a042c07180cf⟩, ⟨0x3757b2213388c44381b60b003e41d40e9054824c10007702d01600ae010,40,0x96013804780ba005a032c028812301d203640db00ee01d4040c0b0810f017601a0080006501a6033006800d701e0014c0170144028a05180a381480294035402b810b01c6033c09e8089⟩, ⟨0x1bd7d9103a81d20e607202a412607703501680b0057,51,0x10c00d80bf000000a80a98029019601fc0898094036e06d405280f9016006d003d8038018a04a809580a301e0042c07180cf016401f80d9812e02b400b80a20145028c05200a500d50364045809901140278045405880a6022e036006a019d⟩, ⟨0xcd106602900b8050024c0d005802b8140092007,6,0x2180bf003600a8014801f⟩, ⟨0xcd105201d40e607202e014009303901a80d005802b814009200a,14,0x2180bf000e00a80140017012a01e40a98001037204c808a00d4⟩, ⟨0x4600b004901c006402c005,3,0x900038010⟩, ⟨0x37afb4fd91087036c19e07c83a81d20a9050024c0ec06a02d01600ae051,42,0x2600440124009401e801b003e00000dd803f008605b8033010000ca05b404a007f014a03e401c00c5019a01bc08580e3019e0494059019d01a801f80d9812e02b405140a3014802940354099013f⟩, ⟨0x1bd7d9103a81d20e607202a414009303501680b0057,46,0xd081030200042805d8094017401dc03900bc016c02dc046806b00da02c00de01ba00de04a805180f00216038c067807e036604b80ad0145028c05200a500d50228045809c813c022a02c4053011701b003500ce81b8⟩, ⟨0xdebec881d40e9073039015209303501680b0057,32,0x36009401f804600ca00000218113002a03280658051037a00e0062806f0216038c067812500fc06cc097015a005c05100a281460290052806a81b2⟩, ⟨0x33a0118050824c0b005502480e002000a,17,0x1d0000010c01d0015019400b40288038018a01bc08580e3019e00b80a20145⟩, ⟨0x12504600b005502480e0032007,8,0xca025000f01540048006c01c806f⟩, ⟨0x3300a90500264126091,6,0x6100bf01e0042c07180cf⟩, ⟨0xdebec8833c19807482a412605a02c0154092038,38,0x6400e801920208047804d00f000a0022803e002400580dd8007002600040e00043038206fc06980cd01ae01bc07180cf024a04a8051815a005c05100a281460290052806a81b2⟩, ⟨0x6f5f6440ea07483981c80a904981a80b4058,26,0xe080ca008601180e10083037c04e409901150228035003780e3019e01f80d9812e005c05100a281460290052806a81b2⟩, ⟨0xd6305c01f00f007503901520a604982440e406a0340198092039,46,0x8480ed0224043408500c1010002e809d01420102026c0560134026602600a801c1014c044c04a00c20194027805c00b000ca010c036806000cc011806a00d800de03c00a2814600a6051c0a4014a00ae042c07180cf⟩, ⟨0xd3606d81ec0b80560298126036,11,0x1b802d80fe00b2053c031806400c403340680147⟩, ⟨0xb801c40d0065030812408202d,5,0x5e00b80168038807f⟩, ⟨0x1bd707c03c01d409303901a80d0065030812407002d,10,0x3500720148071806c006f01c6033c096812e⟩, ⟨0x6c8846017807c03a81d20e4054824c0d406603201680b0037,21,0x83010e058003800b0014c068804b80d800de038c06780a30164067406a014800fc052806a81b3⟩, ⟨0x5e00f20650308124082038,2,0x350072⟩, ⟨0x4d816c05702380ec070037,5,0x3c008001ec0a88061⟩, ⟨0xdeb82d812606802c014009204601d80e006e00a,12,0x76007000d000002a600a401c00c5025004a80a88061⟩]
def os : List (Nat × Nat) := [(386,0xdebebd81d60e9054824c022005), (387,0x25006802080a4022005), (388,0x1af6d63e6883300b804982200b2049), (389,0x1af6d63e6882900f907a03a41900ad05402901260670248044010005), (390,0xdebebd81d20c805682a012606701c0044010005), (391,0x36a1af6d63e7402f00e9064824c0ce038), (392,0x37afaf607482b415009303380e0022005), (393,0x37afaf6d63e7401f00e905682a012606a03301240880380120044010006), (394,0x37afaf6074832015a0a804980e0022005), (395,0x1bd7d7b03a415a0a804980e0022005), (396,0xdebebd81d20ad054024c022005), (397,0x19a2088032015009302480e4022005), (398,0x668833811005e028012606102480c0022005), (399,0x1ac70bc03a81d20a804981a80c205a02480e0062011), (400,0xcd104401900a8050026412606102480c0022005), (401,0x1bd707503a41900a804981840b4011), (402,0x19d008c03841820a101c00dc022005), (403,0x6bdb58f9a208c026012604901b8044014008), (404,0x1bd7d7b6b1c1d40e907082f816e0a8050026412605902480dc022008), (405,0x37ae0f907503a41c20b7054026412605802480dc022005), (406,0xdeb83a41900af054024c0b4011), (407,0x6f5c1d20af054024c0b4011), (408,0x6bdb58f9d00bc03a81d20c9054024c12006a), (409,0x37ae0e9054024c0b4011), (410,0x6f5f58e0e9064024c0b4011), (411,0x1bd7d9183e01d20c804981c80b4011), (412,0xdebec8c1f00e9064024c0b4011), (413,0xd91024c0e605a), (414,0x37afb22074832012607902d0154070011), (415,0x1bd7dbe6c881d20c804981680aa011), (416,0xdeb83e01d20c804981680aa011), (417,0x23108003d01d20be05e02a4140093), (418,0x1b7ed3608c01d20e4054824c0e0064), (419,0x37afb7d07c03a419009303c81800b4011), (420,0x37ae07903401840b00570248104022008), (421,0xdeb83e01d20c804981e40b4011), (422,0x369db210a401a00b00570280124010005), (423,0x6f5c1f00e9064024c0b4011), (424,0x6f5f3440f907503a415209302d01640ae049), (425,0x6f5c1d20c804981680ae011), (426,0x3a81d20a904981e00d405a02b012408a005), (427,0x6f5c1d20c804981680b0011), (428,0x37ae0e9064024c0b4011), (429,0x5e01d40e906482a412607603501680ac019), (430,0xea073039012606b), (431,0xdeb83a81d209302d0164032011), (432,0x6f5c1d40e904981680b2011), (433,0x37ae0eb074824c0b4011), (434,0x1bd7074824c0b4011), (435,0xbc03a81d20c9054824c0b4058), (436,0xbc03a81cc0e404981e40ee07203501600ae049), (437,0x6eac4620f907503a415209304882040e205a), (438,0x23107502f415c093), (439,0x3757b2213388c44381b60b003e41d40e9054824c10007702d01600ae010), (440,0x1bd7d9103a81d20e607202a412607703501680b0057), (441,0xcd106602900b8050024c0d005802b8140092007), (442,0xcd105201d40e607202e014009303901a80d005802b814009200a), (443,0x4600b004901c006402c005), (444,0x37afb4fd91087036c19e07c83a81d20a9050024c0ec06a02d01600ae051), (445,0x1bd7d9103a81d20e607202a414009303501680b0057), (446,0xdebec881d40e9073039015209303501680b0057), (447,0x33a0118050824c0b005502480e002000a), (448,0x12504600b005502480e0032007), (449,0x3300a90500264126091), (450,0xdebec8833c19807482a412605a02c0154092038), (451,0x6f5f6440ea07483981c80a904981a80b4058), (452,0xd6305c01f00f007503901520a604982440e406a0340198092039), (453,0xd3606d81ec0b80560298126036), (454,0xb801c40d0065030812408202d), (455,0x1bd707c03c01d409303901a80d0065030812407002d), (456,0x6c8846017807c03a81d20e4054824c0d406603201680b0037), (457,0x5e00f20650308124082038), (458,0x4d816c05702380ec070037), (459,0xdeb82d812606802c014009204601d80e006e00a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 386 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1680b305962c215e0aa054827e134099c4c025f12f09744b224612008d043c2140eb85f42a21500a7053427012708d846022c11308603ec1ee0e807383941a80b705902c415e0a6050826c10407f03581a40ce05d02d81540a804b022010407a03b014808000a003 else (if page<2 then 0x34b9a3cd1a68033f19f0ce266c31c18dcc6c63531a18b8c5a6283121724b6a5ae2d696a0b4e58e2c695fcafa57c2bc95d4abc53829a14c8a0c4ff27a13b49ca4df26592ec94c4a424f90c884a414206101078a3c21d60e606683211900c7062630d1828ba45cc2e5 else 0x4b524b918c8c346022f113c899448a2350fc87c43da1d90ea870433a1950c885f42ca13d09884a424a12108683e41ea0b104e81d40d205d028813408202500a8044001ff4fe87dd3e41ee8f607933c59e24ef47753b99dc4ee076b3ad9d68ea473b39b1bfcdc06cf)) else (if page<5 then (if page<4 then 0x5f72f8d7c2bd45e4aedd76cbb55da2ec5758bab5d52ea5750ba55c5adf56e2b6f5b22d7167cb33595ac9d636b115762b815baad35682b39592aa353da9dd4eca7353929c54e0a6f53729b54d8a6b534a99d4cca64520a8e941a9ff4ff272d37a9b74d026312e696c else 0x79bbb59da2ec6762baf1d50ea77513a69d32e9874b3a55cfae7c73cb975ca0e4071bb819bf8de66ecb6fdb64da56c4b5c1adad6c6b535a5ab2d586a7b539a98d496a4351da86d4269db345972cb763631ad8ccc65631b11d886c4061fb0e5862c2e60fb075836c18) else (if page<6 then 0x877c3ba1d70e987443921c50e086f43561a70d1865c3261910c786142fa17b0bc85b42d21650b1857c2b21570aa853c292131091845c22210f086840c1fa0d706582e416208703c813404e0210058013fc1f00f7b7b63daded2f677b2bd81eb4f587a43d11e78f3b else 0x21e70f2))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 14, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3973 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 334) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg334 : ∀ k : Fin 3, 3973 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 4104 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (334+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 337) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg337 : ∀ k : Fin 17, 4104 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 4257 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (337+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 354) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg354 : ∀ k : Fin 32, 4257 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 4340 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (354+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 386) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4340, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs337 : i < 337
  · by_cases hs334 : i < 334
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
  · by_cases hs354 : i < 354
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 74 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 10, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<74) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<74) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State4]
  by_cases h : i<4340
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4340 < 74 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4340) hj
    change Sat f (wantedMask (i-4340))
    rw [q]
    exact outGood f good _ hj
