import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x6c901c0086030002800c004, 0x49802800c004, 0x364411c04981640ac03c0100074022005, 0xa404a005, 0x4a00d003801800a404c005, 0x4a00f206801800a404c005, 0x25011801c00dc0600290100064010007, 0x148044012007, 0x5c012007, 0x82038018008003e01d00c8044018007, 0x8c00e006e0290100064028007, 0x12804981a00ce0300148064014008, 0x334411804c024c0b003801b8080014008, 0x8c010407001d00c8058028008, 0x19a208c026008203801b807c028008, 0x19a2125046013006001c007c028008, 0xcd1046013005801c0080028008, 0x2000ce04101f00f00700300148090040008, 0x232072035019008203801800a4048008, 0x94019c08203801800a4048008, 0x9403a812606801b80c0052008, 0x46012605800c8044014009, 0xcd106601700a004980a4014009, 0x248064022009, 0x112009, 0x334411804c024c0b004901c00dc04000a, 0x2500ea04981c40d004901b80c005200a, 0x34d800b, 0x26807402200d, 0x6f5c0dc03e01800bc04c00e, 0x28808402200f, 0xcbb6524120010, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x1a400540104062011, 0x126013, 0xdebed436460c103c81d80e807102080c8048014, 0x74032015, 0x4a015, 0x7a015, 0xea015, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x1b807c032017, 0x2b80dc032017, 0x6688130018, 0x20808403a019, 0x3a81c00d8030010403c019, 0x20808403e019, 0x1bd7da86c8c4ce0c103c8104052019, 0x1a6c0a0024010004101f00f0074019, 0x8300f403e01e00ec06401a, 0x1d807c03a01b, 0xce804001820bc05b82c0140096048021803c01c, 0x334410006082f81700b0050027c13409604a024010c01c, 0xcd106701780a004d025011801c, 0xcd104001d00c105f02e01600a9052028013e09a04b025012201c, 0x668813801c, 0x20808403e01d, 0x1bd704001f40b805b01f00f007601d, 0x10407a01d, 0x3e81740b601d, 0x33a010007c83d01d40e807002dc1520a4050024c06e01e, 0x5780c005f02d015809c01e, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x3f817c09e01f, 0x6a682000f907282e014a093040019c07c03c01c00c0052020, 0x14003f81c408203c01c00dc052020, 0xa0020008203e01e00e0060020, 0x14003c81d40b204101f00e0060020, 0x364610007282f016e0a4050024c100079039019c0b0020, 0x608204082021, 0x4a00d006701b80c0052024, 0x66025, 0x7a025, 0x14a025, 0x8140ec06e034019c08c026, 0x3380dc052027, 0x1a40ce027, 0x14e027, 0x69b0150028, 0x1a6c02080e8062029, 0x3881a40ce029, 0x3c81a40ce029, 0x68f815c02e, 0x5c010007103701a00a0030, 0x34dc0a80388104074031, 0x1a6c0388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0x7a033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x4001fa0e807282f016e0b00548280126037, 0x7b82dc14e037, 0x7b82fc16e037, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00d0038, 0x3757b2307403941920b805802a413209304001e40e4038, 0xd3668fc17403a, 0xbf02000fe07d03b017807c03b, 0x3f81f40f603b, 0x1f408203d, 0x60820408203d, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80dc03e, 0x7282dc12603f, 0x494040, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6082f4162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x2f814409e047, 0x17c0ae047, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3881a40ce049, 0x3c81a40ce049, 0x6b1819804c, 0x6b1819c04e, 0x2f008003c81d80d0058, 0x1b2059, 0xdeb83a412605a, 0x1ec0be05b, 0xe605b, 0x3f81f40f605b, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0xf003841bc0dc06c0340140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x1bc0d2067, 0x3c81c40d2067, 0x1dc0d2067, 0x3f81c40de067, 0x358c1f008003c41d00b004881fc0de067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36fdb4f07803a80e006a, 0x1baad9083c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x1baacbb02180e406b, 0x34d806b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6c88126073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81d4078, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x3100c804c0240112086, 0x3100c80540240112086, 0x6520114086, 0x21d05f02b814009f04d0258120086, 0x126087, 0x3e01ca0e006482f01700b00548260126088, 0x3300b80500264126088, 0x6a01d00b80548298148088, 0x6a01d00b805802a4148088, 0x68824411a089, 0x6482a4122089, 0x12608b, 0x8701d80bc05802b414808c, 0x56827412208d, 0x6682b412208d, 0x3180cc06082c415208d, 0xce803941700a90500264126091, 0x10e83a817c0bd050027c126091, 0x4001e20ec07403841820be05e02e0140091, 0x6082c4152091, 0x788344192091, 0x7883841a2091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x8941f00e005c0280132093, 0x3300f90708280132093, 0x136093, 0x2000f405f02f01700a9052028013e093, 0x87417c0b1054828013e093, 0x1fe0f907a03a81d00be05e82dc13e093, 0x33c0ff07082f813e093, 0x10007a02f81780b80580290140093, 0x22008003981780b7054029c140093, 0x2000f907b03a01ca0bc05b82a0140093, 0x44810007e83941c00bc05b82c0140093, 0x6d81fe0f905c02dc14c093, 0x2000f907b03d01d40e805e82dc152093, 0x4001f20e506c02dc152093, 0x2000ff07e83c41d00e505e02e0152093, 0x8003fc1f80f907a03c41d00be05d02dc15e093, 0x166093, 0x4420e907282f0170093, 0x7e83c41d00e50708334182093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7601f00d906b0350190098, 0x8841f40be05e02ec16409a, 0x49609a, 0x7701f80dd06d035019809c, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x5b82bc1520a7, 0x7883041620a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x68f815c0ac, 0x7883041620ad, 0x30417a0ad, 0x7883041620af, 0x7883bc19e0af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x7c83841b20c9, 0x7c83a41ca0c9, 0x3ec0fe07c03dc1cc0d6, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x408119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x408129, 0x410129, 0x41a129, 0x422129, 0x37ae129, 0x40a137, 0x37ae137, 0x418141, 0x428141, 0x37ae141, 0x40a15f, 0x418171, 0x37ae171, 0x37ae179, 0x40a17f, 0x37ae17f, 0x440189, 0x44a189, 0x43818d, 0x438199, 0x440199, 0x44a199, 0x43819d, 0x43a19f, 0x44019f, 0x44819f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x43a1b7, 0x4401b7, 0x4381c1, 0x4481c1, 0x44a1d9, 0x4421dd, 0x4381e1, 0x4481f1, 0x43a1f7, 0x4401f9, 0x4481fd, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0x33a010107e83941c00b7052028012601e, 0x7282dc126061, 0xce803941700a9050024c04201f, 0x4001e80e805e02dc1600a90520280126037, 0x7c83a01ca0e105c0280132093, 0x1a9a08003e41d00e505c02a0126009, 0x10007e83941c20bc05c028013a093, 0x1a4008003c41d00e507083041780b7052828012203b, 0x6f5c1d409303380f806e030014807c014008, 0x1babcd103941c20bc05c028012603d, 0x1a6ccbb04001e20e807283841780b70548280126031, 0x19a208c0260070037010007c03a008, 0x4001fe0f107403401700b705802bc1520a4, 0xd3602e815c0ac, 0x375797608003e01d00e507082dc1600af054824c0fa07801e00c004001d, 0xdd5e7401ca0b7050024c0f001f, 0x1babce803941c00b70540280126078, 0xdeb899c126030014808003200a, 0x3e41e20e8072838417c0bc05c0280126091, 0x37ae09303b019c07c03701800a403200a, 0x1babce803941780b70540280126078, 0xf907883a01ca0e105f02f41700a8050027c126091, 0xdd5e6881d00e507082f416e0a8050027c126078, 0x33440f9075038417c0bd050027c126021, 0x37579d007c839416e0a8050024c0f0030]
def ts : List Step := [⟨0x1babce803e41ca0b70540280126078,37,0x5500a805600ad00ef0156016801e805e02ee047803c815902b603b4090007800ea00fc01d80fb0170044008900f901b202b4048808f02ea05cc0b7804402dc05580af00ee⟩, ⟨0x66882500ea05f02f41700a004f824c0d003701800a404c00a,15,0x8406680080280000000b8005002a0094063806300f203e406c8155⟩, ⟨0xdd5e7401ca0b70540280126078,46,0x1e805500bc05e4028809b014c015000e00a902b0056807780b2016605e001f808f014405d401d80b801f6044003a817302de03b807880790214048004e007800c402640b001560262057807e004402dc044807c80d9⟩, ⟨0x1babce803a01ca0e005b8280126078,26,0x2100f40232020c02001230166025806000d201ce03b803c810a0240018804c816001f801100b7011201f2036407f817a⟩, ⟨0x1f20e507082f81780b8054828013e093,7,0x36808a0123022403e406c80ff⟩, ⟨0xdd5e7402000f107403941780b7050024c0f0030,32,0x2da02fc011814c006e008007e80ce0202034c05f00c7018001e40aa816802ac05f00bd81220170049006d00fc008805b807f817a0214044807c80d9⟩, ⟨0xce804001d00e505f02e01520a004f824c122021,13,0x30005e00e806600cf01a4034c03c811201f203640ab00ff⟩, ⟨0x6eaf3a010007403941780b7050024c0f0030,54,0x6580f30072050c09f80db007000ec011802002fc012003d80a302fa02e009200da01a4034c07880be018e030003c006300c402640b0007902aa04d80af00ff02d0055805700a902b0056807780b302f805ec0bd00fc008805b8085011201f2036409000ee⟩, ⟨0x33a01e00ee07601f80f807283841bc0b805682a41400930488234112060,11,0x26007d00f7018a032806480c6019803a807600eb⟩, ⟨0x37579d007403941780b7050024c0f0030,88,0x10c022406a0059005e007c01a00200300007806400580208040002980fe018801bc0910150029c052407c00f5029e05100a301450086024c03880b600c8019405000b8014602e802401150226045804080bb02fe034806980e7017c031c060007800c6018804c816000f2055409b01390278057807f816802ac02b804d80a6015205600ad00ef016603b8059017c02f605e807e004402dc042808900f901b20480078809c⟩, ⟨0x37579d008003a01ca0bc05b8280126078,46,0x3200930174010c06e81440298028c07e816901a601e0031009902c005540ab013c02bc02b804d80a6015205600ad00ef016603b8059017c02f605e807e004402dc042809000f10138017c02f0181022401e407c80d9⟩, ⟨0x1babce803a01ca0bc05b8280126078,42,0x38805b00ca02e005180ba022a044c08b018200bc060404d80a6015205600ad00ae01de02c8059817c01dc03c403c810a0240027003c00620132058009e015e01f801100b7011201f203640bd017b⟩, ⟨0xcd104601f20e8072838417a0b7054828013e093,41,0x870038006000b0020019a051c00880fe004e04680470069005e0390071817602c602f806380c00214056c076812000c6018804c816002aa03f007f81110106020003c803b01f6044807c80d9⟩, ⟨0xdd5e7401d00e505b8280126078,39,0x47007b00dd02a405280a2014701fc04000b6015802b403bc059818401000434083018302f603ac06980e701dc01e40850120023a0558095815e01f801100b7011201f2036407f817a⟩, ⟨0x1bab0808384182071033816c07c037,9,0x65012402e005d0115022c02ec09e015e⟩, ⟨0x6eaf3a00e505b8280126078,56,0x198008401780230060012002d803d007e01ec01d80b801f6044003a80da030c026c05300a902b0056804b00ef015402c8059808f0204040c08f818501fe05e807e004402dc04d80af00c001dc03c408501120240027003c006300c402640b0007901f203640aa8156⟩, ⟨0x6f5b753b7cd6366881f20e8072838417c0bc05c028012608103f81c80d403701800a403e008,34,0x100040014004c00e816a0040022c01d817101d2059405500b700f801fc07880be018e030004e006302aa0450089001c02b00568019007901f203640178163⟩, ⟨0x3344098040010407c037018007c03a008,8,0x26a04a8024016a007c018c019002f⟩, ⟨0x3753b7cd6366881fc0f907403941c20be05e02e014009303901a80c003e01800a403e008,33,0x10025000a009a0012009001c805b8165007606240c400b902ce018c03100990228044800e015802b4026c053012001e20270019007901f203640178163⟩, ⟨0x6df34d997608003d01d00e507082f81780b70540280126031,16,0x2cc008405500de00aa009002e805f01e201e4085011201f203640ab8054⟩, ⟨0x1b22cd1026012606a033819007803701800a404802000e8044014008,17,0x3025800b8001012e001c002c00680140026018c03c80f901b202b8013802f⟩, ⟨0x6f5b753b7cd9166881f20e8072838417c0bc05c028013e09304081fc0d403701800a4014008,35,0x2fc08380f401bc013c0c60020007605c40b280aa016e01f003f804b00e6034806980e7017c031c060007902aa048c08a011201f2036404d80a6024003c404e0163⟩, ⟨0x4001e80f105f02f01700a4050027c126090,11,0x2fc08380f401bc030006900d301ce044807c80d9⟩, ⟨0x6f5b7539a208003941c20bc05c028012603d,8,0x2ca02dc01d8072007c01e407c80d9⟩, ⟨0x1a9acbb03e41e20e8072838417c0bc05c028013e093040019c07c03c01c00c0052019,14,0x230022031c00800b880be018e030003c81230228044807c80d9⟩, ⟨0x19d007403941780b70540280126078,67,0x210020809000b2021403200650270014009b813b025e04b400a80a000ac02a80c8018f031a011005c818a02e4062c085806a0162038003c006300f203c8091801c00a201500ac00620132026c05300a802aa02b005700ee013805900ad00f0022800bc0b180b401e202580928187024003000b0010a022403e406c8156⟩, ⟨0x23209303901a80ce06401f00dc06002900c8058014008,14,0x15809f009a0030009806300f203e406c80510264049c0980129⟩, ⟨0x1ba9dbe69b334410007e03e41d00e505f02e816e0af0540260126072035007c03a008,33,0xb900ce039801600aa00aa01740c90132024e04ac0b5002d00f0018c09181570038014402a00620132058004d80a6024003c404e0030005e01e407c80d9⟩, ⟨0x375226707f03f012606701f00f00600290100064014008,19,0x1c0000128025e001009a0012009001fc05c80b702e00094063806300c401e407c80d9⟩, ⟨0xce803a01ca0b70540280126078,55,0x5d001080aa004801740ca00dc0088064c018016c0076020808680fb020c044003a8191005e05900b18079021401e004c80f20246045005a011201f2036404b016002ae007004d80a6015003000aa8156015802b8092812001dc03c404e005402b005680780187⟩, ⟨0xce803941780b70540280126078,65,0x43012600c8032004700f802e401780e201b0037c0a0814b028a063c07400d30214047403c006301e4045008900960136029805400c002aa055804e0131027604b409a012f0036022008d80a200ba02a808f0195016802b0057012501dc03c403c815702400070031009902c003e406c805402b005680780187⟩, ⟨0x67401ca0b70540280126078,50,0x22003c02ec012003d803b016e020807d811000ea065809a012f0262006c02e80aa0110047808d80a2032a0150089007800c6018804c807901f203640ab00f2016803c404b00c002c002b00570125024003b80ab801c02b005680780187⟩, ⟨0x10007c83d01d00c805e02dc1520a40500260126037,17,0x690186043005e0153029004f406780f502c4030006900e70214044807c80d9⟩, ⟨0xd6307c02fc10007883a01c20b0057824410007f03b019c07c01f,7,0x230022810800ec042405080d1⟩, ⟨0x20c03f81f407c03c01d80dc03e01d,4,0x6a01c401b0060⟩, ⟨0x36f9ac610607c02fc14008003a01c20b0057824c0fe07d03b019c07c03c01b807c03a019,15,0x664055003400b60668078815802b4012003f803000c601e407c80d9⟩, ⟨0x33a00e505b8280126078,80,0xe000d004980cd008601100cd807f026a04ec05c80b702a20510094012a024e04ac0a48147003403f80180069021602c40b6003b01c60200041010d01f60418088007503300220017811a011c058c07200a501fe065c04d80a6003802a005601580228048c04b00ae02b402d009280f201e0061c06000d301dc03c408501120240027003c006300c402640b0007901f203640aa8156⟩, ⟨0xea070024c0f206703000f8060029,27,0xac004804d00020130003001500c601e4098813302bc0494033001c02b0056804b815c012c030002b805100c4026407c80d9⟩, ⟨0x67401ca0e005b82a0140093,50,0x708117022002e005780a400da017402f005f033a035c017805700660150085011200f0018c03c8156016a057405380ad01dc04e8033009a0128025404e012602bc0494090019c00c4026407c80d902ae05600ad009702b802580600160⟩, ⟨0x1babdbf6d3c2000e807282f01700a904982040f206a,11,0x39405200ba017001e803f007d00f203e406c8120⟩, ⟨0xdbf6c8c2000e807282f016e0a9050024c0f20760350164060020,26,0x808068014802e003580720092012003c006300c402640b00079014e04d809d015e033e0494090015d0214044807c80d9⟩, ⟨0x33a010007403941c00bc05b828012601f,55,0xb001a002d018c00bc060806e01100148045006d0160058802e005f034001280b0807800c601e40ab00b5026604d809d015802b4025c033009a013804980af0062013203fc0cf819e015a0254077009402b80494090015d012c03000b0019c0214044807c80d9⟩, ⟨0x19d008003a01ca0e005e02dc140093,49,0x6e005e0404044003101480228047006b00da01b005800da01f801100d0819f02140448031807902ac05740ad0097014e02b4077013a00cc026804a009502b80270093015e024a025806001200338018804c816001f2036407f819e⟩, ⟨0x1b7ed9189282020ea03c81d80d403d,15,0x45c05200b8004c01c803a004e00c200a403c811202ba057809280a7⟩, ⟨0x6c8f5359a208083c41d00e507002f01700a904981e40ec07203380f8078038,30,0x1a00c6005e01c4060806e00ee022004e808a00da02bc05c00ba022e046005a8136027404f00af01250240056005d808100f2044807c80d9⟩, ⟨0xce803a01ca0e005e02dc140093,57,0xf01ac057c00c80c40290050405c00f5011c02bc058002a011a01ac04f00ab0348068c04080bb03440348073810a022401e0031807902ac056804b80a7015a03b8095813a00cc026804a009502b80270093015e024a025806001200338018804c816001f2036407f819e⟩, ⟨0x67401d00e507002dc140093,76,0x680340016016b005a00c408e002f01ec01b80a9014a0110051c05200520114023807f006b00da01b0080007d015e05b005c00800104020c0868106022001d40d280ff033c01980ac013a026c04cc04d00a7015a0568093015e0128025404b812502b8057404b00c001d6034c07380ee02140448090009c023a01e003180620132058003c80f901b2055805a819c⟩, ⟨0x11283841700a80500264126090,6,0x5e80d5018404f80a100c0⟩, ⟨0x69b02000ff07e83c41d00e507082f81780b80540280132093,15,0x5b00870105020e043c07e8154029a069c0670121022403e406c8124⟩]
def os : List (Nat × Nat) := [(376,0x1babce803e41ca0b70540280126078), (377,0x66882500ea05f02f41700a004f824c0d003701800a404c00a), (378,0xdd5e7401ca0b70540280126078), (379,0x1babce803a01ca0e005b8280126078), (380,0x1f20e507082f81780b8054828013e093), (381,0xdd5e7402000f107403941780b7050024c0f0030), (382,0xce804001d00e505f02e01520a004f824c122021), (383,0x6eaf3a010007403941780b7050024c0f0030), (384,0x33a01e00ee07601f80f807283841bc0b805682a41400930488234112060), (385,0x37579d007403941780b7050024c0f0030), (386,0x37579d008003a01ca0bc05b8280126078), (387,0x1babce803a01ca0bc05b8280126078), (388,0xcd104601f20e8072838417a0b7054828013e093), (389,0xdd5e7401d00e505b8280126078), (390,0x1bab0808384182071033816c07c037), (391,0x6eaf3a00e505b8280126078), (392,0x6f5b753b7cd6366881f20e8072838417c0bc05c028012608103f81c80d403701800a403e008), (393,0x3344098040010407c037018007c03a008), (394,0x3753b7cd6366881fc0f907403941c20be05e02e014009303901a80c003e01800a403e008), (395,0x6df34d997608003d01d00e507082f81780b70540280126031), (396,0x1b22cd1026012606a033819007803701800a404802000e8044014008), (397,0x6f5b753b7cd9166881f20e8072838417c0bc05c028013e09304081fc0d403701800a4014008), (398,0x4001e80f105f02f01700a4050027c126090), (399,0x6f5b7539a208003941c20bc05c028012603d), (400,0x1a9acbb03e41e20e8072838417c0bc05c028013e093040019c07c03c01c00c0052019), (401,0x19d007403941780b70540280126078), (402,0x23209303901a80ce06401f00dc06002900c8058014008), (403,0x1ba9dbe69b334410007e03e41d00e505f02e816e0af0540260126072035007c03a008), (404,0x375226707f03f012606701f00f00600290100064014008), (405,0xce803a01ca0b70540280126078), (406,0xce803941780b70540280126078), (407,0x67401ca0b70540280126078), (408,0x10007c83d01d00c805e02dc1520a40500260126037), (409,0xd6307c02fc10007883a01c20b0057824410007f03b019c07c01f), (410,0x20c03f81f407c03c01d80dc03e01d), (411,0x36f9ac610607c02fc14008003a01c20b0057824c0fe07d03b019c07c03c01b807c03a019), (412,0x33a00e505b8280126078), (413,0xea070024c0f206703000f8060029), (414,0x67401ca0e005b82a0140093), (415,0x1babdbf6d3c2000e807282f01700a904982040f206a), (416,0xdbf6c8c2000e807282f016e0a9050024c0f20760350164060020), (417,0x33a010007403941c00bc05b828012601f), (418,0x19d008003a01ca0e005e02dc140093), (419,0x1b7ed9189282020ea03c81d80d403d), (420,0x6c8f5359a208083c41d00e507002f01700a904981e40ec07203380f8078038), (421,0xce803a01ca0e005e02dc140093), (422,0x67401d00e507002dc140093), (423,0x11283841700a80500264126090), (424,0x69b02000ff07e83c41d00e507082f81780b80540280132093)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 376 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2521268930488243120890247f23290f08443fe1fa8f947c43de1ed0e8873e38e1c50de46ec3731b58d6c67c3131760b985be2de14a8a1c4b822a10688244041e00eb87443841b60da86bc3461a20d086382ec1750aa852028213f09d83c81de0e90470014008003 else (if page<2 then 0x3f59fa8fd27e83f39f98f9e7a53c59e14f0077d3bd1de4ec07593aa9cece7272d3921c6ce2c70e3841c1cde06ee3759ba0d726b13511a50d2668e3451a20cfc65b3039818be05e02d01668b0e57a2ba95bcada5552a094b4a0e50427a93d09c64c426012fc9604af else 0x579abb15c8ae3570ab795baada56cab25578ab655a2ac955eaac552aa51516a8a53ca9e14d0a5a52aa95149aa4b522a90945aa2b514a8a144ea134fca7a53909b74d826a53469a04cf25ed2f49794b825992a48cd44ca1a90d2849423a10506482b3fd9fe8fee7f5)) else (if page<4 then 0x717b86dc02ded6e93725b52d9d6bfb569a5ad2c69534a1a4ed256923489a42d2068fb479a38d1a68c345da2ad14689b439a12d06682b40da00cfe67db3e19eccf367933c19decee67633a99b2cd366232e9956ca862e3139896c39610afad7c2bc65e2aed1766b65 else (if page<5 then 0x8c5c61e30d17e8bc45aa2bb15989cc4061ff0fd87a43ba1cf0e4871c38a1c30c886042fa17b0bc85d41d20e705e82ec16e0b505982c415e0ab00f7d8beb5ec8f627b0bd79ebaf5c7adbd61e7af3a79c3cbde4cf1c788bc09dbaecc760baa5d46e997453a25ce0e4b else 0x995ccaa6513229904c4e6253119884c266093039814c025fb2fa9794bbe5d12e39694b265912b9951ca4250d28593cc9e24ed274939499e4cb252922c8fa47522090ac8423c11de8e9c74a3911c78e346da36b1b48d746923471a2))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 31, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 351) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg351 : ∀ k : Fin 2, 4753 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 4798 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (351+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 353) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg353 : ∀ k : Fin 7, 4798 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4855 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (353+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 360) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg360 : ∀ k : Fin 16, 4855 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 4908 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (360+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 376) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4908, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs353 : i < 353
  · by_cases hs351 : i < 351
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
  · by_cases hs360 : i < 360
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
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4]
  by_cases h : i<4908
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4908 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4908) hj
    change Sat f (wantedMask (i-4908))
    rw [q]
    exact outGood f good _ hj
