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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x34012005, 0x54012005, 0x25006802080a4022005, 0xa404a005, 0x4a00d003801800a404c005, 0x148044012007, 0x11c012007, 0x3380a404e007, 0x334411804c024c0b003801b8080014008, 0x4400600200088038018008, 0x4a00ce04901800a402a008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x4a00d004101800a4048008, 0x4a00d003801800a404c008, 0x930148064014009, 0x9302480a4014009, 0x148064022009, 0x2480a4032009, 0x112009, 0xdeb824c0d0030014808003200a, 0x3344118064824c12208902c00dc04000a, 0x1a00b, 0x1e00b, 0x3600b, 0xd3702a005000b, 0xd600b, 0x69bb3a200b, 0x34d800b, 0x1bab08e030417a061010007402800c, 0x4700b803c010007403400c, 0x11a00d, 0xcbb6524120010, 0x65d8120010, 0x126013, 0x4600b0038010006402c014, 0x4700b803c0100074034014, 0x37ae07301e00e0048014, 0x4a015, 0xea015, 0x5b80fc06e017, 0x99c07e017, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x3c81840b2019, 0x5f010007d03a016c07801b, 0x668813801c, 0x3e81740b601d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x2080fc06e01f, 0x3f810407e01f, 0x375610107c830408203c01c00dc060020, 0x60810407e021, 0x4a00d003801800a404c024, 0x4a00d006701b80c0052024, 0xb4052025, 0xea025, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x5b80fc06e027, 0x1a40ce027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x6c901c00a80430180074028, 0x1a6e05401ac074028, 0xd3702a00d6028, 0xd376744150028, 0x69b0150028, 0x17809401e40ce06102080dc060029, 0xbc04a010007903380dc060029, 0x34819c092029, 0x3881a40ce029, 0x3c81a40ce029, 0x3c81c40d2029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x2080fc06e02f, 0x1bc07e02f, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x60810407e031, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x5b81dc07e037, 0x5e0100079034019c0b0037, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0x3f810407e03b, 0x60810407e03d, 0x60820408203f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x6082f4162041, 0xd4e69b4190048, 0x6a68190048, 0x5e010007903b019c0c2049, 0x7081840ba051, 0x2f008003c81d80d0058, 0x7081840ba059, 0x1b2059, 0xdeb83a412605a, 0xe605b, 0x1b24d638380126060, 0x998494060, 0x70837c1b2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x3c81c40d2067, 0x1d2069, 0x36460f007501c80e006a, 0x1b5107803a80e006a, 0x36479d107c03a80f006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x3757ac8d4d86701c20a004e824c0e206d, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0xea073, 0xee073, 0xd926b1c126073, 0x1ee077, 0xdd56c841f0078, 0xda86c8c1f0078, 0x6dfc1f0078, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c80540240112086, 0x6520114086, 0x21d05f02b814009f04d0258120086, 0x34c0e605702a014e086, 0x126087, 0x6401a00b00500244118088, 0x3300b80500264126088, 0x6601c20c905c0264126088, 0x7201d00d80680324188088, 0x58824411e089, 0x6c8324132089, 0x4420ea05d02b815808a, 0x4620ea05d02b815808a, 0x43a0ea06082f415c08a, 0x12608b, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6782bc13e08f, 0x6f833c13e08f, 0x2bc14e08f, 0x2c415e08f, 0x708304142091, 0x788304162091, 0x708344192091, 0x788344192091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x4420e907282f0170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x60828413e099, 0x7c8364192099, 0x8841f40be05e02ec16409a, 0x8c41f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x70830414209f, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x3941520a5, 0x39415a0a5, 0x17a0a5, 0x39418a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1ea0a5, 0x3bc15e0a7, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x3041720b7, 0xff04001fe0fa07c837817c0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x3f41820bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083e41e20c1, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x3d41ca0c5, 0x7601f00e006c83581a80c8, 0x26607d03c41a20c9, 0x7c83841b20c9, 0x7781fc0e006f83681ac0ce, 0x8083fc1ee0df, 0x8083fc1f60df, 0x9984940e0, 0x1ce0e5, 0x3d41d20e5, 0x1d60e5, 0x3e41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x37ae111, 0x42a119, 0x37ae119, 0x37ae11d, 0x422129, 0x428129, 0x37ae129, 0x37ae171, 0x420179, 0x37ae179, 0x37ae17d, 0x438189, 0x462189, 0x452191, 0x438199, 0x44a199, 0x45a199, 0x462199, 0x44219d, 0x43a19f, 0x44819f, 0x46219f, 0x43a1a7, 0x4401a7, 0x4621a7, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4481c1, 0x4501c1, 0x4621c1, 0x4521c9, 0x4601d9, 0x43a1df, 0x4601df, 0x4521f1, 0x4381f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4421fb, 0x43a1ff, 0x4481ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36f9b23, 0x37adbab, 0x36a5b2303c81d40d4066, 0x12804980e006002d014809803200a, 0xfc04001f20f407283841920b8, 0x6d40126073, 0x1f80ea04982000e605c, 0x69b01c20c104f824c0c203f, 0x34d80e1060827c12603f, 0x8003c01d40e1060827c12603f, 0x1fa07e03ec174093, 0x6eaf6460fc07502000f20720320160082038, 0x7c03941c00a804981d80c003f, 0x3a816e0a8050824c0c003f, 0x69b01500a104980fc06e026, 0x37af9d0050826012607203080fc06e016, 0x66932ec12804c024c12003f0148098014009, 0x67441ca0a504c024c12003f, 0xdebe6884cc0a1049818407e01f, 0x1ca0b7052828412603f, 0x67401cc0e105e02dc1500a004c824c12003f, 0xd4e69b41900930308064028008, 0x34da0f407283841780b8050027c126091030816407e019, 0x6eaf3a00ea07082f016e0a0049824407e037, 0x4001e20ec07403841820be05e02e0140091, 0x10e839817c0b705702a0126036, 0xdbe85e01fe0f707902dc100072038819c0c2019, 0x6c88126073, 0x2500b7050026412606801f80d8052024, 0x6642000e605f02f016e0a8050024c122036, 0x1ca0e105b829413209304880fc05201f, 0x19d007603a81d00e105e02dc14009f04c824c12203f, 0xce803941c20b7052824c07e00a, 0xdebea734db9a20cc02e014009904982440e206703080fc06e00a, 0x19d00cc84001fe0e507002f81780b7054028012601e]
def ts : List Step := [⟨0xd63e7402000e505b8294132093048818407e00a,63,0x45c06b010e01a6031004180a500d601e8034814a00ea0124023000e002e005403780950154052c07c00f501e2021c04700ee025404a009480b6016a02d00688077024a049c05980eb00cc00e0032006100ac036806600c8007a0328063013c0240019402d805a006a019c020005901d0052406080ac⟩, ⟨0x6eaf4d99d008003941c00b7052826412603f,24,0x12a00540a5800d011c04a806880660070019002b00da019000f409e005b006a01640740067018202b002480c6⟩, ⟨0x3755a9a0cc04001e80e807002f016e0a004f826412609103380fc052024,40,0x130031404f01100208046806b00d30112017407b804c011a03cc035000d001c026400a806f012a02a805480b701a2019801c006400c2015806d005b00ce010002c80e8018202b009200b8⟩, ⟨0xce806642000e507002f81780b7054028012601e,15,0x284072809e0066044c081014b01fa02c805880a901b403040560034⟩, ⟨0x1baacbb06602000e507002dc14a09f04c824c12203f,22,0x3b014e00fa012404200800248051009300ed016c024c05a00b701d601dc06600c8007a0328063013c⟩, ⟨0x33a010007282dc14a099049824407e00a,36,0x8a04a00a600b5024c003809200f5029a04a80a80015012a053c04980d100cc018402b00da019000f4063013c023e048002d0040006800d402c80e80292019c06080ac⟩, ⟨0x19d011884041fe0ea05f02f016e0ac050024c12201e,14,0x4d80c0013e039c04f00330208027405480ae01b403040560034⟩, ⟨0x11003d81cc0be05b82b8150093,11,0x24805e01060212024c05480ae01a2036806080ac⟩, ⟨0x10107f83941be0be05b82b814a093,13,0xbf0134054c07300e70158027405700eb01d2032006380c6⟩, ⟨0xec06601f00e005c0280132093,6,0x4c80e2012a02a805800b1⟩, ⟨0x6eaf3a0101072838016e0a504c824c12203f,31,0x27c0aa009e0066040807e81550224054801b808e0152034407580660070018c030805601b40320063813c00b600d001a805901d0019c06080ac⟩, ⟨0x19d00ef06782020e507002f816e0a5050024c12201e,13,0x15401ca027c050809e006602c805880a901b403040560034⟩, ⟨0x6740460101072838016e0a504c824c12203f,33,0x8d001a038000a8155012a03f808181570228044806880660070019002b00da007a04f002d803500b203a003380c1015802e00248124024c02d80ab00c6⟩, ⟨0x19d007282dc14a099049824407e00a,34,0x68015011a02540a9010002b001240920126017002d80ab015101a203ac033003800c8015806d00c8007a031c063013c00b600d402c80e80292019c06080ac⟩, ⟨0x1fc0a804981f807e03a017009803200a,16,0x258014402480f50248023409300b8016c0238030805600ce036806080ac⟩, ⟨0x66881f0098049818407e037014809804800a,18,0x17800a011203c009500f401ea003800880b70070018402b006701b40304056002e⟩, ⟨0x3344101072838014a09804980fc04c00a,43,0x17403c002f010601e803a80f8010e04a80940129016c02d4093007f0248011c024815b026a038006f80b400ee049409380b301d6019006d003d00ca0568017005200b4016c02c80e800ce030405600c6⟩, ⟨0x2f011804001e40ec06101c0080032016,4,0x52009402f802f⟩, ⟨0x2000ff07c83d01d00e607002f81780b7054028013e093,18,0x4900a3018a02b404f0110020e0434082011a01ac034c04980a901a2036806080ac⟩, ⟨0x33440e507002dc14a09f04c024c07e00a,43,0x57404180f801e2021c0950128025202d805a8126024801240ad813502bc05700ad002e016803a4033003800c8018406d00cc019000f406500c6027800ac032805b00b40148033804000b203a006080ac⟩, ⟨0x19807c03801700a80500264126090,8,0x1f6023c089009902aa02540550093⟩, ⟨0xce806641ca0e005f02f016e0a8050024c12001e,23,0x39807280bc0140028804f00330122044c0840102029e03f404980b2016202a405700d101b403040560034⟩, ⟨0x67401ca0b7052824c07e00a,38,0x7280ad0140028804f00330122044c084010201f4023c05f0160012a02a80b0815902be00d001a805901d0052404980b2016202a403380d101b4030405600660190031809e0120⟩, ⟨0x358f9d007a03a01cc0e005e02dc1500a0049819c07e029,26,0xaf00e0010600d0047004a006a016c02c807201d002d0033005600ce036806080ac0252021c09400b501ea03e009500b6⟩, ⟨0x67401ca0b7052826412603f,28,0x68051c0a4013d0196058c03a8087025002d403b807f00380498092001e003605880928127016603ac09e00c60194032006600e9⟩, ⟨0x8003b01d40e807082f01700a004f824c12203f,6,0x99014101b403040560066⟩, ⟨0xce8039416e0a504f824c12203f,46,0x41813401b603700b2813f00e601640a000b401a20190030806701b4030405600cb016c04a40b18075010e04a005a807700fe00700930124003c006c0b10125024e02cc075813c018c032806400cc01d200b80b20120⟩, ⟨0x8800c005202000c804401c00c,2,0x9800b⟩, ⟨0x33a00e505b829412603f,79,0xc4010008200d8040402a80540212010802c00390286013403d014101ba023801b0073006801640b301400046059c017016402c601d407c00f601ea03c80778087025404a009480b6016a0498092007f0036007800c8018003800680b1011f024002a405700b401a201dc0748125024e02cc075806600700190031806100ac019c06d00c101580330064003d0194032c063013c⟩, ⟨0xdeb824c0ce03f014809003200a,12,0x82003800b00110070018402b006701b4030405600f5⟩, ⟨0xce883a81d00c405b824c12206701f80a404e024,42,0x3e006d01c801bc04b80a600d20444009001501d0042c007805900ae010c020803f008802a405700d100cc019002b006701b40304056001d0102049409380b3016a03d407c012a016c04980920123⟩, ⟨0x33a20ec07503a01880bc05b828012609103380fc052024,38,0x8a810f019e031006f00a5014e01e803e0069009a01380090039001c05a8068806600c2015803380da018202b000e8081024a049c0598087025002d407a812a016c04980920123⟩, ⟨0x19d107a03a81d00b8050026412606701f80a404c024,35,0x35008c80de017c03fc03d007c00d20254026804e0024005401c800e00c2015803380da018202b000e8081024a049c0598087025002d407a812a016c04980920123⟩, ⟨0xe505b829412603f,37,0x145008200fc0b6013a02d601d407a8087025404a005b00b5024c01fc09200480102048c0b4013c0192031806580ca007a032006600d101b403040560077024a049c05980eb⟩, ⟨0x37579a406082f4130061010006002800c,5,0x2c003e0308079012a⟩, ⟨0x67441ca0b704980fc052027,65,0xe102d402e8057816e004400b404b0069000600080090015001e03fc002000501d001cc08601090000005802c80570012010401f8044004802a005480ae0120027404980d102420488033003800ac019c06d00c1015805b400e80f5025402d803a8087025002d40930124024601dc03f8081024a049c05980eb⟩, ⟨0x19d107a839416e09304881a007e029,53,0x111012e042c053005801d00220037805900c00178025807c01d8038407500a9015c0344033006401f001d40438128016a01dc03f8081007800e400a80690024004007a812a016c0498092006100ac019c06d00c1015805bc00e81250246049c05980eb⟩, ⟨0xdd5e69036e0f406802e01480a004c024c1220880308080030014,14,0x10809402dc01a007e00ba0216042405400ae00ce036806080ac⟩, ⟨0x1babd91e9bb3a20f707502dc100074034019c08c04101f80e0058026,12,0xc4023802800d300a601f001f00600110020407c012a⟩, ⟨0x34dd9d102080fc06e02c,3,0x140029005a⟩, ⟨0xdd5e69036e0f407083241700a404c024c1220880308080030014,6,0xb880a60148036806080ac⟩, ⟨0x67441ca0b704981a007e029,59,0x5d00b80139005a025807f80e8021801cc02c005902e605c800400690002004800a803b007800a000300100072005805480ae01a20484091006600700190030805600ce036806080ac02da007407a812a016c01d40438128016a0498092012300ee01fc0408125024e02cc075816f⟩, ⟨0x375624a0fc04001f20e8072832416e03f,11,0x16c02c808e01d0034c09680d600ce034406d00ec⟩, ⟨0x1fe08003fc1f40f907882f816e0af,3,0x36406700d3⟩, ⟨0x33a20e505b824c07e029,58,0x6800cd01c6015c02c805b011c05dc099809c00d0035c06c0115023a046c05d810d0230045808d017601bc03b003d007c00d20134027004c00f205d403a8087025002d805a812600fe04900408123013a02a005480ae00ce034406d00c1015801dc0928127016603ac033016d⟩, ⟨0x10e839817c0b7054027c126036,15,0x28802b809e0284042008100a9015c034406180e800b2036806080ac⟩, ⟨0x6eaf6460f907282dc15009303f81a807e029,42,0x9f000c002801a4017012d0156045807e817900ea021c093012401b604c406180e800e600d002c803600b6034403b80e9024e02cc033005600ce036806080ac024005e007700eb01ea04a809400ec⟩, ⟨0xff07e03e41b20be05d02dc126036,19,0x4cc069011e023801d0085010901d001cc02c0059015202b806880e001b4030405600d3⟩, ⟨0x6eaf64621c07f83e41ca0b704981a807e029,45,0x30004c00f0014003a02f601d4019007100620230038007901ae030806c00d501ac02e408b00a8015c034403b806600700190031805600ce05b4090017801dc03ac07900f501f204a807600e001b4030405600d3⟩, ⟨0x3757b2307c839416e0a804981a807e029,37,0x87024c04e009200bd026e04d804f003401440248020002a006a02b402c0105021004080be00d3011c05e804980a9015c019c06880da018202b007580e900cc05e00950128⟩, ⟨0x37afb24ce803a816e0a8050824c07e037,15,0x21c0930138024802f409b813601b400a80200034006a019c06080ac⟩, ⟨0x1bd7d9203fc1f00e505b82a012607303500fc06e029,59,0x27c011009e000e02700810001029e03f406f8003015401ec013815b001c01bc027803b026a017c030005102620078045812400fc04980970087010a02a4048009d01260344033006400c6018402b00da023e048007a80f800b4014802e0040006800d403380c1015805f80bc00eb⟩, ⟨0x6eaf6460ff07282dc15009303500fc06e029,20,0x96020c03a817f016801dc032005600ce036806080ac01dc03ac07a80f8025404a4094017d⟩, ⟨0x1bd70db02dc12607903400fc06c029,20,0x7800e403000440110015c02c00a9015c0344033006400c2015803380da018202b007a80f8⟩, ⟨0xdebe6883300b8050024c0f206703080fc052026,18,0x17802e00bc025401e001500720040032006100ac019c06d00c1015803d407c004e⟩, ⟨0x6f5f34419805c0280126079033818407e029,14,0x1700aa005e01bc03680430304019003380da018202b007c004e⟩, ⟨0x37af9d0133028412603f,9,0x34018604ec06d012000e603a006080ac⟩, ⟨0x37af9a205b828012607903380fc06c029,11,0x42007e81810306013806880da00e6016406080ac⟩, ⟨0x6eaf6460ff07282dc15009303c81a807e029,36,0x27a051805500d8005c04bc017806e00de017c043012b00ea0614068807701d20198032006100ce048007700eb01f001cc06e80e801b40304056018400b206000950178⟩, ⟨0x1b2307c03a80f006a,3,0x1f8045008b⟩, ⟨0x1babd91839416e0a804981a807e029,28,0x10e049803a8124030a04c00c200e800e600d002c803600b602380c3018702fa019c06d00c1015801dc090017801dc04a80758128⟩]
def os : List (Nat × Nat) := [(332,0xd63e7402000e505b8294132093048818407e00a), (333,0x6eaf4d99d008003941c00b7052826412603f), (334,0x3755a9a0cc04001e80e807002f016e0a004f826412609103380fc052024), (335,0xce806642000e507002f81780b7054028012601e), (336,0x1baacbb06602000e507002dc14a09f04c824c12203f), (337,0x33a010007282dc14a099049824407e00a), (338,0x19d011884041fe0ea05f02f016e0ac050024c12201e), (339,0x11003d81cc0be05b82b8150093), (340,0x10107f83941be0be05b82b814a093), (341,0xec06601f00e005c0280132093), (342,0x6eaf3a0101072838016e0a504c824c12203f), (343,0x19d00ef06782020e507002f816e0a5050024c12201e), (344,0x6740460101072838016e0a504c824c12203f), (345,0x19d007282dc14a099049824407e00a), (346,0x1fc0a804981f807e03a017009803200a), (347,0x66881f0098049818407e037014809804800a), (348,0x3344101072838014a09804980fc04c00a), (349,0x2f011804001e40ec06101c0080032016), (350,0x2000ff07c83d01d00e607002f81780b7054028013e093), (351,0x33440e507002dc14a09f04c024c07e00a), (352,0x19807c03801700a80500264126090), (353,0xce806641ca0e005f02f016e0a8050024c12001e), (354,0x67401ca0b7052824c07e00a), (355,0x358f9d007a03a01cc0e005e02dc1500a0049819c07e029), (356,0x67401ca0b7052826412603f), (357,0x8003b01d40e807082f01700a004f824c12203f), (358,0xce8039416e0a504f824c12203f), (359,0x8800c005202000c804401c00c), (360,0x33a00e505b829412603f), (361,0xdeb824c0ce03f014809003200a), (362,0xce883a81d00c405b824c12206701f80a404e024), (363,0x33a20ec07503a01880bc05b828012609103380fc052024), (364,0x19d107a03a81d00b8050026412606701f80a404c024), (365,0xe505b829412603f), (366,0x37579a406082f4130061010006002800c), (367,0x67441ca0b704980fc052027), (368,0x19d107a839416e09304881a007e029), (369,0xdd5e69036e0f406802e01480a004c024c1220880308080030014), (370,0x1babd91e9bb3a20f707502dc100074034019c08c04101f80e0058026), (371,0x34dd9d102080fc06e02c), (372,0xdd5e69036e0f407083241700a404c024c1220880308080030014), (373,0x67441ca0b704981a007e029), (374,0x375624a0fc04001f20e8072832416e03f), (375,0x1fe08003fc1f40f907882f816e0af), (376,0x33a20e505b824c07e029), (377,0x10e839817c0b7054027c126036), (378,0x6eaf6460f907282dc15009303f81a807e029), (379,0xff07e03e41b20be05d02dc126036), (380,0x6eaf64621c07f83e41ca0b704981a807e029), (381,0x3757b2307c839416e0a804981a807e029), (382,0x37afb24ce803a816e0a8050824c07e037), (383,0x1bd7d9203fc1f00e505b82a012607303500fc06e029), (384,0x6eaf6460ff07282dc15009303500fc06e029), (385,0x1bd70db02dc12607903400fc06c029), (386,0xdebe6883300b8050024c0f206703080fc052026), (387,0x6f5f34419805c0280126079033818407e029), (388,0x37af9d0133028412603f), (389,0x37af9a205b828012607903380fc06c029), (390,0x6eaf6460ff07282dc15009303c81a807e029), (391,0x1b2307c03a80f006a), (392,0x1babd91839416e0a804981a807e029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 332 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x29f94dca5a52c28f9438a1a4f626112a894649924b11f48d04351fd0f0077c3a91ce8e686c235b1a30cbc6543261640b1c4c4228112885442820e104882040a2040fb07cc3e21dd0e7071838a1b30d706a034c19e0ba05cc2cc1480a003c01d409f02d815c00a003 else (if page<2 then 0x4e4271d38c9c34df26e536899b4c425bd2be9574a2a4b51f08ee472235d1a28723f29f24f8e7763a79ca0e4c71f3849bbcda46d03661b18d3e6923481a34d1067a33a98e8c5a62a3089830b8a5c42de16ecb745b12d0167cb305962c115c4ae05582aa154caa454f else 0x66ab33197cc95636b1a58d0c64631b1858c0c5f62f31758b8c5b62cb1618a6c4f626312d892c47618b0c1854c1b5f52fa57d0be65ed2f25704b7c5bd2dd96acb4659d2c75638b1156829ad4bca57527a925490a45511a885440a1c501a8054009fa4fb27753b09cc)) else (if page<4 then 0x86bc3561a70cb85dc2da15109b84c423a03101680abff9fe2fef7f23e95f48f8e7c53e25f0cf737b8bdc1e14ede76cbb31d6ae9674a3a49d20e8f7473a2dcf4e6d72db945ca0e4d723b8f9c70e13709381db1cd776bb35d5ae6d716b635a1a72d3868fb4259c2cd9 else (if page<5 then 0x9b14d726b73509a74d326913479a34d1668733d99d4ce26152e096b4b0254324891447063711b68d546a634f1a58cf46723331988cb462630f17c8bdc5ea2f31788bbc5d62d91508a5c5122491148894446211107883441620910387b43ca1e30ea873c3961c10d8 else 0x9c04dfe6fd37d9be4dde6eb36e9b54da66cf366))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 43, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 299) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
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
theorem origin2Pg299 : ∀ k : Fin 2, 4599 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 4698 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (299+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 301) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg301 : ∀ k : Fin 2, 4742 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 4809 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (301+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 303) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg303 : ∀ k : Fin 2, 4809 ≤ seedRef (303+k.val) ∧ seedRef (303+k.val) < 4872 ∧ seedMask (303+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (303+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 303 ≤ i) (hi : i < 305) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4872 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-4809) := by
  have h := origin5Pg303 ⟨i-303,by omega⟩
  rw [show 303+(i-303)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4872) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg305 : ∀ k : Fin 5, 4872 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 4932 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (305+k.val)-4872) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 310) : 4872 ≤ seedRef (i) ∧ seedRef (i) < 4932 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-4872) := by
  have h := origin6Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4872 ≤ i) (hi : i < 4932) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-4872) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4872+(i-4872)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-4872) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg310 : ∀ k : Fin 22, 4932 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4993 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (310+k.val)-4932) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 332) : 4932 ≤ seedRef (i) ∧ seedRef (i) < 4993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-4932) := by
  have h := origin7Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4932 ≤ i) (hi : i < 4993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-4932) := by
  simpa only [show 4932+(i-4932)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-4932) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4993, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs303 : i < 303
  · by_cases hs299 : i < 299
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs301 : i < 301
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
  · by_cases hs305 : i < 305
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs310 : i < 310
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8]
  by_cases h : i<4993
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4993 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4993) hj
    change Sat f (wantedMask (i-4993))
    rw [q]
    exact outGood f good _ hj
