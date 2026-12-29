import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x23004100c8058022005, 0x668823003700f8064022005, 0x19d008c03841820a101c00dc022005, 0x19a4094026012003801800a404c005, 0xdeb821808c02600b0038010007, 0x148044012007, 0xf804401e007, 0x8c00e006e02000c8050022007, 0x1b807c02e007, 0x46007002000c8058028008, 0x19a208c026008203801b807c028008, 0x4a00d00380148098048008, 0x9403a812606801b80c0052008, 0x930148064014009, 0x9302480a4014009, 0x148064022009, 0x2c8124032009, 0x334411804c024c0b004901c00dc04000a, 0x6f5f34409804981c40d005802480e004000a, 0x2500ea04981c40d004901b80c005200a, 0xd3702a005000b, 0xd600b, 0x69bb3a200b, 0x34d800b, 0x33480e10608284038010, 0x19d0060828403c010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x1a400540104062011, 0x126013, 0x74032015, 0x4d80ec03b01c00dc04c016, 0x1b807c032017, 0x2f807c036017, 0x17c0ae017, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x20808403a019, 0x20808403e019, 0x1bd706082dc0f206702080dc052019, 0x6f5c0f403e01e00ec06401a, 0x23409a02d007803801b, 0x17c0b601b, 0x668813801c, 0x20808403e01d, 0x3e81740aa01d, 0x5780c005f02d015809c01e, 0xcdd668c13c01e, 0x674013c01e, 0x1a6ccd104601500a104980dc06201f, 0x3f817c09e01f, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0xa0020008203e01e00e0060020, 0x608204082021, 0x142021, 0x4a00d006701b80c0052024, 0xea025, 0x14a025, 0x3380dc052027, 0xd3702a00d6028, 0xd376744150028, 0x69b0150028, 0x6f5c10007903380dc060029, 0x34dd9d102080e8062029, 0x388104062029, 0x34819c092029, 0x3881a40ce029, 0x3c81a40ce029, 0x34dd9d10388104074031, 0x608204082031, 0x162031, 0xec06e033, 0x4ce036, 0x104072037, 0xbf02000fe07a038819c07c037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x5f82dc14e037, 0x7b82dc14e037, 0x7b82fc16e037, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0xbf02000fe07d03b017807c03b, 0x3f81f40f603b, 0x5f010007d03d01d00b803c, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80dc03e, 0x7282dc12603f, 0x494040, 0x4081e40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6082c4142041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x80830417a041, 0x1a40ce047, 0xd4e69b4190048, 0x6a68190048, 0x3c81a40ce049, 0xd646a6c19c04e, 0x3f81bc0ce04f, 0x35edac706b03500ac054, 0x1f40ea055, 0x1b2059, 0xd926bdc1b405a, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20de06c0340140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0x37afb2507503980cc064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda76c841cc066, 0x1bc0d2067, 0x1dc0d2067, 0xd6067, 0xe6067, 0x6eaf64a067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0xd9183c81d40e906481c80e006a, 0x36460f007501c80e006a, 0xd9183c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x1de06f, 0x36fdb2307503a4152070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6c88126073, 0x1f40f2075, 0x1ee077, 0x19d107c03a8126078, 0x1b2307c03c81d4078, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x3100a804c0240112086, 0x6520114086, 0x23105c02c01520a60520260120086, 0x126087, 0x1d00e506c03241780b805802a4126088, 0x1c80e303a01cc0d80648310126088, 0x6482a4122089, 0x8901d40c105d02c415208a, 0x12608b, 0x708304142091, 0x19d0cd10384142091, 0x788304162091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x136093, 0x10007a02f81780b80580290140093, 0xfc84001ca0b70580294140093, 0x4380fd07282e0148093, 0x2000f907b03d01d40e805e82dc152093, 0x4001f20e506c02dc152093, 0x2000ff07e83c41d00e505e02e0152093, 0x8003fc1f80f907a03c41d00be05d02dc15e093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x60828413e099, 0x708304142099, 0x8741f40be05e02ec16409a, 0x49609a, 0x70830414209d, 0x30417a09d, 0x70830414209f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x17a0a5, 0x39418a0a5, 0x5b82bc1520a7, 0x7883041620a9, 0x1a6ece8830417a0ae, 0x7883bc19e0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x7f83e41ee0b7, 0x7e02000f907283841920b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07d03b01ca0bc, 0x3f41820bd, 0x1ea0bd, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x7883841a20c9, 0x7c83841b20c9, 0x7c83a41ca0c9, 0x7883841a20cf, 0x1ce0e5, 0x3b41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x37ae119, 0x43211b, 0x37ae129, 0x37ae137, 0x37ae141, 0x43015f, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x462189, 0x43a19f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4621c1, 0x43a1c7, 0x4521c9, 0x45a1e1, 0x4481f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4481fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0x7282dc126061, 0x6eaf6fdb4f07c839416e0a9050024c10206a, 0xdd5edfb69e0fd07c839416e0a9050024c0d4067, 0x4001e80e805e02dc1600a90520280126037, 0x1a9a09403e41d20e504980dc060029, 0x7c83a01ca0e105c0280132093, 0xfc84001fe0f607502f416e093, 0x1a9a08003e41d00e505c02a0126009, 0x6f5c1d409303380f806e030014807c014008, 0x19a208c0260070037010007c03a008, 0xdeb899c126030014808003200a, 0x23209303901a80ce06401f00dc06002900c8058014008, 0x10007c83d01d00c805e02dc1520a40500260126037, 0xea070024c0f206703000f8060029, 0x6eac1f808003c81d80d0038, 0x3e01e20e8073038417c0b705782a4148093, 0x1e00e807282f016e0a9050024c102079, 0xdd5eb1c1e00e504981e40d4069, 0x4480fb07502fc16e093, 0x19d007282dc140093, 0x4d825009303b01a00ce03e01b80c005200a, 0x7e83941780b7050024c102029, 0xfd07403941780b7050024c062029, 0xfd07c83a01ca0bc05b8280126029]
def ts : List Step := [⟨0x7e83941780b7050024c0f0029,31,0x5002180690108037c0418128012402d402e004b00f0044406000a8002e02d8040807c0114042c08680b401c603b008800b7021804280840124⟩, ⟨0x3f41ca0bc05b8280126029,39,0x3c034800c010a00ec093804300a80104023004e0252049801e80b50098012c03c011100b803000540017016c020403e008a0216043405a00e301d803c008800b7021804280840124⟩, ⟨0x3f41d00e505e02dc140093,52,0x130013406a8096017e021809080a00196019408a00a100b8016c025807801e4044006e0076021c044405580ba018e029405800e601a0036406000a80126044c01f812a011c020403e008a0216043405a010f016e02d8086010a0210049007180b5⟩, ⟨0x1fa0e505e02dc140093,53,0xd501400260054804d0246025802e80d6011803880958103012602e808980c7007e04a806e00e601420294058005c01a0036402d804b00f00300054010f00ec043805b011101e40440047008100f80228085810d0168038c05b810c0214042009200b5⟩, ⟨0xf907403941780b70540280126069,46,0x4c80a4013c02a806480fa01f202ec079810001fc040806900de010c01a402280440138029405800e1010201f004500b7007e042c08680b401c6039406d811600ec043805b010c02140420092011101a0036406000a8⟩, ⟨0x9b04a02000f907a03a01780b804981a00ce03e01b80c005200a,9,0xff0172034c01e00910074049405280b0⟩, ⟨0xf907282dc1600a5050024c0d0029,34,0x34800f01a40030055003c01a0013002e001701d8044001e804b00f001f0045010b021a02d007180b701b6036406000a800ec043805b010c021404200920111⟩, ⟨0x1f20e807282f016e0b0050024c0d0029,24,0x1a6014807f80a9017204bc05280b001a0012c03c00e501b6036406000a800ec043805b010c021404200920111⟩, ⟨0x7c83a01ca0bc05b82a0140093,33,0x49026004b809680d000b6012c03c001700f8022807600ed022002dc01f810b021a02d007180e501b6036406000a800ec043805b010c021404200920111⟩, ⟨0x3941780b70540280126078,32,0x28010c034808401be020c0988092016a01700258078022203000540017016c020403e008a01d8044005b810c0214042001f810b021a02d00718124⟩, ⟨0x1ca0bc05b82a0140093,26,0x8f805e008c0138099003f0098012c03c011100b80300054007c0114042c08680b401c6025c09600b7021804280840124⟩, ⟨0x1ca0bc05b8280126078,33,0xde023a045805680db01ca021c04900b501a003640258078018002a0040807c0114042c08680b401c602dc03b010e016c04300850108024804440638133⟩, ⟨0xe505e02dc140093,55,0x140062809b01f003f404f80ce01c8027405380dd022801a406580da00e001ac091008300a6047c02f0090009c04d00638133012e04b004e00d001b20130025807800b80300054007c0114042c08680b401c601d808700b6022203c008800b7021804280840124⟩, ⟨0x7c83a01ca0b7050024c0d2029,49,0x7200ee016403000fb0130040405780dd01a40378043006900fc0114022007f01a0016c040807c011401d808700b6022203c808800d801a8019c033005c0198042c08680b401c6025c06b813501b2030005400b7021804280840124⟩, ⟨0x7c83a01ca0b7050024c102029,39,0x45c0488098006c049403000480070016c026004b00f0044400b807c0114042c08680b401c603b0076811000b00360033805c012e035c09a80d9018002a005b810c021404200920136⟩, ⟨0x7c83a01ca0b7050024c0ec029,69,0x3000ae00b003780eb00dc03bc0388031004600b4036802b00b4009002b0055013002bc010804a010c01080218125016202cc059005b0098005c08700b6010203b007680f101e4044002c00d801a8019c033005c0198025c06b813501b200f4025807802220300054007c0114042c08680b401c602dc086010a0210049009b0137⟩, ⟨0x3e41d00e505b8280126029,28,0x130045c069804f012204e0068004b00f0044403e008a0216043405a00e3016e0430085010802480360033813500b8036406000a8⟩, ⟨0x1ca0b7050024c0f0029,31,0x5002180690108037c0418139012402d402e004b00f0044406000a8002e02d8040807c0114042c08680b401c603b008800b7021804280840124⟩, ⟨0xe505b8280126029,27,0x47c02f0046009c04e8026004b00f0044402e007c0114042c08680b401c6025c06b813501b2030005400b7021804280840124⟩, ⟨0x19a204e0260082021,3,0xa00170027⟩, ⟨0x337409e04e0260082021,6,0x128029005e00c809e0106⟩, ⟨0x1ac8d4d86781c20be050027c12608003f81d80ce03e,12,0xda01640360072018802f005400a601e4044005b810c⟩, ⟨0x6b235361f008003c41d00e105801fc0de067,5,0xe000d8033c036808b⟩, ⟨0xd646a6c3e017e08003c41d00e105802bc10007f03b019c07c01f,7,0x33c06680e000d800d402c813f⟩, ⟨0xe505b8280126078,75,0x158023804d010c05000190012006e04f409f00fc01e8026003480f701ea034404880de00e0031808b00ac022402b4043809201a0041c02d804c009601e000b810f00ec043805b011101d403b80790110011c020403e008a016a016006c00c80184019c033006400b8025c06b80b70218042808400ca007e04ec06601350216043405a00e30248036406000a8⟩, ⟨0x7282dc140093,39,0x4800910083023e01780270095028200fc09d80970198019806b80c8026a01d8087007c016e02d8086010a0114042009200d901c2042c08680b401c6013002580780222017006000a8⟩, ⟨0x37579a207282a014209303501980c0030,23,0x1e403a0075017c009c08d804000300428086007c0138036403c00c0015000e4074807a0220038c070807b⟩, ⟨0x1babcd103941500a104981980c0030,21,0x27017c046c039803e002c050c03d01100138036403d80e10216043405a00e300f003000540039⟩, ⟨0xcd103941500a104981980c0030,13,0x88011a022404780e8028801f404e00b50170038c0708104⟩, ⟨0x6f5f5359d013383e41d00e505c02a014209303380f8060029,17,0xbd004e00cc08d81190030046008500e3009600e403180d900b803000540105⟩, ⟨0x1bd7ce803e41d00e505c02a014209303000f8060029,32,0x2340040017001b0066009c06080a2018602f803b010c028c0268050809c01b20130025807800b8030005400390208039c0470081028a041405a80ea⟩, ⟨0xdebe7401f20e807282e01500a1049818007c030,42,0x800040080017001b0066009c06080a2018602f803b010c02140054020014701d4007c04d00a101380364085810d0168038c026004b00f0017006000a800720410073808e0102051408280b5⟩, ⟨0x67401f20e807282e01500a1049818007c030,35,0x46808e0022005c00cc01380400030030406180be0230042803a810c01d002dc0880148010002040a2809c01c601ec026004b00f000e403180d900b803000540105⟩, ⟨0x1b24ce804601500a10498180062010,14,0x8600760214028c01a001c003403640258078018002a00820105⟩, ⟨0x1babce803941500a104981980c0031,19,0x430085007c008000f800e814a00f4017006000a800f60384085810d0168038c0750110⟩, ⟨0xdd5e7401ca0a8050824c0c0031,34,0x40020000000b80138003018202f803b010c02140054020001d029402080a580ea0220007c05080d90216043405a00e30098012c03c005c018002a001c8105⟩, ⟨0x67401ca0a8050824c0c0031,20,0x3c006c08480a2021401d408600e8016e053004d00a10138017006c80c00150038c0820105⟩, ⟨0x33a00e807282e01500a104981e00c003e,24,0x236010000c0027021402f80860075016c0440049809402920534082809c016a02e006c80e300f003000540039⟩, ⟨0x6f5f37426708003e41e80e805e02e013c09804982400ce03e01800a404000a,26,0x28009000e001800d8032000001a00130027000804b808d801f0134028404e01060098017006000a8007a012c07600ed⟩, ⟨0xe807282e01500a104981e00c003e,46,0x5000e0044008001900260208006400e001d029e028806180be01d401d8088010e00f802dc05b010c01ca0428049003f0114005c084014e020c041c085810d0168038c026004b00f000e4031806200b8036406000a8⟩, ⟨0x6c9334412807c83a41ca0a10498180060029,20,0x20006c01380a2017c01d8086000d022a0268050809c01b2038c0258078018002a00418104⟩, ⟨0x37af9d007c83a41ca0a8050824c0f0060,43,0x2c0100011005c00cc01380130182030c05f008400ec02d8086006902140054020015101be0364085810d0168038c026004b00f0017006000a80072020c04000e7011c02040a2814d020a02d407500ec⟩, ⟨0x1bd7ce803a41ca0a8050824c0f0060,21,0x11b00800060013810a017c043003a80b60126054804e00b501b2038c03c00c0015000e4082814d⟩, ⟨0x19d007483941500a104981e00c003e,39,0x2c08e00220040003c0170033004e010000c006a0182030c05f010a01be01d4086009401d002dc0880153010002040a2814d020a027005c00d901c601ec026004b00f0017006000a8⟩, ⟨0x7282e01500a104981e00c003e,32,0x86003404200ec01020440007807c016e02d8034810c01be0428049003f0114005c08401540106054005a805c0216043405a00e3009601e006000a8⟩, ⟨0x1bd7cd1039416e09303c819c060029,14,0x1380be0054047802e00d901c6016c0258078022203000540142⟩, ⟨0x37af9d007282dc150093,49,0x1000040110020005c006c01980270182028806180be00ec0430085001500800558075001f0134028404e010b021a02d0071804c009601e002e003902aa016c06800d9018002a008200e7011c02040a2814d020a050808880b5⟩, ⟨0x19d007282dc150093,38,0x8d011c001c00880170033004e010000c00c1018602f80850075021803a005b811002ae02000408145029a041404e00d901c601ec02d804c009601e0088805c018002a001c8142⟩, ⟨0x7282dc150093,44,0x3a006c0130125014402f801500ed01d801d8023004e0220043803e00b7016c0430085003f0114005c084015802aa0268050809c00b8034006c8106020e042c08680b401c6016c0258078022203000540142⟩, ⟨0xf9074039416e093,23,0x14406980c601fe03d805c80e5014a02c0068004b00f00444031806100c4050802e00d9018002a00638159⟩, ⟨0x1babd9184001d00e505e02e015209304081e40e406a,11,0x2b80430098012e017402f805e00b8030005400e3⟩]
def os : List (Nat × Nat) := [(297,0x7e83941780b7050024c0f0029), (298,0x3f41ca0bc05b8280126029), (299,0x3f41d00e505e02dc140093), (300,0x1fa0e505e02dc140093), (301,0xf907403941780b70540280126069), (302,0x9b04a02000f907a03a01780b804981a00ce03e01b80c005200a), (303,0xf907282dc1600a5050024c0d0029), (304,0x1f20e807282f016e0b0050024c0d0029), (305,0x7c83a01ca0bc05b82a0140093), (306,0x3941780b70540280126078), (307,0x1ca0bc05b82a0140093), (308,0x1ca0bc05b8280126078), (309,0xe505e02dc140093), (310,0x7c83a01ca0b7050024c0d2029), (311,0x7c83a01ca0b7050024c102029), (312,0x7c83a01ca0b7050024c0ec029), (313,0x3e41d00e505b8280126029), (314,0x1ca0b7050024c0f0029), (315,0xe505b8280126029), (316,0x19a204e0260082021), (317,0x337409e04e0260082021), (318,0x1ac8d4d86781c20be050027c12608003f81d80ce03e), (319,0x6b235361f008003c41d00e105801fc0de067), (320,0xd646a6c3e017e08003c41d00e105802bc10007f03b019c07c01f), (321,0xe505b8280126078), (322,0x7282dc140093), (323,0x37579a207282a014209303501980c0030), (324,0x1babcd103941500a104981980c0030), (325,0xcd103941500a104981980c0030), (326,0x6f5f5359d013383e41d00e505c02a014209303380f8060029), (327,0x1bd7ce803e41d00e505c02a014209303000f8060029), (328,0xdebe7401f20e807282e01500a1049818007c030), (329,0x67401f20e807282e01500a1049818007c030), (330,0x1b24ce804601500a10498180062010), (331,0x1babce803941500a104981980c0031), (332,0xdd5e7401ca0a8050824c0c0031), (333,0x67401ca0a8050824c0c0031), (334,0x33a00e807282e01500a104981e00c003e), (335,0x6f5f37426708003e41e80e805e02e013c09804982400ce03e01800a404000a), (336,0xe807282e01500a104981e00c003e), (337,0x6c9334412807c83a41ca0a10498180060029), (338,0x37af9d007c83a41ca0a8050824c0f0060), (339,0x1bd7ce803a41ca0a8050824c0f0060), (340,0x19d007483941500a104981e00c003e), (341,0x7282e01500a104981e00c003e), (342,0x1bd7cd1039416e09303c819c060029), (343,0x37af9d007282dc150093), (344,0x19d007282dc150093), (345,0x7282dc150093), (346,0xf9074039416e093), (347,0x1babd9184001d00e505e02e015209304081e40e406a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 297 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2ef1728b0e5752ba1554aa654128213f49c64cf26213089604a124412188b24342130fcc7ca3de1ed0f607863ba1d30e7c71c36b19f0c4c6042df16f0b1c58822a114888c43c20d10608243e01df0ea874c3841b40d0863c2ba1510a484fc2740f005082140fc003 else 0x514a89d43ca18509a7d93d29c84dca6c13529a34d026792e6966497a4311ba8cb435212508e8343fd9fe8fec7f53f99fc4fde7eb3f51fa4fcc7cf3d29e2cf0a7803ba1d80eb273939a1c6ce2c7153841c1cde06eb3741ac4d44694344981cc0c5fd2f917bcbd45e0) else (if page<3 then 0x6ce3621b08d55698b4b9a5ad27692b491a44d21690347da3cd1868bb455a28d136853411a06cf667733b19d4ccc66032f5842c115f5aed976ab6557a2bb15c4ade56d2b25578ab655a2ac555eaa554a2a2d514a7753a29994b4a54527291d48ca4452128d5460a2a else (if page<4 then 0x922c91247b23a91247ce3d51e38e4471e38d1b48c545fa2ef16a89ec4061e90e786343020e907382fc17a0bb05b82cc15a0aafde7d8beb5f4af5d7ae3d6deb0f3d79d3cdde5ef2678e3c4de22f0276ebb71d98ebb738392dc74e38717b86dc02df66f43749b9eda9 else 0x13f79facfce7df3ed9ed4f3a7793b99c64d46699346988cc025e52e396c4b4a59f2c9963cb1a5732909434a164f327893b49d24e526d935c9a24cf2659294926491247))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 17, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4753 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 273) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg273 : ∀ k : Fin 1, 4753 ≤ seedRef (273+k.val) ∧ seedRef (273+k.val) < 4798 ∧ seedMask (273+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (273+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 273 ≤ i) (hi : i < 274) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg273 ⟨i-273,by omega⟩
  rw [show 273+(i-273)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg274 : ∀ k : Fin 8, 4798 ≤ seedRef (274+k.val) ∧ seedRef (274+k.val) < 4855 ∧ seedMask (274+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (274+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 274 ≤ i) (hi : i < 282) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg274 ⟨i-274,by omega⟩
  rw [show 274+(i-274)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg282 : ∀ k : Fin 2, 4855 ≤ seedRef (282+k.val) ∧ seedRef (282+k.val) < 4908 ∧ seedMask (282+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (282+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 282 ≤ i) (hi : i < 284) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg282 ⟨i-282,by omega⟩
  rw [show 282+(i-282)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg284 : ∀ k : Fin 3, 4908 ≤ seedRef (284+k.val) ∧ seedRef (284+k.val) < 4957 ∧ seedMask (284+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (284+k.val)-4908) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 284 ≤ i) (hi : i < 287) : 4908 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4908) := by
  have h := origin4Pg284 ⟨i-284,by omega⟩
  rw [show 284+(i-284)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4908 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4908+(i-4908)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4908) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg287 : ∀ k : Fin 1, 4957 ≤ seedRef (287+k.val) ∧ seedRef (287+k.val) < 5012 ∧ seedMask (287+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (287+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 287 ≤ i) (hi : i < 288) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5012 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4957) := by
  have h := origin5Pg287 ⟨i-287,by omega⟩
  rw [show 287+(i-287)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5012) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg288 : ∀ k : Fin 3, 5012 ≤ seedRef (288+k.val) ∧ seedRef (288+k.val) < 5075 ∧ seedMask (288+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (288+k.val)-5012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 288 ≤ i) (hi : i < 291) : 5012 ≤ seedRef (i) ∧ seedRef (i) < 5075 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5012) := by
  have h := origin6Pg288 ⟨i-288,by omega⟩
  rw [show 288+(i-288)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5012 ≤ i) (hi : i < 5075) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-5012) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5012+(i-5012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-5012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg291 : ∀ k : Fin 6, 5075 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 5112 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (291+k.val)-5075) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 297) : 5075 ≤ seedRef (i) ∧ seedRef (i) < 5112 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5075) := by
  have h := origin7Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5075 ≤ i) (hi : i < 5112) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-5075) := by
  simpa only [show 5075+(i-5075)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-5075) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5112, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs284 : i < 284
  · by_cases hs274 : i < 274
    · by_cases hs273 : i < 273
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
    · by_cases hs282 : i < 282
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
  · by_cases hs288 : i < 288
    · by_cases hs287 : i < 287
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
    · by_cases hs291 : i < 291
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
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8]
  by_cases h : i<5112
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5112 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5112) hj
    change Sat f (wantedMask (i-5112))
    rw [q]
    exact outGood f good _ hj
