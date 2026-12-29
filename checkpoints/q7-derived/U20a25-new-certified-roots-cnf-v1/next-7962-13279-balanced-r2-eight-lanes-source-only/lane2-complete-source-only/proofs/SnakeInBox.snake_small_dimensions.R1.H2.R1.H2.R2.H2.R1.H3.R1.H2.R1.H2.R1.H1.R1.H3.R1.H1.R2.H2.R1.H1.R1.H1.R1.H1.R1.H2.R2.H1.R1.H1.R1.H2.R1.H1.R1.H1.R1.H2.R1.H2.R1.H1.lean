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
def ws : List Nat := [0xcbb002800c004, 0x16807401a005, 0x1b21cd104a41f00610148080032005, 0x25006701800a4032005, 0x22c05601b007802e006, 0x8c00e006e0290100064028007, 0x9c02e007, 0x1b80a404e007, 0x334411804c024c0b003801b8080014008, 0x4400600200088038018008, 0x4600b00380100064028008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x9403a812606801b80c0052008, 0x930148064014009, 0x9302480a4014009, 0x112009, 0xdeb824c0d0030014808003200a, 0x34d800b, 0x49421001e00e804001e00e805002200c, 0x21504d00f007402000f007402800c, 0x8240d803c01800b404800c, 0x8300d803c01800b404800c, 0x8500d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0x16807402200d, 0x11a00d, 0x11e00f, 0x65d8120010, 0x28813c092011, 0x28813c09a011, 0x38814409e011, 0x8240e803c01c00c8048014, 0x8500e803c01c00c8048014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x6688130018, 0x3081640ae019, 0x3c81840b2019, 0x334410006082f81700b0050027c13409604a024010c01c, 0xcd106701780a004d025011801c, 0xcd104001d00c105f02e01600a9053028013e09a04b025012201c, 0x668813801c, 0x69b01fe0be05e02b81580a004e824010c01e, 0x13e01f, 0x60810407e021, 0x4a00d003801800a404c024, 0xb4052025, 0x19405a025, 0x14a025, 0x1f80dc066027, 0x5b80fc06e027, 0x14e027, 0x34800f106082c405c028, 0x34d80c105d02c4074028, 0x1a4006082c4122028, 0x69b0150028, 0xbc04a010007903380dc060029, 0x3881a40ca029, 0x3c81a40ca029, 0x3881a40ce029, 0x3c81a40ce029, 0x152029, 0xd3600e805c02c, 0x3881b409a02d, 0x3e81b409a02d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x15a02d, 0x68f815c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x60810407e031, 0x20505900e806c033, 0x20905900e806c033, 0x5b80fc06e033, 0xdb02f81700b7059029812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x7b82dc14e037, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0xd3668fc17403a, 0x3f810407e03b, 0x17603b, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x60820408203f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x37560fc04001cc0b8041, 0x2f007903b01c40ca041, 0xda76c842f007903b01d00e2041, 0x6082e4162041, 0x6082f4162041, 0x808304162041, 0x80830417a041, 0x6a68190048, 0x6b1819804c, 0x3881840a204d, 0x3e81b40ba04d, 0x3e81c40da04d, 0x6b1819c04e, 0x1a2051, 0x1b2204981680ac054, 0xe6055, 0xe6057, 0x2f008003c81d80d0058, 0x1b2059, 0xe605b, 0x2f808003e81e80d805c, 0x37560fc04001e80d805c, 0x1ba05d, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x998494060, 0x7083741a2061, 0x7083741b2061, 0x70837c1b2061, 0x70837c1ba061, 0x8083841ba061, 0x8083841be061, 0x6d4b6460ea03901a80cc064, 0x21403901a80cc064, 0xda76c840cc064, 0xda76c841c8064, 0x1b40d2065, 0x1e40ea065, 0x1f40ea065, 0x1ca065, 0xda76c841cc066, 0x3c81c40d2067, 0x6c841f00f007501e00e0067, 0x1ce067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36f9b4d07803a80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x1baad9083c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x6deb64206a, 0x34d806b, 0x1da06d, 0x1de06f, 0xdbe6c841e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0x369c073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0xdd56c841f0078, 0x3f40fc07d836817407a, 0x3f40fe07d836817407a, 0x3f40fe07e03ec1b407a, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x1fe07f, 0x31c0ce057024011e086, 0x21c07083041500a004c824c120086, 0x21d05f02b814009f04d0258120086, 0x34c0e605702a014e086, 0x126087, 0x3300b80500264126088, 0x3500e805802a414c088, 0x7201d00d80680324188088, 0x49421d05f02e814009f04e025811c08a, 0x4520ea05d02b815808a, 0x12608b, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6782bc13e08f, 0x2bc14e08f, 0x3300a90500264126091, 0x6082c4152091, 0x6082c415e091, 0x788304162091, 0x708344192091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x6d81fe0f905c02dc14c093, 0x6dc1e80e405d82e0150093, 0x23107502f415c093, 0x166093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x6781bc0be050027c134096, 0xdb03d817c0b805b82c814c096, 0x304172099, 0x708364192099, 0x8741f40be05e02ec16409a, 0x8841f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x5882a414e0a5, 0x22107202b01500a5, 0x22c07202b01500a5, 0x7482c41520a5, 0x3941520a5, 0x17a0a5, 0x39418a0a5, 0x5b82bc1520a7, 0x7382dc1520a7, 0x2c415e0a7, 0x3bc1ce0a7, 0x6082c415e0a9, 0x10007a03c41d80e506683241600a9, 0x7883041620a9, 0x3041720a9, 0x1b4ed9083c41d20a9, 0x1b4ed9083e41d20a9, 0x68f815c0ac, 0x1760ad, 0x1760af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x4ce0b6, 0x3041720b7, 0xff04001fe0fa07c837817c0b7, 0x7c83dc1ce0b7, 0x7f83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x3e41820b9, 0x30417a0bb, 0x7f83f41f60bb, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07b03b81bc0be, 0x7f82000ff07d03d81bc0be, 0x7d82020f707303841ac0c1, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7883841a20cd, 0x7883b41ca0cd, 0x7e83ec1ea0dd, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0xda76c841cc0e4, 0x1ce0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x3dc1d20e7, 0x6eab6460ea, 0x34d80eb, 0x3f41f20f5, 0x37ae111, 0x410117, 0x410119, 0x41a119, 0x420119, 0x37ae119, 0x408129, 0x410129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x418171, 0x422171, 0x37ae171, 0x410179, 0x41a179, 0x420179, 0x430179, 0x37ae179, 0x41217d, 0x42017d, 0x37ae17d, 0x44818f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43819d, 0x44219d, 0x44819d, 0x45a19d, 0x43a19f, 0x44019f, 0x44819f, 0x45019f, 0x45a19f, 0x46219f, 0x4401a7, 0x44a1a7, 0x4381a9, 0x4401a9, 0x44a1a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x4381e1, 0x4601e1, 0x4521f1, 0x43a1f7, 0x4381f9, 0x44a1f9, 0x4581f9, 0x43a1fb, 0x4421fb, 0x4481fb, 0x4601fb, 0x4581ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x3699b21, 0x369db23, 0x36f9b23, 0x36f9b51, 0x3755b7f, 0x37adbab, 0x8c010407001d00c8058028008, 0x69b016c036, 0x19fccd108742200ea06082f413e08f0450140082020, 0x21d075030417c0ba058828013e093, 0x12804980e006002d014809803200a, 0x1a6c0d402e01600a605201c40d2067, 0x2000ff07d03b81c20be050027c134096, 0x3841820bd04f824c0f603f, 0x1a6c0e004001820be05e0280122028, 0x1c20dd06082f81700b004f8274134061, 0x34d819d07083041780b004f824c0c203f, 0x69b036c0e705f02e0126036, 0x1a6c02080fc06e02c, 0x69b01fc09804981e40c203f01c00dc04001d, 0x1a6c07f03841820bc05c027c13009303080fc06e01d, 0x8003fc1f40ea070830417c0bc05c02b013e093, 0x1c107082f81700a004f8264126061, 0x10107082f81700a004f8264126061, 0x1a6c11283f817c0bc05c024c11e036, 0xfc04001f20f407283841920b8, 0x2000ff07d039c1c20be057828013e093, 0xd3603e81c20c104f824c0c203f, 0x69b01f60e106082f817a09f04982000fc06101e00c004001d, 0x34d80e106082e813e09303f018407e01d, 0x34d80e1060827c12607e03080fc06c01d, 0x11084001fa0e506e02f0170093, 0x6d40126073, 0x1a6c0e003ec1c20c105f02ec16209f04c824c10007e03080f007003701800b404001d, 0x1a6c0cc03841700a004982400c203c01d00e006002d010007803a019]
def ts : List Step := [⟨0x24c07003701800b405202000c8050014007,5,0x12402de04800038005⟩, ⟨0x69b03800e106082c413e09303f018407e01d,52,0x13e00840410032010a000c006816f002e049400a000100000620007002f02e6061c09b013f01ae038801181790048061806200560058038008d00970024057c0b0016103020600025805c00ba00b402f8059030405dc0c1806400cc018006e80c6⟩, ⟨0x34d80e106082c413e09303f018407e01d,21,0xe201ae05e409e817b029a062403200c401c006040c0004b00b80174016806001ba031802f8183⟩, ⟨0x69b01fc0e1060827c13009303f018407e01d,18,0x52010302f005e405680d000ac06040c0004b00b80174016806001ba031802f8183⟩, ⟨0x34d80e1060827c13009303f018407e01d,54,0x4f8082004202140190017000605bc0068014000400040000188001c00bc01c010301e6038c0a8014101ae0388087018b0046009006200d000ac00b0070011a012e00480af816002c206040c0004b00b80174016805f00b206080bb818300c00374063018a⟩, ⟨0x1a6c070830413e09303f018407e01d,17,0xe302f805ec06c818c0314060402f802d00ba0170025806001ba03180700180⟩, ⟨0x19f07082f01700a004e8264126061,9,0x7c018a034c09b013a027e04f806300c3⟩, ⟨0x70830417c09f04e8264126061,14,0x9b013b018a034c03e807e01ae063806c80c60186031007000de⟩, ⟨0x1a6c070837c18209f04981f80c203f,49,0x83007400f00478011018205cc04980b1013803e00c2815002dc02b004a0175027804e4068816901a602b403f008001c402cc06180c4019a0594068002d0096018006e80c601c0046804b801201bc00900c7802a031a017c0b00161⟩, ⟨0x69b01f80f0066024c10007a03901980c805c,16,0xd801d805580690138033804800930102020c06800950234025c04e80cd⟩, ⟨0x44a10007803a81b00b804981a40ce029,11,0x40808b008b022600f001e808c019a03400ac008d⟩, ⟨0x69b044a10007e03c01b00cc05c024c10007a03901a40b8029,10,0x4e00760134021401d019103240334068011a⟩, ⟨0x34d822508003f01e00d806602e012608003d01c80c205c01800a4040019,21,0x1290262012003a806a00d8023c034809c019e02a80b5001103260278066816501a0046804b8012⟩, ⟨0x1f80ea04982000e605c,9,0x11900de018403a007100e0018006e80c6⟩, ⟨0x3755a6c07c03c019809804981c80c203c01c00dc06002d0120080018008,19,0x47c00b00080080009804780690148027006780cd02ca034008d0097002400900b00161⟩, ⟨0xd3608942000fc07803601980c104c024c0f406102e00fc05200c,32,0x4c02380040043024201d8055816a032c00bc0bb816c020603f00ca00d0005a017002b004b012e065408d005d00c00374063000e002400900b00161⟩, ⟨0xdd587c02000fc078834016009304001e80b8030014808003200a,6,0x7d008d0130004403b016a⟩, ⟨0xd36038418209f04981f80c203f,74,0x208015015404780908008004c01a405200cf033000bc0bb816c020603f00ba00c1032e00380b9802b013c03dc07c0195014e029400d00df00f801ec03f807701a400a0069815002aa056c09d0141028004fc09f00d7032000900c780de0054063402f80b30198030c06200d0005a017402e00560096018001600e0023400480b001610150060006e80c6⟩, ⟨0x1a6c0fd83f817c0b8050027c126036,14,0x6480bd02fa013c05d014c028405700ae80c60188032808d016c⟩, ⟨0x4001fa0ea07303701780b805702a014e093,6,0x890184028602c805980cd⟩, ⟨0x1a6c08003f41b80d805f02f01760b8054029c14009301e00e807003601800b405201d,23,0x800260123024405bc0118024018a028c09c00c8029605d808a819b0068032808d001202c0058407c002f⟩, ⟨0x20905901d007803a01c00d8048014,2,0x10004d⟩, ⟨0x1a6c11203f41c20c105f02ec13e09303080f007403801b00c005a020,55,0x18002002502de05ac005011d024604780ce800e0046009005180c5019004e00c2014b0292013c0ce002f005402fc0b980d3015e01f403f00e101c6035c05d014f027604cc09f80b301860310065006001ba031801600e0002405800b080fc02d803e0082010d⟩, ⟨0x69b01c20c104f824c0c203f,41,0xd601d2045c0590113009e05d80a2014a033c041007c00a7014c066807e003f02d8011c0290058015c0664054018000be02cc06600c301880328066802d00b80158025806001ba0318070011a⟩, ⟨0x6d3b4d80fe07a03841820be05e02ec16e0ae054829c13e093,24,0x21a029c0b980a8029c02c406d815a01aa0350074811401da00f805980cc0186031006500d001ba031807000fc⟩, ⟨0x1a9ad3604a01e80e105f02f01700ae054028013e09301c00c005a026,32,0x16c03ac07380c202a4035405880da027004dc09a813400d002d0046800f00200090017000c02de00bc01c00c60166030c06200ca002405800b08044⟩, ⟨0x1a6c07a03941c20c105f02f016e0ae054829813e093,20,0x21405cc06c014e016205580a400d501a803a408a80c60166032c06180c40194038007e003e⟩, ⟨0x34800f4073830417c0bc05b82b81520a6052028013e093,16,0x1c8046001b80d8028c02c40a400d501a8031805980c30188032807e003e⟩, ⟨0x1baad3608802f00e7070830417c0bc05b829814009304881d80ca028,24,0xc4023c052010b01fc05cc06c014e02920310065016501a0018006e80c601f802700c2809402d2025c08d00cd⟩, ⟨0x37afbaad3603f81ce0e106082f81780bb05b82a414c09f04982440ec06501e00e0064024,36,0x44008c04300290148009008c00fe017c036009b0148029e05340b9810d014e02a006e015b034800dc06600c30188032806800dd018c03800b1816002c203f0097803e⟩, ⟨0x6ea83f01c00bc03f41d40e7070830417c0bc05b82a414a0a004981d80d4065,20,0x1fc04000520062011e03a007900e3021a0594068006001ba031807e009c030a02500b480cd⟩, ⟨0xd3603f81e80e106082f81780bb05b82b813e09303f01d807803801900c005a026,46,0x1400190034006002100a9034c055c0a68139003802c40d281a30060021008a01a203400684049809c025e049c0c280ac02c8025006880cf02d202b406300b30186031006680d001c0058c08d009702be05800b080fc⟩, ⟨0x1b4ed3603f01f00f4073038417c0bc05c02b81500a004f824c10007601c00c005a026,21,0x55007a0288052012d015405a809201270342059004f00ce011202800b300cd012c025c0680038⟩, ⟨0xdd56df74d8093,7,0x61404a009c02d2033408d0097⟩, ⟨0x34d80ff07e03d01c20be05e02e016e0ae053028013e09304001d807003701800b404c020,36,0x1680090008016f0016049c0b501a9012606a001c00e9022403fc06c00c7019a018006e811a012e00480b00161026c052809f803101aa04f806b80e2018c031006500c3⟩, ⟨0x34d80f4070830417c0bc05b82b813e09304001f80ec03c01d00e006e03201800b404c020,31,0x3bc059010801ca014c0d500e302bc05400a200d5028204fc09f00d7020a05e8071010e034e015c07b00c60166030c06200ca01c0046807e0044⟩, ⟨0x34d80ff07a03841820be05e02e015e09f04980f007403801800b404c020,44,0x2600640118124005405bc06f8024030802c000e00e6006c030007800e3014a054006a815b027a050409f00a801ae05e8071010e0166033006180c401940374063002c01c00468009015f02c0058402200f8⟩, ⟨0x6f5f4d80f4070830417c0bc05b82bc15009f049820007003701800b404c020,39,0x3600850115017a038c07300ba02a003540b70156029004f409c0135026802d0012001002de002c01780380196030c06200ca00c0037406300e0023400480b0016101f8011007c0127⟩, ⟨0x6eab6f817808083a81c20c104981d80d4065,10,0x3100a4011e0430085816501a0018006e80c6⟩, ⟨0x1baadbe66882f011007503901c20c105f02f016e0af054827c12607603500c005a020,32,0x12004000c80b5004e007008c00bb0036036005d0147029004f40a7814d01c606b80420114018c02cc06180c401940340070015f01f8024c07600f0⟩, ⟨0x1a6c07a03841820be05e02dc13e09304001f80ec03c01d00e006e03201800b404c020,32,0x214038c06c014e02ac052006a80d401d204540d780f001d806b4097811c015806a406880ad035806ac06580c301880328070011a012e05800b080fc⟩, ⟨0xdbe6c8758da6ccfe092843a11007a03941820be05e82bc1520a004f8258114020,24,0x1e2044004d006800d2007c00e801e003801b40b680bb017802dc08d015f02c0058406f010400ce01940300164⟩, ⟨0x3755b7cd90eb1b4d99fc12505e02200f407903941820be05e82dc15e0a9050027c12c08a03e81d80e4020,19,0x18c04780a2012403d007a80e4028a06c40760165012c03f0075006500c0024c08d0097⟩, ⟨0x6f5f755a6ccfe03d01ca0e106082f817a0b7057827c12608003e81d807003701800b404c020,42,0xac813802fc02d003400a40048003c008003902de002c01780380364020c04400b90188033406800e0002405800b080fc00ce018006e80c602c8033c04981a9030a02500b4809702340470093812f⟩, ⟨0x69b33f80fe07a03841820be05e82dc15e09f04982000fc07a03b00f007003701800b404c020,16,0xb6021c0210084036604c804980a9015806a406880ad01a0046804b8106⟩, ⟨0x1bd7dd569b03c010007c03c01cc0e106f028012608003b01b80c0030,17,0x7900dc01cc0248072011402240478093014806a40b280d00234025c095012f⟩, ⟨0xdbe6c874d81a80b803c01cc0b8058029814808003e81b806002d,9,0x4a02e0010c044808f0126059408d0097⟩, ⟨0xdbeed3b643a6c0d405e02500f807903981700b0053029010007d03b00e006e030,9,0xe4011a00e002a80390142026c04480a0⟩, ⟨0x36fbb4f0be03e01e40f007502000fa07a03901a807802d,6,0x2d80430142024004d809d⟩, ⟨0x37afa6c0f006a02000fc07c03c01cc0e106f02e01600a6052028012608003d01d80dc06001e00e006002d,22,0x21809100b6061404f81b8036e06d805581b5026404bc0950127019a034008d009700a001e806e80c6⟩, ⟨0x69b01e80e1060827c12603f,70,0x96012800c606d8050808f012602a805201a901a205a80dc80f90132014c0bf817101fa0424052815302bc051c0ad813d028204fc09f00d701c406d0022816200ae05c803280670208041807501b000be0330062016501a000b402e805c00ac012c070011a012e01780290051008c05dc03000fc0066013807d805000f4067c06e80c6⟩, ⟨0xda707e836c0ff07d83d417c0b805b82c415e093,14,0x8a00ff022e036005280ee01f0033006200ca01a002a006e80c6⟩, ⟨0xda76c8410007d03d01e40ec074038810407802d,5,0x1300256016c0318043⟩, ⟨0x6eab6f9b4ed90e9004420f507903a81cc0c105882000fa07a03b010407803801800b805a026,14,0x97012600aa00b801e802f006a02680de00a4022c022408900a3⟩, ⟨0x37ada6c07a83841820be05b827c12608003f01d807803801800b805a026,43,0x3bc08400d801fe06f40550105017006ec071815e02a005280ad8141028004fc09f00a801ae05e8071010e012602b00d480d102d402e406200ca019a034003000dd018c03800b1811a012e03f00220107⟩, ⟨0x3755b7cda76c8758da400be05e02500f5070830417c0b805002000fa07a03b018007803801b80c005c02d,24,0x2a205500718078006a01cc01c805401480458085810f0106021004d00690084010c035807700b601680518107⟩, ⟨0xd20668843812807883841820b1050024c07003001700b404c00a,7,0x90058016f018200d407900b3⟩, ⟨0xdd56df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a,41,0xef0228042008b0101018e0290031808f0380038c0af0150029404f40a0813f01ae038808700a9037e03100b2806001c0014007e00fb00f4037406300a3020e024c0670167013c06140b400d0⟩, ⟨0x6df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a,24,0x1c607000a8009a027a050402180d700b6038808700ab015a070406200d001c003f007d807a01ba03180518107⟩, ⟨0x33441c10bc03e01c20dc05f02f01700a004f824c10007e03b01d0070015,21,0x73018a015001200a4004602b401500e201a6035c09d0136027a05380a7814d018c030c06200d0⟩, ⟨0x36f9b21d2005e01820b104001e40ec074032810407002e,5,0x350076026802a8062⟩, ⟨0x1b7cd3603ec1ea0e106082f813e09304001f80ec06001e00e807003201800b805a026,46,0xdd814a02b6011409f813e00ae035c08280e2015a02900e200e3038600880180084022e046c088810d038402a006200d000c003800b1801202c0058407e00a3020e049c0978132037c03ec03d00dd018c024c08d0097⟩, ⟨0x34d8128070830417c0b1057827c12603a01c00c005a026,14,0x12016f016005b801b00c001e002cc070011a002405800b080f8⟩]
def os : List (Nat × Nat) := [(392,0x24c07003701800b405202000c8050014007), (393,0x69b03800e106082c413e09303f018407e01d), (394,0x34d80e106082c413e09303f018407e01d), (395,0x69b01fc0e1060827c13009303f018407e01d), (396,0x34d80e1060827c13009303f018407e01d), (397,0x1a6c070830413e09303f018407e01d), (398,0x19f07082f01700a004e8264126061), (399,0x70830417c09f04e8264126061), (400,0x1a6c070837c18209f04981f80c203f), (401,0x69b01f80f0066024c10007a03901980c805c), (402,0x44a10007803a81b00b804981a40ce029), (403,0x69b044a10007e03c01b00cc05c024c10007a03901a40b8029), (404,0x34d822508003f01e00d806602e012608003d01c80c205c01800a4040019), (405,0x1f80ea04982000e605c), (406,0x3755a6c07c03c019809804981c80c203c01c00dc06002d0120080018008), (407,0xd3608942000fc07803601980c104c024c0f406102e00fc05200c), (408,0xdd587c02000fc078834016009304001e80b8030014808003200a), (409,0xd36038418209f04981f80c203f), (410,0x1a6c0fd83f817c0b8050027c126036), (411,0x4001fa0ea07303701780b805702a014e093), (412,0x1a6c08003f41b80d805f02f01760b8054029c14009301e00e807003601800b405201d), (413,0x20905901d007803a01c00d8048014), (414,0x1a6c11203f41c20c105f02ec13e09303080f007403801b00c005a020), (415,0x69b01c20c104f824c0c203f), (416,0x6d3b4d80fe07a03841820be05e02ec16e0ae054829c13e093), (417,0x1a9ad3604a01e80e105f02f01700ae054028013e09301c00c005a026), (418,0x1a6c07a03941c20c105f02f016e0ae054829813e093), (419,0x34800f4073830417c0bc05b82b81520a6052028013e093), (420,0x1baad3608802f00e7070830417c0bc05b829814009304881d80ca028), (421,0x37afbaad3603f81ce0e106082f81780bb05b82a414c09f04982440ec06501e00e0064024), (422,0x6ea83f01c00bc03f41d40e7070830417c0bc05b82a414a0a004981d80d4065), (423,0xd3603f81e80e106082f81780bb05b82b813e09303f01d807803801900c005a026), (424,0x1b4ed3603f01f00f4073038417c0bc05c02b81500a004f824c10007601c00c005a026), (425,0xdd56df74d8093), (426,0x34d80ff07e03d01c20be05e02e016e0ae053028013e09304001d807003701800b404c020), (427,0x34d80f4070830417c0bc05b82b813e09304001f80ec03c01d00e006e03201800b404c020), (428,0x34d80ff07a03841820be05e02e015e09f04980f007403801800b404c020), (429,0x6f5f4d80f4070830417c0bc05b82bc15009f049820007003701800b404c020), (430,0x6eab6f817808083a81c20c104981d80d4065), (431,0x1baadbe66882f011007503901c20c105f02f016e0af054827c12607603500c005a020), (432,0x1a6c07a03841820be05e02dc13e09304001f80ec03c01d00e006e03201800b404c020), (433,0xdbe6c8758da6ccfe092843a11007a03941820be05e82bc1520a004f8258114020), (434,0x3755b7cd90eb1b4d99fc12505e02200f407903941820be05e82dc15e0a9050027c12c08a03e81d80e4020), (435,0x6f5f755a6ccfe03d01ca0e106082f817a0b7057827c12608003e81d807003701800b404c020), (436,0x69b33f80fe07a03841820be05e82dc15e09f04982000fc07a03b00f007003701800b404c020), (437,0x1bd7dd569b03c010007c03c01cc0e106f028012608003b01b80c0030), (438,0xdbe6c874d81a80b803c01cc0b8058029814808003e81b806002d), (439,0xdbeed3b643a6c0d405e02500f807903981700b0053029010007d03b00e006e030), (440,0x36fbb4f0be03e01e40f007502000fa07a03901a807802d), (441,0x37afa6c0f006a02000fc07c03c01cc0e106f02e01600a6052028012608003d01d80dc06001e00e006002d), (442,0x69b01e80e1060827c12603f), (443,0xda707e836c0ff07d83d417c0b805b82c415e093), (444,0xda76c8410007d03d01e40ec074038810407802d), (445,0x6eab6f9b4ed90e9004420f507903a81cc0c105882000fa07a03b010407803801800b805a026), (446,0x37ada6c07a83841820be05b827c12608003f01d807803801800b805a026), (447,0x3755b7cda76c8758da400be05e02500f5070830417c0b805002000fa07a03b018007803801b80c005c02d), (448,0xd20668843812807883841820b1050024c07003001700b404c00a), (449,0xdd56df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a), (450,0x6df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a), (451,0x33441c10bc03e01c20dc05f02f01700a004f824c10007e03b01d0070015), (452,0x36f9b21d2005e01820b104001e40ec074032810407002e), (453,0x1b7cd3603ec1ea0e106082f813e09304001f80ec06001e00e807003201800b805a026), (454,0x34d8128070830417c0b1057827c12603a01c00c005a026)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 392 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2e29700b765ba2db16d4b405982c695d0ade5582a79528a5a52328f94349ec4b624611a08ca4622300fe87e43c01a98d0868033d1850c186042c8150098848a23111788b445821f10c08543e61f10e3071436a1a80d306502e81730b285782a812406b03200ea006 else (if page<2 then 0x4ad25652ae9564a9a51526c935488a4112068f8472234518e8ab442a20909682d414a0850327c93be1de0eec7753b29d8ceba74f3941c98e3e7093839c18dfe6ef3751b48da06cc3591a40d1a68833a9968ca665231d18b4c546283079830c105f62f997c0bda5ec else 0x61130217d2be65ed2f25704b785b3ace9660b1c56829ad4bca5c52d2929492a48522a911470a3451628a5450a2050ca859426a0e50027f93f69fa4fb27a53ca9e14ed27253909c74e326fd37c9bd4de26dd3689a44d0266d3229884c3a6192f89764b7a5912be95b)) else (if page<5 then (if page<4 then 0x722b911c7ce3871ab849c0edfc6ef3745b98dcb6d836a5b4cda16ca362db12d846b9b5c5ad0d676b23585abcd5469c34cda5ad1f689b4259c2cd566a332d98ec95648b1a98d2c68633b1998c8c63630b1818bec5d62e31618aec54629b13d896c49623b0c1854c27 else 0x873c39a1cb0e3870c3821bf0d786b43561a90d386242a214b0a384dc26a13109784b423a11708a80c405e02d015809c049fe2fee7f6bfb1fccfe47e43eb9f48f947c7be39f0cf837be3dedecef0777f3a41d1ee8e746ba31cf2e7673839b5cc4e5b729b935c8ee46) else (if page<6 then 0x9544a8653d29c94c4a5e52d294948ca4251728a943c9ca4b125792448f247720d90447063811bc8dc46de36b1a98d1c68233d1988cb462e30117d8be45ee2f31778bac5be2d91568a8c492229113888c44221f108883c41620910387cc3e21ef0f387943aa1d30e8 else 0x9644b1e5812be95ecae65632b0))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 43, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4546 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 363) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg363 : ∀ k : Fin 7, 4599 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 4698 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (363+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 370) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg370 : ∀ k : Fin 1, 4698 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 4742 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (370+k.val)-4698) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 371) : 4698 ≤ seedRef (i) ∧ seedRef (i) < 4742 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4698) := by
  have h := origin3Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4698 ≤ i) (hi : i < 4742) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4698) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4698+(i-4698)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4698) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg371 : ∀ k : Fin 21, 4742 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 4809 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (371+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 392) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4809, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs370 : i < 370
  · by_cases hs363 : i < 363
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
  · by_cases hs371 : i < 371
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
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5]
  by_cases h : i<4809
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4809 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4809) hj
    change Sat f (wantedMask (i-4809))
    rw [q]
    exact outGood f good _ hj
