import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x94019c08203801800a4048008, 0x930148064014009, 0x112009, 0x69bb3a200b, 0x34d800b, 0xdd5e6881820bd030808002800c, 0x1b405a00d, 0x65d8120010, 0x308104042011, 0x2080c4052011, 0x388104062011, 0x1a400540104062011, 0x4700b80410100074034014, 0x72015, 0x6688130018, 0x34d822508003f01e00d806602e012608003d01c80c205c01800a4040019, 0x308104042019, 0x104072019, 0x1a6c0a0024010004101f00f0074019, 0x3c81840b2019, 0x6f5c0f403e01e00ec06401a, 0x2d80ec03a01b, 0x1ec0b601b, 0xcd106701780a004d025011801c, 0x668813801c, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x69b01fe0be05e02b81580a004e824010c01e, 0xce806642000e507002f81780b7054028012601e, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x10e84401820be05e82bc13e09304780e806c020, 0xcd103e01d409c04c024c0f606102e0164078020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700b0020, 0x608104062021, 0x334809c0480184082021, 0x30817c0a2021, 0x7081840b2021, 0x4a00d003801800a404c024, 0x14a025, 0x1dc0ce027, 0x1a6c0e004001820be05e0280122028, 0xd376744150028, 0x69b0150028, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x3c81a40ce029, 0x152029, 0x1a6c06082f415c02c, 0x5e02d, 0x38810406202d, 0x7602d, 0x68f815c02e, 0x1babcd1030417a06102080f8070030, 0x5c010007103701b00a0030, 0x608104072031, 0x34dd9d10388104074031, 0x1a6c0388104074031, 0x608204082031, 0x162031, 0xea033, 0x1a6c0fd83f817c0b8050027c126036, 0x10e839817c0b7054027c126036, 0x34d810007d03841820be05e027c126036, 0x10e839817c0b705702a0126036, 0x8742020e605f02dc126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x7c83a01ca0d805e02e016e0b205802a4128037, 0x7b82dc14e037, 0x7b82fc16e037, 0x99816e037, 0x6eaf6460fc07502000f20720320160082038, 0x5e00fa0790340160082038, 0x3753b4ed9085041f807903b01c4082038, 0x5e010007903a019c0b0038, 0x6eaf6479a210e03941b00b8052028012608003c81c80c2038, 0x5e010007903b01d00d0038, 0x1e4082039, 0x608204082039, 0xea039, 0xd3668fc17403a, 0x3e81ec0b603b, 0x3f81f40f603b, 0x1a4006082c415203b, 0xd2002b815803b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x1f408203d, 0x17a03d, 0x494040, 0x37560fc04001cc0b8041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37560fc04001e40d6041, 0x6082c4142041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0xd4e69b4190048, 0x6a68190048, 0x3c81840b2049, 0x5e010007903b019c0c2049, 0xd646a6c19804c, 0x3e81c40da04d, 0xd646a6c19c04e, 0x3f81840be04f, 0x1a2051, 0x1b2204981680ac054, 0x3c81840b2055, 0x3c81840b2057, 0x2f008003c81d80d0058, 0x1b2059, 0xdeb83a412605a, 0x1ba05d, 0x1be05f, 0x70830417c09f04e8264126061, 0x70837c1a2061, 0x7083741b2061, 0x70837c1b2061, 0x8083841b2061, 0x70837c1ba061, 0x8083841be061, 0x99c1c2061, 0xda76c840cc064, 0x1ca065, 0x3f81c40de067, 0xe6067, 0x3f81e40ee067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x34d806b, 0xdbe6c841e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0x19d107c03a8126078, 0xdd56c841f0078, 0x3f40fe07e03ec1b407a, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x3100c80540260112086, 0x34c0e605702a014e086, 0x38c0e606b033818e086, 0x126087, 0x6401a00b0050024411c088, 0x3300b80500264126088, 0x13303f417809d04d026412c088, 0x548264122089, 0x5882a414e089, 0x49421d05f02e814009f04e025811c08a, 0x8901d40c105d02c415208a, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x43a0ea06082f415c08a, 0x8b01e20ea06082e816208a, 0x12608b, 0x18c06602b012008d, 0x6682b413a08d, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6f833c13e08f, 0x2bc14e08f, 0x19807c03801700a80500264126090, 0x788304162091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x4001fe0fd078839417c0b8052028013e093, 0x8003fc1f40ea070830417c0bc05c02b013e093, 0x33c0ff07082f813e093, 0x10007a02f81780b80580290140093, 0x166093, 0x4420e907282f0170093, 0x1fa07e03ec174093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x2000ff07d03b81c20be050027c134096, 0xdb03d817c0b805b82c814c096, 0x8741f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x39415a0a5, 0x17a0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x3bc15e0a7, 0x6082c415a0a9, 0x6082c415e0a9, 0x7883041620a9, 0x7483941920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x30417a0ad, 0x1a6ece8830417a0ae, 0x6082fc16e0af, 0x1760af, 0x7883bc19e0af, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x3f41820bd, 0x7f82000ff07d03b81bc0be, 0x4940c0, 0x7d82020f707303841ac0c1, 0x8083f41c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7201d00d8068032418c0c4, 0x3d41ca0c5, 0x7781fc0e006f83681ac0ce, 0x7f83841be0cf, 0x3ec0fe07c03dc1cc0d6, 0x8083e41ee0d9, 0x9984940e0, 0x1ce0e5, 0x3d41d20e5, 0x1d60e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6eab6460ea, 0x37ae11d, 0x37ae129, 0x410141, 0x418141, 0x37ae141, 0x37ae161, 0x37ae171, 0x41a179, 0x37ae179, 0x41217d, 0x37ae17d, 0x37ae17f, 0x44a189, 0x44218d, 0x45a191, 0x438199, 0x44219d, 0x44819d, 0x43a19f, 0x44019f, 0x44819f, 0x45a19f, 0x44a1a7, 0x4381a9, 0x4401a9, 0x44a1a9, 0x43a1b7, 0x44a1b7, 0x4381c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x43a1c7, 0x44a1c9, 0x43a1df, 0x4481f1, 0x4521f1, 0x43a1f7, 0x44a1f7, 0x4401f9, 0x43a1fb, 0x4421fb, 0x43a1ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0xe805f02dc1600a90530290126036, 0x7282dc12603f, 0x8741f00e605b8298126036, 0x4420fd07282e0148093, 0x1ba908883f00c204101f00e0060020, 0x2000ce04101f00f00700300148090040008, 0x4001f20e506c02dc152093, 0x34d80e805e82dc1600a9052024c06c02c, 0x6eaf34414007283841700a4050024c10006101f00e0060020, 0x1b2307c03c81d4078, 0x33210007c03941780b70540280126036, 0xd9184001f00e505b828012606101b00a4040018, 0x364610007282f016e0a4050024c100079039019c0b0020, 0xd9184001f00e807283841780b705482801260720338184040018, 0x36460e505e82e015c0a004981e40e4061, 0x44010007c03981780b70540280126036, 0x2000f907b03d01d40e805e82dc152093, 0x1b7d07c03a8126078, 0x8941f00e005c0280132093, 0x44810007e83941c00bc05b82c0140093, 0xe505b824c0c201f, 0x3757ac7072824c0d4066, 0x6eaf4d80e505b82a012608003080d8060020, 0x5000fa06102080f8060019, 0x1babcd103941c20b80520280130093040018407c030, 0x1f20e505b824c0c2036, 0x19a20cc03a817c0bc05c02c414009f04e824c0c2021, 0x1bd7d3666883300b7054028012608001f00dc060020, 0x668825010007a02f81780b8058028012606701c00c005200a, 0x10e83a817c0bd050027c126091, 0x1bd7d926b1c12607f03e819c0c205c01f00ec06e031, 0x19d010e83f81c00be05b828012601e, 0x1f20e505b82a0126061, 0x2000f405f02f01700a9052028013e093, 0x33a010007c83d01d40e807002dc1520a4050024c06e01e]
def ts : List Step := [⟨0x10007c839417c0bc05b8280126061,46,0x55804e01fe02a0033810001c4025009f80b701e2037006e80cc01780314066806501f8041407180c802a203540480165013405280a600d20246053c06b014b0292051c0b900f401d205c0046005202d204540b20114⟩, ⟨0x10007c839417c0b7050024c0c2030,42,0xb6812f005203a00118050004002a80b0003c00de0390081817301f804140a281460294053006901510098019407180c80238053c06b014b0292051c0b900f401d205c0046005202d204540b20114⟩, ⟨0x8003e41ca0b7050024c0c2030,18,0x9f810001b801440388174018a033403280fc020a038c064011502d203a407a0170⟩, ⟨0x3e41ca0b7050024c0c2030,75,0x2f803c0017003002e003c802001c200f406f00a800540210027008f009a006804a00230246047808e0090015402ac0a7816501ac03540a5814901da02680a380e0025205bc099012a0220037406d804f02100424085007000e401cc05601750178031406300cd01f804140a3014a0298034808a015102c80454026006501c60320046005202d203a407a0170⟩, ⟨0xef06781fc0e005f028013e093,8,0x21a030406f00bf0190034406800c6⟩, ⟨0x8003e41ca0be05b8280126061,69,0xfa01f2025403d003f00f801ec0b70026004e007000c002002ee04ec09d012a026204bc07400ab00a003fc05500f602c00390081817301f805180a88042008200a00bb010500ca038c064008102ac05380a680d5023a053c04f009002ca02680a5014c01a403580a58149028e05c807a00e902e002300290169022a059008a00d3⟩, ⟨0x4001f20e505b8280126061,18,0x9f810001b801440388178018a033403280fc020a038c064011502d203a407a0170⟩, ⟨0x1f20e505b8280126061,45,0x5e009c00fc04a0123012002a8055814f02ca035806a814b029202680a3816f01b60420084810a00e401cc0bc804102ec0314066806501f8041407180c802940530069011402a2059008a808c00a405a40748170⟩, ⟨0xf907282dc126061,22,0x28010001d004fc09800dc00da01b0037017a01e803a40b80169022a0314066806501f8041407180c8⟩, ⟨0x10007c03a81c20be05e02e01620ac04f824c102061,20,0x17604b408100ca0196027005500ab02c20298034806a00ce01a005e00d700ca041407180c8⟩, ⟨0x1babd63e6883380f8075038417c0bc050027c126080032018407c030,21,0x5300260394007009f01b402140a68018003401640ac80d5018a034c032810501c6032008e014f⟩, ⟨0xcd106601d40be05e02e01620a004f824c0c2021,6,0xc016a0032019407180c8⟩, ⟨0xdd5e6883380e505f02f016e0a8050027c12608003080d8060020,12,0x292052c0b3017d022802380a8817b0222012c07180c8⟩, ⟨0x34d99d00ce06302000e105f02f016e0b1056028012608003d01c80c2030014808003c01c,23,0x3c09600c4003e02f404380e50114020c00700d901b4021400b8018018a031807e010501c603200a20021⟩, ⟨0x19d0080039417c0bc05b82a014a0a0049818406c030,53,0xe0164000400101550036060004680a8012e01180188004013202740a480590140052c053011701ac05fc0bf017c01ce04d002281430042051005800d301ae019407e0105022802380a881640222012c07180c802b40494094015f02f6044801680ea⟩, ⟨0x80039417c0bc05b82a014a0a0049818406c030,35,0xac040015b005c000401600000240046401a814f02ca035806a814b00d000d00a480a5006002680018147030201940a5014c01a404500bd81110096038c064002d⟩, ⟨0x4001ca0be05e02dc1500a5050024c0c2036,37,0x940142035404b014b00660524018009a028e03ec01080ee0278011c0228152026c04d00738042030403b0032814a0298034808a0164019c057c0bd811201f8041407180c8⟩, ⟨0x3f40fc07d839817c0b7054027c126036,20,0x15c012409701330258032c07c00a7019e02a005800d1018c033407e01050222012c07180c8⟩, ⟨0xce804001ca0be05e02dc1500a0049818406c030,33,0x6802fe056406b00d502960524023018402fc039c09a004500420510069806502280590088804b02b404a00a081530306057c0bd811201f8041407180c8⟩, ⟨0x4001ca0be05e02dc1500a0049818406c030,35,0xac01180540240047001a80aa029e059406b014b0068052405280300134051c0c2806502940530069011402a2044402581530306057c0bd811201f8041407180c8⟩, ⟨0x2000e505f02f016e0a8050024c0c2036,65,0xad021602c406380af000e0218044010e0012041006781430060043c07c0020004203b8061004a024c04e40920047008a05480a1013d027004c809b81350268039c02101860218054c06e01830160034006280c6019a01940a3014a0298034808a01640222012c0ad0141019c057c0bd811201f8041407180c8⟩, ⟨0x10007282f016e0a8050024c0c2036,42,0x2c0091024000d4055814f02ca0358051814b01b801a001a014901d40294018009a028e02e401080fd01fc03dc073018702be02f006280cd00ca03f008280e3019004480a5014c01a404500b2017b⟩, ⟨0x34d99a20cc03e01d40bd05c02a0140093032018407c030,31,0x3806380130102015008f80a9006a046c08e008d0044025c03400d4014c036001e00340062026c06b80640206006400c00e4020a019407180c8⟩, ⟨0x19a20cc03e01d40bd05c02a0140093032018407c030,13,0x590078056406b00d5029605240c480d300ca041407180c8⟩, ⟨0xd3665d82000fc07c039817c0ba05b82b01500a004f824c06c031,29,0xdf021e03b80250049019e04f80998141025804ac05f80c0000e018000580320062052006800c6019a019407e01050222012c07180c8⟩, ⟨0x19d0080039416e0a8050024c0c2036,37,0x8100ae014c04f8159029a035806a814b0292062c020803e0314049c02281430042051006980fc02280238089015102c805ec075810301ea0404038818800ca041407180c8⟩, ⟨0x80039416e0a8050024c0c2036,31,0x56c009802b00a602400b280d601aa052c034003402920294018009a028e0630081818800ca0414047014a0298034808a017b0222012c07180c8⟩, ⟨0xdd5e6881f80e507082f81700a4050027c12607a03a018407c030,14,0xc0085003805a0031006900c60488055014f00ca041407180c8⟩, ⟨0x8741f80fb07082f813e093,8,0x14e032c0a0012a01a202a007180c8⟩, ⟨0x34d80fe07e03ec17c0b8050027c126036,6,0x53804401a202a007180c8⟩, ⟨0x69b33a010007282f81780b7050024c0c2036,60,0xaa027004b80120022035005300d8001c0638059017c0084029005a804a0092006c099801802580074065819000be03bc07800f1005e039c09a0127031e02a0023009b029002c006300cd01ae019408a015102f6044402580360288028c08b017100420590074818d01f8041407180c8⟩, ⟨0x33a010007282f81780b7050024c0c2036,34,0xae801300560594029806b00d0016404f8159029a035806a814b0292064408b011302e20084069806501f8041408a008e02c805ec088804b01c60320074818d⟩, ⟨0x6eaf6479a213303941780b80548280126079039018407c030,23,0x2cc05a0053000e00ac004001802b000680b400c60228023808880e900b201a003280e3019004700a78143⟩, ⟨0x3646100072838417c0bc05b82a414009303c819c0c2031,16,0x2ba004c089815c019800a002100fc020a05ec074806800ca038c0640090⟩, ⟨0x10007282f81780b7050024c0c2036,42,0x11802b0154015808b00a302e200800c9819402400470048014f02ca035806a814b00d001640a480a50134051c0c9006501f804140a3014a0298034808a015102c805ec088804b01c60320074818d⟩, ⟨0x8003941780b7050024c0c2036,44,0x2ba004c079015c00e800a003b81930122048004800ab029e059406b00d5029601a00a480a50134051c010002101fc03980ca806501f804140a3014a0298034808a015102c805ec088804b01c60320074818d⟩, ⟨0x6eaf4d99d0080039416e0a0049818406c030,38,0x410157002c0018030818e0018001400e005a00b600340910118015400f00a780fc02a2044402580e9031a0190081807100de00840b20019003005100720196020a019407180c8⟩, ⟨0x34d99d0080039416e0a0049818406c030,58,0x1200b601740174093807d018e009403f807e0102018802b001c0144047c09080a90236046808e008d0034055004b806800b20350053011701b0065c05e00c601a603f008a008e02a205ec0320103020201c40108164003200600a200e4032c041403280e30190026004d80d7⟩, ⟨0x6eaf6479a2080039416e0a0049818406c031,28,0x2a4015c076808102bc014c0ac80d301f80450047011202f603a40c6803e00cc0070055001801c801040328103032c041407180c8⟩, ⟨0xd3603a017a0b70548290126036,14,0x1d805c01da00e001d015002ae0404038806f020a019407180c8⟩, ⟨0x1bd704001f40b805b01f00f007601d,6,0x21801400c4005402e8122⟩, ⟨0xdd5e9b334410007282dc140093030812406c031,33,0x7600a8024c020019b0104028000e0120033202a80a780d7022805440bd806402060060072009b007c0104082806501c6032004900f303340658074818d⟩, ⟨0x1a9ace804001ca0b7050024c0c2036,35,0x4cc0960049017e03b40600037000e00e4005009c01a8067003a80f201e606680cc0149018c033406b80fc01d20634038819600ca041407180c8004205900a18144⟩, ⟨0xce804001ca0b7050024c0c2036,25,0x23023801640cc80aa029e056406b00d50296067400c80180288034c032811402a205ec08180e4032c041407180c8⟩, ⟨0x4001ca0b7050024c0c2036,35,0x1d80298074012003c80b280d601aa05400a580ed00d001640a480f6014a02680a3819e00de01c4081819601d20634032810501c60320047014a0298034808a017b⟩, ⟨0x44a10107302dc126036,15,0x418025013e0266034006300cd01f804440258073020a019407180c8⟩, ⟨0x1ca0b7050024c0c2036,44,0x120014c0b280d601aa052c009805902920038052809a028e008000f80de025806800638127020e0224045804800e602b00cf81110096031803280fc020a038c064008e022405180a5014c01a404500b2017b⟩, ⟨0xdd5e9b334419808003f41f00e507002f81780b8054028013e0930408184070030,29,0xe0002030c00000c4005a05b0064808d0138025c055816100d4019c03400d700ca041407180c80228023808c814f013600100188116⟩, ⟨0x1babd3667402000fd07282f016e0a8050024c0c2030,25,0x16202c600380bf001002d6068807e011402a205ec0260065028800780460052034203980108164020a038c064014f⟩, ⟨0xdd5e9b33a010007282f016e0a8050024c0c2030,28,0x26a039c0b1017e001c008c0b380aa034603f008a015102f601300328144003c023002901a101cc00840b2010501c6032008e014f⟩]
def os : List (Nat × Nat) := [(371,0x10007c839417c0bc05b8280126061), (372,0x10007c839417c0b7050024c0c2030), (373,0x8003e41ca0b7050024c0c2030), (374,0x3e41ca0b7050024c0c2030), (375,0xef06781fc0e005f028013e093), (376,0x8003e41ca0be05b8280126061), (377,0x4001f20e505b8280126061), (378,0x1f20e505b8280126061), (379,0xf907282dc126061), (380,0x10007c03a81c20be05e02e01620ac04f824c102061), (381,0x1babd63e6883380f8075038417c0bc050027c126080032018407c030), (382,0xcd106601d40be05e02e01620a004f824c0c2021), (383,0xdd5e6883380e505f02f016e0a8050027c12608003080d8060020), (384,0x34d99d00ce06302000e105f02f016e0b1056028012608003d01c80c2030014808003c01c), (385,0x19d0080039417c0bc05b82a014a0a0049818406c030), (386,0x80039417c0bc05b82a014a0a0049818406c030), (387,0x4001ca0be05e02dc1500a5050024c0c2036), (388,0x3f40fc07d839817c0b7054027c126036), (389,0xce804001ca0be05e02dc1500a0049818406c030), (390,0x4001ca0be05e02dc1500a0049818406c030), (391,0x2000e505f02f016e0a8050024c0c2036), (392,0x10007282f016e0a8050024c0c2036), (393,0x34d99a20cc03e01d40bd05c02a0140093032018407c030), (394,0x19a20cc03e01d40bd05c02a0140093032018407c030), (395,0xd3665d82000fc07c039817c0ba05b82b01500a004f824c06c031), (396,0x19d0080039416e0a8050024c0c2036), (397,0x80039416e0a8050024c0c2036), (398,0xdd5e6881f80e507082f81700a4050027c12607a03a018407c030), (399,0x8741f80fb07082f813e093), (400,0x34d80fe07e03ec17c0b8050027c126036), (401,0x69b33a010007282f81780b7050024c0c2036), (402,0x33a010007282f81780b7050024c0c2036), (403,0x6eaf6479a213303941780b80548280126079039018407c030), (404,0x3646100072838417c0bc05b82a414009303c819c0c2031), (405,0x10007282f81780b7050024c0c2036), (406,0x8003941780b7050024c0c2036), (407,0x6eaf4d99d0080039416e0a0049818406c030), (408,0x34d99d0080039416e0a0049818406c030), (409,0x6eaf6479a2080039416e0a0049818406c031), (410,0xd3603a017a0b70548290126036), (411,0x1bd704001f40b805b01f00f007601d), (412,0xdd5e9b334410007282dc140093030812406c031), (413,0x1a9ace804001ca0b7050024c0c2036), (414,0xce804001ca0b7050024c0c2036), (415,0x4001ca0b7050024c0c2036), (416,0x44a10107302dc126036), (417,0x1ca0b7050024c0c2036), (418,0xdd5e9b334419808003f41f00e507002f81780b8054028013e0930408184070030), (419,0x1babd3667402000fd07282f016e0a8050024c0c2030), (420,0xdd5e9b33a010007282f016e0a8050024c0c2030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 371 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x32b1950c9a6403151810bfe5f92fb9770bae5ca2e11700b645b02d315b8a8c52628f1460a2450827f13e89e44e726f136895a4ab25492a093c48f24212048fe47523791288604152028fb47d23dd1ec8f2c6cc3381818c085e42e8169098c46221e10e87e83961af else (if page<2 then 0x485a3c11a68d0452a25d0f4863418a0b102a8133e41f1cf8c7c33e09efcf7a7bb3d81eb0f567aa3d49ea0f347493a11cf4e787313981ca4e4a71e3871c20e0e7043809be0dde6ec3759b98dca6e036c1ae8d726b63599a98d4469e34d9a68d3269834319b4cc2657 else 0x616306d814be35efaf757aebd65e9af19772ba85beaddd6e4b29564ab11552aa55512a7953aa8d542a9e94eea7553929bd4b8a5b52d29494a2a3f517a8b5442a1e50da84d424a0e50628253f09f74f9a7713849b04d726b13569aa4d4a69d33c96a4b024f126491f)) else (if page<4 then 0x7633af9d72eb774bba49d02e7b73cb9c1cbae3e71eb8c9c4ae1d70c3829c00df26f6b7a1bc8dd06db3689b22d876af354daa2d0f685b4299c6ce2670b3819becdd66e33699b2cd866bb3599aacd46683335996cc165fb2f9974cb7658b2b9958c8e62b3131896c3d else (if page<5 then 0x8fcc7d23e51ef8f7473a34d19e8cb46563291928c4461a2f917b8bd45da2d916a8b4c5a22c91638ab453e28113b89944ae24d11e88d44461f10b5858c2c2137081813c04a02300d8064025fecfda7e1be61f1af3878d3c61e2ef14788bc39e18ef87773b8ddb4ed0 else 0x512e895449a1750a684f41ba0b505682540ca00cff67ef3f49c44e1270134f97fcba65c92e096f4b5e5992af94e4a6a4ef264931c9824af24f92248ea47322d91648aa451226910c87e43921b90cc82a3ff1fe))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4677 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4677 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4677 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4677 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 16, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 336) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg336 : ∀ k : Fin 6, 4677 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 4730 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (336+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 342) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg342 : ∀ k : Fin 2, 4730 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 4781 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (342+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 344) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg344 : ∀ k : Fin 3, 4781 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 4824 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (344+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 347) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg347 : ∀ k : Fin 5, 4824 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 4875 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (347+k.val)-4824) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 352) : 4824 ≤ seedRef (i) ∧ seedRef (i) < 4875 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-4824) := by
  have h := origin4Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4824 ≤ i) (hi : i < 4875) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4824+(i-4824)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-4824) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg352 : ∀ k : Fin 1, 4926 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 4976 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (352+k.val)-4926) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 353) : 4926 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-4926) := by
  have h := origin6Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4926 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4926+(i-4926)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-4926) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg353 : ∀ k : Fin 3, 4976 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 5024 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (353+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 356) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5024 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-4976) := by
  have h := origin7Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5024) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg356 : ∀ k : Fin 8, 5081 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5145 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (356+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 364) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5081) := by
  have h := origin9Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5081) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg364 : ∀ k : Fin 7, 5145 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 5196 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (364+k.val)-5145) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 371) : 5145 ≤ seedRef (i) ∧ seedRef (i) < 5196 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-5145) := by
  have h := origin10Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5145 ≤ i) (hi : i < 5196) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-5145) := by
  simpa only [show 5145+(i-5145)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-5145) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5196, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs347 : i < 347
  · by_cases hs342 : i < 342
    · by_cases hs336 : i < 336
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
    · by_cases hs344 : i < 344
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
  · by_cases hs353 : i < 353
    · by_cases hs352 : i < 352
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs356 : i < 356
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs364 : i < 364
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<5196
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5196 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5196) hj
    change Sat f (wantedMask (i-5196))
    rw [q]
    exact outGood f good _ hj
