import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x7402a005, 0x37af9a203a00f006e032010007c032005, 0x3c012007, 0x1b807c02e007, 0x334411804c024c0b003801b8080014008, 0x4600b0038010006402c008, 0x1bd7d91038412606100f8074032008, 0xd360460126058010007c032008, 0x19a208c0260070037010007c03a008, 0x4a00d00380148098048008, 0x930148064014009, 0xcd106601700a004980a4014009, 0x112009, 0x34d800b, 0x4780bc03e010007c02c00e, 0xc405e00f, 0xcbb6524120010, 0x65d8120010, 0xd36047823809302e00f806e031010007c03a011, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x126013, 0x4700b80410100074034014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x15403a015, 0x4780bc03e010007c034016, 0x1bd702d80f807803b019008003e016, 0x1b807c032017, 0x5b80dc04e017, 0x6688130018, 0x8c0160070037010007c03a019, 0x364409303081680b2019, 0x8640f403e01e00ec06401a, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x2d80ec03e01b, 0x668813801c, 0x6f5f645a6c04c024c0c205801c00dc04001d, 0x6bdb58f9a204c024c0c205c01e00e004001d, 0x1bab0fc04001f20f6074038016e080030817804001d, 0x1bd704001f40b805b01f00f007601d, 0x3081740b601d, 0x3e81840ba01d, 0x19d010e83f81c00be05b828012601e, 0x674013c01e, 0x2fc08003f81f40ce06101f00ec06e01f, 0x6f5f3440f807502a413009304482000f006101f00f006e01f, 0xdeb83800f405b02080f807601f, 0x37560fe035818408201f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0x6bdb58f9a204e026012607d03080f0070020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x6eaf3a02670db06782c00f9053028012608003081700b0020, 0x608104062021, 0x6f5c0e806c0340194088024, 0x194052025, 0x1a6e07582e8150028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x1a6c02080e8062029, 0x348194092029, 0xd3600e805c02c, 0x67f015802c, 0x38810406202d, 0x1b406202d, 0x15a02d, 0xd2067f415c02e, 0x38810406202f, 0x15e02f, 0x608104072031, 0x1a6c0388104074031, 0x60810407a031, 0x60810407e031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0xea033, 0x3e41d40b70500264126036, 0xdb03e41ce0be05c02dc126036, 0x69b043a0ea05f02dc126036, 0xdb03d81700b7059029812c036, 0x4ce036, 0x3f81dc0ae037, 0x4001e80e805e02dc1600a90520280126037, 0x5f82dc14e037, 0x7b82dc14e037, 0x7b82fc16e037, 0x99816e037, 0xd37690417403a, 0xbf02000fe07d03b017807c03b, 0x3f81ec0b603b, 0x3f81f40f603b, 0x17603b, 0xbe02000fe07d03a01700b603c, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x2fc08003f81cc0bc03e, 0x494040, 0x5f010007d03601940b8041, 0x6082fc17a041, 0x328134092045, 0xd4e69b4190048, 0x6a68190048, 0x3081640a2049, 0x3881840a2049, 0xd646a6c19804c, 0x6b1819804c, 0x3081740a204d, 0x3e81840ba04d, 0x3e81b40ca04d, 0x1a2051, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x3e81840ba055, 0x7081840ba059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1ba05d, 0x1be05f, 0xd91038010c060, 0x1b24d638380126060, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x36a5b2307303900cc064, 0xda76c841c8064, 0xce065, 0x1d40d2065, 0x3e81c40da065, 0x1f40ea065, 0x1b2107c03c01d407803901c00d4066, 0x1ce067, 0x36fdb4f07803a80e006a, 0xd9183c81d40e905481e00e406a, 0x6c8c1f20f207503a415206a, 0xdbe6d3c1d406a, 0x6d4c1d406a, 0xea073039012606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x6dfc1e4072, 0x6ea3642072, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1ea075, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6520114086, 0xd9165d81d6086, 0x126087, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x8901d40c105f82dc15808a, 0x8743e010007883a01ce0d006682e816008a, 0x12608b, 0x6701780a004e826812808c, 0x8a41d80bc05802b414808c, 0x56827412208d, 0x3300a90500264126091, 0x7883841a2091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x8941f00e005c0280132093, 0x3300f90708280132093, 0x136093, 0x1f907c83801780b7054028013a093, 0x3f210007e83e41d40bc05b82a0140093, 0x166093, 0x39416e093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x7c8364192099, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0x7e83e41e40ea074830417c0bc05c02c01520a0, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x6a01d00b805802a414c0a4, 0x21c07202b01500a5, 0x2b41520a5, 0x3b415a0a5, 0x17a0a5, 0x1ea0a5, 0x6a01d00b805802b41520a6, 0x7382dc1520a7, 0x3bc1ce0a7, 0x7c83a41920a9, 0x7883a41ce0a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x1b4ed9083e41d20a9, 0xd3602e815c0ac, 0x30417a0ad, 0x7883b419a0ad, 0x4941fa07f03ec1b40ad, 0x1d60ad, 0x6082fc16e0af, 0x7883bc1ce0af, 0x1d60af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0xff04001fe0fa07c837817c0b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e01fa0f907b03601820b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x1d60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x3f810007e83e41d60c1, 0x7701f80e006e83681a80cc, 0x7883841a20cd, 0x3f010007c83d81d00d8, 0x9984940e0, 0x21d07903a81cc0e4, 0x22507903a81cc0e4, 0x23007903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x7c83c41d20e7, 0x3dc1d20e7, 0x1d60e7, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x1de0eb, 0x1f60eb, 0x34d80eb, 0x364a0eb, 0x3f41f20f5, 0x41a119, 0x37ae119, 0x41211d, 0x43211d, 0x37ae11d, 0x40a11f, 0x37ae11f, 0x37ae129, 0x408161, 0x410161, 0x418161, 0x42a161, 0x37ae161, 0x42817d, 0x43017d, 0x37ae17d, 0x37ae17f, 0x46218d, 0x44a199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45019d, 0x46219d, 0x43a19f, 0x46219f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x44a1b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4621c1, 0x44a1d9, 0x45a1d9, 0x4421dd, 0x4481f1, 0x4521f1, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4601f9, 0x4481fb, 0x4481fd, 0x4601fd, 0x43a1ff, 0x4481ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36f9b23, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x10007e83e41d40e807382dc152093, 0x10007b02f81780b70580298140093, 0x1b5207503901c008603501980c8060, 0x8c41d40e805e82dc152093, 0x2f810007f83e01d40be05e02dc1520a004982000fa078, 0x358c19c0be02f014009d04982000fa065, 0x5f010007d03881940b6041, 0x10007f83f41d40e705b82a4140093, 0x7c02000f907883ac1820a9, 0xfc076038019c0cc06302000fd07c838016e0ac054828013a093, 0x10007c83d81d40e805e82dc152093, 0x19d005b8280126030, 0x65d81fa0eb07202a0126078, 0x375610007e03c41dc0e705b829812606503080ec06201d, 0x19d0080038017c0b70540280126078, 0x69b82f80a804001fc0fa0710328104078031, 0x36fb9d008003a81c00b70540280126078, 0x67402000fe07e83d81e20ea07382f016e0ad054028012609103c01940c203b01b80a403e00a, 0x3757b2207f03f01c009303280ec06201f]
def ts : List Step := [⟨0x1ba9ce804001fc0fc07c83d81d00e005e02dc1500a004981d40ca06101d80a403e00a,31,0x7c00e000a004a00300138125006c046008b80bc0288028805180f50114023004f00ec0296013401e005002c201ac07e005a0202033c05d803e⟩, ⟨0x37afac6ce804001f20f607883a01c00bc05b82b41500a004e824c0e8065,44,0x7a01b80220070019c01d000280e5012c00300580123025204a006d007d015e03d408000b1017802d00760053009a00f007e005a0202003800900160298058403580cf017605280a5803e008005340a78112⟩, ⟨0x37afb22ce804001f20f607883a01c00bc05b82b41500a004981d00ca01f,37,0x3400f2007000e80040000006c0008025004e05a800c8117002e02b80a5804d0078013c02800fc010602a4007005400860584035805a0202033c05d803e008005340a780c6⟩, ⟨0x1ac608003e41ec0f107403801780b705682a014009d04982440fa07a03a01840bc031,27,0xe808e0076023c01d003480e5012c02c009480da00fa02bc07a8100016202f005a00ec00a6014801e004f00d603f006780bb⟩, ⟨0x19d008003a81c00b70540280126078,63,0x47c0340023005a0094013816c00c800d805280a302d605a408380a102d0059c08300880024025c02a0092002c014407180430080003804a814c029a053c04d0083018c02740a9015302cc02a406480bf0294052c029004f00a00584036806b01d003bc076805f00b4040401780d102c803f006780bb⟩, ⟨0xce804001c00b70540280126078,64,0xf601a003d008c00fe016c043803200c400c0032006100940118020804202a800d80908120007e026405300a402aa0538042009b018e05400a780c8029a0588054010f021c0424073816d005e03b407780e801a2059006000a90184030406200bf0294052c029004f00a0058403580fc00b4040406780bb⟩, ⟨0x2000fd07c83a817c0b705802a4140093,12,0x204055809b00d201a6031007600bf01f203f006780bb⟩, ⟨0x8003e41e80ea05e02dc1600a90520280126037,12,0x1c0040802e00cc016802f806200ec01f8033c05d80bf⟩, ⟨0x6df42000fd07502dc1600a9050024c0f0037,18,0x7000f10206050805600d702e0017c0b78110013e02b806200bf01f203f006780bb⟩, ⟨0x19d008003f41d60e005b8280126078,51,0xb001d807e00fa03c4079802700be01740af80d3023a050809d813a024404a809a812c024a05540a301470108031c07e814f01400534054010f021c039c05480c401d802fc0a5014b00a6014801e016100d60168080816e01f203f006780bb⟩, ⟨0x19d008003f41c00be05b8280126078,43,0xc40558155017204bc0170108014204e009b015702de034c076014b00a4013c028006b01f203f004180a901b805740830092012a05340a780c602a405c402d0101019e02ec0298161019202fc0b9016e⟩, ⟨0xda704001fa0f907502dc152093,5,0x15601c4041806480bf⟩, ⟨0xdebec8b3a010007c03a01c00bc05b82b41520a6050024c0bc01f,45,0x3000c00000110002003a01500228010001e007801000b80278049004f013100b8036c00b80ae01d8052c029804d0078013c028016100d603f002d0101019e02ec04180a9001c05340a780c60092035c0890117⟩, ⟨0x1babce804001fa0e005b8280126078,47,0x18c019004e011a01f806f8175006c02980aa805000d603e404e8153010602a4044808801b8057408300c9017e00bc06880e301d003b40b980fc02e8024804a814d029e03180a9017100b4040406780bb00a605840b9016e⟩, ⟨0xce804001fa0e005b8280126078,19,0x2840bb0174012402540a6814f018c05480b881720192014c0b0805a0202033c05d816e⟩, ⟨0x2000f907502f81780b705802a4140093,12,0x2ae03c006e0102026c034c06200ec01f8033c05d80bf⟩, ⟨0x6eaf3a01f80db067833810007c83d81d00e005e02dc14c0a004981fc0c201f,20,0x196009c040802a007600d805a014b00a400f00b080fc00d6040406780bb023a055403e8100⟩, ⟨0x3757a6cce804001f20ea07383801780b7054828012607d,65,0x24004a019002a0014002202c80100021004e056c042015102b0020c0bc807d0200050c0920127026604ac0980131025c04b406d80e0011c029c05700a901d802fc0a5014b009a014801e004f00a001ac02e805f00b4040401780d101260254089012002aa038c07400ed014c03bc0bc005302c203f006780bb⟩, ⟨0x1b7dd3667402000fc07c83a81c00bc05b82a4140093,39,0x198040007e01b6020c0990105020805e804f017001ae029807181200148055404980c5012a02a406200ec017e0148027806b01d003bc07680fc00ba05e0029816100b4040406780bb⟩, ⟨0xdd5e74035210007c83d81d00e005e02dc14c0a004981fc0c201f,8,0x2f2050c0938133025604c0097012d⟩, ⟨0x36fb9d008003a81c00bc05b8280126078,38,0x7a814201b402b006a80db02f80240019809b010802980a880c7018c053c0a6817b005e017c02e80ef01a205e005700c400d603b007e005302c2016808080cf017605b80bb809f⟩, ⟨0x8003e41d40e805e82dc152093,6,0x78010402c0056406200bf⟩, ⟨0x6df74d80fc07c83a81d20e0054824c06201d,25,0x4e011e00ac04c80800106027003f009101480554062809501520310029004f00a001ac07e00cf0176038806480e1⟩, ⟨0x1b7dce804001d40e005b8280126078,21,0xc6029e02440a6809402fe03800bf002701a005f404f80c401f8033c05d80bf029605840b70177⟩, ⟨0x6f5f6f99a210e87c0338100074039c1c00bc05d02e01600a9052028012608002f0160070020,28,0xe001c805b0097005002b40138074019601d403c0081007000e805700b40192016808080cf0176020c054814d029e03180a9011d⟩, ⟨0xdebedf334421d0f8067033010007f03f01d00e707002f01740b80548290140093032816006201f,38,0x5900120050004c013807b02b601e40510035006800d80c08120022e04540a50053009a014801e005000d603f002d0101019e02ec04180a9013402740a980c9029a053c0630152⟩, ⟨0x8841f80e005e028013a093,9,0xfe0196032806000bb018402d0093813d⟩, ⟨0xdbe67402000fc07c83a81c00bc05b82a4140093,72,0x164008000900210026044408981160236046808c803a005a009c0c18036014a028c0c1007d020004f80a18124024e04bc0980131025c04b406d80d701c600bc07680ef01d003440bc00f001c403b00a5014b00a60134029003c00a0058403580fc00b4040406780bb010602a404d009d02a6022006e0106012402540a6814f018c054806480bf⟩, ⟨0x67402000ea074038017c0bc05b8280126078,42,0x1880ab017204bc0170138026c056806980ec0296014c029004f00a0058403580fc00b4040406780bb010602a406e0106012402540a6814f018c054805f80a4024005540508184030005dc0b700c9⟩, ⟨0x33a010007503a01c00bc05b8280126078,31,0xd80ba80a601c600bc07680ef01d003440c280fc019e02ec04180a901b804180490095029a053c0630152017e05540508184030005dc0b700c9⟩, ⟨0x19d008003a81c00bc05b8280126078,32,0x2b8023403f00df030c0480052015501420610029016101f801ac06780bb02dc05dc04e8153020c02240440092012a05340a780c602a4060006480bf⟩, ⟨0xda704001f20ea05e82dc152093,3,0x5f807100c9⟩, ⟨0xce804001d40e005b8280126078,43,0x3a40b18097008a022c024006c005a0480052015501420620026002701c603d806800e4030e03700830088012402540a6814f010603180a901800152032405f814b00a4058407e006b019e02ec0b70177⟩, ⟨0xcd107042000fc07c83ac1c00bc0548280126031,51,0xac03f80610052012805900460024012c0238015013000b40af0027027e060c0918139026e04e0061004d00a400f0027805000d603f006780bb01ce03a807b80a801520528042014e02a003200aa80a4018e026404d814f029a043808780c4⟩, ⟨0x1babce804001f80f907b03a01c00bc05b82a414c0a004981fc0c201f,35,0x1f405b803b001200b40138183026a04b00928141028803d400680da015603540be00ec0296014c02680520078058407e006b00b4040406780bb0148044808e8155⟩, ⟨0x67402000fc07c83ac1c00bc05b82a4140093,47,0xe4039008000de026003f00de01c2062c01b002f014c017c02e80d101a8034c0c500ec00a6014801e016101f801ac02d0101019e02ec05400a90294052c0a800c80108029004c809b021e031008e8155018e053c0a6810e⟩, ⟨0x3539a6dcd104001f20f407403801700b0054829014009304001840bc05c01c008003e01d,22,0x680aa001204c805b014400de03d0038807d007200e802d0101019e02ec089011d02aa031c0a7814d⟩, ⟨0x6a734db9d008003e81f20f4074038017c0b70548290140093030817003e01d,23,0x5080a480f501dc03c8053003601040634076014b00a60134029003c02c203f003580cf0176031c0a7814d⟩, ⟨0x8702000f907a03a01700b705802a4148037,5,0x5e01ea03540a0012d⟩, ⟨0x6a734db9d008003e81f20f407703a01c00be05b82a41480a004981840b801d,14,0x7d80f2005c05200c7818e01d803f0029816100b4040406780bb⟩, ⟨0x67402000e005b8280126078,53,0x4a008c018402580470056026003f00e1032000b4013806d01a0036407d018c013202900aa814e013602100638150029e0280064014d0150043c087010d021803dc07500e7031205dc0b700a9018802fc0a5014b00a4013c028016100d603f006780bb⟩, ⟨0x2000fd07c83a81d00bc05b82a0140093,24,0x1f0036007300d6019a05180a281020208040c07800f201e2044005e80c2016802f806200ec01f8033c05d80bf⟩, ⟨0x34d810007502f81780b70580280126036,7,0x4d802c00d301d803f006780bb⟩, ⟨0x1babd9169b01fc0fc070824c0c203b018807c032008,21,0x2400aa0098034002200f80020032012002240298052015500a400f0027805000d603f006780bb⟩, ⟨0x6f5f645a6ccd104001f20f607403841780ad050024c122061010007c032008,12,0x25405100578100016201f40138008000e044805d80b4⟩, ⟨0x6742000f607883a01ce0d005b82c0126036,13,0xdd01d6016409f81330252049805a80be01d803f006780bb⟩, ⟨0x6701780ad0500274126091,4,0x15e02c405d80b4⟩, ⟨0x3645a6cce804001f80f907503a01c20bc05b82801260910380184076008,49,0x114023e00600340025003400b40138197032c019004600a50146065407800b3020c022004b8092018a065004d009c019202fc029003c009e01ac010005602960254077802f01a2038c074019300c00214029816101f8033c05d8065⟩, ⟨0x1a6cce804001f20ea07403841780b70540280126061,51,0x230034008600f801a80040064006c04840900112011c02980520155020a04280cc002f01de03440c980120016024c00b00510086010000700950298031005f814a00a6014801e004f00a0058403580fc019e02ec0c9002000ac0180042814b⟩, ⟨0x2000f907382f81780b70580280126036,8,0x26804e002b80d301d803f006780bb⟩, ⟨0x2000f607883a01ce0e106682f016e0b00500274126036,5,0x196019403fc05d80b4⟩, ⟨0x5f010007d032818409a03c,4,0xce01d803b808c⟩, ⟨0xce804001f20ea07403841780b70540280126061,54,0x33007f005a00dc013819b00e6067004c008c02ca021801980a6005e03bc068819a01e0023804c81050240026c052010b02aa054406380c6029e05340cc805600c0021406100c4017e052c029804d00a400f0027816100d603f006780bb029c05400618192⟩, ⟨0xcd1089423010007c83d81d00e105c028012603801b80a404000a,7,0x1f40028100001802e80a10123⟩, ⟨0x1babce808902000ea05e02dc14009304881f4076032,25,0x250048009c0320197014c00bc05600ef01a2034c09c0128015c03b00a58053009e01400b0806b01f8033c05d8155⟩]
def os : List (Nat × Nat) := [(361,0x1ba9ce804001fc0fc07c83d81d00e005e02dc1500a004981d40ca06101d80a403e00a), (362,0x37afac6ce804001f20f607883a01c00bc05b82b41500a004e824c0e8065), (363,0x37afb22ce804001f20f607883a01c00bc05b82b41500a004981d00ca01f), (364,0x1ac608003e41ec0f107403801780b705682a014009d04982440fa07a03a01840bc031), (365,0x19d008003a81c00b70540280126078), (366,0xce804001c00b70540280126078), (367,0x2000fd07c83a817c0b705802a4140093), (368,0x8003e41e80ea05e02dc1600a90520280126037), (369,0x6df42000fd07502dc1600a9050024c0f0037), (370,0x19d008003f41d60e005b8280126078), (371,0x19d008003f41c00be05b8280126078), (372,0xda704001fa0f907502dc152093), (373,0xdebec8b3a010007c03a01c00bc05b82b41520a6050024c0bc01f), (374,0x1babce804001fa0e005b8280126078), (375,0xce804001fa0e005b8280126078), (376,0x2000f907502f81780b705802a4140093), (377,0x6eaf3a01f80db067833810007c83d81d00e005e02dc14c0a004981fc0c201f), (378,0x3757a6cce804001f20ea07383801780b7054828012607d), (379,0x1b7dd3667402000fc07c83a81c00bc05b82a4140093), (380,0xdd5e74035210007c83d81d00e005e02dc14c0a004981fc0c201f), (381,0x36fb9d008003a81c00bc05b8280126078), (382,0x8003e41d40e805e82dc152093), (383,0x6df74d80fc07c83a81d20e0054824c06201d), (384,0x1b7dce804001d40e005b8280126078), (385,0x6f5f6f99a210e87c0338100074039c1c00bc05d02e01600a9052028012608002f0160070020), (386,0xdebedf334421d0f8067033010007f03f01d00e707002f01740b80548290140093032816006201f), (387,0x8841f80e005e028013a093), (388,0xdbe67402000fc07c83a81c00bc05b82a4140093), (389,0x67402000ea074038017c0bc05b8280126078), (390,0x33a010007503a01c00bc05b8280126078), (391,0x19d008003a81c00bc05b8280126078), (392,0xda704001f20ea05e82dc152093), (393,0xce804001d40e005b8280126078), (394,0xcd107042000fc07c83ac1c00bc0548280126031), (395,0x1babce804001f80f907b03a01c00bc05b82a414c0a004981fc0c201f), (396,0x67402000fc07c83ac1c00bc05b82a4140093), (397,0x3539a6dcd104001f20f407403801700b0054829014009304001840bc05c01c008003e01d), (398,0x6a734db9d008003e81f20f4074038017c0b70548290140093030817003e01d), (399,0x8702000f907a03a01700b705802a4148037), (400,0x6a734db9d008003e81f20f407703a01c00be05b82a41480a004981840b801d), (401,0x67402000e005b8280126078), (402,0x2000fd07c83a81d00bc05b82a0140093), (403,0x34d810007502f81780b70580280126036), (404,0x1babd9169b01fc0fc070824c0c203b018807c032008), (405,0x6f5f645a6ccd104001f20f607403841780ad050024c122061010007c032008), (406,0x6742000f607883a01ce0d005b82c0126036), (407,0x6701780ad0500274126091), (408,0x3645a6cce804001f80f907503a01c20bc05b82801260910380184076008), (409,0x1a6cce804001f20ea07403841780b70540280126061), (410,0x2000f907382f81780b70580280126036), (411,0x2000f607883a01ce0e106682f016e0b00500274126036), (412,0x5f010007d032818409a03c), (413,0xce804001f20ea07403841780b70540280126061), (414,0xcd1089423010007c83d81d00e105c028012603801b80a404000a), (415,0x1babce808902000ea05e02dc14009304881f4076032)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 361 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e71574aaa5292909480a3c51d28793949c64e126e134c99a4cc26112f494a4a324c124491e48e243912887c42821390547bc3dc1d80e887103851ba8dbc6b834b1a08c5862a3131760b805be2a514008b43fc1d40e886c43521a60d2068c2e215809c8304166003 else (if page<2 then 0x4b5259d2ba94f490240d1fc8fb452228112a890447212508e84041f200cfe47d23e41e0cee076e3b69daceca75b3ac1d50ea271638a9c40e1e70737e9b84da26cc3649b10d666a934d9a3cd1c68c3449a14d0466432a193cc7e6283139878c105f32f3975cbaa5d4 else 0x680b3fd9e2ce6672b3899c0cdf66f33719b6cd96643261874c2b6103041816c095ddaed56acaf756f2b4159eacc565aafd550aa5551aa7550ea86542aa014faa6b53529854b4a515242919488a4051e2895412a07500a7f53f49f44f5a77d3ba9a84d0a65531696d)) else (if page<4 then 0x7dbbeb9e92f42798bc9de48f2278c3c41e0cf0277e3beddf4ef8779bbc9ddceec763bae9d70eae74fba6dd30e9374039f5cf6e7773b39b1c88e39714389dc42e1d70b3841c06dea6f4b799baadba6c8b5eda32d14689b449a1ed0e686b431a16d0a684b421a0ed06 else (if page<5 then 0x911c88a3fb1fa8fc47323951c98e4471e3811bd8ddc6d23671b28d8c6c235f1a28cec6723351998cc465e32118f8c6c5e62cf1608afc57a25b12b894c4a224f0d085ec2de16d0b5858c2a614b080833c19a0c305f82ec17209b04c825c0ee07303881ac0ce059005 else 0x13dc9edcf567a93ce9e6cefa7793879aecd6a65b32198d4c6261330297b4bbe4ed272938c9b64d726092fc9764b7259927c93648123e91ec8ea469231917c8ba45b22c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4727 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4727 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4727 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4727 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4727 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 22, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 342) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg342 : ∀ k : Fin 6, 4832 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 4891 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (342+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 348) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg348 : ∀ k : Fin 2, 4891 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 4945 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (348+k.val)-4891) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 350) : 4891 ≤ seedRef (i) ∧ seedRef (i) < 4945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4891) := by
  have h := origin4Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4891 ≤ i) (hi : i < 4945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-4891) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4891+(i-4891)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-4891) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg350 : ∀ k : Fin 2, 4945 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 4994 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (350+k.val)-4945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 352) : 4945 ≤ seedRef (i) ∧ seedRef (i) < 4994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4945) := by
  have h := origin5Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4945 ≤ i) (hi : i < 4994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-4945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4945+(i-4945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-4945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg352 : ∀ k : Fin 1, 4994 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5037 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (352+k.val)-4994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 353) : 4994 ≤ seedRef (i) ∧ seedRef (i) < 5037 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4994) := by
  have h := origin6Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4994 ≤ i) (hi : i < 5037) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-4994) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4994+(i-4994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-4994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg353 : ∀ k : Fin 8, 5037 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 5085 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (353+k.val)-5037) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 361) : 5037 ≤ seedRef (i) ∧ seedRef (i) < 5085 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5037) := by
  have h := origin7Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5037 ≤ i) (hi : i < 5085) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-5037) := by
  simpa only [show 5037+(i-5037)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-5037) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5085, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs350 : i < 350
  · by_cases hs342 : i < 342
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs348 : i < 348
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
  · by_cases hs352 : i < 352
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs353 : i < 353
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
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<5085
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5085 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5085) hj
    change Sat f (wantedMask (i-5085))
    rw [q]
    exact outGood f good _ hj
