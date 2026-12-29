import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x16804401a005, 0x11401a005, 0x2300580208064022005, 0xcd104601300580248104040005, 0xc8044012007, 0x248064012007, 0xf804401e007, 0x4600b00380100064028007, 0x334411804c024c0b003801b8080014008, 0x4400a00300100044018008, 0x4400a0030010004401c008, 0x46007002000c8058028008, 0xcd1046013005801c0080028008, 0xa403200ce0580280124088008, 0x5200d0058028012408c008, 0x112009, 0x334411804c024c0b004901c008002800a, 0xcd1046013009302c012403e00a, 0x334411804c024c0b004901c00dc04000a, 0x1a00b, 0x3600b, 0xd3702a005000b, 0xd600b, 0x34d800b, 0x23802000e806802800c, 0x4700fa061010007402800c, 0x16807402200d, 0xcbb6524120010, 0x65d8120010, 0x308144092011, 0x3881840a2011, 0x126013, 0x4600b0038010006402c014, 0x4700b803c0100074034014, 0x74032015, 0xea015, 0x5b80fc06e017, 0x99c07e017, 0x6688130018, 0x3a81c00d8030010403c019, 0x308164092019, 0x364409303081680b2019, 0x3c81840b2019, 0x2d807c03a01b, 0x19d0060828403c01c, 0x668813801c, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0xb0038010006102f01700a0020, 0x60810407e021, 0xd3702a00d6028, 0xd3602c4122028, 0xd376744150028, 0x69b0150028, 0x152029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x3e81b409a02d, 0x3e81c40da02d, 0x68f815c02e, 0x2080fc06e02f, 0x33a024a0a002841320800308104070030, 0x5c010007103601a00a0030, 0x60810407e031, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x5b81dc07e037, 0x5e0100079034019c0b0037, 0x99816e037, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0xd3668fc17403a, 0x1ec07e03b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60810407e03d, 0x60820408203f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x6082c4142041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x80830417a041, 0xa703380dc05e028013c094046, 0x1a40ce047, 0x1dc0ce047, 0xd4e69b4190048, 0x6a68190048, 0x3c81840b2049, 0x3c81a40b2049, 0x5e010007903b019c0c2049, 0x3c81a40ce049, 0x1ec0b604b, 0x6b1819804c, 0xd646a6c19c04e, 0x7081840b2051, 0x1a2051, 0x2f008003c81d80d0058, 0x33a024a08c0284122058, 0x7081840be059, 0x35edac704981e40c2059, 0x1b2059, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1ec0be05b, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x708364142061, 0x7083741b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x20503901a80cc064, 0xda76c840cc064, 0x1ca065, 0x1bc0d2067, 0x3c81c40d2067, 0x1dc0de067, 0x1d2069, 0x36460f007501c80e006a, 0x36f9b4d07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0xe606b, 0x34d806b, 0xdbe6c841e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xee073, 0xd926b1c126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c804c0240112086, 0x6520114086, 0x38c0e606b033818e086, 0x126087, 0x3300b80500264126088, 0x6601b00b804c8258128088, 0x6a01d00b805802a4148088, 0x7201d00d80648318188088, 0x688284122089, 0x6482a4132089, 0x6c8324132089, 0x8901d40c105d02c415208a, 0x4420ea05d02b815808a, 0x43a0ea06082f415c08a, 0x12608b, 0x6701780a004e826812808c, 0x3180cc06082c415208d, 0x67817c0a004f826812c08e, 0x6f833c13e08f, 0x3300a90500264126091, 0x6082c4152091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x7601f00d906b0350190098, 0x7601f00e006c83581a8098, 0x60828413e099, 0x708304142099, 0xce80384142099, 0x7c83841b2099, 0x8741f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x5b82bc1520a7, 0x2c415e0a7, 0x3bc15e0a7, 0x7883041620a9, 0x7483941920a9, 0x30417a0ad, 0x1a6ece8830417a0ae, 0x1760af, 0x7c02000f107603a01a00b0, 0x1b50d9187e02000f907403601700b7, 0x3041720b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03b81bc0be, 0x4940c0, 0x7d82020f707303841ac0c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083fc1fa0c1, 0x3d41ca0c5, 0x7883841a20c9, 0x7c83841b20c9, 0x7701f80e006e83681a80cc, 0x7f83841be0cf, 0x3ec0fe07c03dc1cc0d6, 0x9984940e0, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x422111, 0x37ae111, 0x408119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x432141, 0x37ae141, 0x422149, 0x37ae149, 0x37ae14f, 0x37ae161, 0x422171, 0x37ae171, 0x410179, 0x420179, 0x428179, 0x430179, 0x37ae179, 0x37ae17d, 0x438189, 0x43818d, 0x438199, 0x43819d, 0x45a19d, 0x43a19f, 0x4381a9, 0x4401a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x43a1c7, 0x45a1c9, 0x4381d9, 0x45a1d9, 0x4381dd, 0x4381f1, 0x43a1f7, 0x4381f9, 0x43a1fb, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34dd9bb, 0x34d99d1, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36f9b23, 0x37adbab, 0x21c080030417c0b0050026412c088, 0xbe02000fe07d03a01700b603c, 0xcd103e01d409c04c024c0f606102e0164078020, 0x4600b00380100074032016, 0x1b23d646a6c3e010007503a01c20b003e81ec0da02d, 0x1a6c0e004001820be05e0280122028, 0x1a6c02080fc06e02c, 0x6f5f645a6c04c024c0c205801c00dc04001d, 0x34d80e1060827c12603f, 0x36fdb230b803a810007903881b80a0030, 0x8003c01d40e1060827c12603f, 0x1fa07e03ec174093, 0x1ac707e03e01d40e104982000f40740390184078038, 0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c, 0x6eaf6460fc07502000f20720320160082038, 0x37af9d0050826012607203080fc06e016, 0x4602200e103080e006002000f8064022007, 0xce806781c20b7050024c07e037, 0x10e839817c0b705702a0126036, 0x6c88126073, 0x19a208c024c0b003f00f8064014008, 0xec06601f00e005c0280132093, 0x2f011804001e40ec06101c0080032016, 0xe505b829412603f, 0x10e839817c0b7054027c126036, 0x37af9d0133028412603f, 0x1b2307c03a80f006a, 0x37560fc04001e40d6041, 0x1ca0b7054024c07e029, 0x6eaf6a1b2312504041d407603901a807e037, 0x4001fe0fd078839417c0b8052028013e093, 0x358f9d0110036016e0a004981e407e037, 0x1ca0b7054024c07e037]
def ts : List Step := [⟨0x3e41ca0d905b82a012603f,43,0x344062802f029e00900190012002600a003280ce01e001d005a00b901c003d402d803800a60170074014e002e04b001d8130026402f407c0102026c0300098812f0078054c07a004902ae034005c00fa⟩, ⟨0x3e41ca0b7054027c12603f,31,0x37c07b01280282053c07000f500b602280498095026802fc098812f007802f801c8153026004c805e80f801d403a007a004902ae034005c0158⟩, ⟨0x1f20e505b82a012603f,33,0x128023a038802400e1013c00d8019015902b003a807d00b50172017007000e800b600ec0980132017a03e00600131025e00f00a980f40092055c06800b8⟩, ⟨0x6eaf6479a210e03941b00b8052028012608003c81c80c2038,16,0x18a03ec0728145005800a005b8115016802e402e00e801a002e007c0082⟩, ⟨0x10007a02f81780b80580290140093,8,0x23e035006300b4017203a006800b8⟩, ⟨0xd4d87f83f40ff07e03e01dc0e507082e812607903b019c0c203f,38,0x31006d00d6018c04180f200ea050c02900e700e401b803980960284051404e00bc010402f407c005b00b20160029805c012a04d005f8109022204d8060013101d803a006800b8⟩, ⟨0x6a6c3fc1fa07f83e01dc0e507082e81700b0052028012607903b019c0c203f,9,0x15c01f603940ae80ec01d0034005c005b⟩, ⟨0x43a0e505b82a012603f,48,0x1e6057806b80d8013203740238048029204a80948127023a02ec05a80b901c003a007a805b029c01fc04a81340104022c03d80f401a002e00a8004902ae04d8060003b02a2056801c8130026402f405f8131025e00f00a980f8⟩, ⟨0xe505b82a012603f,40,0x18a03ec072814500e8056c0af815102b4054003d804902ae025409b0134018002fc098812c025e00ec01c803c02a602d005c80e0010404c009900bd01f00164029805c01d0034005c014e⟩, ⟨0x4380fd07282e0148093,8,0x18a03ec07280b4017203a006800b8⟩, ⟨0x6f5f6fdb2312507001fe0ea07082f81780b8054828010007903a01c80d40670308164070030,13,0x850280013c04380d901a803b0037005c01d00430088808a⟩, ⟨0x6eaf6fdb2312507001fe0ea05e02e01520a003c81d00e406a03381840b203f,18,0x6c808701a8013c0aa005a009203d00b1005b00b2014c023005c01d0044409b008a⟩, ⟨0x1babdbf6c8f591a9b13387c02000ff074039416008003c81d00e406a03081780b804101f80f0070020,12,0x28801bc0438037009e01f802d010a022204d804500f8⟩, ⟨0x1babd91ea6c4380e807282f01700a904981f40f207203501840b203f,49,0x33006200f8014013b0198034c0a800f402c8017402f8163013c01dc02a813800ac015c03b007500e604c405e012d026004c805e803800b20160029805c01d0034005c011e024c044809a0096012602f803f808201fa04d807c002c⟩, ⟨0x1babd9188701ca0bc05c02a414809303c81c80c203f,28,0x8800a00ad812c025c04bc0b2802c008c041809b009c02a401d00a2808202c203e0029805901d0017006800b801ee031405a00b9⟩, ⟨0x6a681e20ea06c0344152089030012008201e,8,0x5000a409600a801de04b8033012f⟩, ⟨0xdd5ec8c4380e505e02e01520a404981e40e403f,54,0x4f80ef019801e80988167014e029406a00de01b2021c035004f00a4055001a005a009201ec0b300f701f2031405100b40172016c0898119023c04980888134012c027003f80fd026c022804980be02a401d00a2808202c203e0029805901d0017006800b8⟩, ⟨0x2670d405e01d40d805e82dc1520a404981e40e803f,30,0x98812f02ac0150055804201b8035806a808600a4010c025005a009202b40700130026402f402c805301b6038c02f006001d0017006800b8⟩, ⟨0x1babd9188701ca0b704981e40e403f,36,0x1aa036806b006501b804b8096015b00ce01ec0b4806000bc05a003a0145010404c009900bd01f00164029805c02c004640888136012c02700b0814e01c003a006800b8⟩, ⟨0x6601b00c905c02a4132093,4,0x150029005a00b5⟩, ⟨0xdd5ec8c4380e505b824c0f203f,38,0x190034027e012403c007b005800a00b5812c025c0198097806800e804c40290051012a02500b5009601440164029805c02c004540888136013805840a700e001d0034005c0134⟩, ⟨0xdd5ec8c4380f807282dc12603f,7,0x238048815102d804d405f00f8⟩, ⟨0xd91024c0c003f,15,0xc801a013f009201e403d80a200b803a006800b8025c04bc09880bf⟩, ⟨0x6b1833817c07c03a814009804981f40e806102e016407e02d,19,0x30c03600d1008004e402b0057016800e002c805800b803a006800b8025804b80978131⟩, ⟨0x37afac613388701f00ea07402e01520a404c024c0fa07203081700b203f,29,0xa500c00044062800d013000940b78146027a009c02480b4017200e0029805c01d0034005c0116023204080890028025804b80978131⟩, ⟨0x37afb2210e03e01ca0d806482e01520a404981f40b203f,41,0x2d004600bc06880c5013000940b7803f006600d4019013f02a003d00b80076005600a00b580da016802e407c003800b0017007400d00170045408b010402240528096012e025e04c405f816e⟩, ⟨0x19d00cc05001b00b804c824c0c203f,9,0x44016e0164029804600b803a006800b8⟩, ⟨0xdebe74014209804981c80c203f,4,0x28c009c0248150⟩, ⟨0x1bd7d9108701f00e506c02e01520a404981f40b203f,13,0x66005405c4014017202dc041808a812c025c04bc09880bf⟩, ⟨0x37afb2213387703380fc04c024c0b003f,25,0xf101860310068802f027c01f802480ba017802d001c005300b803a006800b8025805cc0b7012e025e04c405f814a⟩, ⟨0xdebec884380f807283601700a9052024c0fa03f,42,0x8004028e007801d00a501b40044033014b002600c809f80f402ea05d001401720070014c023005c01d0034005c003d022a045808c812502c203fc0810106003204ac096012e025e04c405f816e⟩, ⟨0x6f5f4d821c07c03941b20b8054829013009303e81c80c203f,41,0x1c00360090017801e018800e803000a5002200fc0a58033006a00c806d013f00fa05cc01400c9019402e805d80b40070017007400d0017000f408b0119024604080820019025604b00970074⟩, ⟨0x6eac4380f807282dc12603f,49,0x2000200fc0040033006a0030005801f0064019800f0011027e02d805900a3029801100bb817602dc04ac0960019025c04bc098814a017e05b404e010601fe04d801c005900a6011802e0160022a048c0b0814e01c003a006800b8⟩, ⟨0xd4d08702f0148080036417c0b0054828013209304001e40ce061,21,0x1000c801a8034801f00cc00780548011016404dc05a80e801a002e008a812b025804b80978074⟩, ⟨0x1bd7d4d08701f00e506c82f81700a9052024c1000790338184070020,30,0x52801101b40038064817900c0017803080c50130009402801110210040805d00bb016802e402e00e801a002e008c8123025804b80978074⟩, ⟨0x1a6c0ec06a033811c08c03e01ca0d905c02a414809804981f40c203f,36,0x38006c012002f003c031001d0060014a004401f814b006600d401900da027e01f403e00280192032805d00bb016800e002e00e801a002e001e8019025604b00970074⟩, ⟨0x375421c07c03941b20b8054829012603f,67,0x40018008001e0030005801f0064019800f0011027e02d805900a3029801100bd8105020203f808381030220043c087010d00a0025c04d817a00e8016c01c005900a6011802e00e801a002e008a81160232048c0b080c2013405b800c808c01020224049014a01f802f807c008f01820208095812c025c04bc09880c0⟩, ⟨0x67403300d805c026412603f,11,0xd0024803201e8032c06680b700b803a006800b8⟩, ⟨0x19d010e04601ca0b8054829014209302c00fc03200a,27,0xb8012014b0012004400000a5000803dc00f00c500e2017802e8021015a02d005c803800a6017007400d001700464095812c⟩, ⟨0x6a684ce1a80ce06302300e505c02a41480a004c024c0b003f,26,0x5780a5018602b806880da005e0198008813a002800280138049016800e0029805c01d0034005c0019005004b0097012f⟩, ⟨0x375421c07c03941700a9052024c0fa03f,65,0x4500400104042001e011000e806c80a501b40044033003f0296004c0198035006404fc07a017f02fc0404085810f021c014004b813300b2014c023005c01d0034005c003d0228045808c8019011802040448092029402f80478082025600b0014017d02f80454096012e025e04c4060016e01f803e004d00c1⟩, ⟨0x4380f807282dc12603f,54,0x5280da00c0004403300c5001c004804c002500a00444081009b030000b0014017d02f8020409600890032023c0970092025e05b80a50131013403f006100c002f0058408c8115016802e405f00c101c003e0041003800b2014c02e00e801a002e00a70160⟩, ⟨0x19a208c02601260580248080014009,9,0xe001401080ad00b8034005c0028⟩, ⟨0x1b6074839416e09303c816009003f,32,0x900264026807000fe044404a81360268022c06000bf011e04c4032806601b4021805a80b901c0020809900bd01f0016c02c805c01d0034005c0160⟩, ⟨0x46012605800c8044014009,8,0x180020021015a017006800b8⟩, ⟨0x19a20d404601f00e505b826012608802c00fc014009,31,0x54405f808f02620194033018301b40294059801d0308060805000ad0144038009900bd01f000e002e00e801a002e00a70160023a06040958028⟩, ⟨0x19d00d404601f00e505b8260126088030816007e009,47,0x31006900f4005e009c08b801a0044032001280fb01ca014003f814502e604440820095026c054409a00c0017e04c4097808b0032005400c0016030a02d005c80e001f0020801c005900a6017007400d001700538014012c⟩, ⟨0x33a00fd07c03d01ca0e105b828012603f,28,0x1c8033c07980aa009005700a400eb017602b405a80f801ea016c0b00118023a049c0c080c701ca02d00a700b901c003a006800b8⟩, ⟨0x19d008c83e01ca0b7050024c0b003f,45,0x9002aa03b40420032013a013401a004b009203d00c380e000b6053804900980136025c02800800104040004d0059021e0404029805c01d0034005c008c011a052807e00f8014404ac09600c1017c030809b0102⟩, ⟨0xce806a01f00e505b8260126088030816007e009,38,0x240099009a01c004300a500ba0620040008d0294026807e010f026c04040800102030c028805a80b90182038007c008200b6016402e00e801a002e00a70160023a0604095812c⟩, ⟨0x33a022105c029014209304001e40ce05801c0064014009,20,0x3a01c40c20101021e014004c00c600bc02d005c80a0015a028802e00e801a002e0095812c⟩, ⟨0x8742020e605f02dc126036,13,0xe901e8012002480bb016a02e407000e801a002e008e8127⟩, ⟨0x69b33a01a907c03d41d00e506482dc140098049824411003f,33,0xa1014c02c405800ca006000c80a40034031604f007700e60174028805d80b500b803a006800b801ea016c01e8160023004840c0812202480470090011b⟩, ⟨0xdd567403520f807282dc130093044016007e009,54,0x1300470274035801780ac01a203180c6001d00cc060c0c2018203100628040808900320234049012f029404c404d00fc018002d005a80b9017c030405000ad0144038007c008200b600e002c805300b803a006800b8029c058008e8181025600a0096011a⟩, ⟨0x668843a11807502f416e0a9049816007e019,19,0x98023813a01ac00bc05600d1015a02d405c80e000b600e0029805c01d0034005c011d⟩, ⟨0x6f5c3b819c07e03e01d40b704c024c0d406102c00fc06e019,15,0x5440a6817500980098027003800b2014c02e00e801a002e00810111⟩]
def os : List (Nat × Nat) := [(344,0x3e41ca0d905b82a012603f), (345,0x3e41ca0b7054027c12603f), (346,0x1f20e505b82a012603f), (347,0x6eaf6479a210e03941b00b8052028012608003c81c80c2038), (348,0x10007a02f81780b80580290140093), (349,0xd4d87f83f40ff07e03e01dc0e507082e812607903b019c0c203f), (350,0x6a6c3fc1fa07f83e01dc0e507082e81700b0052028012607903b019c0c203f), (351,0x43a0e505b82a012603f), (352,0xe505b82a012603f), (353,0x4380fd07282e0148093), (354,0x6f5f6fdb2312507001fe0ea07082f81780b8054828010007903a01c80d40670308164070030), (355,0x6eaf6fdb2312507001fe0ea05e02e01520a003c81d00e406a03381840b203f), (356,0x1babdbf6c8f591a9b13387c02000ff074039416008003c81d00e406a03081780b804101f80f0070020), (357,0x1babd91ea6c4380e807282f01700a904981f40f207203501840b203f), (358,0x1babd9188701ca0bc05c02a414809303c81c80c203f), (359,0x6a681e20ea06c0344152089030012008201e), (360,0xdd5ec8c4380e505e02e01520a404981e40e403f), (361,0x2670d405e01d40d805e82dc1520a404981e40e803f), (362,0x1babd9188701ca0b704981e40e403f), (363,0x6601b00c905c02a4132093), (364,0xdd5ec8c4380e505b824c0f203f), (365,0xdd5ec8c4380f807282dc12603f), (366,0xd91024c0c003f), (367,0x6b1833817c07c03a814009804981f40e806102e016407e02d), (368,0x37afac613388701f00ea07402e01520a404c024c0fa07203081700b203f), (369,0x37afb2210e03e01ca0d806482e01520a404981f40b203f), (370,0x19d00cc05001b00b804c824c0c203f), (371,0xdebe74014209804981c80c203f), (372,0x1bd7d9108701f00e506c02e01520a404981f40b203f), (373,0x37afb2213387703380fc04c024c0b003f), (374,0xdebec884380f807283601700a9052024c0fa03f), (375,0x6f5f4d821c07c03941b20b8054829013009303e81c80c203f), (376,0x6eac4380f807282dc12603f), (377,0xd4d08702f0148080036417c0b0054828013209304001e40ce061), (378,0x1bd7d4d08701f00e506c82f81700a9052024c1000790338184070020), (379,0x1a6c0ec06a033811c08c03e01ca0d905c02a414809804981f40c203f), (380,0x375421c07c03941b20b8054829012603f), (381,0x67403300d805c026412603f), (382,0x19d010e04601ca0b8054829014209302c00fc03200a), (383,0x6a684ce1a80ce06302300e505c02a41480a004c024c0b003f), (384,0x375421c07c03941700a9052024c0fa03f), (385,0x4380f807282dc12603f), (386,0x19a208c02601260580248080014009), (387,0x1b6074839416e09303c816009003f), (388,0x46012605800c8044014009), (389,0x19a20d404601f00e505b826012608802c00fc014009), (390,0x19d00d404601f00e505b8260126088030816007e009), (391,0x33a00fd07c03d01ca0e105b828012603f), (392,0x19d008c83e01ca0b7050024c0b003f), (393,0xce806a01f00e505b8260126088030816007e009), (394,0x33a022105c029014209304001e40ce05801c0064014009), (395,0x8742020e605f02dc126036), (396,0x69b33a01a907c03d41d00e506482dc140098049824411003f), (397,0xdd567403520f807282dc130093044016007e009), (398,0x668843a11807502f416e0a9049816007e019), (399,0x6f5c3b819c07e03e01d40b704c024c0d406102c00fc06e019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e29710b805982cb163cb044f627212a894c4a3250126492e496234113083e3fa1fb8fa078e3c01ce8e686c23531978ca864c30b1818b2058e245111887442a20e10488204081f50fa07c83e21c30e086703161820bd05cc2aa14a0a284fc1cc08b03d01bc00a003 else (if page<2 then 0x4afa5752ac94f4a2a4b524c92047ba3d11e28e446da3651a68d144121bd0928193fd9fa8fca7e33f01f24f8e7b73da9e80ef87763ba1dc8ee074f3941c98e3e7093831c14de06ea3691b40d986c635e9ae0d3e6923481a34d1067a33a98e8c506203061820be65ed else 0x630317d8bcc5d62e316d8b0c4f625b129892c4761130217d0bc95ddae45704b7c5bb2dc96acb555a62ce5654b2058e2b414e0a575272925490a455222881438a1950b284d406a014fda7e93ec9e94ed27353989c94e4271d38c9bc4dca6d133e99b4cd26212de960)) else (if page<4 then 0x7f23f85f4afa47c7be39f18f8a7c4be21f0cf737a03c55deaede76b3ad5d2ee90747ba39d18e8b73bb9c1cdae6272db941c8ee3871bb849bf8df26efb6d9b52d8e6c5b611aa8d3868fb44da12ce166a3345988cc265f32ed972c6c63531a58d0c6763331918c6c61 else (if page<5 then 0x9854a56523287931c90645f22a913c7063711b68dac6aa3531a78d2c67a3391988cb461e2f71758b7c5a628b14389fc496237112888443e2070fb87d43e21ef0e5871c37e1a70bc85b42a213709a84cc26212d08e845c1d60b1044820c0ca062ffe7fcbfc5fdefeb else 0x9f7cfae7d53e89f3cf0e7793b99d74e8a72538a9b84dba6d335a9ab4d1e67b33c99dccea671320))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 55, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 311) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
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
theorem origin2Pg311 : ∀ k : Fin 4, 4599 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 4698 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (311+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 315) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg315 : ∀ k : Fin 1, 4698 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 4742 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (315+k.val)-4698) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 316) : 4698 ≤ seedRef (i) ∧ seedRef (i) < 4742 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4698) := by
  have h := origin3Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4698 ≤ i) (hi : i < 4742) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4698) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4698+(i-4698)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4698) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg316 : ∀ k : Fin 3, 4742 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 4809 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (316+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 319) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg319 : ∀ k : Fin 7, 4872 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 4932 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (319+k.val)-4872) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 326) : 4872 ≤ seedRef (i) ∧ seedRef (i) < 4932 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-4872) := by
  have h := origin6Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4872 ≤ i) (hi : i < 4932) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-4872) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4872+(i-4872)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-4872) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg326 : ∀ k : Fin 6, 4932 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4993 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (326+k.val)-4932) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 332) : 4932 ≤ seedRef (i) ∧ seedRef (i) < 4993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-4932) := by
  have h := origin7Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4932 ≤ i) (hi : i < 4993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-4932) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 4932+(i-4932)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-4932) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg332 : ∀ k : Fin 6, 4993 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 5054 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (332+k.val)-4993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 338) : 4993 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-4993) := by
  have h := origin8Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4993 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-4993) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 4993+(i-4993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-4993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg338 : ∀ k : Fin 6, 5054 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 5104 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (338+k.val)-5054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 344) : 5054 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5054) := by
  have h := origin9Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5054 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5054) := by
  simpa only [show 5054+(i-5054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5104, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs319 : i < 319
  · by_cases hs315 : i < 315
    · by_cases hs311 : i < 311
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
    · by_cases hs316 : i < 316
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
  · by_cases hs332 : i < 332
    · by_cases hs326 : i < 326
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
    · by_cases hs338 : i < 338
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<56) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<56) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10]
  by_cases h : i<5104
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5104 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5104) hj
    change Sat f (wantedMask (i-5104))
    rw [q]
    exact outGood f good _ hj
