import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x6c00c004, 0xc8044012005, 0x54012005, 0x5401a005, 0x47007602000f8074022005, 0x23805c0208074022005, 0xc8044012007, 0xf804401e007, 0x1b807c02e007, 0x3380dc04e007, 0x334411804c024c0b003801b8080014008, 0x19a208c0260070037010007c028008, 0x4600b0038010006402c008, 0x18804401e009, 0x1a6c0d403941700b0053024c032009, 0x112009, 0xcd1046013009302c012403e00a, 0x334411804c024c0b004901c00dc04000a, 0x34d800b, 0x4700b803c010007403400c, 0x47807c02000f806802c00e, 0x4780bc03e010007c03400e, 0x2880c402200f, 0x19a20608284038010, 0x3901c00cc06401d80c4050010, 0xcbb6524120010, 0x65d8120010, 0x34dd9d102080e8062011, 0x1a6c02080e8062011, 0x388104062011, 0x42007202d01580a8012, 0x126013, 0x4600b0038010006402c014, 0x4700b803c0100074034014, 0x4700b80410100074034014, 0x1bd702d80f807803b019008003a014, 0x37ae0c103c81d80e806802080c8048014, 0x74032015, 0x154032015, 0x15403a015, 0x66015, 0x7a015, 0xea015, 0x4600b00380100074032016, 0x1bd702d80f807803b019008003e016, 0x4780f605b01f008003e016, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x23208003c819c0b003e01c00dc064016, 0x1b807c032017, 0x2b80dc03e017, 0x99c0ee017, 0x334419806c02fc126018, 0xcd265dc130018, 0x6688130018, 0x1a6c0a0024010004101f00f0074019, 0x308164092019, 0x364409303081680b2019, 0x3c81840b2019, 0x8140f403e01e00ec06401a, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x2d807c03a01b, 0x2d80ec03e01b, 0x5f010007d03a016c07801b, 0x668813801c, 0x6f5f645a6c04c024c0c205801c00dc04001d, 0x3081740b601d, 0x3e81840ba01d, 0xa001f40c204101b80c004001f, 0x30810404201f, 0xdeb83800f405b02080f807601f, 0xdd585f81fc079035818407c01f, 0x37560fe035818408201f, 0x30817c0b601f, 0x3f81840be01f, 0xa004a00e2067030810407c03801800a404c020, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0xcd103e01d409c04c024c0f606102e0164078020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x7a025, 0x3380dc052027, 0x34dc0a801d00b8058028, 0x5a00e00690330190090028, 0xd376744150028, 0x69b0150028, 0x1a6c02080e8062029, 0x388104062029, 0x3c81a40ce029, 0x3c81c40d2029, 0x152029, 0x67f015802c, 0x1a6c06082f415c02c, 0x1b406202d, 0x10407a02d, 0x3f81c40de02f, 0x1a6c0388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x3881b40d2031, 0x162031, 0x5b81dc06e033, 0x380076033, 0x7a033, 0xea033, 0x104072037, 0xbf02000fe071033817807c037, 0x3b819c0ae037, 0x3c81dc0ae037, 0x5e0100079034019c0b0037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x3f81e40ee037, 0x7c83a01ca0d805e02e016e0b205802a4128037, 0x5f82dc14e037, 0x99816e037, 0xbc01e40e8071034015c082038, 0x6eaf6460fc07502000f20720320160082038, 0x5e00fa0790340160082038, 0x3753b4ed9085041f807903b01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0xd3668fc17403a, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81f40f603b, 0xbe02000fe07d03a01700b603c, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c, 0x1f408203d, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x2fc08003f81cc0bc03e, 0x494040, 0x2f007903b01840aa041, 0x5e00f207403881a00b0041, 0x37560fc04001cc0b8041, 0x4081e40c2041, 0x4081f40c2041, 0x37560fc04001e40d6041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x808304162041, 0x80830417a041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3c81840b2049, 0x5e010007903b019c0c2049, 0x1a2051, 0x1b2204981680ac054, 0x1af406b03500ac054, 0x3e01d409303901a80cc06403081680b2056, 0xdd503e01d409303081680b2056, 0x3c81840b2057, 0x5e0100079034019c0c2057, 0x35edac704981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd916bd41b405a, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1ec0ba05b, 0x1ba05d, 0x6eaf3440c105e82000d6061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x20503901a80cc064, 0x21103901a80cc064, 0x37afb2507503980cc064, 0xda76c840cc064, 0x1ca065, 0xda76c841cc066, 0x1bc0d2067, 0x3c81c40d2067, 0xe6067, 0x6eaf64a067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0x6d4c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xee073, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x19d107c03a8126078, 0xdd56c841f0078, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x126087, 0x3300b80500264126088, 0x1c80e303a01cc0d80648310126088, 0x6a01d00b805802a4148088, 0x6482a4122089, 0x6482a4132089, 0x12608b, 0x608284132091, 0x12a093, 0xec06601f00e005c0280132093, 0x6601b00c905c02a4132093, 0x136093, 0x10007a02f81780b80580290140093, 0x166093, 0x4420e907282f0170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x7601f00e006c83581a8098, 0x60828413a099, 0x49609a, 0x30417a09d, 0x1c008003fc1c00c105e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x17a0a5, 0x5b82bc1520a7, 0x7483941920a9, 0x6d4b6460f207503a41920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x30417a0ad, 0x7f83c41de0af, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x30417a0bb, 0x3f41820bd, 0x4940c0, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x3d41ca0c5, 0x7601f00e006c83581a80c8, 0x1ce0e5, 0x3d41d20e5, 0x1d60e5, 0x3e41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x408119, 0x410119, 0x41a119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x40a11f, 0x43211f, 0x37ae11f, 0x37ae129, 0x40a137, 0x37ae137, 0x418141, 0x37ae141, 0x37ae161, 0x408169, 0x408179, 0x410179, 0x41a179, 0x428179, 0x430179, 0x37ae179, 0x41217d, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x440199, 0x450199, 0x45a199, 0x44819d, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4481c1, 0x43a1c7, 0x45a1c9, 0x4401d9, 0x45a1d9, 0x4481f1, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x347d9fd, 0x34819ff, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0x7282dc12603f, 0xce803941700a90500264126091, 0x4420fd07282e0148093, 0x3644119049819c0c205802480f8076031014007c020008, 0xdeb6ea42000e505e02dc1600a4050024c0f2075, 0x1b2307c03c81d4078, 0xd9269b81740ac054024c0fa07b02b0150058028, 0x36460e505e82e015c0a004981e40e4061, 0x1ca0b7049818406c01f, 0x6eaf4dd9fe06082f415008003080c4050020, 0x4001f20e505b824c0c201f, 0x2000ff07e83c41d00e505e02e0152093, 0x8003941780b704982040c201f, 0x83410007903380dc060029, 0x3539a6dcd106602f00b8054824c10007903a019c0c2037, 0x4001fa0e807282f016e0b00548280126037, 0x8003941780b7049818406001f, 0x1b7d07c03a8126078, 0xd36046012607903080a403e019, 0x8941f00e005c0280132093, 0x2fc08003f81f40ce06101f00ec06e01f, 0x5e023008003c81d80c203801b808003e019, 0xdd5eb1c44810007282f016e0a004981d80c201f, 0x8003941780b7054024c0c201f, 0x1bd7d91024c10007f03e81d80ce06101f00dc03e019, 0x4601f00ea054824c12208903c018403e019, 0xdd5e6882000e807282f016e0a004981e00c201f, 0x375610007483941780b7050024c0c201f, 0x1babd3665d82000f807283801780b8054828013209304001f40f206101f00dc06201f]
def ts : List Step := [⟨0xdd5ec8b34410007282f016e0a004981980c201f,52,0x5a019000f802700ae01c0034802100f400440b1803b006400dc0b50013024c052005800af0294032c0760020020602cc0a7004700da02b403b815800ca041802f011a02580534069814001240574034015e02ca05580b4016902b4023007a80e3⟩, ⟨0x6eaf34410007282f016e0a004981980c201f,39,0x5a80a400370294058c06500c9015c05ac0588103020c02cc087814e008e01b4056807702b00454088811a02580534069814001240574034015e02ca05580b4016902b4023007a80e3⟩, ⟨0x37579a208003941780b7050024c0c201f,33,0x14a029005900b50161006e058c039016c02d005000818106029c011c036808c01ea038c056807702b0056808d012c029a034c0ae816900d005780b28156⟩, ⟨0x1bab08003941780b7050024c0c201f,67,0x6c00b80dc002c014801b00db008202a40258161026e02a004c8164014800ec04e007200f202b8065014c01d80528066814801a003080a2014102da034c0ae8169025c04b0092811f022a05340748103016605080a18149029603a8088814e008e01b4056807702ac05600ad006800ca0578046010601ea038c07c8165⟩, ⟨0xd4d05e02300e805c02c01520a4050024c100079033818406e01f,18,0x99813901b2036c06e80370134058c04e004700da023007a80e3028205100a40072⟩, ⟨0x37adba9d3605f82000f807283801780b8054828013209304001f40ce06101f00dc06201f,16,0x2c4035000e80f7003604e80a781610118041807a80e300d005000a08144⟩, ⟨0x3753a9a08c04001f80f807403941c00bc05c02a414009304001e40ce06101f00dc06201f,31,0x2801780000052000c010800b007600c801b8170024204bc0690127025805bc01000de008e01b404600f501c601a007c8013028205100a40072⟩, ⟨0x10007403941780b7050024c0c201f,47,0xdc01d817000f804a809780d202a4046408b011a02e205740818106029c01b404600f501c602b403b815602b401a00af00f902ca03bc06881580282051005900be018e032c08a00eb0222030c0a4014a01da05b807700b3⟩, ⟨0x8003941780b7050024c0c201f,56,0x2a20044007809b006a019000f00e100ec026808700c5027a04d809880e401f803f8073011002e402c80a080be0026030c0a200c70290032c0a500d1022803b40b700e701d003ac077008c0206041807a80e3022202cc0a700ad00ee05580ac006802bc017807c8165⟩, ⟨0x6f5f4d99a2050826412603e01b80c404001f,21,0x15001000240000005007c007400d804201be03d001000de0118041807a80e30280047008f8013⟩, ⟨0x6f5f3440f807502a413009304482000f006101f00f006e01f,23,0xb401d00290070002c00601670020011c036808c01ea038c08d0124002605200a500ec02a603ac0190037⟩, ⟨0x19a208c026012606102480dc04000a,7,0x4801c806d011803d40718037⟩, ⟨0x1bd7cd103e01ca0e005e02e01520a104982000f006101f00dc06201f,37,0xf301b4043409f013c01e204ec09c8136026a036c07e009802ec05d40ba001302900528076015301ce03a007000e501d60444087804700d00194046010601ea038c07c811a⟩, ⟨0x6eac2000f107403941780b8054824c100079035818407c01f,8,0x2b20248024808c01ea038c098014d⟩, ⟨0x37579a208003a01ca0bc05c02a414209904982000f206101f00dc06201f,42,0xae00cf026603c409c813601b6037404c809c00e402b80bc00c6019003280a600ec029400780a4001b02e8037c07000e501d60418059814b01d4011c04600f501c601a007c8140022a0444096014d⟩, ⟨0x334411e08c030414207903080f8070037018808003e019,10,0x8015000e00380010018001a00b001d8032⟩, ⟨0x1babcd104001f00e507002f01700a9050824c10006101f00dc06201f,27,0x14c04d80440096026405300fc008405e40ba00f4006e05e80bb8125023e04680a68106029603a8088804700da023007a80e3⟩, ⟨0x1a9a0bc03a01780b805802a414809904982000f207603381840b0038,10,0x9b00db01e20374067809a00fa027007000e5⟩, ⟨0x5e412607603380ec06e02000f807402200a,15,0xc000500090000001408d81210250049c01000de00da023007a80e3⟩, ⟨0x1a9acd103a01780b8054829014209904982000f206703080dc06201f,26,0x9c013201b6038806e80a5013405f004e017d003a006c02100df01e80418023806d011803d407180680280004c0a40072⟩, ⟨0x66882300c105082000f207603080f8070037018808003e019,4,0x23c04ac0bd0163⟩, ⟨0x33440c105082000f206703080f8070037018808003e019,9,0x7d00d804a8018811902fe00ec0190072⟩, ⟨0xcd104001f00e507002f01700a9050824c10006101f00dc06201f,31,0x31400f00fe003605f806f8037030002c805f00c1018e032c0a500d1022803b40bd814001b003ac0770106022202cc023806d011803d407180f9⟩, ⟨0x3757b2307403941920b805802a413209304001e40e4038,15,0x29407100790266054009c813601b6037404600f501c6044405980f9⟩, ⟨0x3757b2308003a01ca0bc05c02a412608003c81c80d406102c00f806e01f,21,0x8a009803540ac80bb016a02d803c807100da023007a80e3025804c00a68072015c02cc05f8111⟩, ⟨0x1d00e506c03241780b805802a4126088,13,0xda021a04f0078813b027204d809a80db01c0039408780f9⟩, ⟨0x4001ca0bc05b824c0c201f,66,0x2900170154005802400400038006c06e0184009602a005200a5030600d80c100fd0132058c04e0072015c04b0092811f023403280a6814c01da03b00a500bf029003400610144028206040b9816500d005780ad00e901d6040c08300b30284050c0a4814b01d404440a7004700da023007a80e3015a01dc0ab0158⟩, ⟨0x6f5f6440e004981f40ce05c01f00f006e031014808003e01d,27,0xc00378009013c00000408028000800f40110014007c01a802a805a00400378036808c01ea038c08e0122002605200a500ec⟩, ⟨0xd36047823809302e00f806e031010007c03a011,13,0x1500100024000003e000c007401000de011803d40718013⟩, ⟨0xdd583e01ca0e005e82e012607803080f806e01f,53,0x3f004600e80130043006e053c00d018702ae06180a301470164052002280be02940108056014001d805040af815301a003ac07700d701bc03600598149029603a808880f60126047008f804f024805340368089008e02440698105020c023007a80e3⟩, ⟨0x3757a3f0f804001d80e807282e81600af054024c0fa07b03901a80cc031,24,0x202040806a80bc0104019803f81470290052807600ae016803b804600f501c602cc0878115029a044406400eb⟩, ⟨0x1b24d3705e017a0a804981f40f6079033818406e02c,16,0x2a80170051007e011a01f0039006d020004100830091011803d407180cd⟩, ⟨0xdeb899c1d209304001ec0f207401f00e004001f,7,0xd0017007e014c02e408f812c⟩, ⟨0x37579a213384001f00e505e82e015009303080f806e01f,56,0x2c204fc01b818902c0018002c818b0290052807600ae0314051402f811300c2031006400850108023c022804201d602cc0a4814b01d4040007b01040126025408a8111023404b0097004f024805340368089008e0248048808c019a062005680d3020a041807a80e3⟩, ⟨0x1bab13384001f00e505e82e015009303080f806e01f,33,0x7e00b801c805700ca029803b00a5014800b005100a0818c016605240a580ea00da0454088812c029a0248048808c019a062005680d3020a041807a80e3⟩, ⟨0x1bab07e03e01d40ba056024c0f2066032018407c03c01b80a003e01d,36,0x14001e004700670102006403f8187029005140a5005f01d8018405700850108023c02281150238047c096012e009e04900a6806d008e0248048808c01ea038c06680d3⟩, ⟨0x37560fc07c03a81cc0ba056027012607903301900c203e01e00dc05001f,18,0x5700ca01d805280a40144028201080c700b1022a0534049009101a6023007a80e3⟩, ⟨0x6eac2000e505b824c0c201f,66,0x43013f013a04dc06a805201f0020c054804b01f602a005d8155014803b00a5016f016c02e403f00c800f801c805c00b7031e01780c680cd01240620048812e0258049408d00d3029a03a407581030166043c0750111029c011c03680ad00ee05580ac008901f4041408000f60208024c04a8185020c023007a80e3⟩, ⟨0x100079033810407c03c01b80c0052020,4,0x246056c027806d⟩, ⟨0x6f5f7540f8075024c0d006703080f807803b01b80c804001d,15,0x9001580a100fc028c038812c00da024004600f501c601c806880ee⟩, ⟨0x37540fc07c03a81c0093033818407c03c01b80a403e01d,43,0x27c01400a7006600880408030023600f00908128024e01f802280ce01a4064801f006a00b4064402a805c01ce03a407400eb008e01b407781140120023007a80e30180030c0a4014a01da01c806880ee⟩, ⟨0xdd4edf353414107e03941700b0054829014009303c818406e01f,20,0x1fc05bc0628129023001ec091806d0120023007a80e300e402c805f01110186052007700b3⟩, ⟨0x1baa0bc03f01f00e505c02c01520a4050027012606101f00f006e01f,51,0x53c00d0051030e01f40428045019c04b408d811d01a4045c08b011a02de03f004d009c01ae037806c00c0028001080a0814400e402c805f00c3029002cc0278194018e032c08a011101d6052807680ef00da011c04800d101dc023007a80e3⟩, ⟨0x2000e505b824c0c201f,68,0x5800c80288037029e00680c38085008a033808c812d02360474069012a0250049c0960195009e065002c81930084050005900c0028202f80618144018e052004800cb0294034408a00ef01da064004a809301ec041407d0089030a056007580ee01ae037806c0103020c0444059814e008e01b404600f501c602b403b8156⟩, ⟨0x1b52078039415009303901a80cc031,17,0x14800b2052802d80ec017802b805a00ee011803d407181110166043c06400eb⟩, ⟨0x1bab078039415009304001fc0fa06a03080f806e01f,24,0xb401640a4014a01d803180370162032e04540888050024801b4023808c01ea038c064008b009804c00a680eb⟩, ⟨0x6eac1f20e505b824c0c201f,52,0xdc02ec05700ec029405200a20141008403c002280ab00a6029409a007501e403fc07c81980116013006980d50094041c085010b0224038007281030166053802380ad00ee055806b0094012e02580cb008c020c03d4071811502220494098014d⟩, ⟨0x1bab08083e01d409303c019c0c203e01b80c005201f,23,0x42005d00d3009a01180770106008e01b404600f501c60480092014d0196030c0a4014a01d8054c0758055⟩, ⟨0xdd584041f00ea054024c0f006703080f806e01f,26,0xb100d301aa042008480ba00b401980cd005901dc023008300f501c60358098014d0196051c0618148029403b00a980eb⟩, ⟨0xdd584041fa0f8075024c0f006703080f806e01f,20,0xdc013005d00d502100430077010601ea038c06b0130029a032c0618148029403b00a980eb⟩, ⟨0xdebec8b3a00e505c02a414009304001fc0fa06703080f806e01f,23,0x53c01b801a02cc0074039816201ae037806c0130028005040a4014a01d80140092006d008e023007a80e3⟩, ⟨0x7c03a01ca0e006482f01700b00548260126088,8,0x1e604f80c2013901b6039c07400f9⟩, ⟨0x3e01ca0e006482f01700b00548260126088,2,0x7e019e⟩, ⟨0xdd584041f00e507002e012607803080f806e01f,49,0x19f013005d80ba814f0034007805d010901aa0674028008701a606700cd80b2017c004c06181480294050006580ec0282057c0a980d001d603b806b80de01b00444059804700da035804a0097012c023008300f501c60468092014d⟩, ⟨0x1babda784041d40e0054024c0f206101f00dc06001f,37,0x5600c6017405e00c8004a022804580740098035402501080218034c031008800a801ac015004e008c013c07581060292052c075004700da023007a80e301ac0490098014d⟩, ⟨0x1b52078039415009303801a80cc031,4,0x19802f40cb8111⟩, ⟨0x3757a6c080839415009303c81a80cc06101f00dc06201f,21,0x8000e8013006980d5021004240d1005a00cc01640a3808c020c03d407180d6022a0444098014d⟩]
def os : List (Nat × Nat) := [(363,0xdd5ec8b34410007282f016e0a004981980c201f), (364,0x6eaf34410007282f016e0a004981980c201f), (365,0x37579a208003941780b7050024c0c201f), (366,0x1bab08003941780b7050024c0c201f), (367,0xd4d05e02300e805c02c01520a4050024c100079033818406e01f), (368,0x37adba9d3605f82000f807283801780b8054828013209304001f40ce06101f00dc06201f), (369,0x3753a9a08c04001f80f807403941c00bc05c02a414009304001e40ce06101f00dc06201f), (370,0x10007403941780b7050024c0c201f), (371,0x8003941780b7050024c0c201f), (372,0x6f5f4d99a2050826412603e01b80c404001f), (373,0x6f5f3440f807502a413009304482000f006101f00f006e01f), (374,0x19a208c026012606102480dc04000a), (375,0x1bd7cd103e01ca0e005e02e01520a104982000f006101f00dc06201f), (376,0x6eac2000f107403941780b8054824c100079035818407c01f), (377,0x37579a208003a01ca0bc05c02a414209904982000f206101f00dc06201f), (378,0x334411e08c030414207903080f8070037018808003e019), (379,0x1babcd104001f00e507002f01700a9050824c10006101f00dc06201f), (380,0x1a9a0bc03a01780b805802a414809904982000f207603381840b0038), (381,0x5e412607603380ec06e02000f807402200a), (382,0x1a9acd103a01780b8054829014209904982000f206703080dc06201f), (383,0x66882300c105082000f207603080f8070037018808003e019), (384,0x33440c105082000f206703080f8070037018808003e019), (385,0xcd104001f00e507002f01700a9050824c10006101f00dc06201f), (386,0x3757b2307403941920b805802a413209304001e40e4038), (387,0x3757b2308003a01ca0bc05c02a412608003c81c80d406102c00f806e01f), (388,0x1d00e506c03241780b805802a4126088), (389,0x4001ca0bc05b824c0c201f), (390,0x6f5f6440e004981f40ce05c01f00f006e031014808003e01d), (391,0xd36047823809302e00f806e031010007c03a011), (392,0xdd583e01ca0e005e82e012607803080f806e01f), (393,0x3757a3f0f804001d80e807282e81600af054024c0fa07b03901a80cc031), (394,0x1b24d3705e017a0a804981f40f6079033818406e02c), (395,0xdeb899c1d209304001ec0f207401f00e004001f), (396,0x37579a213384001f00e505e82e015009303080f806e01f), (397,0x1bab13384001f00e505e82e015009303080f806e01f), (398,0x1bab07e03e01d40ba056024c0f2066032018407c03c01b80a003e01d), (399,0x37560fc07c03a81cc0ba056027012607903301900c203e01e00dc05001f), (400,0x6eac2000e505b824c0c201f), (401,0x100079033810407c03c01b80c0052020), (402,0x6f5f7540f8075024c0d006703080f807803b01b80c804001d), (403,0x37540fc07c03a81c0093033818407c03c01b80a403e01d), (404,0xdd4edf353414107e03941700b0054829014009303c818406e01f), (405,0x1baa0bc03f01f00e505c02c01520a4050027012606101f00f006e01f), (406,0x2000e505b824c0c201f), (407,0x1b52078039415009303901a80cc031), (408,0x1bab078039415009304001fc0fa06a03080f806e01f), (409,0x6eac1f20e505b824c0c201f), (410,0x1bab08083e01d409303c019c0c203e01b80c005201f), (411,0xdd584041f00ea054024c0f006703080f806e01f), (412,0xdd584041fa0f8075024c0f006703080f806e01f), (413,0xdebec8b3a00e505c02a414009304001fc0fa06703080f806e01f), (414,0x7c03a01ca0e006482f01700b00548260126088), (415,0x3e01ca0e006482f01700b00548260126088), (416,0xdd584041f00e507002e012607803080f806e01f), (417,0x1babda784041d40e0054024c0f206101f00dc06001f), (418,0x1b52078039415009303801a80cc031), (419,0x3757a6c080839415009303c81a80cc06101f00dc06201f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 363 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x21610ac82a40f20290087e83ed1e58f247883ad1cd8e4070637f1bd8de46ea36c1b50d9c6ca3621af0d7069633a19c0cdc66432e1918c086002ff1690b4457c2b814609d04de23210f07fc3fc1fa0f4875434c1a00bb05ac2bc14909f023c11807102c8158010003 else (if page<2 then 0x38f1c10dfc6f83779bb0dd66ea3731b7cdb06d43691b44d9c6cc3659ae4d6c6863421a0ccfe66d3339980cb665731d9818c005f72fb1770bb05d72e11700b645b02c915d4ab254027f13f09e44de26d136499a4c926393009784b925912bc91e48d23e11d4884437 else 0x50ea86d426a1250728314129fc4fba7c13de9e64ee270937e9b64d9a6c93609964b0250d28493f49f24f1264929488a42d1fe8fe46d234d1a0831416205502680d3e39f0cf827bf3de9ec0f567aa3d41e84f3e79a3a81d38e927463a11cf8e7a73c39d1ca4e4a722)) else (if page<4 then 0x71f38f5c6ae3270037b5bc8dd06dbb61dabcd3769b338d9c4ce066eb3719b4cd966bb3599aacd4669b335996cc165bb2d5964cac6392f8d768bad5c42de16eeb295582a95544aa154f2a754f4a7753929bd4d8a5c52da9694b0a52528a90147ea36517a8b5442a1e else (if page<5 then 0x8f7471a3871a88cf46522fd17d8be45ee2f51648ad45662af13289644ae24d11e88ec47223511988c43e61f10b5858c2a214509b844421e10508183e41d20e5070837c1ba051027809c04601b00c804bd3de70f1978c3c5de2cf1578a3c31ddceda75bba5dd0ce5d else 0x4e7e73d39d9cdce6a73338a9c4ce1a7093839c04dfe6ed3729b5cda26cb3619abcc365d32e89664ade53726392d495e489239916c8b2455228913489244722190fc872437219))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 14, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 334) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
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
theorem origin1Pg334 : ∀ k : Fin 3, 4677 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 4730 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (334+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 337) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg337 : ∀ k : Fin 1, 4730 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 4781 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (337+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 338) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg338 : ∀ k : Fin 2, 4781 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 4824 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (338+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 340) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg340 : ∀ k : Fin 2, 4824 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 4875 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (340+k.val)-4824) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 342) : 4824 ≤ seedRef (i) ∧ seedRef (i) < 4875 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-4824) := by
  have h := origin4Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4824 ≤ i) (hi : i < 4875) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4824+(i-4824)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-4824) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg342 : ∀ k : Fin 1, 4875 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 4926 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (342+k.val)-4875) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 343) : 4875 ≤ seedRef (i) ∧ seedRef (i) < 4926 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-4875) := by
  have h := origin5Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4875 ≤ i) (hi : i < 4926) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4875+(i-4875)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-4875) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg343 : ∀ k : Fin 5, 4926 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 4976 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (343+k.val)-4926) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 348) : 4926 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-4926) := by
  have h := origin6Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4926 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4926+(i-4926)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-4926) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg348 : ∀ k : Fin 15, 4976 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5024 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (348+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 363) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5024 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-4976) := by
  have h := origin7Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5024) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-4976) := by
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5024, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs340 : i < 340
  · by_cases hs337 : i < 337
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
    · by_cases hs338 : i < 338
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
  · by_cases hs343 : i < 343
    · by_cases hs342 : i < 342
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
    · by_cases hs348 : i < 348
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
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<5024
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5024 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5024) hj
    change Sat f (wantedMask (i-5024))
    rw [q]
    exact outGood f good _ hj
