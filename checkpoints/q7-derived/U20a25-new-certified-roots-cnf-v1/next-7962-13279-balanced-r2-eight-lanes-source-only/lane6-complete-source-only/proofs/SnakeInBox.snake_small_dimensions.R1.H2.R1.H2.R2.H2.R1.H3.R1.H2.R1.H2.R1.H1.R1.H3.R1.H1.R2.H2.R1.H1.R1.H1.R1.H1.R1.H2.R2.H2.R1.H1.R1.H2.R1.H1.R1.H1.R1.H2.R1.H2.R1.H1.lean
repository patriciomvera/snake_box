import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x4700b803c010007403400c, 0x18804401e00d, 0x26807402200d, 0x47807c02000f806802c00e, 0x65d8120010, 0x2080c405a011, 0x388104062011, 0x308144092011, 0x1bd702d80f807803b019008003a014, 0xea015, 0x4780bc03e010007c034016, 0x1bd702d80f807803b019008003e016, 0x4780ba05b01f008003e016, 0x12e017, 0x6688130018, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x2d807c03a01b, 0x2d80ec03e01b, 0x5f010007d03a017007601b, 0x1ec07601b, 0x334410005f02e01600a004d025011801c, 0x668813801c, 0x3081740aa01d, 0x3e81840ba01d, 0x674013c01e, 0x30817c09e01f, 0x30817c0ae01f, 0x3f81840be01f, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xce808c01ec0c105f02f016e0a90500248062021, 0x364409004581c406202c, 0x67f015802c, 0x38810406202d, 0x7602d, 0xd2067f415c02e, 0x38810406202f, 0x608104072031, 0x60810407a031, 0x60810407e031, 0x608204082031, 0x12505801c006102d81600a0031, 0x162031, 0xec06e033, 0x380076033, 0xea033, 0xdb03d817c0b805b82c812c036, 0xdb03d817c0b805b82c814c036, 0x4ce036, 0x6eac2fc0fe03c81ac082037, 0x5e0100079034019c0b0037, 0x3c81dc0ce037, 0x5b829c12e037, 0x6eaf6460fc07502000f20720320160082038, 0x5e00fa0790340160082038, 0x5e01000790328160092038, 0x5e010007903a019c0b0038, 0x2f008003c81cc0b0038, 0x6eac1f808003c81d80d0038, 0xd37690417403a, 0xd603b, 0x3f81f40f603b, 0x5f010007d03d01d00d803c, 0x5f810007f03d01b80bc03e, 0x494040, 0x5e010007903a01a00b0041, 0x5f010007d03601940b8041, 0x37560fc04001e40d6041, 0xd4e69b4190048, 0x69bc190048, 0x3c81640aa049, 0x36fa0f807901640aa049, 0x3c81640ae049, 0x3649ac903c81680b2049, 0x3c81840b2049, 0x3c81a40b2049, 0xd646a6c19804c, 0x6a7419c04e, 0x1b22d6381680ac054, 0x1b24d6481680ac054, 0x35edac706b03500ac054, 0x3c81840b2055, 0x1e40ea055, 0x1b7f0fc04001ec0f405c01840b2057, 0x3c81dc0ce057, 0x2f008003c81d80d0058, 0x7081840ba059, 0x7081840be059, 0x1b2059, 0xd926bdc1b405a, 0x7081840be05d, 0x1ba05d, 0x1be05f, 0xf3075038010c060, 0xd91038010c060, 0x69bc1c0060, 0x998494060, 0x8083841b2061, 0x8083841ba061, 0x8083841be061, 0x6d4b6460ea03901a80cc064, 0x1b7ed3781a80cc064, 0xda76c840cc064, 0x1b40d2065, 0x3c81c40d2065, 0x1e40ea065, 0x1ca065, 0x36460ea03c81d40d4066, 0xda76c841cc066, 0x3f81c40de067, 0x1ce067, 0x6d4b6460e607201e40e2069, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0xdbf6c841d40e906482a40e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x36460f807501e00e406a, 0x1b2307c03a80f006a, 0xdbe6d3c1d406a, 0xd37024810c06b, 0xda96c8c1e606b, 0x36fdb2307503a4152070, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xf6073, 0x1e6073, 0x34de073, 0x6c8b58e073, 0x1f40f2075, 0x1b2307c03c81d4078, 0x6b241f0078, 0xdd56c841f0078, 0x6dfc1f0078, 0x3f40fe07e03ec17407a, 0x9281f607b, 0xdd587f02000f307082f013a07c, 0x6eac3f8100079833417807c, 0x6eac3f8100079837017807c, 0x6eac1f807c, 0x1fa07d, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6520114086, 0x2000c105e02dc1600a004f8258124086, 0x69b0124086, 0x38c0d6067032018e086, 0x3640086, 0x6601700a004c8258128088, 0x6601b00b80500264128088, 0x3300d8050026412c088, 0x4001d00c105f02f01700b00548290140088, 0x6a01700b00548298148088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x548264122089, 0x4c825c12a089, 0x6482a4132089, 0x54829c14a089, 0x11a08b, 0x11e08b, 0x13608b, 0x33c0e106f02dc13e08b, 0x15a08b, 0x15e08b, 0x17608b, 0x19608b, 0x1d608b, 0x4500f206d03581a8092, 0x4600f206d03581a8092, 0x65db292092, 0x6601b00b8050026412c094, 0x8841e80bc05c02c8148094, 0x354132095, 0x14a095, 0x166095, 0x1ea095, 0xdb03d817c0b805b82c814c096, 0x5b827c132097, 0x6b82dc132097, 0x5b82cc14e097, 0x7083641aa099, 0x7c83841b2099, 0x8741f40de06e036c19409a, 0x49609a, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x1660a5, 0x1ea0a5, 0x8741ec0ee074039c18c0a6, 0x7382dc1520a7, 0x7e02000f907283601700a9, 0x7883a41920a9, 0x7c83a41ce0a9, 0x43a0f207883a81d20a9, 0x36fdb2307883a81d20a9, 0x7c83c41d20a9, 0x1b4ed9083e41d20a9, 0x45210007f83f41e40f107503a01a00b0, 0x1e60b3, 0x3041720b7, 0x3f010007c83cc1b00b8, 0x7f02000fd07a03b01b80bc, 0x7f82000ff07b03b81bc0be, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7883841a20cf, 0x7f83c41de0cf, 0x1e60d5, 0x1e60d7, 0x3f010007c83d81d00d8, 0x8083841ba0d9, 0x8083841be0d9, 0x7e83841ba0db, 0x1e60db, 0x9984940e0, 0x23007903a81cc0e4, 0x1b7ed9183a81cc0e4, 0xda86b1c1e60e4, 0x3b41d20e5, 0x3d41d20e5, 0x1e60e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x7f83c41de0e7, 0x1e60e7, 0xdbf6c8c1e60ea, 0x6eab6460ea, 0x36a60ea, 0xdd56df758e0f2, 0x1ea0f3, 0x6c8b58e0f3, 0x35920f3, 0x37ae11d, 0x37ae11f, 0x37ae161, 0x408179, 0x37ae179, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x438191, 0x448191, 0x452191, 0x45a191, 0x44a199, 0x43a19f, 0x44a1a9, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4601c7, 0x4601f9, 0x4601fb, 0x4601fd, 0x4601ff, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x36ffa6f, 0x358da9b, 0x3591a9d, 0x6c97593ac7, 0x3645ac9, 0x364bb23, 0x37adbab, 0x4600f207503a41920a9, 0x17e04001fc0fa07103380f8076037, 0xdd4edf3642101070830410007c03c81d80ce058, 0x1bd704001fc0f205b01f00f0076037, 0x33c0ff07082dc13e08b, 0x1a400458104062011, 0x1b2307803a80e006a, 0xda76c842020f807503841820ba05702b00f0072035010406e031, 0xce808c01ec0c105f02f016e0a90500248062019, 0xf605f02e016e0b00548280132087, 0xc802c01520a004c824411c08c, 0x46010007e83c41d00e507083201780a4, 0x3755a41ce808c02000f606082f81780b705802a414009904902000e003e01e00e0058020, 0x19d00db06a023c11c08003d81d00be05c02dc1600a9053028013208b01f00ec040011, 0x19a208f047013209504580f8076037018808003e011, 0x1bd7ce808c02000f607903841820be05e02dc1600a004c825812408601f00f0076036, 0xd91674046010007b03c41c20c105f02f016e0a905002480fa031, 0x1b22ce808c02000f807b03841820be05e02dc1520a004901f40b0031, 0xce8088423c11c08003d01820bc05b829c1480a004c824810c03b01b80c4040011]
def ts : List Step := [⟨0x19d011804001fa0f607903841820be05e02dc1520a70500248076031,50,0x6800e301ba027005700a1016402c405c80b8024a04a007380c001c0031008480ac020403c407901150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a011f019c02bc085800e023c043000f802b⟩, ⟨0xd91674046010007c03d81c20c105f02f016e0a905002480b0031,74,0x40015009e02d002a8053005c00240180056008400cc033803800e401d002280c8022c01c409181290120049c01e0079021c0200088808501de044c04c00ac0154044008680960200040407f810301e203c807a81150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a011f019c02bc085800e023c043000f802b⟩, ⟨0x6c8f3a023008003d81e40e106082f81780b7054829c14009203c8160076031,37,0x3600d604a407000ac018800e807a81150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a011f019c02bc085800e023c043000f802b⟩, ⟨0x19d0110866023c11c08003d01820bc05b82a414e0a004c824810c03b01b80c4040011,6,0x4c80a3016604a001a80ce⟩, ⟨0x1babd9183a81c208003e81e40c205802080f807803b01c008003e016,15,0x2802d8014008600fc0340036006e021804880f201ec00e807a8115⟩, ⟨0x19d011804001f00f6070830417c0bc05b82a414e0a00490160076031,64,0x40001005c002c0134047808d011c04b400c80b7001a01840178031025803c006680ee025601dc01e81090158043404b01020200040407e810301e203c808a8122023600140030004024003f008280be014a02900140026004e00a402080bd014c025008f80ce015e042c007011e0218007c015812a⟩, ⟨0xce808c02000f807b03841820be05e02dc1520a705002480b0031,48,0x144048404e0036018001ac04400e100f601f4088810f0108043801e012e018802b00550122023600140030004024003f008280be014a02900140026004e00a402080bd014c025008f80ce015e042c007011e0218007c015812a⟩, ⟨0x36479d010e86a02f011e08e04001f00f605f02e016e0b0054829814009904582000e005801f00ec040011,17,0x34006001b006680560084032003880770238048c01e80ac008202f40530100⟩, ⟨0x674046010007c03d81c20c105f02f016e0a905002480b0031,73,0x9701ac030c06600e80064019801b006f017000e00700030016c011806000c1014402fc04f808800f603a803e8111021e0210087003c026004bc0950106015802a80820100020203fc08180f101e403d407c01150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a011f019c02bc085800e023c043000f802b⟩, ⟨0x33a023008003d81c20c105f02f016e0a905002480b0031,18,0x7000c7018a033c06d00bb0262041c0560094023e003808f002b019c02bc085810c⟩, ⟨0xdd5ec8b3a023008003801820be05e02dc1520a7050026412408602c00ec062020,49,0x7003a011400c00a20120005404e00e401ce02d406100e00258031005600290082040807e81030008048007e0105017c033805280a4005603c407900f3022a00c406f80bd014c0250057810b021803bc088010d012c017c0888113⟩, ⟨0x6c8b3a023008003d81820be05e02dc1520a00490160076031,62,0x338038006601c8065804500e801cc0640071024604cc0400111010a03bc08980980158044008680960200040407f810301e203c807a81150244046c00280060008048007e0105017c02940520028004c009c0148041003e00c406f8132017a029804a011f001c047801580ce015e042c086003d⟩, ⟨0x1babd91e74046010006082f81780b7054829c14009904902180b003b01b80c8062020,45,0x36010401dc00780e701cc01ac008001501c0006405a80ee012a04b001a80c4015800a401380260050010405e80a6020403f40818004024003f008280be019c02940520094015e00ac085810c01e203c808a803d⟩, ⟨0x33a023008003d81820be05e02dc1520a00490160076031,48,0x194048c0980135023804d0016803d0158040008080ff020603c407900f5022a048808d8005000c001009000fc020a02f805280a40050009801380290082007c01880df026402f40530094023e003808f002b019c02bc085810c⟩, ⟨0x3757a6fce807f82000f607883a01c00c105f02f016e0b0054829c14009904902000b0020,43,0x35c068804e0126006800e005d003c001c02300a201380064060009501c200d406200ac0008048007e0105017c029405200f3022a00c406f80bd014c025008f80ce015e042c086010f00c0044c088810e⟩, ⟨0x19d011804001ec0c105f02f016e0a905002480b0031,69,0x50002e006c00c801d0054007805b8007002a02d802300b30182028805f809f026e01ec03e811202260444030010f021c00f009b0132021402b00550110021a0258080010101fe040c07981150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a011f019c02bc085800e023c043000f802b⟩, ⟨0x19d0110866023c11c08003601820bc05b82a414e0a004c824810c03b01b80c4040011,5,0xb5016004b001a80ce⟩, ⟨0xd91674046010007b03841820be05e02dc1520a70500248076031,65,0x130014006402b8058016e00340308125006204e40430072024c031404800e00252031008380980158040807e810301e203c807b01150244046c00280060008048007e0105017c02940520028004c009c0148041017a029804a00af0216007c02c8138007a03bc0428110021a025808f800e023c043001580ce⟩, ⟨0x6c8b3a023008003d81c20c105f02f016e0a90500248076031,74,0x680b00016049000c811a01260464016003100c2013c025804900e40120065804500e801f003980c8024604e80400111010a03bc089809801580440086809601fc040008080fd01fe040c07880f2022a048808d8005000c001009000fc020a02f805280a4005000980138029008202f40530094023e0338057810b001c0478086001f0056016409c003d⟩, ⟨0xce808c02000f607903841820be05e02dc1520a70500248076031,60,0x14004c00c808600ee02dc006809001b4049409480c8020e040407b011c027600f4056005800ae0184018813900b203c807881150244046c00280060050009801380290082001009000fc020a029405200fd0206040805f001f017a029804a011f001c047801580ce015e042c0860138⟩, ⟨0x674046010007b03841820be05e02dc1520a70500248076031,69,0x1200b40028028801900a402dc0068077005e015007500cf019a03b806c80de01b004f002c0061006204e408380ac0220043404b01020200040407e810301e203c808a8122023600140030004024003f008280be014a02900140026004e00a402080bd014c025008f80ce015e042c007011e0218007c0158059027000f408a013b⟩, ⟨0x33a023008003d81c20c105f02f016e0a90500248076031,69,0x5100b4011c024800b0032011401600b7001a044401800b6011403c006680d901bc036006500c601920320091813d0238045009d803d0158044008680960200040407f810301e203c808a8122023600140030004024003f008280be014a02900140026004e00a402080bd014c025008f80ce015e042c007011e0218007c0158138⟩, ⟨0x3757a6f12508c02000f107503a01ca0e106082f81780b805802a414009904001e40b2038,20,0x6200d0030803b00ca012c0260044008c0484051009c018001ac07600410108044c088810e⟩, ⟨0x19d011804001ec0e106082f81780b70548280124031,75,0x400000030022003000c80b7001a012800a80b6008c02cc06080a2017e027c06200e0027e021c06d007b00fa044807801130222043c087003c027c041c05600aa0220043404b0100020203fc08180f101e40454091011b000a0018002012001f8041405f00a5014800a001300270052010405e80a60128047c06700af0216003808f010c003e00ac02c8138⟩, ⟨0xd9169b446021d07503a41c00a904301c00d4059,16,0xe4032c0258074008a020008b00c80222017c04280ef02260260088010d⟩, ⟨0x69b446021d07503a41c00a904301c00d4059,12,0x8a012c088807600bc03c004180ca018c032008e0141⟩, ⟨0x19d011804001ec0c105f02f016e0a90500248076031,48,0x284048c09c803d012c02b00810100020203f407f810301e203c808a8122023600140030004024003f008280be014a02900140026004e00a4020801f00b204e001880df028002f40530094023e003808f002b019c02bc085810c⟩, ⟨0xce808c02000f606082f81780b70548280124031,46,0x59809a01380288023004b010e036803d80f002260444030010f021c00f00a1814000b204e008d80060008048007e00fd020a040c05f0107015802a805200a5008202f40530094023e003808f002b019c02bc085810c⟩, ⟨0x1b2107e03e01e40f0075039810007203801a80b0038,11,0xe404300f501200454036807f00e801c803e0080⟩, ⟨0xdd5ec873a019e08083c81cc0e106082dc1160720340160076031,35,0x64053801c00ba0184020003100dc0474036807800fc00dc01f00f801ea02400498115015202a8054002801aa051401e80d401a4034c0130029008202f405300ac⟩, ⟨0x6ea76f9b21080838418208003c81c40d006702c00f8076037,9,0x11701ee024808c00f401ea00d001980d5⟩, ⟨0x1fa07f03f01f608b,5,0x8b011802a805e80a6⟩, ⟨0xd916c8758f9d008083e81e40e6070830416e0a905202801320920458160076031,48,0x15a02c805c00bc0134026c032006300c40184018814700da01e00768089028c01c404f00ff01fa03f807d80fa01f204800500020028a020404280ce005602b005200a5015600a40130028008202f405300d301a40350011803d⟩, ⟨0x3643ac7ce808c02020f207303841820b705482801320920458160076031,22,0x1d00f5006c045403b80eb0292030003580e0015800a40130041017a0298069814801a80354084003d⟩, ⟨0x1b21d63e74046010107303841820b705482801320920458160076031,22,0x1b80f500e0024008a811c01d601d807780e50106052807600ac004c010405e80a601a6034806a003d⟩, ⟨0x6c841fc0fc07c03c81e00ea04001c80e006602c010407803b,17,0x68008400fc01f00f601ea01a80480093022a019c03f807400e401f001e8080⟩, ⟨0x8c02020fa07b039c1c20ca05f02e016e0b00548280134099049024411c08c,20,0x17802b806e00db017402e004d00b60166030404e80ff01fa040007d00f90240028007480c4⟩, ⟨0x674046010107b03841820be05b82a41400990490160076031,36,0x10a053008e00060008053403780e9029600f404c00ac014802940558110021a02580148027008202f405300d301a4052006a00d50128047c01580ce015e042c0860108⟩, ⟨0x6c8b2ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031,32,0x4800840128022028a0534002011b007801e40870111010a044c04c00ac015202a805400a4014a02ac088010d012c010405e80a60128047c01580af⟩, ⟨0x32ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031,23,0x1940348039007400dc08e008601ea01100480115010e03ac0a780ec0158010405e80a60128047c01580af⟩, ⟨0x33a023008083d81c20c105f02dc1520a004c82480b0031,41,0x24004200f00128022021e01d403d00e101c403bc07480e502a0053805480aa015003b00560110021a02580148026008202f405300d301a4052006a00d50128047c01580ce015e042c0860108⟩]
def os : List (Nat × Nat) := [(297,0x19d011804001fa0f607903841820be05e02dc1520a70500248076031), (298,0xd91674046010007c03d81c20c105f02f016e0a905002480b0031), (299,0x6c8f3a023008003d81e40e106082f81780b7054829c14009203c8160076031), (300,0x19d0110866023c11c08003d01820bc05b82a414e0a004c824810c03b01b80c4040011), (301,0x1babd9183a81c208003e81e40c205802080f807803b01c008003e016), (302,0x19d011804001f00f6070830417c0bc05b82a414e0a00490160076031), (303,0xce808c02000f807b03841820be05e02dc1520a705002480b0031), (304,0x36479d010e86a02f011e08e04001f00f605f02e016e0b0054829814009904582000e005801f00ec040011), (305,0x674046010007c03d81c20c105f02f016e0a905002480b0031), (306,0x33a023008003d81c20c105f02f016e0a905002480b0031), (307,0xdd5ec8b3a023008003801820be05e02dc1520a7050026412408602c00ec062020), (308,0x6c8b3a023008003d81820be05e02dc1520a00490160076031), (309,0x1babd91e74046010006082f81780b7054829c14009904902180b003b01b80c8062020), (310,0x33a023008003d81820be05e02dc1520a00490160076031), (311,0x3757a6fce807f82000f607883a01c00c105f02f016e0b0054829c14009904902000b0020), (312,0x19d011804001ec0c105f02f016e0a905002480b0031), (313,0x19d0110866023c11c08003601820bc05b82a414e0a004c824810c03b01b80c4040011), (314,0xd91674046010007b03841820be05e02dc1520a70500248076031), (315,0x6c8b3a023008003d81c20c105f02f016e0a90500248076031), (316,0xce808c02000f607903841820be05e02dc1520a70500248076031), (317,0x674046010007b03841820be05e02dc1520a70500248076031), (318,0x33a023008003d81c20c105f02f016e0a90500248076031), (319,0x3757a6f12508c02000f107503a01ca0e106082f81780b805802a414009904001e40b2038), (320,0x19d011804001ec0e106082f81780b70548280124031), (321,0xd9169b446021d07503a41c00a904301c00d4059), (322,0x69b446021d07503a41c00a904301c00d4059), (323,0x19d011804001ec0c105f02f016e0a90500248076031), (324,0xce808c02000f606082f81780b70548280124031), (325,0x1b2107e03e01e40f0075039810007203801a80b0038), (326,0xdd5ec873a019e08083c81cc0e106082dc1160720340160076031), (327,0x6ea76f9b21080838418208003c81c40d006702c00f8076037), (328,0x1fa07f03f01f608b), (329,0xd916c8758f9d008083e81e40e6070830416e0a905202801320920458160076031), (330,0x3643ac7ce808c02020f207303841820b705482801320920458160076031), (331,0x1b21d63e74046010107303841820b705482801320920458160076031), (332,0x6c841fc0fc07c03c81e00ea04001c80e006602c010407803b), (333,0x8c02020fa07b039c1c20ca05f02e016e0b00548280134099049024411c08c), (334,0x674046010107b03841820be05b82a41400990490160076031), (335,0x6c8b2ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031), (336,0x32ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031), (337,0x33a023008083d81c20c105f02dc1520a004c82480b0031)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 297 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3c39dc4ee07673a59d18e8273a39b1cd4e4471b38c1c44df46ef3769b3cd986c535b1aacd546a73521a68cdc6693239908c7262d2a114d4a684fe27c13d89b24bc25b927092e469234117c8a845321e8f947903921c80e3470c3581928c746262e8142899c4c624a else 0x546aa254faa7c53da9a14c4a5a52ba9594a4a51527a931494a4451d28cd44ea2050f2869420a0f500a7ed3e69ef4f727b13aa9cf4db26d53549a04cb25fd2e29654b1a5752a294a49c24b922c914489a35914286c434a19d0ca862430a1490a27ee3f21f80fb279a) else (if page<3 then 0x7183859b76db56d636a1b0ad7b6bc35b1ac8d5e6aeb561a7ed3a67e33e99f0c3a61cb0e186ec3661ab0cd85cc2d600affd7f6bf35ec2f497a0bcf5e5af19788b0e5852c015feaf4572ab915c6ae156f2b755b4acf562aaf9578abb55d2aa153aa9a54caa55522a8e else (if page<4 then 0x8f1c73e37f1b68dac6d23651998c9c64a30b17f8afc3be1d10ad856429e14d08e846c23210307f83cc1e20ef073838c1be0d706982ec12208903b81d40de069027801bfe5ef4f797bc3dddec0f5279abc6de24ef27563aa9d50ea77533a69d18e6672d3951c98e45 else 0x13bc9ddceea7733b79db4ed67593a89d3ce926ef36d9aacd4a6a33279654b2655329e94c4a525272929484a3e51b28193fc9d64df269931c82a3fb1fc8fdc7ea3f31ed))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4778 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4778 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4778 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4778 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 22, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4778 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 278) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4778 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4778) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u25Bank11105) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg278 : ∀ k : Fin 2, 4778 ≤ seedRef (278+k.val) ∧ seedRef (278+k.val) < 4855 ∧ seedMask (278+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (278+k.val)-4778) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 278 ≤ i) (hi : i < 280) : 4778 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4778) := by
  have h := origin1Pg278 ⟨i-278,by omega⟩
  rw [show 278+(i-278)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4778 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-4778) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4778+(i-4778)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-4778) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg280 : ∀ k : Fin 1, 4855 ≤ seedRef (280+k.val) ∧ seedRef (280+k.val) < 4917 ∧ seedMask (280+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (280+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 280 ≤ i) (hi : i < 281) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4917 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4855) := by
  have h := origin2Pg280 ⟨i-280,by omega⟩
  rw [show 280+(i-280)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4917) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg281 : ∀ k : Fin 5, 4917 ≤ seedRef (281+k.val) ∧ seedRef (281+k.val) < 4990 ∧ seedMask (281+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (281+k.val)-4917) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 281 ≤ i) (hi : i < 286) : 4917 ≤ seedRef (i) ∧ seedRef (i) < 4990 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4917) := by
  have h := origin3Pg281 ⟨i-281,by omega⟩
  rw [show 281+(i-281)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4917 ≤ i) (hi : i < 4990) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-4917) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4917+(i-4917)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-4917) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg286 : ∀ k : Fin 11, 4990 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 5053 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (286+k.val)-4990) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 297) : 4990 ≤ seedRef (i) ∧ seedRef (i) < 5053 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4990) := by
  have h := origin4Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4990 ≤ i) (hi : i < 5053) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-4990) := by
  simpa only [show 4990+(i-4990)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-4990) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5053, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs280 : i < 280
  · by_cases hs278 : i < 278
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
  · by_cases hs281 : i < 281
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs286 : i < 286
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<41) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<41) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State5]
  by_cases h : i<5053
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5053 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5053) hj
    change Sat f (wantedMask (i-5053))
    rw [q]
    exact outGood f good _ hj
