import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6f5c0e8038016809000c004, 0x6f5c1d20a90498168022004, 0xc8044012005, 0x16804401a005, 0x4ce14008c02000e204101e0064022005, 0x23805c0208074022005, 0x6402a005, 0xdeb821808c02600b0038010007, 0xc8044012007, 0xf804401e007, 0x334411804c024c0b003801b8080014008, 0xcbb04401200500180080018008, 0x4400a0030010004401c008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0xcd1046013005801c0080028008, 0x4600b0038010006402c008, 0x2c806402a009, 0x112009, 0x42206a01d00b805800a, 0x1a00b, 0x220050018008002200b, 0xd600b, 0x69bb3a200b, 0x34d800b, 0x49411901e00e804001e00e805002200c, 0x24a08e01c80ac05401e00e804001e00e805002400c, 0x4700b803c010007403400c, 0x6f5c0d803c01800b404800c, 0xa603300d805c028013408800c, 0x16807402200d, 0x1b405a00d, 0x11a00d, 0xfc05e00f, 0x11e00f, 0x67402800c105082000c204101c00dc060010, 0x65d8120010, 0x17003c81c40d006703080c005e011, 0x30814409a011, 0x3881840a2011, 0x126013, 0x4600b0038010006402c014, 0x4700b80410100074034014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x4a015, 0xea015, 0x5b80fc06e017, 0x99c07e017, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x3a81c00d8030010403c019, 0x308164092019, 0x5e010007903b019c092019, 0x3c81640aa019, 0x3c81640ae019, 0x364409303081680b2019, 0x3c81840b2019, 0x5f010007d03a016c07801b, 0xce804001820bc05b82c0140096048021803c01c, 0x19d0060828403c01c, 0x334410005f02e01600a004d025011801c, 0xcd106701780a004d025011801c, 0x668813801c, 0x3081740b601d, 0x3e81740b601d, 0x3e81840ba01d, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0x12505001c008001d80e0060020, 0xb0038010006102f01700a0020, 0x60810407e021, 0x1b405a025, 0x5b80fc06e027, 0x152029, 0x1a6ece880e805c02c, 0x1a42ce882ec05c02c, 0x3881b409a02d, 0x3e81c40da02d, 0x15a02d, 0xd2067f415c02e, 0x68f815c02e, 0x2080fc06e02f, 0x5c010007103601a00a0030, 0x60810407e031, 0x5b80fc06e033, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x99816e037, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0xd3668fc17403a, 0xd37690417403a, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60810407e03d, 0x60820408203f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x37560fc04001d00d6041, 0x6082c4142041, 0x6082f4142041, 0x18a045, 0x1a40ce047, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x3c81840b2049, 0x3c81a40b2049, 0x5e010007903b019c0c2049, 0xd646a6c19804c, 0x7081840b2051, 0x1ac606702400c2051, 0x35edac706b03500ac054, 0x3c81840b2055, 0x3c81840b2057, 0x7081840ba059, 0x35edac704981e40c2059, 0x1b2059, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1ec0be05b, 0xe605b, 0x1be05f, 0x1b2407002180e6060, 0x1b24d638380126060, 0x998494060, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x1ca065, 0x3c81c40d2067, 0x1dc0de067, 0x36460f007501c80e006a, 0x36479d107c03a80f006a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x34d806b, 0x1da06d, 0x36fdb2307503a4152070, 0x1b7d07c03c80f0072, 0x6dfc1e4072, 0xd926b1c126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x21d05f02b814009f04d0258120086, 0x23105c02c01520a60520260120086, 0x38c0e606b033818e086, 0x126087, 0x6a01700b00548298148088, 0x6a01d00b805802a4148088, 0x7201d00d80648318188088, 0x7201d00d80680324188088, 0x6482a4122089, 0x5882a414e089, 0x68832418a089, 0x49421d05f02e814009f04e025811c08a, 0x43a0ea05d02b815808a, 0x43a0ea06082f415c08a, 0x12608b, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6782bc13e08f, 0x60828413e091, 0x6082c4152091, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x6781bc0be050027c134096, 0xdb03d817c0b805b82c814c096, 0x8741f40be05e02ec16409a, 0x49609a, 0x60828413e09d, 0x70830414209d, 0x30417a09d, 0x70830414209f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x8c01e80ec07403941880a4, 0x5b82bc1520a7, 0x6082c415a0a9, 0x6082c415e0a9, 0x1a6c06082e81620a9, 0x7883041620a9, 0x7483941920a9, 0x1a6ece882e815c0ac, 0x7c02000f107603a01a00b0, 0x3041720b7, 0x30417a0bb, 0x7f83f41f60bb, 0x3f41820bd, 0x4940c0, 0x7283341920c5, 0x3d41ca0c5, 0x68833c1920c7, 0x7883841a20c9, 0x7701f80e006e83681a80cc, 0x3ec0fe07c03dc1cc0d6, 0x8083fc1ee0df, 0x8083fc1f60df, 0x9984940e0, 0x1ce0e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3f41ea0e5, 0x6eab6460ea, 0x37ae111, 0x420119, 0x42a119, 0x37ae119, 0x37ae11d, 0x428141, 0x37ae141, 0x37ae14d, 0x37ae161, 0x37ae171, 0x428179, 0x37ae179, 0x37ae17d, 0x44219d, 0x45a19d, 0x43a19f, 0x4401a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4501c1, 0x43a1c7, 0x45a1c9, 0x4421dd, 0x4401f1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x33f99d1, 0x34d99d1, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x36f9b23, 0x37adbab, 0x1a6c0e004001820be05e0280122028, 0x1a6c02080fc06e02c, 0x36fbb4f0be03e01e40f007502000fa07a03901a807802d, 0x34d80e1060827c12603f, 0x36fdb230b803a810007903881b80a0030, 0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c, 0x6eaf6460fc07502000f20720320160082038, 0x4602200e103080e006002000f8064022007, 0xce806781c20b7050024c07e037, 0xdbe85e01fe0f707902dc100072038819c0c2019, 0x6c88126073, 0x19a208c024c0b003f00f8064014008, 0xe505b829412603f, 0x34dd9d102080fc06e02c, 0x37af9d0133028412603f, 0x1b2307c03a80f006a, 0x6eaf3440c105e82000d6061, 0x6eaf6a1b2312504041d407603901a807e037, 0x10007a02f81780b80580290140093, 0xe505b82a012603f, 0x1babdbf6c8f591a9b13387c02000ff074039416008003c81d00e406a03081780b804101f80f0070020, 0xd91024c0c003f, 0xdebe74014209804981c80c203f, 0x4380f807282dc12603f, 0x46012605800c8044014009, 0x19d008c83e01ca0b7050024c0b003f, 0xce806a01f00e505b8260126088030816007e009, 0x8742020e605f02dc126036, 0xdd567403520f807282dc130093044016007e009, 0x668843a11807502f416e0a9049816007e019, 0x6f5c3b819c07e03e01d40b704c024c0d406102c00fc06e019]
def ts : List Step := [⟨0x67401f00e505b8260126088030816007e009,51,0x9809d8123003404c408d811d018e04c803300a3027c017c030014100e403d805100cd0280040c07d8122027e043008781050212042009e80be017e030407200f401e401c0037006800e203a006980c0025e014809b010b0274045001a8115⟩, ⟨0x21d08003e01ea0e505f02f01700a9052028012608804001e00b803c,27,0x43008480d9015e037c08d80d2023a0294063806c0264029c03900f601e60288060807101d0034c06000f40208048805200c9⟩, ⟨0xce803e01ca0b704982200c205901f80d8032009,44,0x5c0050004004c02f409a8143016e020c03f00dc026203c409f005e00c000a805c00bf0182039007a00f200e0013c037006d00b801c407400d3018004bc09b010b0274045008a80f80244029001e00c9⟩, ⟨0x87417c0b1054828013e093,8,0x15402f406f00ad017e03a006980c0⟩, ⟨0x674043a0ff07a03941780b7050024c11004801f80e805c01e,29,0x6901a4016403b80f001b8038409a80ae015e051402300bf023c031407a0070026c041c0240108019a030407200e801a6030009780be⟩, ⟨0xdebe74043a0ff07a03941780b704c024c11006102400fc06e009,28,0x6001004480af004a04e403981460210033405f00c101c801b8034005c01d004bc09b0035022a03f8030804a00b401c406980c0⟩, ⟨0xce808741f00ea07002f416e09303c018407e01e,34,0x27007f018e022805d8045017404c802300b50084029c05b813300e8039406b00e7017002fc038004f00dc01c407400d30180041c08a8100024402900648048⟩, ⟨0x33a00f807282dc130093044018407e009,42,0x28012400d6046c043811d0076031c09900a7005a01c807b00a2028e052004700a900ba012803180620288041009100a4002600f001b8142019203d0037006d00d001c407400d3018004e801a8115⟩, ⟨0x67401fe0f807282f016e09304401840b203f01b8078032008,42,0x7680cb0198043c0828108015e03d80798146028a00fc021002e001e03ec09100a4007800dc06100c4017c03240720070009e01a0074012f026c04e808a804800c2016803880d3018000c40470063⟩, ⟨0x33a00ff07c03941780b704982200c203f01b8078032008,34,0xa809800400058096801b005c03dc01f802501fa048809e00fa01f203ec009014a0062016803080ad01e8013c037006d00d0017003880e801a6030008a0115⟩, ⟨0x19d007f83e01ca0bc05b824c11006101f8078032008,13,0x4601b0035c0788060029602fc07400d30180041c09d0048⟩, ⟨0x7d836c0fe07c039816e09303080fc032008,23,0x4807d803c0150029006500a90062018802f80ee018602fc06080c901c801c0027806800e203a006980c0⟩, ⟨0x6eab47f9a210e83fc1f00ea05e024c0ec05801f807c032008,33,0xa100cc029808100e601f403ec069012e012e01a400d0098023604b408e80a401ee032806400ad01820318064807000dc01a00740114009601c406980c0⟩, ⟨0x347f9a210e83fc1f00ea05e026012607602c00fc03e008,22,0x638132023a019808d803000340060008812e020603ec091014e009e01b8034007101d0034c0600035⟩, ⟨0x33a00f807282f016e09804982200c203f,61,0x70082000401100170254003401300bd020c04d40670143026203f007d80f802440290041807e0078053c02c80dc014603c409f005e00be0180024804a029802f805f80c10192039007a0070009e01b8036806800b801c407400d3018004bc09b0114029a052401a81150226042c09d00f2⟩, ⟨0x19d007c039416e09804982200c203f,34,0x1e013c0290003c09580310094017801700dc008402dc03a00d602a0052405c00bf0182039007a0070009e01a003880e801a6030009b0107021604e801a8115⟩, ⟨0x33a00f807282f416e09303080fc032008,31,0xf009e0148001e04ac018804a00bc00b806e0042016e01d006b00b8017e030407200f400e0013c034007101d0034c0600136020e042c09d0115⟩, ⟨0x19d010e84601fe0bc05b82bc15209301f8078032008,27,0xf805d00ef0172011801f802e001e00c4068805e01b8037805680bf01820390038004f00d001c407400d30180041c0858048⟩, ⟨0x1f00ea064024c0f0048,8,0x264031c04d011d00ee01e008f00c5⟩, ⟨0x674043a0ff07c03a81780b7054824c11206102c80fc03c019,26,0x7802e006400fc09880aa016405500a980fb0244029001e0037015a02fc0648070009e01a003880e801a6030000a0048⟩, ⟨0x37af9d010e83fc1780b7054824c12005801f8078032008,16,0x26202a80190153002403ec05680bf00e0013c034007101d0034c0600048⟩, ⟨0x33a00f807282dc130093048018407e01e,40,0x360080017003f02780490006006100c003c4093001a02360474064012202ac0098027806d00d001c407400d301800450024015502a4053400a0113021603c80a88035022a04e809b00f4⟩, ⟨0x19d007c039416e098049818407e01e,30,0x1900f10024036009e00460178055c0aa8048017e03d0027806800e203a006980c0026c041c0a68113021604e807901520028054401a8115⟩, ⟨0xce803e01ca0b704c024c0c203f,59,0x1c02000010044005c095000d004c04c407e00fb01f002c809101540148020c03f003c006e053c02c80b301b8028c078813e00bc017c0300049009405600a9014d0028054405f00bf0182032407200f401e401c0027806800b801c407400d3018004d808581130274045001a8115⟩, ⟨0x674033c0e105b824c07e037,8,0x256035c0740048009401c406980c0⟩, ⟨0x67401f00e505b826012603f,35,0xc00158066010a027401b008b02b4040c07d8122009403dc08f812100de00c80300138011a056401a8115015a031807a004f00dc01a003880e801a60300083813a⟩, ⟨0x2f011804001e40ce05801c0080032016,3,0xc0032802b⟩, ⟨0x8003c41d00e5070834017c0b8058029013a093,11,0x444071810c01ea036409a80d501ac03a006980c0⟩, ⟨0x1bd7d9186782000e5070832417c0b8054829012608003c81d80e406a02c80e005a02600f006402c015,38,0x5c80d7008e01080ae802401d80380004809300ec01900338002002600200170030005e02b405f807101d0034c0600117023804780628103011e024004b0095013c031807a00e1⟩, ⟨0x33c0ff07082f813e093,7,0x34006c00d7017e03a006980c0⟩, ⟨0x4001d00c105f02f01700b00548290140088,4,0x218042406c80af⟩, ⟨0x67472ec26707502c415209304000f0032009,28,0x280030026012602f4070002a017001c407400d30180006404c811c023c031404f811f018e03ec07f01220190047408d8119⟩, ⟨0xdd5e6884940bd03c816c07e014,16,0x58011001e80a00084029c06b00e7009e01b8036807101d003f00820122⟩, ⟨0x19d10cf039416e09303c818007e019,78,0x7600930162019007500a2019a0588087010a021002bc0b08114008e057c00a000f02bc02180400039007402140ae00e100ee02a401c013402600144025006200de00c8030008c011a030806200c3017c0304072011700e0013c037006d00d001c407400d3018004bc09b00fb02060488064008f0120025804a809e013e047c063811d0236046406300990238047806280f4⟩, ⟨0x67441f00e505b824c07e019,62,0x5780e00138024c09600ee0028042002f8010019a00c401800f601ce057003281290078058c06180be017e030407200f200e0013c037006800e203a006980c0025e04d8083810b022604e8090809401f6040c09100c8013c0318047809f023e031c08e811b0232024004b00990238047806280f4⟩, ⟨0x1c80e303a01cc0d80648310126088,6,0x5600eb016002c405680c3⟩, ⟨0x34da1c607403941780b805802a414809304401e40ce03f,33,0x6f00ce023403d807a00ee0594042806501d4028808700cd0214042005780be018203c808f00c501e801b8034007101d0034c06001030244032008e811b⟩, ⟨0x6b1f3759a30cf024c0c003f,15,0x57c02380a900940188030008c011a01c406980c000e0032008f80c7⟩, ⟨0xdeb84001e80e8072831017c0bc05c02c014809804981c80ac05401e00e806002d0100078030011,25,0x2f003c007001000330136035006d8135019e00a805f00c101d0034c060011601f8011c08b811c023c031407a0035⟩, ⟨0x353626710e83d41d00e505e02dc1600ac04c024c12007903501840b603f,45,0xab01b8044805b013701a40220052806c010e029c07b00a2015a02e006080e4018a01c0027806e00da01a0074012f026c0410091013400de025404f00c6013e047c06380f401520188030007101a60300064011d⟩, ⟨0x33a226710e83a01ca0bc05b82c013009303c816407e018,79,0x7c02a802801260080021807d025000cc07480b400ea03500880168026a03340b48057008e02a409a013000940184031006f00c002f80608070009e01b8036805c00e203fc09100c8012a027806300820102021804200c4004c02c803b807a02ce00d40838166011e027c08f80c7023a046c0480096013204640868136025e039007400d3018000d008b01170238047806280f4⟩, ⟨0x1f00e807282f016e0b004c024c0b203f,67,0x1400080530016012c023815f004603b8007000d00be01f803180f102d40098059007700f4030c05f80c101e401c0027805c00e2042c089801901f004880640034022c059c01a8164020e045c00a0166011e027c08f8090012c0250063811d0236026408e011e018a03d008c815b021a04e809b012f01c803a006980c0⟩, ⟨0x1a6ece888741fa0bc057024c07e01f,18,0x7300d200d40160054804900960130060807101a6030003801180190047408d8119⟩, ⟨0x69bb3fa21d07f83f41780ae04f824c07e03a,14,0x7300d200d4016002d006001e2057c060807101a603000380107⟩, ⟨0x1bab0fb06d81fc0f807302dc12603f,13,0x6200be02a407700c3017e030403880e401d0034c0600070⟩, ⟨0xf807403941780b7058026012603f,53,0x4d02da057c023816c01b8036808400cd01ec04a40b580be01820390048011700e0013c037006800b801c407400d3018004bc09b01070230025004c811c023c031407a009f023e031c07f0122006a05900b700c8023a046c08c815b0226042c09d00f2⟩, ⟨0x33a221d07282f416e09804981e407e018,53,0x1d004200f4098006b010c01780228084014003700198129014e02dc06b00e7018802e005f80c101c8024008b0070009e01b8036806800e203a006980c0026c042c04f811f018e03f008201220190059c01a811d0236046408381170238047806280f4⟩, ⟨0x36fdb23d4e69b42f0170074839415208003c819c0c2030,8,0x12401f0093807900ee027007080f4⟩, ⟨0x1f00e505b826012603f,60,0x14e015802d816c00a8009c0148091008e03880130093028a037405e80de01c001cc0b7817102e0059c01a003502c8023c04f01030202027c0910094023e0320063811d012c046c04c811902b60318048011a022c045c08e011e018a03d0038006e00b801c407400d3018004d8083813a⟩, ⟨0x19d110e83fc1f00ea05e02dc1620a904981e40ce03f,45,0x5f014604c003381250140029c07300a501a40244071009301ba037807000bf01820318072007000dc01b4034007101d0034c060010b0132047008f00c50240048404f811f018e040c08201220190047408d8119⟩]
def os : List (Nat × Nat) := [(322,0x67401f00e505b8260126088030816007e009), (323,0x21d08003e01ea0e505f02f01700a9052028012608804001e00b803c), (324,0xce803e01ca0b704982200c205901f80d8032009), (325,0x87417c0b1054828013e093), (326,0x674043a0ff07a03941780b7050024c11004801f80e805c01e), (327,0xdebe74043a0ff07a03941780b704c024c11006102400fc06e009), (328,0xce808741f00ea07002f416e09303c018407e01e), (329,0x33a00f807282dc130093044018407e009), (330,0x67401fe0f807282f016e09304401840b203f01b8078032008), (331,0x33a00ff07c03941780b704982200c203f01b8078032008), (332,0x19d007f83e01ca0bc05b824c11006101f8078032008), (333,0x7d836c0fe07c039816e09303080fc032008), (334,0x6eab47f9a210e83fc1f00ea05e024c0ec05801f807c032008), (335,0x347f9a210e83fc1f00ea05e026012607602c00fc03e008), (336,0x33a00f807282f016e09804982200c203f), (337,0x19d007c039416e09804982200c203f), (338,0x33a00f807282f416e09303080fc032008), (339,0x19d010e84601fe0bc05b82bc15209301f8078032008), (340,0x1f00ea064024c0f0048), (341,0x674043a0ff07c03a81780b7054824c11206102c80fc03c019), (342,0x37af9d010e83fc1780b7054824c12005801f8078032008), (343,0x33a00f807282dc130093048018407e01e), (344,0x19d007c039416e098049818407e01e), (345,0xce803e01ca0b704c024c0c203f), (346,0x674033c0e105b824c07e037), (347,0x67401f00e505b826012603f), (348,0x2f011804001e40ce05801c0080032016), (349,0x8003c41d00e5070834017c0b8058029013a093), (350,0x1bd7d9186782000e5070832417c0b8054829012608003c81d80e406a02c80e005a02600f006402c015), (351,0x33c0ff07082f813e093), (352,0x4001d00c105f02f01700b00548290140088), (353,0x67472ec26707502c415209304000f0032009), (354,0xdd5e6884940bd03c816c07e014), (355,0x19d10cf039416e09303c818007e019), (356,0x67441f00e505b824c07e019), (357,0x1c80e303a01cc0d80648310126088), (358,0x34da1c607403941780b805802a414809304401e40ce03f), (359,0x6b1f3759a30cf024c0c003f), (360,0xdeb84001e80e8072831017c0bc05c02c014809804981c80ac05401e00e806002d0100078030011), (361,0x353626710e83d41d00e505e02dc1600ac04c024c12007903501840b603f), (362,0x33a226710e83a01ca0bc05b82c013009303c816407e018), (363,0x1f00e807282f016e0b004c024c0b203f), (364,0x1a6ece888741fa0bc057024c07e01f), (365,0x69bb3fa21d07f83f41780ae04f824c07e03a), (366,0x1bab0fb06d81fc0f807302dc12603f), (367,0xf807403941780b7058026012603f), (368,0x33a221d07282f416e09804981e407e018), (369,0x36fdb23d4e69b42f0170074839415208003c819c0c2030), (370,0x1f00e505b826012603f), (371,0x19d110e83fc1f00ea05e02dc1620a904981e40ce03f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 322 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x226111c86a3fa1fb8fcc7de3ec1f40f1c7803be1d48e747343611ad8d4c6843301950c986163071798b205742a014809884b224511e08c445021a10b885442820e10308103fa1f10eb867c3381940c586082fe1730a504fc2760b704882240de05800b802400a003 else (if page<2 then 0x43ca1bd02e7e53f19f80fa47c93e39ed4f3e7723b81d90e9e7283931c7ce127063829bacdd46d23681b30d8c6bd35c1a40d1a68833d19d4cb463a3141830c106052fb17ccbd85ca2e21700a9e52427b13909884aa253128c94049924b92588fc47d23e11a08c4461 else 0x624b11d844c175f32f69792b825be2dd56ceb5f5ad2d39674b395952ca15a0a7052fa979492a48522a911468a2050e286542ca13501a7ed3ec9e84f0a7693b09cc4e4a72138e9c34dca67d3369884afa57528a92d490246d1f08f747a23c51c88db46ba2f514488a)) else (if page<4 then 0x828c0ca060ffe7f8bfbdfdcfe47d23e3df18f8a7c4be19ee6f717b83d01deaed675bbad5d42e8b736b989cb6e387093739b6cda96d43685b38d846aeb551a70d3368fb425a0cd04670b35192ac91636b1b18d2c6763331918c6c61630317d8bcc5d62e316d8b0c4f else (if page<5 then 0xa12d08e843420a0e50668174069fe4fe27e93e89e44ef27733a89d14dc26dd36a9ad4d5a67b33c9904c2a5f3291943c7063711b78db46aa3531a78d2c69233d19d8ce46663311968b7c5ba2d916a8a34496237112881c3ee1f50f8872c38e1c10a884dc26611d075 else 0x284f426))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 35, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 291) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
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
theorem origin4Pg291 : ∀ k : Fin 2, 4742 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 4809 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (291+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 293) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg293 : ∀ k : Fin 1, 4809 ≤ seedRef (293+k.val) ∧ seedRef (293+k.val) < 4872 ∧ seedMask (293+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (293+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 293 ≤ i) (hi : i < 294) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4872 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-4809) := by
  have h := origin5Pg293 ⟨i-293,by omega⟩
  rw [show 293+(i-293)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4872) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg294 : ∀ k : Fin 4, 4872 ≤ seedRef (294+k.val) ∧ seedRef (294+k.val) < 4932 ∧ seedMask (294+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (294+k.val)-4872) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 294 ≤ i) (hi : i < 298) : 4872 ≤ seedRef (i) ∧ seedRef (i) < 4932 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-4872) := by
  have h := origin6Pg294 ⟨i-294,by omega⟩
  rw [show 294+(i-294)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4872 ≤ i) (hi : i < 4932) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-4872) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4872+(i-4872)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-4872) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg298 : ∀ k : Fin 5, 4932 ≤ seedRef (298+k.val) ∧ seedRef (298+k.val) < 4993 ∧ seedMask (298+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (298+k.val)-4932) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 298 ≤ i) (hi : i < 303) : 4932 ≤ seedRef (i) ∧ seedRef (i) < 4993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-4932) := by
  have h := origin7Pg298 ⟨i-298,by omega⟩
  rw [show 298+(i-298)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4932 ≤ i) (hi : i < 4993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-4932) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 4932+(i-4932)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-4932) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg303 : ∀ k : Fin 4, 4993 ≤ seedRef (303+k.val) ∧ seedRef (303+k.val) < 5054 ∧ seedMask (303+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (303+k.val)-4993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 303 ≤ i) (hi : i < 307) : 4993 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-4993) := by
  have h := origin8Pg303 ⟨i-303,by omega⟩
  rw [show 303+(i-303)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4993 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-4993) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 4993+(i-4993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-4993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg307 : ∀ k : Fin 2, 5054 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5104 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (307+k.val)-5054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 5054 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5054) := by
  have h := origin9Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5054 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5054) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5054+(i-5054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg309 : ∀ k : Fin 13, 5104 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5160 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (309+k.val)-5104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 322) : 5104 ≤ seedRef (i) ∧ seedRef (i) < 5160 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5104) := by
  have h := origin10Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5104 ≤ i) (hi : i < 5160) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5104) := by
  simpa only [show 5104+(i-5104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5160, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs298 : i < 298
  · by_cases hs293 : i < 293
    · by_cases hs291 : i < 291
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs294 : i < 294
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs307 : i < 307
    · by_cases hs303 : i < 303
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs309 : i < 309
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11]
  by_cases h : i<5160
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5160 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5160) hj
    change Sat f (wantedMask (i-5160))
    rw [q]
    exact outGood f good _ hj
