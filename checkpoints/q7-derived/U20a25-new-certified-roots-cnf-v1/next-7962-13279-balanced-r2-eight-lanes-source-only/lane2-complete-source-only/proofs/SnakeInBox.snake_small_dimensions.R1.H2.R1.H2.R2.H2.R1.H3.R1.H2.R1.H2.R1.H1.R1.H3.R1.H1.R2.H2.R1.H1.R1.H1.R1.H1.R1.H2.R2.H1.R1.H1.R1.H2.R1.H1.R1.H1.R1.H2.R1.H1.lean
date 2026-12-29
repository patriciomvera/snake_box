import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0xcbb002800c004, 0x34012005, 0xc8044012005, 0x16807401a005, 0x37ae09802e016008202000e8064028005, 0x6f5c0c20550208074032005, 0xcd106601700a00498044012007, 0x8c00e006e0290100064028007, 0x4600b00380100064028007, 0x334411804c024c0b003801b8080014008, 0x4400600200088038018008, 0xcbb04401200500180080018008, 0x4400a0030010004401c008, 0x4600b00380100064028008, 0x6c841f008003b01d00b00410100064028008, 0x4600c20490208064028008, 0xcd1046013005801c0080028008, 0x4a00d003801800a404c008, 0x9403a812606801b80c0052008, 0x1bd7075024c0f206802c00c0052008, 0x25007903280c0052008, 0x930148064014009, 0x112009, 0xdeb824c0d0030014808003200a, 0x34d800b, 0x49411901e00e804001e00e805002200c, 0x49421001e00e804001e00e805002200c, 0x21504d00f007402000f007402800c, 0x4700b603c010007402800c, 0x4700fa061010007402800c, 0x37adba908e030417a061010007402800c, 0xdd5e6881820bd030808002800c, 0x8500d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0x16807402200d, 0x1b405a00d, 0x11a00d, 0x88014008202d010007402200e, 0xa703380dc05e028013c09400e, 0xfc05e00f, 0x11e00f, 0x65d8120010, 0x308144092011, 0x126013, 0x4600b0038010006402c014, 0x8c01e40ae03801b8080032014, 0x4700b803c0100074034014, 0x74032015, 0xea015, 0x2b80dc032017, 0x1f80dc04e017, 0x3b80fc06e017, 0x6688130018, 0x308164092019, 0x364409303081680b2019, 0x3c81840b2019, 0x132019, 0xfc07601b, 0x16c09601b, 0xcd106701780a004d025011801c, 0x668813801c, 0x3081740b601d, 0x3e81840ba01d, 0x13a01d, 0x13e01f, 0x60810407e021, 0xb4052025, 0x5b80fc06e027, 0x14e027, 0x34800c105880b8058028, 0x1a4006082c4122028, 0x69b0150028, 0x3c81a4092029, 0x3881a40ca029, 0x3c81c40d2029, 0x152029, 0xd3600e805c02c, 0x67f015802c, 0x3e81b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x15a02d, 0x68f815c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x15e02f, 0x5c010007103601a00a0030, 0x60810407e031, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x99816e037, 0x60810407e039, 0x2f40fa03f01f00f603a, 0xd3668fc17403a, 0x3f810407e03b, 0x17603b, 0x5f010007d03d01d00b803c, 0x60810407e03d, 0x60820408203f, 0x17e03f, 0x494040, 0x2f007903b01840aa041, 0x5e010007903a01a00b0041, 0x37560fc04001cc0b8041, 0x6082e4162041, 0x6082f4162041, 0x808304162041, 0x808304172041, 0x80830417a041, 0x6a68190048, 0x3c81c40d2049, 0x6b1819804c, 0x6b1819c04e, 0x3881840a204f, 0x7081840b2051, 0x7081840ba051, 0x1ac606702400c2051, 0x1b2204981680ac054, 0x7081840ba059, 0x1b2059, 0xda8024c0e605a, 0xe605b, 0x2f808003e81e80d805c, 0x1be05f, 0x70837c1a2061, 0x7083741b2061, 0x70837c1b2061, 0x8083841b2061, 0x70837c1ba061, 0x8083841ba061, 0x8083841be061, 0x99c1c2061, 0xda76c840cc064, 0xda76c841c8064, 0x1f40ea065, 0x1bc0d2067, 0x1ce067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36f9b4d07803a80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0x34d806b, 0x1da06d, 0xdd56df41e4072, 0xea073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x3f40fc07d836817407a, 0x3f40fe07d836817407a, 0x3f40fe07e03ec1b407a, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c80540260112086, 0x31c0ce057024011e086, 0x21c07083041500a004c824c120086, 0x21d05f02b814009f04d0258120086, 0x34c0e605702a014e086, 0x126087, 0x10e02c01580a004e024411c088, 0x2210c803901a00a80528280122088, 0x3300b80500264126088, 0x58824411e089, 0x688324122089, 0x5882a414a089, 0x5882a414e089, 0x4420ea05d02b815808a, 0x4480ea05d02b815808a, 0x4520ea05d02b815808a, 0x12608b, 0x6401a00b0050024411c08c, 0x18c06602b012008d, 0x18c06602b013808d, 0x2c415a08d, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x6782bc13e08f, 0x2bc14e08f, 0x2c415e08f, 0x3bc15e08f, 0x6082c4152091, 0x6082c415a091, 0x6082c415e091, 0x788304162091, 0xd1f0304162091, 0x12a093, 0x3e81b00be05e02ec1700b2050026412c093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x19806c02f4132093, 0x136093, 0x23107502f415c093, 0x166093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x304172099, 0x10006f030417c0b8058027c13a09a, 0x8741f40be05e02ec16409a, 0x8841f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x8a01f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x70837419a09d, 0x7e83841ba09d, 0x70830414209f, 0x70837c19e09f, 0x7f83841be09f, 0x1fa0f907403601820be05e02e01600a0, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x5882a414e0a5, 0x3941520a5, 0x17a0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x7382bc1520a7, 0x2c415e0a7, 0x3bc15e0a7, 0x3a41ce0a7, 0x3dc1ce0a7, 0x1a6c06082e81620a9, 0x7883041620a9, 0x3041720a9, 0x69b01720a9, 0x7c83a41920a9, 0x7c83a41ca0a9, 0x7c83a41ce0a9, 0x30417a0ad, 0x3bc1620af, 0x1760af, 0x7f83bc1ce0af, 0x3ec0f807b83981ac0b6, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x3041720b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x17a0b9, 0x3e41820b9, 0x1ea0b9, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07a03b01b80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81bc0be, 0x7d82020f707303841ac0c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7c83841b20c9, 0x7c83a41ca0c9, 0x7e83841ba0cd, 0x3ec0fe07c03dc1cc0d6, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0x1ce0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x3bc1d20e7, 0x7f83e41ee0e7, 0x6eab6460ea, 0x34d80eb, 0x3f41f20f5, 0x418111, 0x422111, 0x37ae111, 0x410119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x422129, 0x428129, 0x37ae129, 0x37ae14f, 0x37ae171, 0x41a179, 0x37ae179, 0x42817b, 0x41817d, 0x37ae17d, 0x44a189, 0x43818d, 0x44218d, 0x44818f, 0x45218f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43819d, 0x45a19d, 0x43a19f, 0x44019f, 0x44819f, 0x45019f, 0x45a19f, 0x46219f, 0x43a1a7, 0x44a1a7, 0x44a1a9, 0x4521a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4381c1, 0x4481c1, 0x4581c1, 0x44a1f7, 0x44a1f9, 0x43a1fb, 0x4421fb, 0x4481fb, 0x4601fb, 0x4421fd, 0x4581ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x3699b21, 0x3755b7f, 0x37adbab, 0x24a08003e41d00d806082f817a0a004f825811c08a, 0x8c010407001d00c8058028008, 0x69b016c036, 0x21d075030417c0ba058828013e093, 0x37adba90db03f81740b8053024c07e03a, 0x6c882380e104981ec0c205901e008003a019, 0xdd56def69da9a0cc05e01c20b8050026412608003e81840b0038, 0x12804980e006002d014809803200a, 0x37afb22070824c0fa07b03080f007002d010007403200a, 0x1a6c0d403941700b0053024c032009, 0x2000ff07d03b81c20be050027c134096, 0x3841820bd04f824c0f603f, 0xfa07082f81780bb059028013e09d04d0258128061]
def ts : List Step := [⟨0x1ba9d36099c2000fa07083041780ae04f824c07e03a,43,0xd4057016d025802bc02380a4014e03a007380db017603a80a18152027404e006f80de01c2018402680530088041002a005d0206016c03380ab0190033c02f805800d0038806680e602c200640af015f⟩, ⟨0x1a6c0e004001820be05e0280122028,5,0xea01f2011c0240161⟩, ⟨0x7d03a81c20dc06082f81780b104f8274126061,9,0x14002d2035c0b900cd018c032006780e6⟩, ⟨0x1bd7d9169b01c209303f01ec0c203c01d00e006e02d010007803a019,20,0x380008098800100c00024005016e02d600c005000e2019a00640ae815e02be00e40938129⟩, ⟨0x1c20dd06082f81700b004f8274134061,3,0x3740420085⟩, ⟨0x34d819d07083041780b004f824c0c203f,36,0x14049c01c00a401380354052801600ba01200b40035021003e008200dc01d4021807400db02a805080a0814000ce032006a004200be01a007100cd01cc00640af015f⟩, ⟨0x1fc0fc066024c0fc03c01800b404800c,8,0x44013c05080a400e6035406980a5⟩, ⟨0x34d80fa070830416009f049818407e01c,47,0x404080010f02e005e40218053009a018402a005c00ba05700aa804802d005180a2010801f0041006d802502ee0210072808501ac00f006b817801a0019402c006801c405c8071803d02bc057c07300cf019003180668067⟩, ⟨0x1a6c07d038418209f049818407e01c,27,0x30c05c00b50174051401e00db028004d404200e402d205d40bd017201c600f403380cd016c031806400cf01cc047c0af015f⟩, ⟨0xc803401600af050027c12208c,2,0x5b80bc⟩, ⟨0x69b036c0e705f02e0126036,6,0x7a805900b405a006400cf⟩, ⟨0x1a6c02080fc06e02c,3,0x13402a005c⟩, ⟨0x10007f83e81f00ea07082f81780b6056028013e093,18,0x80810f020005700aa80b301be05180a2014301b605c007400cd01a002d806400cf⟩, ⟨0x69b01f40e106082f81780b9056027c12607e03080e006e020,26,0x501270070029004e00d5014a05fc00b0048006a01bc08400f801b8035003400e2019a039808f801902bc057c02f0087⟩, ⟨0x69b01fc09804981e40c203f01c00dc04001d,27,0xf803c800500d2000401a0009005a00b801c001902ba00c001a815e02be047808f81270260029006a80a500ba01a007100cd⟩, ⟨0x6f5f645a6c04c024c0c205801c00dc04001d,18,0x3c803e000c00140008032001200b403400e2019a00640ae8030006a05780af8127⟩, ⟨0x1a6c07f03841820bc05c027c13009303080fc06e01d,55,0x3e80748048008e0284004002a00fc00000118024000801c400e807a006c00dc03d8182013806040bb01330252049c0520162023c035406980a500ce00b005b00d400840198032805f008203980b0811f0032057402e805c02fc01a007100cd006000d40af015f⟩, ⟨0x8003fc1f40ea070830417c0bc05c02b013e093,15,0x3a807f01540166037c0a3014301b605c007400cd016c032006780e6⟩, ⟨0x1c107082f81700a004f8264126061,9,0x820194036c09e014202a6054806680c8⟩, ⟨0x7d03a81b00c105f02f01700b1050027c132093,6,0xb4813a018e032806400cf⟩, ⟨0x69b02000fa070830417809f049818407e037,31,0x2a006180f60166037c0a1014301b602080c300ea030a060c0c200ab016c032006780e6023e05ec0c0005202fc017402f804200d003880668067⟩, ⟨0x34d80fa070830417809f049818407e037,22,0x9e01440194060c06d8083022402180c3818000a405f802e80670190010802f806801c40334073017b⟩, ⟨0x10107082f81700a004f8264126061,8,0x278051006500db0106021806680c8⟩, ⟨0x34d819f08003e81820be05e0280126036,19,0x2a807b00f201d405f402c81540292053c06f81460288050c06680ab0190033c0820168⟩, ⟨0x1a6c11283f817c0bc05c024c11e036,21,0xda023403b40550118017c04580be805900b405540a4814f0156034006300c8019e034808f8168⟩, ⟨0x34d810007d03841820be05e027c126036,23,0x30805380b4017e03a80700153026e062c07400e701b602ec0c500cd015602d806400cf01cc047c0820168⟩, ⟨0x1a6c07d03841820bc04f824c0c203f,18,0x88017d00b405540a7814401b602180c6010402d0062003380cd01a0032006780e6⟩, ⟨0xfc04001f20f407283841920b8,3,0x41408a0113⟩, ⟨0x64024c0d006101c00c0052026010006402800a,13,0x7102c40040069812602ca04ac00c001200d003880668016⟩, ⟨0x34d819f07d038418209f049818407e036,63,0x18802680a402da03540950165024a049c008807b02cc02340c7818e002c00c001a80cb022c01200b800f001e602f8022811800b205f402d016800ce034006400cf01a4010802f805801cc00640af015f02f6041c087007000d00388066813c029e05540ab014400ac02cc0a180fd016c04280c6811f⟩, ⟨0xd3608703f01f607d03e41d00e6070830417c0bd057827c1300930440184070037016808003a008,36,0x46007c06a802a025005940560124024e0300005017000f60408082810601a00320073001902ba0100083810e01fa01c0036806801c4033402f0087006000d40af015f⟩, ⟨0xd36067c1f40f907283841820a804f824c0c203f,47,0x59c09300330256063c009808d032202980c7011900ce02ac021005f00b0041c0870070028402cc0a180fd016c04280c6811f026805540ab017e032001a007100cd006005ec00b0035019604f00a200e602bc057c00c8048⟩, ⟨0x36c10007d03a41ce0e105d02e014009f04980fc074030014808003200a,11,0x3540b5016502e0006007a011c011a019c06680c8⟩, ⟨0x69b033e0fa07c83841820a804f824c0c203f,41,0xa4024e035400500a500f6047408281060326045c0c90016006a032c069004200be0160073011f003205780af8107021c0428038018d028604f00a781560288017403400e2019a01700c80048⟩, ⟨0x2000ff07d039c1c20be057828013e093,4,0x20005c006680c8⟩, ⟨0x6dec1fc0fc07c024c10007e03d018407801d,9,0x64007e026409980a10148035405280d2⟩, ⟨0x6dec2000fc07d03e01c20de05f02d815e0a004f824c10007e03d018407801d,12,0x2020654087819601a005540a2015c028c036c06680c8⟩, ⟨0x44a10007d03e41e80ea073038417c0b805b02c015e0a9052028013e093,14,0xb8010201e6041807580fb0230033406800c801a405280aa8156⟩, ⟨0x1a6c07d03841bc0c104f824c0c203f,39,0x3ac07e00f1033006500cb805e00ba06400a500b30288050c06d8067016c0320033006501cc047c049809401a8021c0bd8107021c03b808680fd021401c0036806801c403340b8818d⟩, ⟨0x69b01fc0fc072024c10007e03d018407801d,16,0x122022404b008a012e019001f81330142029006a80a501a4035008f8094⟩, ⟨0x1a6c07d039c1c20c104f824c0c203f,49,0x2600f00488069801b004000c001180350054033005e0029027c02ec0a88053032005f4030804d00aa0174031019a0232019c064004200cc019403400e2019a0104073015d02bc057c0bd8107021a04280b8818d01ce03a00410199⟩, ⟨0x1a6c07d038418209f04981fc0c203f,52,0x244002c00d816f006000d4066013e0296045c011815102a005380150059017802f801480bb00a606400b40061009a015402e806200ce032006780d20084019402c004101cc047c0ae815e02be05ec083810a00da063403400e2019a02080cc819b⟩, ⟨0xd3603e81c20c104f824c0c203f,32,0x2c00184027003a004800bc00f003100c801f801f81330252028405200d5014a0670074019902e2042807e810d031a05ec021006600ca01a007100cd⟩, ⟨0x69b01f60e106082f817a09f04982000fc06101e00c004001d,41,0x123001a05bc0520078006a035406980cc03340294015008201d002f005e80be0052036c05d80ce0298051c09f815a013a01b4085010d020e0344064006801cc047c0ae815e02be028007100cd⟩, ⟨0x69b01f80e106082e813e09303f018407e01d,30,0xc1818b019604200cb00e801b602ec0a3813f02b2056804e80d101900398049809401a802800cf019d00b00194033004200d003880668067⟩, ⟨0x69b044a19807f03841b00c105e02e013e093047818407e01d,5,0xca0306062c03380e6⟩, ⟨0x69b01fc0e106082e813e09303f018407e01d,32,0x30202700b40108020803700d0008201b602ec0a3813f02b20568052809e01a2032006a005f01cc02800cf019d00b00194033004200d003880668067⟩, ⟨0x197612502bc13e08f01e00e806002d0100074028008,8,0x244006c0058023005402f00148041⟩, ⟨0x65d84940e1048018407803a01c00c005a02000f0074032008,9,0x7600180038091001a0036008c0150030⟩, ⟨0x1a6c10e07f032018c0c403f41c20c105e02e817209f049818407e01d,46,0x860095022a008400e00b9004a05f005800a60158068c0d1005300a4018400b004302fc015002e0030009005a001a80f8020801b006e010901560108032805f00b001a007100cd0082039800c815d02bc057c0200111⟩, ⟨0xd3608701c20c105d02c413e09303080fc06e01d,24,0x346005801a80a8018a01840bf005c01560108032805f00b001a007100cd0082039800c815d02bc057c02400f6⟩, ⟨0x34d80e106082e813e09303f018407e01d,40,0x1e402a802c817d02d0069407b00ea0348055009c81490268053c0ad8136028405180a281440286036c07401a10222067c05580c8019e03980cf019d00b00194033004200d003880668067⟩, ⟨0x1a6c07c03841820b104982400ec07403080fc07402800f0074032008,25,0x165024602700068028007001d8023000f03460350021006600ca017c02c006801c403340b0802a02ba05780af8030⟩, ⟨0x1a6c0cf83841820bc057027c12606101f80e806c01d,45,0x10006001c0d3803502340268057002a01b402c806080ec009803a805501100136046002c805a02fa05500aa8149029e04f00a3014400ce02ac06800c60190033c069004101cc047c00c815d02bc057c0820168⟩, ⟨0x1bd7dd569b01e00e1067024c0c205e01e00e0060029010007403200e,29,0x880094022c0478091004e025801d807d005e00dc03d0076001c006000b003001a4058c06a00940032047808f807401a6049c094812d⟩, ⟨0x34d80e1060827c12607e03080fc06c01d,51,0x2a802c817d0290053409d00ae006a06a406080c4015e05d007500a70148054c09b80d50316029404300e801ce01fc01480db017606a0082016801560320067805f01cc05780af819e033a01600328066008401a007100cd00ce018c07f81a6⟩, ⟨0x11084001fa0e506e02f0170093,7,0x3bc06c810c02360318067815b⟩, ⟨0x6dfb4d8128078039012607901b80c0052008,8,0x120022402580150026035008f8094⟩, ⟨0x6d40126073,2,0x3e007d⟩, ⟨0x1baada705c02000fe07d83a81c20df05f02f01700b1054028013e099049824410007103080c005a029,37,0x5700a0012c03a80880138048006c808c015a045c0d580af013e02ec09c8157028404f409d813a019401d004000820108039c06880c60190033c06900d40140038806680d3⟩, ⟨0xdebeeab4d810007f03ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029,33,0x1ac0356027000b8081019602b8065009f027805600a2014301b606b806880c8014003880668091011e02580d6809202c803480b180d4023e0250096012e⟩, ⟨0x6f5f755a6c08003ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029,21,0x4900280270038801700f6032c06480ae019404f00a200db01d006bc06680c801a8047c0b100d3⟩, ⟨0x3755a6c08003ec1e00e105f02f01760b805882a014009f04c824c12208003f018407003701800b405201d,35,0x5b0097807b0264032803f013c00a200fc0a200a201b6042c07400a40360023c0488096035a058804900d501a6059006400d202c6047c049809401a8028007100cd⟩, ⟨0x34d81c007d83841820be05e02ec16209f04c824c12208003f018407803801b80c005a01d,32,0x11c0260065805100d6019009e007e007e051005180db021603a009980a502ca06c406080c402e8032006a00e6023e0250050006c00dc01a007100cd⟩, ⟨0xdd5e5d81f60e105d824010007e03d01d00c203c0180080018008,9,0x6400ee028c006010b0266048c0528165⟩, ⟨0x1a6c0e003ec1c20c105f02ec16209f04c824c10007e03080f007003701800b404001d,52,0x25e01a809080720018023c015809600e206b40b100920138034c0b201b301340360058801700f6032c06480ae019403dc011813a015000a805481b20156031806400cf01a4058c06a00e6023e02500ae815e02be02800cf00ff00d801a007100cd⟩, ⟨0x1a6c0cc03841700a004982400c203c01d00e006002d010007803a019,11,0x40018007034600a807100cd003205740af015f⟩]
def os : List (Nat × Nat) := [(371,0x1ba9d36099c2000fa07083041780ae04f824c07e03a), (372,0x1a6c0e004001820be05e0280122028), (373,0x7d03a81c20dc06082f81780b104f8274126061), (374,0x1bd7d9169b01c209303f01ec0c203c01d00e006e02d010007803a019), (375,0x1c20dd06082f81700b004f8274134061), (376,0x34d819d07083041780b004f824c0c203f), (377,0x1fc0fc066024c0fc03c01800b404800c), (378,0x34d80fa070830416009f049818407e01c), (379,0x1a6c07d038418209f049818407e01c), (380,0xc803401600af050027c12208c), (381,0x69b036c0e705f02e0126036), (382,0x1a6c02080fc06e02c), (383,0x10007f83e81f00ea07082f81780b6056028013e093), (384,0x69b01f40e106082f81780b9056027c12607e03080e006e020), (385,0x69b01fc09804981e40c203f01c00dc04001d), (386,0x6f5f645a6c04c024c0c205801c00dc04001d), (387,0x1a6c07f03841820bc05c027c13009303080fc06e01d), (388,0x8003fc1f40ea070830417c0bc05c02b013e093), (389,0x1c107082f81700a004f8264126061), (390,0x7d03a81b00c105f02f01700b1050027c132093), (391,0x69b02000fa070830417809f049818407e037), (392,0x34d80fa070830417809f049818407e037), (393,0x10107082f81700a004f8264126061), (394,0x34d819f08003e81820be05e0280126036), (395,0x1a6c11283f817c0bc05c024c11e036), (396,0x34d810007d03841820be05e027c126036), (397,0x1a6c07d03841820bc04f824c0c203f), (398,0xfc04001f20f407283841920b8), (399,0x64024c0d006101c00c0052026010006402800a), (400,0x34d819f07d038418209f049818407e036), (401,0xd3608703f01f607d03e41d00e6070830417c0bd057827c1300930440184070037016808003a008), (402,0xd36067c1f40f907283841820a804f824c0c203f), (403,0x36c10007d03a41ce0e105d02e014009f04980fc074030014808003200a), (404,0x69b033e0fa07c83841820a804f824c0c203f), (405,0x2000ff07d039c1c20be057828013e093), (406,0x6dec1fc0fc07c024c10007e03d018407801d), (407,0x6dec2000fc07d03e01c20de05f02d815e0a004f824c10007e03d018407801d), (408,0x44a10007d03e41e80ea073038417c0b805b02c015e0a9052028013e093), (409,0x1a6c07d03841bc0c104f824c0c203f), (410,0x69b01fc0fc072024c10007e03d018407801d), (411,0x1a6c07d039c1c20c104f824c0c203f), (412,0x1a6c07d038418209f04981fc0c203f), (413,0xd3603e81c20c104f824c0c203f), (414,0x69b01f60e106082f817a09f04982000fc06101e00c004001d), (415,0x69b01f80e106082e813e09303f018407e01d), (416,0x69b044a19807f03841b00c105e02e013e093047818407e01d), (417,0x69b01fc0e106082e813e09303f018407e01d), (418,0x197612502bc13e08f01e00e806002d0100074028008), (419,0x65d84940e1048018407803a01c00c005a02000f0074032008), (420,0x1a6c10e07f032018c0c403f41c20c105e02e817209f049818407e01d), (421,0xd3608701c20c105d02c413e09303080fc06e01d), (422,0x34d80e106082e813e09303f018407e01d), (423,0x1a6c07c03841820b104982400ec07403080fc07402800f0074032008), (424,0x1a6c0cf83841820bc057027c12606101f80e806c01d), (425,0x1bd7dd569b01e00e1067024c0c205e01e00e0060029010007403200e), (426,0x34d80e1060827c12607e03080fc06c01d), (427,0x11084001fa0e506e02f0170093), (428,0x6dfb4d8128078039012607901b80c0052008), (429,0x6d40126073), (430,0x1baada705c02000fe07d83a81c20df05f02f01700b1054028013e099049824410007103080c005a029), (431,0xdebeeab4d810007f03ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029), (432,0x6f5f755a6c08003ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029), (433,0x3755a6c08003ec1e00e105f02f01760b805882a014009f04c824c12208003f018407003701800b405201d), (434,0x34d81c007d83841820be05e02ec16209f04c824c12208003f018407803801b80c005a01d), (435,0xdd5e5d81f60e105d824010007e03d01d00c203c0180080018008), (436,0x1a6c0e003ec1c20c105f02ec16209f04c824c10007e03080f007003701800b404001d), (437,0x1a6c0cc03841700a004982400c203c01d00e006002d010007803a019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 371 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x23f11f08d046221c10c48003fa1fb8fa07803991c90e206c23531978cb86543261818b2054029013c89904c425912288c445e227112088c44021f10c085c42a1f30f887143701b70da86cc3381990cb065030417f0ba05cc2aa1540a1031015607502c015c00c003 else (if page<2 then 0x48da40d1f08ec472235d10a87943921bd0a084b40c9facf9277c3bd1de0eec7753ae9d5cea874f3941c7ce1270637f9bbcdd46e83691ae0d2068d34419e8cea63a314186cc1e60c30417d8be65ef2f69760b8a5c02de16d4b665982c69584ab054f28f93d896c481 else 0x5f52fa57ccbda5e4aef176cba75c7ae096f0b775bb2d696b0b505a32c71636b1456829ad4bca5c52d2941492a48522a911470a3451628a5450a2050e286542ca1350027e93c29da4e4a71d38c9bd4de26dd3689a44cd261d2ec96f4aea56d2b49594ac255d2ac954)) else (if page<4 then 0x6fe37e5bbedc66e136edb64db06d4b6a1b2ad936c7362db0ad846bb35c5ad0d5e6aa34e1a6cd33696b47da26d0d684b3859aecd666ab3519a4cc7648b1a98d2c68633b1998c8c63630b17d8bac5c62c315d89ec4e626312d894c49624311d856c2a613b095844bec else (if page<5 then 0x86c435e1ad0d586a434e1970c586242f61790b8854429214109b84bc23a0b101880b4055ffcff97f8bfbdfdcfec7f23f85fc0fc87d73e91f32f927c7be39f0cf7c7bdbd01e08ee276f3a41d1ee8c73cb9c1cdae68731396dcaee537293945c9ae3871ab8c9c62e05 else 0x49e64e525892a492649124391fc8fa47920d904481e3831c08dac6a63471a08cf466232d18b8c146022fb17c8bdc5de2e3113888c43e20f106882c4122070fc87d43e61e70f187543a61d10e787343961c70df))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 38, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4546 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 358) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg358 : ∀ k : Fin 11, 4599 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 4698 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (358+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 369) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg369 : ∀ k : Fin 2, 4698 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 4742 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (369+k.val)-4698) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 4698 ≤ seedRef (i) ∧ seedRef (i) < 4742 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4698) := by
  have h := origin3Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4698 ≤ i) (hi : i < 4742) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4698) := by
  simpa only [show 4698+(i-4698)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4698) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4742, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs358 : i < 358
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs369 : i < 369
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
theorem osLen : os.length = 67 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 3, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<67) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<67) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4]
  by_cases h : i<4742
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4742 < 67 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4742) hj
    change Sat f (wantedMask (i-4742))
    rw [q]
    exact outGood f good _ hj
