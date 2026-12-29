import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x86408802400a0030010006, 0xb401a006, 0xe806402a006, 0x1a806402a006, 0x1a807402a006, 0x9402a006, 0x11402a006, 0x1680a404a006, 0x1a80b404a006, 0xf807303041780b805b829814009f044021c080006, 0x26812408a006, 0x2a812408a006, 0x2a813408a006, 0x10e007, 0x6f5c0a00300100038018008, 0x32009, 0x92009, 0x26010c009, 0x19e80540288130009, 0x8240b803c010007402800c, 0x6f5c0b803c010007402800c, 0x37ae04f02480bc04000c, 0xa603300d805c028013408800c, 0x35360cc035814008800c, 0x13405a00d, 0x11a00d, 0x11e00f, 0xdc9ea7342a13407c02d0048014, 0x12a015, 0x1a9c0640260090018, 0x26010c018, 0x6601700a004c824c110018, 0xcc02e014009904b0250110018, 0x6601b00b80500264126018, 0xcc03601700a004c8258128018, 0x6630130018, 0x6798130018, 0x6a68130018, 0x492018, 0x8403a019, 0x13405a01d0070035016809003a019, 0x37ae05c01a80b403a019, 0x46013005801c00d403e019, 0x37ae0a804c01e40d005801680a4040019, 0x218042019, 0x6798042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x68f82500b405401a005a019, 0x5e0100079034015406a019, 0xbc02000f2068032816006a019, 0x34800b405401e4072019, 0x2c8154092019, 0x35e9ac706b03500b2019, 0x5e010007903b01d00d0019, 0x4c825c112019, 0x920132019, 0x33d00a805100a003c01c, 0x81403c01c, 0x663413801c, 0x679813801c, 0x1e80d405a01d, 0x13e01f, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x3a01c40ca058024811005a024, 0x5680f405a025, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x3380dc05e027, 0x19c08e027, 0x35eba4105c01c4092028, 0x19e8054028810c028, 0x19e6060826410e028, 0xd4d02a010e028, 0xcf302e010e028, 0x19e8cc682a0144028, 0x6b01d80bc056829011802c, 0x6b01d80bc05682a811802c, 0x6b01d80bc05682a814802c, 0x11083b01780b005702b414802c, 0x4ba02c, 0x1c406202d, 0x36cfa9c07c02d01500a204f027009202d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x56829411a02d, 0x97015a02d, 0xd0a679c15c02e, 0x342a2a00da03f41e80e505c0250080034, 0xc805a0218090034, 0xcc05a0218098034, 0x66304420ec05e02e016a0b0056829010c034, 0xdb302d010c034, 0x97436819407a03501700b5052026011a034, 0xda03d01780b805a8290128034, 0xda03d01700b505902b4128034, 0x1a40d0986d01e80b805902b4128034, 0xd20684c168034, 0x6854168034, 0x68f8168034, 0x6a68168034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0x3f81dc0ce037, 0x17e03f, 0x2000e106e03601a00c105e02e00c0040, 0x1fa0f107403401820b805682800e0040, 0x2000dc06082f016a0a004e8264118040, 0x8003781820b704f826411c040, 0xe004001fa0c105c02b4140040, 0x7002000c105e02e0140040, 0xfd07a03b01c20d506082e015a040, 0x46210006082f01700b404f8264110041, 0x924182041, 0x960182041, 0x974182041, 0x29006802c0140092044, 0x2900710340160092044, 0x2a8134092045, 0x29006802c0140092046, 0x18e047, 0x1a9c064028810c048, 0xdeb032010c048, 0xdeb0320116048, 0xd4e68fc190048, 0x6904190048, 0x29006802c015409a049, 0x29006802b81540a0049, 0xa4028810006803281600a0049, 0x1c40a2049, 0x3c81640aa049, 0x1af4d4d85201fa0e106e81a00b0049, 0x14409804301e40b2049, 0xe603b01b80d0066832811804c, 0x11083b01b80d0067033411804c, 0x1ac8d4d87301e20dc068031015a04c, 0xd646a6c19804c, 0x6a7419804c, 0x1c40a204d, 0x7c02000f1074033416004d, 0xa8419a04d, 0xe703b81a00cf065031811c04e, 0xa804c8258124033015c04e, 0x77833c18e04f, 0x7c02000fd078837c19e04f, 0xa8419e04f, 0x7882040e2051, 0x1a3f06603200e2051, 0x1a9b06703300e2051, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xdeb035810c056, 0xd7a6b1c1ac056, 0x6b241ac056, 0x3f81e40ee057, 0xdeb03c41c20dd06602a014409804402180e2058, 0x510218100058, 0xd7ae904190059, 0x1b2059, 0x1ba05d, 0x8b42000f807083701a80d00640280130060, 0xf004001fa0e106a8340132060, 0x7803bc10007f03841b80d0067028013c060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x9601c2061, 0x69040cc064, 0x6bd40cc064, 0x6d9b6160fd07a83540d4064, 0x6bd41c8064, 0x1ca065, 0x3617a41d1f83e00e2069, 0x1d2069, 0xd9c83e00f006a, 0x36ce06b, 0x7882040e206d, 0x1de06f, 0x8c01e20ec073838415a070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0xd7a83e0102071, 0x1bd6dc983e0102071, 0x7883bc1d2071, 0xa801e2071, 0x1ea075, 0x1bd6db283f81f0078, 0x6d9c1f0078, 0x6bd41fc07e, 0x11683401600a20500248110086, 0x45a0d806802e01600a20500264110086, 0x4520c80540260112086, 0x14409e04e0248114086, 0x110828813a086, 0x10e828813e086, 0x6798144086, 0x6a68144086, 0x6082e0152086, 0x38c0e6067032018e086, 0x38c0e606b032018e086, 0x3724086, 0x264112087, 0x116087, 0x8b41a00b00538280118087, 0x27c11e087, 0x8841d80bc056829011e087, 0x4f826412e087, 0x5b827c12e087, 0x31c12e087, 0x43a0c6053027c132087, 0x7581c20d7069033c132087, 0x1108278138087, 0xdb03d81820b805b829813e087, 0x43a0e106b82f813e087, 0x5b82bc14e087, 0x31c14e087, 0x67832418e087, 0x8c01e20e80738330192087, 0x8a41a00b00500238118088, 0xcc03601700a004c8258128088, 0x12406601b00b8050026412c088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11a089, 0x11e089, 0x4c825c12a089, 0x2a4132089, 0x324132089, 0x22104f027012408a, 0x11a08b, 0x15608b, 0xd603b01780b005682a814808c, 0x11483b01780b005702b414808c, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x8b41bc0be050027c12c08e, 0x33c15e08f, 0x12a093, 0x36c0be05c02dc14c093, 0x166093, 0xda03d01780b805a82c8148094, 0x19406a0270130095, 0x19406a02d0138095, 0x6d81ec0be05c02dc14c096, 0x7581ec0d806b834818c096, 0x6b82dc132097, 0x7601f00d906b0350190098, 0x492098, 0x708364192099, 0x7083641ae099, 0x663413c09c, 0x679813c09c, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x6082fc15e09f, 0x6082fc16e09f, 0x70837c19e09f, 0x70837c1ae09f, 0x3841820a1, 0x4420fd07883a41520a2, 0x8841e40f107503a41920a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0xd6039419a0bc05802b41540a4, 0x13206d01e80bc05c02d41640a4, 0x1a407202d01500a5, 0x1a407482d01500a5, 0x5a82b41520a5, 0x39418a0a5, 0x3a41ca0a5, 0x34c0e605b02b81500a7, 0x7782bc1560a7, 0x3a41ce0a7, 0x4b20a8, 0x6a815c0ab, 0x7782fc15e0ab, 0x8881fa0e8072831016a0ad, 0x8c01fa0f1070835416a0ad, 0x7e830417a0ad, 0x7e83c41da0ad, 0x3dc0fe077839819c0ae, 0x7883bc19e0af, 0x11087c01e20ec073838418e0b0, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x6c81680b3, 0x6c816c0b3, 0x3e80f807a83901a80b4, 0x11804001fa0f107283701780b5, 0x3ec0fe07c03dc1cc0b6, 0x8842000fd07a03b01b80bc, 0x1c406a03301900c5, 0x1c407203501980c5, 0x7a83641aa0c5, 0x7281980cb, 0x77837c19e0cb, 0x7e83841ba0cd, 0x70837c1ae0cf, 0x7883bc1ce0cf, 0x3c41c20d1, 0x7481a80d3, 0x7e83841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x70837c1b20d7, 0x70837c1ba0d9, 0x7c83d41d20d9, 0x3f41ea0dd, 0x4041e20e1, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x7c83c41d20e7, 0x3dc1d20e7, 0x3dc1de0e7, 0xd7a83e41e20e9, 0x1fa0eb, 0x1fa0f3, 0x1fe0fd, 0x42a119, 0x408129, 0x410129, 0x428129, 0x37ae129, 0x412135, 0x37ae135, 0x410149, 0x41a149, 0x37ae149, 0x43014d, 0x37ae14d, 0x418171, 0x37ae171, 0x37ae179, 0x442195, 0x45a199, 0x4421a5, 0x4521a7, 0x4421ab, 0x4421ad, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c7, 0x4421cb, 0x4421cd, 0x4521cf, 0x4421d3, 0x43a1d7, 0x45a1d9, 0x43a1df, 0x45a1e1, 0x4521ef, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x9704b0248, 0xa844b8248, 0xa844ba249, 0xa804b8258, 0x542259, 0x542265, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a3f, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3615af5, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x36c9b0b, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x3c41c20a3, 0x1b0b0f804001f00f107603400d2029, 0x6bd41f00a803400d405a029, 0x690342622107e83c41c20c105c02c815a0a404e026011a035, 0x7e83c41c20c105c02b415208c, 0x11003f41e20e106082e015a0a9, 0x7e83c41c20c105c02b4152098, 0x11688a41f00f107303841a80cf064030417e0ae054027c130088, 0x1fa0f107083041700ae05682600e0035, 0x1ac7d2083581a80cc06401a00c8058, 0x7e83c41c20c105c02bc15a070, 0x8b444221d0e303c41cc0e106e833c1980c806082e013c09c04c8238114088, 0x6d01fa0f807a03981b20d606a03301900c105c02d81640ae05682a01480a204e026410e06e03401900b804601f00b403200c, 0x1a1207c03301900b805b02b815009c04381b80d006402e016008c03e01a80b402800c, 0x1a3f07c03501980a803400dc06a02d0148050018006, 0x1af4d1f83e01a80cc06401a00b00460120050018006]
def ts : List Step := [⟨0x4420fd07883a41c20c105c02b4132070,99,0x118023806b031a02b80618189033a0168025819c00d405f80cb818202fe05f40cd800900d000740490021004e0668049807c01b001b00938117014603cc03800aa01aa036400701090192066407800ec01cc006808280a4022003b80958135024202dc08b013f027c02c405300ba021c02e00ab816e02d605c00b7815902cc05900b1815f02c401c4029807602f002b008d011b021a04300b5015d02b8056c0ad013402780638092810b028c05100a28120023e02ec0cc00b3⟩, ⟨0x8801fa0f107083041700ad,8,0xec0468039019302c004f0085811f⟩, ⟨0x7e83c41c20c105c02b4132070,32,0xe803ac08a00f101a20080028819201d2033001c80590234055c03a807700ec05c80b8806e0172067809a013c0216048008f815b023605680cf8198⟩, ⟨0x8b445222110e83e01e20e6070835c1a80cf064030415c0a804e0260110087,3,0x65406e00da⟩, ⟨0x3f41e20e106082e015a070,68,0x2c0630016805a00be017000f80ca034203fc055009400b6024803000e6003403e8082811001dc01cc0958121022c04fc09f00ba021c02e00b6016e02e005bc086816402c6057c0b1006e00e201d80bc00ac00d004680cb01940200068008d8198017604d009e018e024a042c0a30144028a048008f815602b4056c0ae819f⟩, ⟨0x1fa0f807883841ba0cc06402a013008804301c40d0058,13,0x800306021c0c281500178028005080cb02fa05ec065018e⟩, ⟨0xfd07883841900c105c02d01640ad04c023410c048,14,0xc8805c010203200cf817b0194063802c005302ec040005f81a2⟩, ⟨0x3f41e20e907283841820b8056826011a086,42,0x4c80c2006a02200d201a301f201cc095813f027c048008f815d0166007c07b00f8018803180860162021a05140a2019f031c04940b1807100ec05e409e010b026803c802c005302ec040005f81a2⟩, ⟨0x3f41e80f107483841820b8056826011a086,43,0x2640610035011006900d180f900e604ac090011f02ba02cc00f80f601f00310063010c02c404340a28144024a058c038807602f204f0085813401e401600298176020002fc0d10140021e06940cf818e⟩, ⟨0x1fa0f107483841820b8056826011a086,35,0x24404a80a702760698091810f034a04bc07900f0026804940a3012002ce067c056016902e005880b6816e02c602f8064815f00e201d80bc80bf0344042c09e018e⟩, ⟨0x1fa0f507883a41c20c105c02b4130086,39,0x47808980a501de04e807a80a8014e04ec0a30120023e0560056016402da05b80b180c902be03840d38125018c04300868145031c05100cf816200e201d80bc80bf034404f00858134⟩, ⟨0x13206d01e80b805a82c815a094,2,0x310069⟩, ⟨0x1980b40430140068030016808001c008,5,0xf0032063002e805f⟩, ⟨0x1bd706602a0144086034014006a030016806401c008,10,0xbf018002f802340250019005e003c0a5802d⟩, ⟨0xfd07883a41c20c105c02b4130086,52,0x6a026403f00a0031806ac0d501a9012e04c4039812b0350006c07081a701f003d80be80c4005a05ec0630012003e032809a01250240047c0ae817a02c4058c038807602f2042c09e00b3021804340a2818e0288067c02a005302ec040005f81a2⟩, ⟨0x6bd347e0d406603200d002400c8050018006,13,0x14e010400d4000009a001602300c1008002fe00400c18185⟩, ⟨0x68f81680a804e01a00b8035016806402800c,8,0x7c0050017003d029205ec018817d⟩, ⟨0x7883a41a80cc06402d01500a204e01c40b80350168078032006,26,0xe018302f8026c01d0032005405540a680b4016a06340c580bc0320050c0c38188031206180d681ae000802cc0010009⟩, ⟨0x6bd731a0f107483201700a805101c406a02d,8,0x9202040bf017c009c06400a180b3⟩, ⟨0x11083f41e20e907083741700b404c021c0e2035,40,0x20544008801700ae0078006808c030602680c281b0012e00140be803c030405ec0120026004a06bc01f80da020a04c409b00a4021804340a2818e02880008004800e00a605d808000bf⟩, ⟨0xe603f41ea0f107483701aa0d006403101700ad054028813007102c00d4030006,26,0xc600af02a0010c03c801800160238048001e0116060c0c2818403600608012002601660008004805302ec040005f80c0⟩, ⟨0x2d015009803a01a00b003501680a4048019,10,0x1d802b0052051c0a6014a029205200178030⟩, ⟨0xe206802c013409202400a0030010006,4,0x29c000003c800b⟩, ⟨0x3591a9bd1f87301e20dc06803201880ad03881a00b002400a0030010006,4,0x10006d00458183⟩, ⟨0x8843c00fd07883a41c20bc05c02d015a0a004c021c0e2035,47,0x55401980c2031a02c005e0188031206140da817d02f6013002681b3000800400d9012e025004fc060013a014604ac05401b1001204d009e012002d005cc0560179016604300868145031c0510001000e00a605d808000bf⟩, ⟨0xd6483f81f00d603a01c40d0019,11,0xdc04f81550184063405e00c30310062404f0185⟩, ⟨0xd646a6f47e1cc07e83d41e20dc06a83401900c405681c40d00580168090010006,18,0xc600af02a0010c03c8018000e06d40010184030403000400183012002fc047008b⟩, ⟨0x4421e007e83c41d20e106e02f01700b4056828010e07101a00b4032008,35,0x200dc004d02f601900c00183036e04b8094013f018004e009d00a3025602ac054013402780518090016802e602b00bc80bf016604340a2818e028800380338066⟩, ⟨0x5c02d015a0a8051021c0b8034016809403c019,14,0xc0801500c800a00bd803a009a01100030008000400380be0065⟩, ⟨0x6a03301900b805a02a014408703881a0068028012007803200c,12,0x9202040d68064000605ec01d004d001c01980be0065⟩, ⟨0x34820d406603200d0058,8,0x1360208046818302a002040c00181⟩, ⟨0x347e1b407a03c41d20d406603201700b205682a013809804a016006802d0148090032006,17,0x2c016802d40c68143030e06200c481ad000600f4017017b00c606f00598002⟩, ⟨0x8843c00fd07883a41c20bc05c02d015a0a004c021c0e2019,53,0x420068052c05a00b5031a02880a181870310062401b010a0152028c0de81bb037400fc06d00fa020a04ec0988136014806e409a015602ba02b00bc80b3021a05140a20002001c014c0bb0100017e04980ae00660304019c009817c00ca06d8086018e⟩, ⟨0x4421e007e83c41d20e105e02e01680ad050026010e071,38,0x2400ad00f6021005100bc028606140200085030605400a58081030006040040064009c05ec0120025037c05f003281b6016604300868145031c051002a005302ec040005f800e⟩, ⟨0x34820d406401c40d0006,11,0x1e000600a201360614042818302a002040c00181⟩, ⟨0xfd07883a41c20dd06082e015a098,43,0x50407e00d2021e03580840058022c049c030806201f40368082813b02680638092815602b805740af015f00a605d8080011e02c801a40df81ac02dc058c038807602f204f00cf811f021605e805f81a2⟩, ⟨0x7e83c41d20e106082e015a098,27,0x4e8052812b0150070408f01bf035804d0090011f015805900b7016300e201d80bc80bf0344042c09e010d028a06380a2019f⟩, ⟨0x4420fd07c83c41d20a2,3,0x43c0a0013e⟩, ⟨0x10007e83841820b50568274132040,5,0x6f01e20414085811f⟩, ⟨0x11088743e00f107603a41ce0e1058027c132087,3,0x36008c8123⟩, ⟨0xfd07883a41c20c105c02d415a087,44,0xb205dc02900e301ba04e40050070024e04440948116027e043c0e280d501a60368068000e024a048008f815c02ba05e80af816402e005880ab816300e2042c0e1819f031c07100e1007602f202fc0d1013c⟩, ⟨0x15087381dc0d0067832818c08e,2,0x488095⟩, ⟨0x1fa0f107483841ba0d806082e016a0ad,55,0x18809380e801fc03f408301c701ce0314054814602b805740b4816b02da02f809a80a602dc058c056013402d4048c0b801620282043c08b005e020603240af8071021607100e1007602f204f008f8125024001a40bd00bf034407180c7013b025e04c40b3819f⟩, ⟨0xfd07883a41c20dd06082e016a0ad,42,0x3e80830306054004e809a030a02f405e00a10204028c0e40097026202cc0868145028802980e1016e02c601c403b010b015805e405f81a2026804f00e1819f019e0608065817d02f603280e3018e⟩, ⟨0x7e83c41d20e106082e016a0ad,39,0x1f4041818302a0027404d0185012c02f405e00a10204028c05401c90304032c06781c6016604340a28144014c07080b7016300e201d808580ac02f202fc0d101340278070c0cf818e⟩, ⟨0x3e80f807a83a41a80b4,2,0x94013f⟩, ⟨0x1f00d606a032014408604081c40d0050,12,0xfa020c0c18150013a02680c280bd0178033c0c100cb⟩, ⟨0x22d11088743e01ce0e303f41f00f107703b01c20d606603201820b804c82180e2068,29,0xce0246071c0738106018a02a405180a10398025c0be817b019203280c70125021605180b680a602dc02b00bc80bf026804f00978167⟩, ⟨0xa8445a22107603841ba0c105e02e015a0a404e0264128087,16,0xa40164083817701e800e409c802101c4035406d00d401a004940858157⟩, ⟨0x3f41e20e907083041700ad,56,0x4400e4063817701da0164077004f01cc031408101cd0192073807d8105026204ac0e581130394070c05301c2021a043005f00b3026806380928144028a048008f815602b0056c0b9819f0158057c0b3016902e005880b7015702c601c403b0179017e0688085813c⟩, ⟨0x1a1307c03501980c805b02a014408603881a00b0024,10,0x25004102f8052c035017e017a06f005080cf⟩, ⟨0x7c03c41a80cc064028810c08103881700a002d,15,0x1e800b801900fa02300c181520134061405b00bd0178033c0c100cb⟩, ⟨0x3e01980c805a02a014409e04e021809802d,7,0x6200c2805500fa023004680cb⟩, ⟨0x6b03300fe07c03c41d80d806b83501980c805e02e01680b005682a01440a004f027013209404602180e206e03401700a002d,27,0x21804c80c100fe06300aa005603a407440e8004501dc03b407f00c70046008801c817700b202fc0bd8104031406100c100cb⟩, ⟨0xfb075838c1b60d606a83481980ca03f81f00f107783b01b00d706a034819c0cc05e02e01680b005682a01440a004f027013208904301c40d005c,26,0x7e812a019a00e007b80c7027a009c08c011c023603b4089017500a0013c02981d301f605e405f80b70130032c07300ea⟩, ⟨0x9904442210f807581fa0f407883a01c20d706903101700b505802b4132089,18,0x31012701d003f807e81420246043c08e8069031c05700ae8124024004d009e0102⟩, ⟨0xfd07c03c41c20d706082e015a099,64,0x2f801280bf018f016407500ea812c030805f4075018202f6031406600cb02080368099010a020a04ec09880a4015201b4081018e028c047c0ab015802b4056c0b2817a02c205980b5815e02e8057c0ab8124039e0480092817002c404d4053016e02c601c403b010b015805e405f81a2026804f00b5019f⟩, ⟨0x7c02000f807883b01a00a805102180e2069,11,0x5f0025017e031e02c80c20182019605f40bd80ca⟩, ⟨0x5c41ac0d406402180d0050,8,0x106026404e007e0318053c0aa0153⟩, ⟨0x3f41f00f107083301900c105c02b4132086,55,0x74808e805600a0039806281d8021e046c0998122020c02a405180a1039804b004b8146023e05680ad816502c205b405b8124039e0494053016e02c602b00eb00c902be03200cf817d02f603280eb80cc02e00588038807602f202fc08581a20240063809e0134⟩, ⟨0x3f41e20e106683041700ad,26,0x9800ab0112022809880f2011e05a00cf80ac02dc058c09201cf0240049409a017002c401c403b0179017e0688085813c⟩, ⟨0xfd07c03c41c20c105c02b4132086,16,0x18a03a808081d902680638092816300e201d80bc80bf0344042c09e01da⟩, ⟨0x9904601f60f007783901c40db06d03641980ca03f41f00f107403841ac0cc06483041780b804c821c0c0040,26,0x93811101b603ec08300e2022a041409d813701be037806b812d015201b407000e501c804040858146014c04d009e00d0⟩]
def os : List (Nat × Nat) := [(414,0x4420fd07883a41c20c105c02b4132070), (415,0x8801fa0f107083041700ad), (416,0x7e83c41c20c105c02b4132070), (417,0x8b445222110e83e01e20e6070835c1a80cf064030415c0a804e0260110087), (418,0x3f41e20e106082e015a070), (419,0x1fa0f807883841ba0cc06402a013008804301c40d0058), (420,0xfd07883841900c105c02d01640ad04c023410c048), (421,0x3f41e20e907283841820b8056826011a086), (422,0x3f41e80f107483841820b8056826011a086), (423,0x1fa0f107483841820b8056826011a086), (424,0x1fa0f507883a41c20c105c02b4130086), (425,0x13206d01e80b805a82c815a094), (426,0x1980b40430140068030016808001c008), (427,0x1bd706602a0144086034014006a030016806401c008), (428,0xfd07883a41c20c105c02b4130086), (429,0x6bd347e0d406603200d002400c8050018006), (430,0x68f81680a804e01a00b8035016806402800c), (431,0x7883a41a80cc06402d01500a204e01c40b80350168078032006), (432,0x6bd731a0f107483201700a805101c406a02d), (433,0x11083f41e20e907083741700b404c021c0e2035), (434,0xe603f41ea0f107483701aa0d006403101700ad054028813007102c00d4030006), (435,0x2d015009803a01a00b003501680a4048019), (436,0xe206802c013409202400a0030010006), (437,0x3591a9bd1f87301e20dc06803201880ad03881a00b002400a0030010006), (438,0x8843c00fd07883a41c20bc05c02d015a0a004c021c0e2035), (439,0xd6483f81f00d603a01c40d0019), (440,0xd646a6f47e1cc07e83d41e20dc06a83401900c405681c40d00580168090010006), (441,0x4421e007e83c41d20e106e02f01700b4056828010e07101a00b4032008), (442,0x5c02d015a0a8051021c0b8034016809403c019), (443,0x6a03301900b805a02a014408703881a0068028012007803200c), (444,0x34820d406603200d0058), (445,0x347e1b407a03c41d20d406603201700b205682a013809804a016006802d0148090032006), (446,0x8843c00fd07883a41c20bc05c02d015a0a004c021c0e2019), (447,0x4421e007e83c41d20e105e02e01680ad050026010e071), (448,0x34820d406401c40d0006), (449,0xfd07883a41c20dd06082e015a098), (450,0x7e83c41d20e106082e015a098), (451,0x4420fd07c83c41d20a2), (452,0x10007e83841820b50568274132040), (453,0x11088743e00f107603a41ce0e1058027c132087), (454,0xfd07883a41c20c105c02d415a087), (455,0x15087381dc0d0067832818c08e), (456,0x1fa0f107483841ba0d806082e016a0ad), (457,0xfd07883a41c20dd06082e016a0ad), (458,0x7e83c41d20e106082e016a0ad), (459,0x3e80f807a83a41a80b4), (460,0x1f00d606a032014408604081c40d0050), (461,0x22d11088743e01ce0e303f41f00f107703b01c20d606603201820b804c82180e2068), (462,0xa8445a22107603841ba0c105e02e015a0a404e0264128087), (463,0x3f41e20e907083041700ad), (464,0x1a1307c03501980c805b02a014408603881a00b0024), (465,0x7c03c41a80cc064028810c08103881700a002d), (466,0x3e01980c805a02a014409e04e021809802d), (467,0x6b03300fe07c03c41d80d806b83501980c805e02e01680b005682a01440a004f027013209404602180e206e03401700a002d), (468,0xfb075838c1b60d606a83481980ca03f81f00f107783b01b00d706a034819c0cc05e02e01680b005682a01440a004f027013208904301c40d005c), (469,0x9904442210f807581fa0f407883a01c20d706903101700b505802b4132089), (470,0xfd07c03c41c20d706082e015a099), (471,0x7c02000f807883b01a00a805102180e2069), (472,0x5c41ac0d406402180d0050), (473,0x3f41f00f107083301900c105c02b4132086), (474,0x3f41e20e106683041700ad), (475,0xfd07c03c41c20c105c02b4132086), (476,0x9904601f60f007783901c40db06d03641980ca03f41f00f107403841ac0cc06483041780b804c821c0c0040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 414 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x235901c7f83fb1f40f907c63d51e88f3074e3961bb8dd86d23491a28cf866e32418d8c1c60a3041818be45f02f71788bc05b42d71508a344561e50d6853427e12409004041e40ed07203801b20d504a822808003e01e80ec06202e011808403e01d00e003c00a001 else (if page<2 then 0x55eaaf1572a9e541a9894a4a4c51f28f5478a304e9a6fd36c9994cba6012ec95746322b513a86f43721b50d886b41f20f506c82b413a0990328174061ed8ecc75839e1ce0e6070237b9ba4dcc6e23701724b6c5b42d916b0b425872bf95a0aa254328d143ca1c509 else 0x7c6be21ef4f797b43d59ea0f177643ae1d66ea074bba39ca2e3c71738b1c56dfc6c63629b12d886b4358dabcd14684b4219d2ce766fb3559a8cd165eb2f1972c8b644b211892c4461fb07d822bdc5e8aed5752ba85cb2e2970cb085802bc15c4add56dab3d580abf)) else (if page<5 then (if page<4 then 0x936493247923290748123d71dc8ed47563931a88d2464a30517a8b9c5ca2cd1618acc5262911428a0c50227313488cc4562010e686fc32e1910b685942b215709784ac24611707883bc16a0ad05081ac0aa05302080d406602b0137fe3fe9fecff57f53f39f9afa3 else 0xaca564eb23583abad5baad5560aafd56aa9b546a9ed4eaa5d51ea8e538a9b34cca4a515a895439a1a50c685b428a12d07e82b410a0350168073f29f8ced27553a19ccce1270736e9b64dae6b53579984cbe651324988cbe65ef2ef976cb8e5bb2bd95e4ada563270) else (if page<6 then 0xbdcdee2f6f7b6bdadeb2f577a9bd35e92f47791bc65e2ef15789bc1ddceed3761bacdd3ae95742b9e5ccae55728b93dc9ae4b724b91dc42e17705b7cdbcedd36e2b705b46d936b5b58d9aacd365db2cd962c57626b055822c0b604afad792bad5c2ad95692b3f59e else 0x30fd87dc3e61e70ed875c39619f0c9863c3161870bf85bc286126f977cabe3df1af897c3be15f06f817bfbdf5ef6f797bb))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 14, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6092 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 398) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg398 : ∀ k : Fin 16, 6209 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 6271 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (398+k.val)-6209) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 414) : 6209 ≤ seedRef (i) ∧ seedRef (i) < 6271 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6209) := by
  have h := origin3Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6209 ≤ i) (hi : i < 6271) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6209) := by
  simpa only [show 6209+(i-6209)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6209) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6271, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs398 : i < 398
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State4]
  by_cases h : i<6271
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6271 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6271) hj
    change Sat f (wantedMask (i-6271))
    rw [q]
    exact outGood f good _ hj
