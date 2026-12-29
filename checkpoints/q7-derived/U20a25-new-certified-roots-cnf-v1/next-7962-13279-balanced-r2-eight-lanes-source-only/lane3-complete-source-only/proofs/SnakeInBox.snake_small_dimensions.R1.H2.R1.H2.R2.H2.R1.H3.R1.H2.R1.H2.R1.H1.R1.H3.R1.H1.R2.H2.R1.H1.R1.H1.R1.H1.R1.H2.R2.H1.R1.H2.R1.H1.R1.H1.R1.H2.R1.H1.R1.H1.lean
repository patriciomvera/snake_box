import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x47007602000f8074022005, 0x1b807c02e007, 0x3380dc04e007, 0x334411804c024c0b003801b8080014008, 0x19a208c0260070037010007c028008, 0x930148064014009, 0x112009, 0xcd1046013009302c012403e00a, 0xd3702a005000b, 0xd600b, 0x34d800b, 0x33a024a10280f807402000f807002c00e, 0x6f5c0dc03e01800bc04c00e, 0x34d8140040010406e030010007c02200f, 0x17807c02200f, 0x67402800c105082000c204101c00dc060010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x1a6c02080e8062011, 0x1a400540104062011, 0x126013, 0x4600b0038010006402c014, 0x6f5c1820b703c81d00d004101b80a4048014, 0x37ae0c103c81d80e806802080c8048014, 0xdebed436460c103c81d80e807102080c8048014, 0x66015, 0x7a015, 0x2f011804001e40ec06101c0080032016, 0x1bd702d80f807803b019008003e016, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x23208003c819c0b003e01c00dc064016, 0x1b807c032017, 0xcd265dc130018, 0x6688130018, 0x1bd706082dc0f206702080dc052019, 0x308164092019, 0x364409303081680b2019, 0x3c81840b2019, 0xcd106701780a004d025011801c, 0x668813801c, 0xa002000c204101f00e006001d, 0xa001f40c204101b80c004001f, 0x30810404201f, 0xdeb83800f405b02080f807601f, 0xbf02000fe07d03b016c07c01f, 0xdd585f81fc079035818407c01f, 0x1ba90a083f8100076037018407c01f, 0x37560fe035818408201f, 0x30817c0b601f, 0x3f81840be01f, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x7a025, 0x3380dc052027, 0x3380dc05e027, 0x1bc0ce027, 0x34dc0a801d00b8058028, 0x68033a20f106082c4058028, 0xd3702a00d6028, 0xd3602c4122028, 0xd376744150028, 0x69b0150028, 0x34dd9d102080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x3c81a40ce029, 0x152029, 0x1a6ece880e805c02c, 0x10407a02d, 0xd36010407a02e, 0x15e02f, 0x33a024a0a002841320800308104070030, 0x34dc0a80388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x162031, 0x380076033, 0x7a033, 0x104072037, 0xbf02000fe07a038819c07c037, 0x5e0100079034019c0b0037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x3f81e40ee037, 0x6eaf6a1b230db03a41700b704981e40ee037, 0x5f82dc14e037, 0x99816e037, 0x6eaf6460fc07502000f20720320160082038, 0x1b50d9185e00f207603a01c4082038, 0x3753b4ed9085041f807903b01c4082038, 0x5e010007903a019c0b0038, 0xbc04001fe0f805f02f01700b0052028013209304001e40ce038, 0x5e010007903b01d00d0038, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81ec0b603b, 0xd603b, 0x3f81f40f603b, 0xd2002b815803b, 0x17603b, 0xea03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01b80bc03e, 0x5f810007f03d01d80bc03e, 0x494040, 0x2f007903b01840aa041, 0x37560fc04001e40d6041, 0x6082c4142041, 0x6082fc142041, 0x6082fc162041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3081640a2049, 0x3c81840b2049, 0x5e010007903b019c0c2049, 0x3881bc0da051, 0x1a2051, 0x1b2204981680ac054, 0x5e0100079034019c0c2057, 0x2f008003c81d80d0058, 0x35edac704981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0x3e81840ba05b, 0x1ec0ba05b, 0xe605b, 0x3f81f40f605b, 0x37560fc04001e80d805c, 0x1ba05d, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x1bc0d2067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0x69bb3a206b, 0x34d806b, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x19d107c03a8126078, 0xdd56c841f0078, 0x3f40fe07d836817407a, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6520114086, 0x126087, 0x4001d00c105f02f01700b00548290140088, 0x6a01d00b805802a4148088, 0x6482a4122089, 0x6482a4132089, 0x8901d40c105f82dc15808a, 0x12608b, 0x3180cc06082c415208d, 0x608284132091, 0x788304162091, 0x788344192091, 0x78834419a091, 0x12a093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x6601b00c905c02a4132093, 0x136093, 0x10007a02f81780b80580290140093, 0x4380fd07282e0148093, 0x166093, 0x11084001fa0e506e02f0170093, 0x4420e907282f0170093, 0x7f41fe0fd07883a01ca0d006082f8170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x8941e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x60828413a099, 0x8741f40be05e02ec16409a, 0x49609a, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x6a01d00b805802a414c0a4, 0x8a41e80ec07403941880a4, 0x3941520a5, 0x39415a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1a6c06082e81620a9, 0x7883041620a9, 0x7483941920a9, 0x1a6ece882e815c0ac, 0x7f02000fd07d03941780ad, 0x4941fa07f03ec1b40ad, 0x3dc0fe077839819c0ae, 0x6082fc16e0af, 0x7f83c41de0af, 0x45210007f83f41e40f107503a01a00b0, 0x7c02000f107603a01a00b0, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83f41f60bb, 0x7f02000fd07a03b01b80bc, 0x7f02000fd07d03d01d80bc, 0x4940c0, 0x1c406a03301900c5, 0x7601f00e006c83581a80c8, 0x7883a41ca0c9, 0x7883bc1a20cf, 0x1ce0e5, 0x3b41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x408119, 0x41a119, 0x42a119, 0x432119, 0x37ae119, 0x37ae11d, 0x40a137, 0x37ae137, 0x418141, 0x432141, 0x37ae141, 0x37ae161, 0x408179, 0x41a179, 0x428179, 0x430179, 0x37ae179, 0x40a17f, 0x43017f, 0x37ae17f, 0x45218d, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x44819d, 0x4401a9, 0x4521a9, 0x4401b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4521c5, 0x4401d9, 0x44a1d9, 0x4401ef, 0x4401f1, 0x4521f1, 0x43a1fb, 0x4481fb, 0x4421fd, 0x4481fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x3485a01, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0x7282dc12603f, 0xce803941700a90500264126091, 0x4420fd07282e0148093, 0x8003d01e20e807283401780b70580290140093, 0xd360460126058010007c032008, 0xdeb6ea42000e505e02dc1600a4050024c0f2075, 0xd360460126058010007c032011, 0x1b2307c03c81d4078, 0x1ca0b7049818406c01f, 0xce805002300a104982000c203e01b80c003e00a, 0x4001f20e505b824c0c201f, 0x19a208c0284126037014807c02000a, 0x2000ff07e83c41d00e505e02e0152093, 0x8003941780b704982040c201f, 0x6eaf4d810007282f016e0a8049818406001f, 0x364410007282f016e0a8049818406001f, 0x4001d00e505e02dc15009303080c005201f]
def ts : List Step := [⟨0x2000e807282f016e0a8049818406001f,78,0x6a80b601560470008806e0226003c01a80ba001a02140130090013402080150083003604a000e0063007e016809f8129012802340208009008a010c0a3009d013c0134036803d00ac00780990037007004c0087010b020a03fc0a200fa026a04f407c8134028a031806400ac016602b407480ee011e04c409980c701ec04d8017805700e2034c05e808c00be04f80a00143⟩, ⟨0x34d81d80d4067033018c0a004601f00e807002f01700a9052024c10006101f00dc06001f,22,0x5780070168001406680bb005600b009f8129001604b005c80ee005a007801c0057005e01c406980bd⟩, ⟨0x3539a6dcd106602f00b8054824c10007903a019c0c2037,12,0x4c02f003c002a010601f0031805a00ae01c406980bd⟩, ⟨0xdd5e9b734410007282f016e0a9049818406001f,57,0xb4019a00ac06a013f01d40258019000a011a0524016008f026204cc06380fa01fe042c087002d00da00e00a18110023204e008780cf0228033807c00a90072041409a813600ae04f801780710172030006c00e901dc034c05e813d028003d8064009e026803240990130⟩, ⟨0x375610007403941780b7049818406001f,74,0x7100f201cc03a00a100f700840268030805a009e0250046804c012c04a40a5009d013c04f409a00c9026404c00a40114021e0484090011e022a044006700cf027003e0054804d00da00dc01c80380216041407f80fa026a02e406000c801d203b804780f3025a04bc0988133018e03d809b002f00ae01c406980bd0118017c09f01400286012c06c0147⟩, ⟨0x37afa6c07282e015209304001e40ce06101f00dc06001f,34,0x88137001e0098006802a012000fc031801b009c01b401e8056003c00e009f810b020a03fc05600b3015a03b8017805700e2034c05e800b025004a4096005a⟩, ⟨0x4001fa0e807282f016e0b00548280126037,11,0x35802f0115017c04e007c00e901dc034c05e80d8⟩, ⟨0x4001d00e505e02dc1600a0049818406001f,47,0x1900750033004c0240015006500c60420081802e0150053409d802f00ae01c406c00cc025204b002d014c011c024c04e009f01f2032007b0097011e04c009900ca0148052c0658140028e050c09f013601d203b806980bd⟩, ⟨0x6f5b753a6c07e83e01ca0e005f02f01760b8052028012608003c81c40ce06101f00dc03e011,22,0x7f010d0278016001500aa004c03ac05300bb01a4047808800bf02700300017807101a602f4094812c⟩, ⟨0x2000e807282f016e0a0049818406001f,48,0x5c0188054014f0132004806e00dd008801d80a7002f00ae01c4046005f009603600660128025204b002d014c011c024c04e009f01f2032007b0097011e04c009900ca0148052c0658140028e050c09f013601d203b806980bd⟩, ⟨0x34d81d80d4067033018c0a003e01d00e005e02e01520a4050824c10006101f00dc06001f,18,0x12000c004c003807d80500020052001b802d01dc00bc02b807101a602f4094812c⟩, ⟨0x6a681fa0f807403941c00bc05c02a414209304001e40ce06101f00dc06001f,36,0x54001001300b100f201f008400fc0206054400380af0228043c08f011502200338067813801f002e4060002f00ae03600058129025804c002d007401dc01c406980bd⟩, ⟨0x10007403941780b7049818406001f,55,0x4580578112016202f0013002a010601e4031807c0210040c01700a10150054803a01500298016804700950252024c04b812c013804c004f8132014803e406600ca029603600a380c8019603a407700f6011e04d8017805700e2034c05e808c00be04f80a00143⟩, ⟨0x10007282f016e0a8049818406001f,36,0x11a010c02d001a003601b401e8056003c022001c0084020a03e809a813d01f2051406400ee011e04c409980c701ec04d80178057027c01c406980bd0280050c0488153⟩, ⟨0xdd584001f00e907283801780b8054824c10006101f00dc06001f,39,0x234064814c012e04c803b807800f201e801e003b011603b00548035011000e40420106020a03e809a808f0266031c07b002f00ae01c406980bd01e8049c06800f50172030006d00de⟩, ⟨0x8003941780b7049818406001f,48,0x17404fc004010401fa04280848059011c04a4049807b0016025c096009c00f204c004f8132014803e4065015501e003780aa011e0220030804881530188031406400cb01d203b806980bd01ec023c09b008c00be04f80a00143⟩, ⟨0x1b7d07c03a8126078,4,0x13e026c09e80c8⟩, ⟨0x10007e83d01e20ec07402f01740b705802bc140093,18,0x7200a5014c03a00768122024a048c08d81190230035007180c601d203b806980bd⟩, ⟨0x1a4008003f41e20e807282f016e0b0050024c12203b,20,0x1de02dc05c011d01ae04e406780d900d6056007b80f8018802e406000e901dc034c05e806c⟩, ⟨0xd36046012607903080a403e019,8,0x27400a8003002f00e2034c05e800b⟩, ⟨0x8941f00e005c0280132093,3,0x2ec08f8111⟩, ⟨0xdd5e9b02000e505e02dc14009303c818405201f,38,0x5480e000cc038401b005c016402ac06a00d5024c049008d015b004c056806300b301d203b807b01360118017c09f01400286015007f810e026a04a4096004802ac01c406980bd⟩, ⟨0x2fc08003f81f40ce06101f00ec06e01f,4,0xd401c002d8036⟩, ⟨0x6eaf4d810007403941780b7054024c0c201f,57,0x29027400800030024004c056c08d00d5015605740548159011c02640498157027a0570008805502500504024012900a6005c023000b012e04b009700c8019602b005980ad01d203d80478136005e023002f813e0280050c02a005202ac01c407700d3017a03fc0870135⟩, ⟨0x44810007e83941c00bc05b82c0140093,15,0x38407000b201a8035409301240234031805980e901dc034c05e80f6⟩, ⟨0x5e023008003c81d80c203801b808003e019,2,0xf8024⟩, ⟨0xdd5eb1c44810007282f016e0a004981d80c201f,33,0x85006202080558060015203540af811a018c03a4077008f026c015c03880d3017a023002f813e028601500ab010e026a04f40a000f60190027809a00c9⟩, ⟨0xdd584001d00e505e02dc1500a0049819c0c201f,62,0x6f815801b2036c05481390140028805b806501340044036004a0092004c023804502520094013015b02c202b005980ad01d203b8095012b0262023002f805402ac027404f013400f001f009980c702c0016809e80c9026404c00af014001ec032008580ff026a050c02b813e005e01c406980bd⟩, ⟨0x1bd7d3766881500a104981d80ce037018808003e018,25,0x220006000800000010082002400a80140026004801600b501a200980940018016603b802b807101a602f40800102⟩, ⟨0x6eac2000e807282f016e0a8049819c0c201f,61,0xc300fc03b401d80ab014c021c0340030006a03dc04280a901040280051008100ca02680250049008e0114094816300ea05880b0005a018c03a407701310266031c09b002f00ae01c406980bd0118017c09f014302ac03fc083010b026a04f40a000f6013a027809a00c9026404c00af00c8⟩, ⟨0x375610007403941780b7054024c0c201f,58,0x1d002a00fc022c01300e50182056c08d811902be03540a0809a002604a4028807300860258019000a00d202340b2009d013c04f409a00c9026404c00af010e020c03fc07d0135019003a4077008f026204cc06380f6026c00bc03880d3017a023002f813e0280050c02a0156⟩, ⟨0x1bd7dd4ec8b34410007e03e01780b7058028012608003c819c0c203e01d80dc05201f,24,0x1aa029c08d00680060056c03f80a0004c02000328072004e042c07480ee00ae01c406980bd0118017c02d004a⟩, ⟨0x1baa08003c41d00e505e02dc140093048818405201f,52,0x234056c06a8026015405680ae80fd021804240838065014202a00b3015901d203b809b00570118017c0a18054019804b8094812c012a01200ab007101a602f402d013e00940238049809c013e03e406400f6012e04c009900ca011e02900658140⟩, ⟨0x10007403941780b7054024c0c201f,47,0x880120101004c03ec05a814102ce004401f005a0250026404700480252014c00b8093008c002c04b812c025c0270098009f0264029007c80ca02ca032006580ac016602b407700f6011e015c09f007101a602f40a00156⟩, ⟨0x1bab0f804001fc0fc07c03b01d40e907002c012608003080f806e01f,26,0x73809200fc01f404c008a00b800ec03780890062021804400360108043808300ab006802a409a80cb005e01c406980bd⟩, ⟨0x10007282f016e0a8050024c0c201f,54,0x11815a0054009002a8026011c01200948093008c025c096009c0260027c09900a401f203280b480bb01aa057c06400cb01ec023c09b005700e2023002f813e0280050c02a015601e8033806d00b9018003d40880119023c0484061016801d203b806980bd⟩, ⟨0x2300f807502a014209303c00dc06201f,15,0x50400b8046001604b80980132019204a409e80a3019001c406980bd⟩, ⟨0x1a6ccd104601500a104980dc06201f,8,0x282005c023000b025c01c406980bd⟩, ⟨0x6eaf3441b6074839416e0a8050824c100079035018406201f,30,0xb0016300ba023404a00e901dc023c0988133018e00bc02b807101a602f407d00f602160274044008401900324099013002d803fc09a813e⟩, ⟨0x37579a20db03a41ca0b7054028412608003c818406201f,15,0x5040098043001405b403880d3017a04c409980c701ec04f807f8135⟩, ⟨0x1bab08003941780b7054024c0c201f,40,0x15203b403380a60060011c022812902dc05ac04200ff026a01c40988133018e03d809b008c00be04f80a0014302ac03d008b80c2024c033806d00b9018003d40b400e901dc034c05e816a⟩, ⟨0x8003941780b7054024c0c201f,39,0x1f003c810901e203f402d0099028202380948053002e024c023000b012e04b0097009c0260027c09900a401f203280b7816a02d00320065807101a602f407b008f027c05000a18156⟩, ⟨0x1bd7d91024c10007f03e81d80ce06101f00dc03e019,17,0x1d00420064020002900dc00c401b002f00ae01c406980bd01fe04080870024⟩, ⟨0x4601f00ea054824c12208903c018403e019,14,0x140077027402c0003802f00e2034c05e81300264032409e80c8⟩, ⟨0x1babcd104001d00e505e02dc14009304881e00c201f,37,0x17100b602ac07500ae02e4009809b80e901dc034c05e81360286036007f8135014602380498097026004c8064813d0190055c0a000f60196023c054814d00a805580b8013e⟩, ⟨0xdd5e6882000e807282f016e0a004981e00c201f,54,0x10002400520098002015b000e046805700d501d402ac0ae8055002c00480b980a9029a03a409b002f00ae023002f813e02860150029015600e203b806980bd01b005c007f810e026a04a0005808e0126025c0980132019204f40640157028003d8065808f⟩, ⟨0x375610007483941780b7050024c0c201f,26,0xb480ea02be048405f00ce018403d007a80b9018003a407700d3017a03d809b008c00be04f80a0014300a8055806c0170⟩, ⟨0x1babd3665d82000f807283801780b8054828013209304001f40f206101f00dc06201f,18,0x33005c006c02ac06a8016023400480ad813700e203b806980bd00a8043809a812c⟩]
def os : List (Nat × Nat) := [(327,0x2000e807282f016e0a8049818406001f), (328,0x34d81d80d4067033018c0a004601f00e807002f01700a9052024c10006101f00dc06001f), (329,0x3539a6dcd106602f00b8054824c10007903a019c0c2037), (330,0xdd5e9b734410007282f016e0a9049818406001f), (331,0x375610007403941780b7049818406001f), (332,0x37afa6c07282e015209304001e40ce06101f00dc06001f), (333,0x4001fa0e807282f016e0b00548280126037), (334,0x4001d00e505e02dc1600a0049818406001f), (335,0x6f5b753a6c07e83e01ca0e005f02f01760b8052028012608003c81c40ce06101f00dc03e011), (336,0x2000e807282f016e0a0049818406001f), (337,0x34d81d80d4067033018c0a003e01d00e005e02e01520a4050824c10006101f00dc06001f), (338,0x6a681fa0f807403941c00bc05c02a414209304001e40ce06101f00dc06001f), (339,0x10007403941780b7049818406001f), (340,0x10007282f016e0a8049818406001f), (341,0xdd584001f00e907283801780b8054824c10006101f00dc06001f), (342,0x8003941780b7049818406001f), (343,0x1b7d07c03a8126078), (344,0x10007e83d01e20ec07402f01740b705802bc140093), (345,0x1a4008003f41e20e807282f016e0b0050024c12203b), (346,0xd36046012607903080a403e019), (347,0x8941f00e005c0280132093), (348,0xdd5e9b02000e505e02dc14009303c818405201f), (349,0x2fc08003f81f40ce06101f00ec06e01f), (350,0x6eaf4d810007403941780b7054024c0c201f), (351,0x44810007e83941c00bc05b82c0140093), (352,0x5e023008003c81d80c203801b808003e019), (353,0xdd5eb1c44810007282f016e0a004981d80c201f), (354,0xdd584001d00e505e02dc1500a0049819c0c201f), (355,0x1bd7d3766881500a104981d80ce037018808003e018), (356,0x6eac2000e807282f016e0a8049819c0c201f), (357,0x375610007403941780b7054024c0c201f), (358,0x1bd7dd4ec8b34410007e03e01780b7058028012608003c819c0c203e01d80dc05201f), (359,0x1baa08003c41d00e505e02dc140093048818405201f), (360,0x10007403941780b7054024c0c201f), (361,0x1bab0f804001fc0fc07c03b01d40e907002c012608003080f806e01f), (362,0x10007282f016e0a8050024c0c201f), (363,0x2300f807502a014209303c00dc06201f), (364,0x1a6ccd104601500a104980dc06201f), (365,0x6eaf3441b6074839416e0a8050824c100079035018406201f), (366,0x37579a20db03a41ca0b7054028412608003c818406201f), (367,0x1bab08003941780b7054024c0c201f), (368,0x8003941780b7054024c0c201f), (369,0x1bd7d91024c10007f03e81d80ce06101f00dc03e019), (370,0x4601f00ea054824c12208903c018403e019), (371,0x1babcd104001d00e505e02dc14009304881e00c201f), (372,0xdd5e6882000e807282f016e0a004981e00c201f), (373,0x375610007483941780b7050024c0c201f), (374,0x1babd3665d82000f807283801780b8054828013209304001f40f206101f00dc06201f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2af9564a804fe27e13e89bc4da26c932498e4c025e92f09764b925912bc90247523790148043f41f18f2c7923901c18dfc6f63751b78d9c6ca34c1a58d0c66432e1818c005f62f81790b485a22c41430a104f627110f085c4241fe0fd072c3401760b58578118003 else (if page<2 then 0x469a341196831416207102a8134069f08f7c7bb3d81e7cf347513a79d38e8c7333989ca4e507263929c88e0870337c1bbcddc6eb3731b7cdaa6d43691b44d9c6ba35b1a10d0666d330196ccaa64131e1880c0c5e02ee175cb845c02df96c8b605a92ce160caea56d else 0x661b30596ecb565932c5958c9864ab2398e4c1e5f1af71768bad5c42e15652ab05512a8553ca9d548aa35504a7a53ba9c94dea6c52da9694a4a51526290147ea3b517a8b543ca1c50da8314129ef4ee27093649b04b0254928e9464a1a50927e93c49924a523e911)) else (if page<4 then 0x83a41ce0e507083740a204f012807403601900a804be4dec8f4f78fbc31dd8ee9771baf9d6ee9774a3a45d1ce8673cb9c9ccae5c72538c9c4ae246f937c5bd0de46ebb741b6edb66af3545a6ece6672338d9becdd66e33699b2cd766b33559a8cd36673335998ccb else (if page<5 then 0x9af4c365992bb95bcaa253126392d495e489239916c8b2455228913c89a44b22190fc872437219904c81a40b2008ff47be3db1e78e2470e3371968cac6523271928c3c5f62f71648ad45662b11578a144ca26312c88f447623911a88c43e216b0b4858c2a2145081 else 0x4dbe6d93699b44d966c9361))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 54, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 310) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg310 : ∀ k : Fin 3, 4677 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4730 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (310+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 313) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg313 : ∀ k : Fin 2, 4730 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 4781 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (313+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 315) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg315 : ∀ k : Fin 3, 4781 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 4824 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (315+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 318) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg318 : ∀ k : Fin 1, 4875 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 4926 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (318+k.val)-4875) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 319) : 4875 ≤ seedRef (i) ∧ seedRef (i) < 4926 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-4875) := by
  have h := origin5Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4875 ≤ i) (hi : i < 4926) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4875+(i-4875)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-4875) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg319 : ∀ k : Fin 8, 4926 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 4976 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (319+k.val)-4926) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 327) : 4926 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-4926) := by
  have h := origin6Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4926 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) := by
  simpa only [show 4926+(i-4926)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-4926) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4976, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs315 : i < 315
  · by_cases hs310 : i < 310
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs313 : i < 313
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs318 : i < 318
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs319 : i < 319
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<4976
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4976 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4976) hj
    change Sat f (wantedMask (i-4976))
    rw [q]
    exact outGood f good _ hj
