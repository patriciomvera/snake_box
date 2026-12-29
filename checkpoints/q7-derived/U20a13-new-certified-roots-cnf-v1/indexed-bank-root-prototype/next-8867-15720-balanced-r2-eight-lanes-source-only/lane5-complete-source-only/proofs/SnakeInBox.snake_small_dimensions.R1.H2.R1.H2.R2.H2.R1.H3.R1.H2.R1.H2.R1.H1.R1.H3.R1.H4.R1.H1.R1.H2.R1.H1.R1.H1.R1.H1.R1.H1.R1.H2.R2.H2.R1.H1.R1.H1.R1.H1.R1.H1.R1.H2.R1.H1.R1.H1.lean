import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x9002800c004, 0x49802800c004, 0xd3702e815c0ac0490228024004, 0xc8044012005, 0x4401a005, 0x4400a00300148080022005, 0x3c012007, 0xc8044012007, 0x5c012007, 0xf804401e007, 0x27804401e007, 0x4400a00200088038018008, 0x6f5c5540e004f01840bc058028008003e01900a0044018008, 0x4400a00300100044018008, 0x220050018004401c008, 0x22006102680c0022008, 0x4600b002000c8058028008, 0x4600b00380100064028008, 0x490090044014009, 0x19760248044014009, 0x112009, 0x1d600b, 0x4400a0030010004401c00c, 0xdeb81f40b603c010007c02800c, 0x13402200d, 0xba00d, 0x11e00f, 0x32f19490490240024010, 0xcbb0240114010, 0x184042011, 0xcbb6524124012, 0xaa013, 0xae013, 0xb6013, 0x126013, 0x32ec013, 0x6c93592013, 0x4600b0038010006402c014, 0x6f5c0e805c02c0154088014, 0xd4032015, 0xba015, 0x17c0ae017, 0x33d019805a828013c09604400a003c018, 0x19ba04f026003c018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x8c01840aa03701a808003e019, 0x184042019, 0x1c80dc06a019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0xcf037814009f04d025811c01e, 0xcf037817c0a004f826812c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0xd6485801c008003c814004001f, 0x18404201f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0xb003800c205b02c014009e020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0x36fa0f807903800fa07203081600a0020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700a0020, 0xd3783f81c00c804001640ac020, 0x1ac9d37e6eb2ee0e0064030417e080030817c0b2020, 0x184082021, 0xd403a01700b00548290110028, 0x3757b2308083e41d60c10400140082029, 0x608204082031, 0x162031, 0x4ca034, 0x7a82d414a035, 0x34dc0ba05b02b8158036, 0x15509380fa03d, 0x6c8c3f80eb06082d41520a004081e00c2040, 0x155093838010006082c0132040, 0x3e41e20eb06082a4140040, 0xe004001820be05e02e0140040, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x6082c4142041, 0x808304142041, 0x6082fc162041, 0x808304162041, 0x808304172041, 0x6082fc17a041, 0x80830417e041, 0x2a8134092045, 0xd4e69b4190048, 0xd6569bc190048, 0x3081640aa049, 0x1ac903081680b2049, 0x3c81840b2049, 0xe603b01b80d0066832811804c, 0xd646a6c19804c, 0xd656a7419804c, 0x1840ba04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x30817c0ae04f, 0x3f81840be04f, 0x5801c008003081780b0050, 0x3649ac704981680ac054, 0x194907581680ac054, 0x3c81840b2055, 0x1840ba055, 0x1aa055, 0x17c0b2057, 0x3c81840b2057, 0x3f81840be057, 0x1ae057, 0x1ac903c81840b4059, 0x359210106081840ba059, 0xd64e6eb2ee09e04c01840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x375627013201840be05b, 0x1ec0be05b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x4081fc0c205f, 0x1be05f, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x36460f907583a01b00c105c02040e2061, 0xdd587f01f40f906e02040e2061, 0x37560fc04001e80e8061, 0x4081f40f2061, 0x1ac908003ac1820a903f01f00f0070, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0x1b2307a82d40f8078, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x6b241f0078, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0xfe04001fa0fa076037017807c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0x6eac2000eb06f03041780b805b82c014007e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0x3100c804c0240112086, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x31c0ae04f024011e086, 0x3ac1bc0d606a0254124086, 0x34c0e605b02b814e086, 0x38c0e606b032018e086, 0x6401a00cd0580280122088, 0x6601b00b80500264128088, 0x6601b00b8050026412c088, 0xcc03e41920c1050026412c088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0xd6486601b40d805c027c132088, 0x6601b00b50548280132088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x548264122089, 0x6482a4132089, 0x5882a414a089, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x14208d, 0x12706781bc09f04d025812208e, 0x39c0eb06f033c18c08e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x7401c00d10670330190090, 0x6601700a904c8258128091, 0x304142091, 0x6082c4152091, 0x68833c192091, 0x788344192091, 0x78834419e091, 0x12a093, 0x12e093, 0x136093, 0x6d01e80bc05c02d4148093, 0x1aa093, 0x1ae093, 0x6c93592093, 0x6601b00b8050026412c094, 0x354132095, 0x12706781bc0be050027c134096, 0x6b827c132097, 0x6b82dc132097, 0x3dc1ae097, 0x304142099, 0x6082e4152099, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x6082fc1620a1, 0x8083041620a1, 0x1ba0a1, 0x7482c41520a5, 0x1a407202d01580a5, 0x6082e41620a9, 0x7883041620a9, 0x6082e416a0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01d00b0, 0x80830417e0b1, 0x4ca0b4, 0x3ec0f807b83981ac0b6, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e01f20f607a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083fc1820bf, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x1c407203501980c5, 0x68833c1920c7, 0x78834419a0c9, 0x1d60cb, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6d436460eb, 0x6df36460eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae161, 0x44a189, 0x43a18f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x44819f, 0x45019f, 0x46219f, 0x4381a5, 0x4421a5, 0x43a1a7, 0x4401a9, 0x44a1a9, 0x4521a9, 0x44a1b5, 0x4401bf, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4521c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x4521d1, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x44a1f9, 0x4581f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4601fd, 0x43a1ff, 0x4401ff, 0x4601ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x1acb, 0x3755b23, 0x1b25, 0x6eac2000eb06f030417c0bc05c02c00fc040, 0x15507002000c105c02c0140040, 0x2aa12704001820b004c8258110040, 0x155093838010006082a4122040, 0x6f5c1d60e006082a410e061, 0x5542700cc036017e0b80548280132088, 0x1ac90b004001d60e006082e01520a0044021810006102c8140080020, 0x7381d60de067833419208e, 0xdebeb202000f007583801b00c105c028013209004402181000610280100060020]
def ts : List Step := [⟨0xdeb84001d60e006082c41520a0048022010006102c8140080020,38,0x91814701ae029407080a8007200e804080400110011c0400073006800cc017015d019e034000f002302940530087014f02a2056c08b8153021a02b40ac80c1009c03a4074007f⟩, ⟨0x37afac908003ac1c00c105c028012008604001840b205002000c0040008,41,0x15c00d601b80a7800a009202200010000008e015800d0004003204d8096800e001e003400f00ac003603500120115022e03bc07800fc002a052c0a6810f015a030407f0057022804300a90154⟩, ⟨0x6f5c2000eb07003041620a9050024010006102c8140080020,48,0x154057006a8137023a04600910121006c00e40368009001402200008047003401a80020019001c003c00680ce019e034000e001e004605280a6010e029e05440af801402bc045408b8015029c0440056815901820138074007f⟩, ⟨0x37ae10007583801820b1054824010006102c8140080020,26,0xa8814f01a8043800f014c007000e40200047010000840398034006600b006f80db02c0045c0a6810f015a05640608154⟩, ⟨0xca483ac120010,14,0xd80d4004805440a7810e0298052800e00c1029605340878154⟩, ⟨0xdeb84001d60e006082c415209003081640a0040,34,0x68812a0156050c0a0809701380398079808c0144026405400890114022c0b0807f02a600740b100e8012603a40898111021a02b40ac80c101fc015c08a010c⟩, ⟨0x1bd713804001d60e006082c410c08003081600a0011,47,0xa807080e30006001406780a501e602a0000011d015605140a4803f00f200800030014028605040518073002c003404f808500ea020000c8086011001100388115022e04240878015022804300a9810d015a030400e804e⟩, ⟨0x6f5c2000eb07003041620a904801840a0040,60,0xc0040011004a00c40138051005803dc05b00fb029e02f8073015101a2035001100cf027e04a808e80ab0286050404b809c01e6013c051009901500224045008b02c8058c08b00ef01e003f000a8153003a0588074009301d2044c088810d015a056406080fe00ae04500860154⟩, ⟨0x9c01d60de06c02e01520a004c8248110086,14,0x6f014801b003cc05780d6017202cc05b81140218047005600c1⟩, ⟨0xca484041d60c1030817c0b2019,10,0x540081020201cc04c8033006a054c0868077⟩, ⟨0x6b244e016008083ac1c00c105c02a414008603081640a0020,27,0x268034010100ca012005e8166005a059c087014c00ee02200a50047003c01f006a0024029a043c05680c1015201fc0a90154⟩, ⟨0x1b2308083ac182093030817c0b201f,13,0x99020201d00540072008201000a8014e0220054c03b8154⟩, ⟨0xd91e6e033c101075830417c0a004981840be059,6,0x1c803702d2022006800cf⟩, ⟨0x65242020eb06081840ba059,10,0x4c810000f00284039808500ea02000a9810d⟩, ⟨0x9c02c010107583801820be05c02a414008603081640a0020,23,0x47406a8121005c05a80b3804702d60338067801e004605280a6010e029e05440b4007f021a02b406080a9⟩, ⟨0x37ae0eb07003041620a904801840a0040,24,0xf202a0039810200ea0200023004400e205b007200f20152059402b811702a6043400e8162015a056406080e8⟩, ⟨0xd6484001d60c105f02e01520a004301840be059,37,0xaf01b002cc05a80bd005a0264032803300ec01ec0338073007004380408041029802940a501460238007805600d4004805340878153021a02b4060807f011001dc0a90154⟩, ⟨0x6eaf37021d08003ac17c0a004d02580c205f,7,0xdc01c8041014a05140900088⟩, ⟨0x4001d60c105f02e01520a004301840be059,31,0x48c0a38037014a00e4040804000e600cc01600d5023605bc06700cf01a00078011814a029804380a7815102dc01dc0440153021a02b4060807f⟩, ⟨0x5802000eb070030417c0b8054828010c08003081640a0020,24,0x1aa0338067811d015600b00a181410068027c039808500ea0200043004702e001fc084810c02a6043405680c1⟩, ⟨0x1bd707583801820b105482400c2050,34,0xa280a5028201e404f8073010a01d4040008601100110038817100b0017802e005f02da024c07400e9022e0424086011302a60444086801d02c402b40ac80c1⟩, ⟨0x65241d60c105c82a40c2059,9,0x350058025006e00eb02160254089010d⟩, ⟨0x5802000eb07003041600a9050021810006102c8140080020,40,0x13003cc04700830104025802380f9010003b4039809900c800d00198035006400b00a880d501a80338067813f023a02b0097012d02ac044008a010c02a6043402b807f02e602b40608154⟩, ⟨0x2c010007583801820b0054821810006102c8140080020,24,0x29e054408700d40298007801c80380080011c040002100e600d0019802c01be036c0ba014d021e02b40608154⟩, ⟨0x6f5c2000eb070030415209004001840a0040,60,0x2b80190009801000d401b40a8803800560350057005401c2029809800ab028a04d408c803a015005100a0803f00de00a403c809f00e601b00428075010000a00430088008801c40ba8116022e03c0084810a002a0450086014d021e05380880153021a00740b100ad02b203040b90154⟩, ⟨0xd9184001d60c105c02c01520a004081e00c2040,18,0x5100f30150014c045008b0284024c096805502ac044c08a010c02a6044402b8099⟩, ⟨0x2000f907583701600a90490218102061,16,0x1dc03c4049008d028204e805580ac02120428086011302a6043405680c1⟩, ⟨0xdeb84001d60c105802a410c0810308164080011,55,0x414034813400d404e800c00f1002e01480490039013602300a600ed021c01900a7815101a805e001380f3009e01cc0a40034006600c806f002c01be036c07280c202ee026403f017300fe0424085010602260538088010d015a030400e80fe00ae04500860154⟩, ⟨0x6df44e00eb07003041720a903081600a0020,10,0xa480a301e6011407500eb0216025408a010c⟩, ⟨0x6f5c2000eb07003041520a004801840a0040,60,0x34002c06200120110031c05880640030010c076015100d4021807880d401a6008804f009f0122024809e0138026a04c80560142011e0224097812c025a05dc0ab0115022e0420084810a002a044c08a010c029c04400a9817a02f205d80b90057003a0588089010d015a05640608154⟩, ⟨0x10007583801b80b0054824810c08103081600a0020,14,0x4f8045028205e0055810b0212043004a81530224043405680c1⟩, ⟨0xd37652423010007583041700b004081840be04001a808003e019,19,0x14401780f600e602a00aa803f0080021c04400ef01e003f00a9810d01fc015c08a010c⟩, ⟨0x37ae10007583801820a904801840a0040,42,0x3000e003000c804302fa00e40a6010e029e054406a002202f8009c027814801bc00b006f80db01ca05ec0bd017902ec045808b801502280430089010d003a05880568159018205c802b8154⟩, ⟨0x2700b004041d60e006082c015208603081640a0020,58,0x2800f8017403d40580140025204f8093011f023c046c0ad00d301da02f4070001e01320190079804f0072052803a0066003e05200a60073007404380408041029e02a00a880ff02d005b006d802c02ce01dc023817302d601fc0780108022004500860153021a02b406080a9⟩, ⟨0x1bd707583801820a904801840a0040,22,0x3c80a800e6040803a8080008c0110038817f015205f802b811702a6043400e8162015a05640608172⟩, ⟨0x2c010007583801bc0d806482fc1700a9050026412408603081700a0041,25,0xa7007a037401c00d901b4036005780d6016602d005e80f001f80428086014d021e02fc056811c0256051805600c1⟩, ⟨0xb004001d60e006082a414009204302000c205c02c8140082020,27,0x204054007301c200cc03e802c030201240a8814f021c05300a500bf029a043c0a9810d00fe05c40b980ad0182022003b8047⟩, ⟨0x1ac810e83ac1ac09e04802180c205f,22,0x8200b1018a0310036803e015c00e40780108021404180a7011001100530087014f02a204640990135⟩, ⟨0x1ac80cc84001d60d606082fc15209004301840be059,27,0x3e8076809900c801d00330073010203d405400e001c2060c0a0013e023e046c084011002a6043403f8173015a030403b8151⟩, ⟨0x5802000eb07003041520a0048021810006102e01640a0041,31,0x3840540039010201000398033005803540c2014c021c053c0a880d401a60338067818200ee011c0a9810d00fe05c40b9801d02c402b40608154⟩, ⟨0x2c010007583801820a9050024010c08003081640a0041,24,0x1aa0338067811d015600b00a181410068027c039808500ea02000430185021204300a9810d00fe05cc05680c1⟩, ⟨0x16008003ac1c00c1054824010c08003081640a0041,26,0xa78151021c03500a6001e007200e00200047010000840398034006600b006f80db030c0534087801d02c402b40608154⟩, ⟨0xb004001d60e006082a412008604001840a0041,29,0x18301c2035005280ab028a02a00a0807900f4027c039808500ea02000430088008801c40c381090218054c086801d02c402b40608154⟩, ⟨0x1bd708003ac1c00c105482400c2050,56,0x17402c000a00f6001e038803500e701ca027804e009f026004a00930125028404f409d8139027403c407580fd01dc026405080a801200248026805900b4016c02c0188022a045c07780f0020e0420084810a0218044c0a7011002a604340b100ad02b203040b90180⟩, ⟨0x1b23d6485802020eb07003040c205c028010404001f,7,0x4040540099007a00ec0a980a9⟩, ⟨0x1a6f0cc02e015209f04c81e40c2059,10,0x5c00bd0108019403d806800fe05440a78152⟩, ⟨0x2c010107583801820b0054824810c06102c8140082020,40,0x1ce012c05c80ed017a0120080804c0132062c01c018a02a2053c087014c02940490093811c017e02ac05600ef020e05340878153021a018002e807f00ee00b00b3804702d602a405680c1⟩, ⟨0x16008083ac1c00c105802a412008603081640a0041,28,0x6e060c090011b01aa05a406a00d3019c033c068018c0058059c044004702d601fc086801d02c402b406080a900c0018802e8154⟩, ⟨0xdeb83ac1c00c105482400c2050,22,0x3c80a800e6040803a8080008c0110038818d015206240c00172003a058808b8153021a02b40ac80c1⟩, ⟨0x2c010007583801820b0054828010c08003081640a0040,14,0x6700c0015800b0096803002ac05d40b9807f0228043005680c1⟩, ⟨0xdd5edf42c010007583801820b0054828010006102c0140080020,14,0xa1012d013a0558042808602f40118022010901fc015c08a010c⟩, ⟨0x10007583041520910430184080021,15,0x33c0560157025a02f00ac002c007400c001e0114021802b406080ca⟩, ⟨0x2c010007583801820b0054828010c0800308140080020,7,0x6400c781530224043405680c1⟩, ⟨0x3292100075830415209104081840b2040,6,0xbb807e02e6043406500c9⟩, ⟨0x1bd708003ac1c00c105481840a0040,61,0x63004c01cc013806f008400b0021804f00c801b403501510190025804301490198033406a00ce019e028004f009f01460244049013c023a02b00a1008f011204bc097012d02ee05580bd01930324064402b81170212044c08a010c029c04400a98112021a02b40ac80c1019403240c70154⟩, ⟨0x1ac8ca487f83ec1c80e206402c010007583801ac0d406082f015209104401840be05c02c814008201f,31,0x40c05d80b201da032c03200f400cc029c039806d014802a0020003e007a041c084010a021805380880153021a0328064807f02e6022003b8151⟩, ⟨0x35919490b004001d60e006b03501820bf054826813209604a02440c205f02e01640a0041,31,0x1c003680a8018c0384061803900740654099811a028a04f80900131023c046c08e00c8017805380880153021a05cc0308088029804380a78151⟩, ⟨0x2c010007583801820a9048821810006102e01640a0041,31,0x3840540039010201000398033005806580a6010e029e054406a00d301a4033806780d000ee06080238153021a05c40b980ad018203240250154⟩]
def os : List (Nat × Nat) := [(350,0xdeb84001d60e006082c41520a0048022010006102c8140080020), (351,0x37afac908003ac1c00c105c028012008604001840b205002000c0040008), (352,0x6f5c2000eb07003041620a9050024010006102c8140080020), (353,0x37ae10007583801820b1054824010006102c8140080020), (354,0xca483ac120010), (355,0xdeb84001d60e006082c415209003081640a0040), (356,0x1bd713804001d60e006082c410c08003081600a0011), (357,0x6f5c2000eb07003041620a904801840a0040), (358,0x9c01d60de06c02e01520a004c8248110086), (359,0xca484041d60c1030817c0b2019), (360,0x6b244e016008083ac1c00c105c02a414008603081640a0020), (361,0x1b2308083ac182093030817c0b201f), (362,0xd91e6e033c101075830417c0a004981840be059), (363,0x65242020eb06081840ba059), (364,0x9c02c010107583801820be05c02a414008603081640a0020), (365,0x37ae0eb07003041620a904801840a0040), (366,0xd6484001d60c105f02e01520a004301840be059), (367,0x6eaf37021d08003ac17c0a004d02580c205f), (368,0x4001d60c105f02e01520a004301840be059), (369,0x5802000eb070030417c0b8054828010c08003081640a0020), (370,0x1bd707583801820b105482400c2050), (371,0x65241d60c105c82a40c2059), (372,0x5802000eb07003041600a9050021810006102c8140080020), (373,0x2c010007583801820b0054821810006102c8140080020), (374,0x6f5c2000eb070030415209004001840a0040), (375,0xd9184001d60c105c02c01520a004081e00c2040), (376,0x2000f907583701600a90490218102061), (377,0xdeb84001d60c105802a410c0810308164080011), (378,0x6df44e00eb07003041720a903081600a0020), (379,0x6f5c2000eb07003041520a004801840a0040), (380,0x10007583801b80b0054824810c08103081600a0020), (381,0xd37652423010007583041700b004081840be04001a808003e019), (382,0x37ae10007583801820a904801840a0040), (383,0x2700b004041d60e006082c015208603081640a0020), (384,0x1bd707583801820a904801840a0040), (385,0x2c010007583801bc0d806482fc1700a9050026412408603081700a0041), (386,0xb004001d60e006082a414009204302000c205c02c8140082020), (387,0x1ac810e83ac1ac09e04802180c205f), (388,0x1ac80cc84001d60d606082fc15209004301840be059), (389,0x5802000eb07003041520a0048021810006102e01640a0041), (390,0x2c010007583801820a9050024010c08003081640a0041), (391,0x16008003ac1c00c1054824010c08003081640a0041), (392,0xb004001d60e006082a412008604001840a0041), (393,0x1bd708003ac1c00c105482400c2050), (394,0x1b23d6485802020eb07003040c205c028010404001f), (395,0x1a6f0cc02e015209f04c81e40c2059), (396,0x2c010107583801820b0054824810c06102c8140082020), (397,0x16008083ac1c00c105802a412008603081640a0041), (398,0xdeb83ac1c00c105482400c2050), (399,0x2c010007583801820b0054828010c08003081640a0040), (400,0xdd5edf42c010007583801820b0054828010006102c0140080020), (401,0x10007583041520910430184080021), (402,0x2c010007583801820b0054828010c0800308140080020), (403,0x3292100075830415209104081840b2040), (404,0x1bd708003ac1c00c105481840a0040), (405,0x1ac8ca487f83ec1c80e206402c010007583801ac0d406082f015209104401840be05c02c814008201f), (406,0x35919490b004001d60e006b03501820bf054826813209604a02440c205f02e01640a0041), (407,0x2c010007583801820a9048821810006102e01640a0041)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 350 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25c12d8960495247120c90247f23e91d4858428213108882e40c2000ff87f83fb1e98f3c7963931c08dec6be35c1ad8d686ae3561aa8d4063630c17a8bc8556298136096c4ae22d0f907c43941ba0dc06c43581a50d105fc2fa1760b985c815008f0390054008003 else (if page<2 then 0x543a9e94eea73536a9a14c2a5d52e294d498a4851aa8d140a9fe4fd27c93e29c94da26cd32e94e4a5a51926e93647aa3a11cc8e547123851bc8db45f22f51788ba45a229d13a89c4452178f7679e3ac1c6ce1a63c2fc150ca6252b294148ca4051e28e144497e4bc else 0x6c9b5e5aead656ad354daa4d516a7b535a98d4b6a2b501952ca664eb26192cc916483229910c6d635b1998c6c5a62030fd87cc3c61b30b9852c1e60e2fd57e8bf35f92fad7bcbd35e32f11782bb6594aca164cb255912c85640acd55faae9552a9e54aaa51526a90)) else (if page<4 then 0x848421610907682e41620af056829412e085041817403a00effb7f23f25f86fc27ddbebdf56fa97b83db1eb4f4e7a6bd19e72f357973cade44ee376f3b41d7eebb7553a5dcfce7b73a39cdce2e70737b9b9cace50727390dc7ae2d71337d5be4df16f0b74db54d94 else (if page<5 then 0x9ca4e3270b3839c14e067013599a9cd466a134b9a0cce2667331997ccba65b32c993cc5a60b304981cbf25ef2f697acbce5e52f09774bb65d92eb9754b865b12d4945480a3eb1dc8e0c6fa37b1bc8ddc6ea3711b78db46d63691a68cf44221cf0cf86042b21570aa else 0x29d94e8a73d39a9cb4d1a5bd2b68293fa9fccfce7dd3ed9f64faa7bf3dd9ee4f6e7873b29d4ce967493a39d04e7e73d396))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5123 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5123 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5123 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5123 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5123 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 21, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5123 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 341) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg341 : ∀ k : Fin 1, 5123 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 5179 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (341+k.val)-5123) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 342) : 5123 ≤ seedRef (i) ∧ seedRef (i) < 5179 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-5123) := by
  have h := origin1Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5123 ≤ i) (hi : i < 5179) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-5123) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5123+(i-5123)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-5123) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg342 : ∀ k : Fin 1, 5240 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 5301 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (342+k.val)-5240) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 343) : 5240 ≤ seedRef (i) ∧ seedRef (i) < 5301 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-5240) := by
  have h := origin3Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5240 ≤ i) (hi : i < 5301) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-5240) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5240+(i-5240)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-5240) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg343 : ∀ k : Fin 7, 5301 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5357 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (343+k.val)-5301) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 350) : 5301 ≤ seedRef (i) ∧ seedRef (i) < 5357 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-5301) := by
  have h := origin4Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5301 ≤ i) (hi : i < 5357) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-5301) := by
  simpa only [show 5301+(i-5301)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-5301) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5357, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs342 : i < 342
  · by_cases hs341 : i < 341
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
  · by_cases hs343 : i < 343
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
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<5357
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5357 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5357) hj
    change Sat f (wantedMask (i-5357))
    rw [q]
    exact outGood f good _ hj
