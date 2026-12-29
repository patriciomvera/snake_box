import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x6520114004, 0xe005, 0xc8044012005, 0x148044012005, 0x54012005, 0x8801c40a004100c8044018005, 0x4401a005, 0xb401a005, 0x13401a005, 0x4400e2050020804401c005, 0x4400a00410148080022005, 0x37af9e714809c049c0eb030810407e0310170080022005, 0x4400a004f02080bc022005, 0x26005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x208028013804001e0088030010006, 0x32ec0900090040014006, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x42a05a01d007803600a, 0x43205a01d007803600a, 0x43206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x4400a0030010004401c00c, 0x8640b803c010006802800c, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0x37ae2aa13809900be05c01a808002800c, 0x6f5c0c205b01d808002800c, 0x19b8088026012008a043814006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0xba00d, 0x353a22107583701a000d, 0x27807c02200f, 0x2f807c03600f, 0xc405e00f, 0x93c0be00f, 0x11e00f, 0xcbb0240114010, 0xca483ac120010, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x388104062011, 0x41207202d01580a8012, 0x43007202d01580a8012, 0xcbb6524124012, 0x32ec013, 0x7a015, 0x1640aa015, 0x19ba04f026003c018, 0x67985582aa14809c03300a00438130050018, 0x33d00f905c82d4050018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x2f80fc03e01b, 0x4f817c03e01b, 0xfc07601b, 0x17c0b601b, 0x13601b, 0x4f80fc03f01d00d805c01e, 0xeb05c02a412408603c81840b201e, 0x19b80cf037814009a04c823810e01e, 0x19b80cf037819e0a004d026410e01e, 0x4480de058028013e096048823811001e, 0xcf037814009f04d025811c01e, 0x6781bc0be04f825811c01e, 0xcf037817c0a004f826812c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x1ac90b003800f206102c814004001f, 0x2080fc05e01f, 0x2080fc07601f, 0x69bb4261b607b02e81700b204b010407e01f, 0x4f817c07e01f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x30817c0b601f, 0x3f81840be01f, 0xa0030010004101e00e005e020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0x2ac1550a4049c140060020009804101f00f006a020, 0xa0030010004101f00f0070020, 0x5001720b10400104078020, 0x2aa127050018008003c810407c020, 0x2ac155050018008003c810407c020, 0x1d60b1048810407c020, 0xb0038010007f030813c09a020, 0xb0038010006102d814009e020, 0xb0038010006102f01700a0020, 0x34de0f1070034419e08003081700b4020, 0x1f20d006482e01600a9050026410e028, 0xd403a01700b00548298110028, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x364617007e03c01d60800280134060029, 0x2080e4062029, 0x388104062029, 0x342d9e705702b005c02c, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0xaa807a02d, 0x3881b409a02d, 0x38810406202f, 0x36461c80d403e41d60d806883341920b8054821c082031, 0x162031, 0x3001740b405702b0080034, 0x4ca034, 0x2080e406e035, 0x2ac1550a404e024e0260104072035, 0x3c8104072035, 0x1f407a035, 0xcf383ac16c036, 0x172039, 0x1a4106002e808003a, 0xd37690417403a, 0x690c17403a, 0xbe03f010007d03a01c409a03c, 0x15509c008203d, 0x17a03d, 0x17e03f, 0x1b230758300126040, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x67982200a8048021c0a0041, 0x4081f40c2041, 0xd9184001f20eb06c03241780b805a82040c2041, 0x1640aa045, 0x1a9b067033009c04c, 0xe603b01b80cd065031011804c, 0x3980eb068033413604c, 0xd646a6c19804c, 0x6a7419804c, 0x1840ba04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x3f81840be04f, 0x19e04f, 0x1ac704981680ac054, 0x194907581680ac054, 0xd6481680ac054, 0x358e0fc03081740ac054, 0x3c81840b2055, 0x1d40b2055, 0x1aa055, 0xd6481840ba056, 0x17c0b2057, 0x3c81840b2057, 0x1ac903c81840b4059, 0xd64e6eb2ee09e04c01840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x375627013201840be05b, 0x1b605b, 0x1f40c205d, 0x37561fc08003ac0c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x4081f40e2061, 0xdd587f02000f907582040e2061, 0x1d606b, 0x6c8c2000eb06c03401600a004c824410e070, 0xdbf6c8c1e0070, 0x1d6073, 0x7e82040fa075, 0x1b2307a82d40f8078, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x1f2079, 0x6eac1f807c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff03fc1f40f6077037817c07e, 0x6eac1fc07e, 0x202081, 0x1128248114086, 0x1148248114086, 0x6520114086, 0x38c0e606b033818e086, 0x3ac1bc0d806783241700a004c8238110087, 0x1d60e806f03601a80cf0648238110087, 0x12c07203500e806c03401920b805802a4110087, 0x648264112087, 0x6482a4112087, 0x4f824411e087, 0x67827c11e087, 0x29c11e087, 0x33702700cc03e41b00b80500264122087, 0x3ac19e0c90580280122087, 0x3ac1bc0d8068033c1920b80500264124087, 0x126087, 0x6601b00b5054826412c087, 0x4f826412e087, 0x6b827c12e087, 0x6601b00b805a8280132087, 0x6601f20d805a8280132087, 0x2000f907883ac1b00d006482e0132087, 0x7381d60cf066832413e087, 0x4b022507c83601a00c905c02c0152087, 0x67832418e087, 0x39c0eb06f034019e087, 0x6401a00cd0580280122088, 0x6601b00a004c8258128088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x7201d00d80648318188088, 0x19907403901b00d4066032418c088, 0x7201d00d8068032418c088, 0x648264122089, 0x6482a4132089, 0xcbb652412408a, 0x1d608b, 0x13608d, 0x7381dc0de067832818c08e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x6c8c1f00eb0600278132090, 0x1f00d804001e20eb0680324180090, 0x7401e00e00688338198090, 0x3300f906482d4132091, 0x7882c4152091, 0x688334192091, 0x68833c192091, 0x788344192091, 0x21d07703781a00cf06302e8158092, 0x4500f206d03581a8092, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x3592093, 0x2d4132095, 0x27012702e4152099, 0x7c82e416a099, 0x27012703e4172099, 0x1ba09b, 0xff06f82000ff075837818009e, 0x49e09e, 0x7f82fc16e09f, 0x6c01e00c005882b81580a8, 0x7c83a41920a9, 0x684815c0ac, 0x1d60ad, 0x1d60af, 0x3e010007883ac1920b0, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x7f83e41ee0b7, 0x1d60bb, 0xab03f80fd07a03ac1b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x6883341920c5, 0x1c407203501980c5, 0x68833c19a0c9, 0x78834419a0c9, 0x7c83c41d20c9, 0x1d60cb, 0x3741aa0cd, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x36fe0eb, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x8083fc1f20f7, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae135, 0x42813f, 0x37ae141, 0x43014b, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae17d, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x46219f, 0x44a1a9, 0x4521a9, 0x4481b1, 0x4521b1, 0x43a1b7, 0x43a1bf, 0x4421c5, 0x43a1c7, 0x44a1c9, 0x4521c9, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4601cf, 0x4521d1, 0x4381f1, 0x4481f1, 0x4521f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x43a1ff, 0x15509c04c824e, 0x4b224f, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3485a17, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x37adbab, 0xdd503ac1c00a003081640a0020, 0x2000fd07c83ac1b00b5050026410e07c, 0xd9103ac1c00a003081640a0020, 0x1babd91e79c1f20eb064830012208002080c4052020, 0xdebe6e01d60e004c02000c205c02b01500a004f02080ec040005, 0x1d60e0064828013009103081640a0020, 0x33700de06c0340140099048822010e01e, 0x6a7737016007c83ac1c00d80680324140099049024410006102f81580a0020, 0x3ac1c00c9050024410006102c8140080020, 0x3ac1c00c9050024410007903081640a0020, 0x1ac8cdc05001d60d8064828013209104382000c205f0270104078020, 0xd91e7981f20eb0680324140099048821c082031]
def ts : List Step := [⟨0x33700eb07003401920a0048821c10006102e01640a0020,43,0x1cc0ae00080106007402a004200a601780b70036013a05b4091005800b2057c0b4816a0212042808780a8025e03940b4008602d604a80908112022602ec0b6016501a6000005880a300ce04c80b10163⟩, ⟨0x37afac8cdc09c01f20eb06c03381980a004c824410e06102f8170078020,22,0x2480460274007409b001101a001ec080815600a2002402c0093012e02c0095012102bc049000000b1⟩, ⟨0x337027007c83ac1bc0d80500264122088043810404001e,13,0x8800c80134025813a027004d806800cd01aa04040280051⟩, ⟨0x19b807583801920a0048821c10006102e01640a0020,51,0x6003b813000bc01d800c80420046008800e801e0012023c01b0090013a016002c817102e002d807a00f301e405bc05a001a024a057809200a8025e04c40728168010c05ac09501210224044c05d816c02ca000005880a300ce04c80b10163⟩, ⟨0x1babd91e6e41f20eb06803241800b805002641220870400104062020,6,0x34806c02cc01e4091815a⟩, ⟨0x6eaf6479b907c83ac1b00d00648300140099048821c10006102f813c082020,28,0x21c0304040008800f8017802e817302aa04d806b810d00f604040ab00510184016004c811f025e0588043012a02420448058815a⟩, ⟨0x3757b23cdc83e41d60d806803241800a004c824410e080030817c082020,16,0xc20348068809802e804bc0b100860254048408900d30162057c091015a⟩, ⟨0x7583801920a0048821c10006102e01640a0020,45,0x164025202f404b010d004605580478051013a030802c00660012019405b0098012803d007980f202ea05840af812202b405c80518067024a04a80908112022602a0098813202c4058c0b4016b017605b00b28000⟩, ⟨0x3ac1c00c9050024410e08003081640a0020,23,0x548088013701720360086811102b002f405f00ad015e05d809501210224044c054016302d002ec0b60165⟩, ⟨0x7203881b00c803e41d60d806a03401920c60600280122088,10,0x6f0106022a046008380e101c80424085011c⟩, ⟨0x6eaf6479b80ff06f836c0f9075838013c09904982000c205c02c8140082020,46,0x2f808500aa02d805e812b0250049809480a00206026c061007b00b2015c080815600a00410087812502100424085016002bc049008d812f0268021809501210224044c05880a300ce04c80b100f801f4057c0b080fd⟩, ⟨0xe7072038c1c40d806401f20eb06f03601ac0d406803241800a004f8244110086,7,0x3b007580c702f0047408f8119⟩, ⟨0xcdc03ac1c00c9050024410006102e01640a0020,66,0x2f0071011001ac027010700b0038805b0097018e045407a00f301e405e80bc8145027e04d40aa8148028605040a0013a028404e409b013701be03f407e00fb01ee03e007c80330068056408e011d024a057809200a8025e03940b4008602d604a80908112022602ec0b60165018c05dc07400b100ce04c80b10163⟩, ⟨0x3ac1c00c9050024410006102e01640a0020,37,0xec01d603cc04c005800a204100ab010d01e004e40a500c5018803f40b0815f024405680bd80b100ce03a008f8119025404840890113026405880b18168017605b00b28177⟩, ⟨0x1d60e0064828012208003081640a0020,22,0xa90110026e02e4078010d0222056005e80be015a02bc0be00bb02d804a809081120226058c0b28168⟩, ⟨0x1babd9183e41d60d8068032416a0a004c821c102061,9,0xb302a402d809b80d901b0040009280c3⟩, ⟨0x6eaf6460f907583601a00c9060028013209104382040c2040,29,0xf00da020407880d9016a02d805c007f016404ac05f001102b001e8086817e0214043c092812a024204480968162018600000458109⟩, ⟨0x375627008003e41d60d8050026410e07c,7,0x4340b20158017a02f80950121⟩, ⟨0x1babd9183e41d60d80648300140099048821c102061,9,0xf402fe02d804680b20300049408900c3⟩, ⟨0x1b23ca483ac180040,7,0x5640ad00e70116022408480e8⟩, ⟨0xeb070032414009103081640a0020,24,0x2000238086811102b002f405f008d030403180c080bb014e030c0be816801d004a80908112022602a00b18165⟩, ⟨0x6f5c1d60e004c024010007903081640a0020,33,0x11003a01ec022815600ce01440510052014a0584043015f000e022c09100010056056801d003b00780424074012a0242056c0918112022604c802080a4⟩, ⟨0xd4e83e01d60e0064828010e08003081640a0020,36,0x270037c0a500fe01d4043406700dc0162055804c006700a201980510052014a058408f81190254048408900a80264029006580d501da044c0c200bb02ca060c0b10163⟩, ⟨0x1bd713283601800a9050027c13208704001e40be05c02080f004000c,17,0x4e0274011802b0088026c007403000d4002201f8086807b025e000006a80b1⟩, ⟨0x6eac1d60e006c02a414009f04c821c10007903081700ac0540280104040011,23,0x1400e0014008600c80148051015605580c30067016e04b00990162001c021809501210224044c0038000⟩, ⟨0x3e01d60e0064828010e08003081640a0020,56,0x184049c03a00b6015c00b8018015200b804dc03d803800c6056005f009e015a02540c3800b00560564046008602b40228091015f030a0000084810a021e03a0092812a024205800af012402360448054012c025e0104052009f01da061005d816202c6044c0b28183⟩, ⟨0x1f00eb070032414008003081640a0020,45,0x4e027403e007c81360090038007f80e600d600b4044005c00c4043403d80510156016405880670152021804e002c030403180c400ed0308027c05200bb01d004a80908112022602a0097813202c4058c0b28183⟩, ⟨0xdeb83ac1c009804802000c20590280100040005,35,0x1d4039801d02b80114041002800ce008000a0015013a02880038010000600fc020002b007805640b0815a02be022c04501090214043c074012a0242044c0960132⟩, ⟨0x1bd7cdc03ac1c009804802000c205c02c8140040005,31,0x59c00b8012006400c40138045003a00500038010000600fc015803c02b203a005b801a025800080070086031404a809081120226028c0338132⟩, ⟨0x7583801a00c9050026010e08003081700b6059028008003c014,53,0xd6009803d8067011a0124029809d8025028c0250009814b0298052407a8009000e037406e001d0130011403300ac0212043c090011f0034056c09180d300040038043018a0254048408901130162019c099016102be04880ad018b0000060c0b10163⟩, ⟨0x2800c004001f80b404101e00d406002e010007803600a,7,0x4b800b0047008801f002f005d⟩, ⟨0xdd5ec8c1f20eb06c03401920c005c02a412008704001840be05a028013c0820350100078036011,24,0x1dc04980a7813e016c036c0180079031a030804c800d00340494097808602540484089006e001604b00b10000⟩, ⟨0x9941d60e0068032414009804382000c205c02c814004001e,47,0x3240670098031c041c066006c007200740058007005600dc01d803f014202740c600e802b6048c054012c02ca0624043018a0254048408901130162028c033813202c2057c091015a0316060c0b10163021a004403d8000⟩, ⟨0x37afa9d070034419208003081700b605001e0080028005,9,0x940012045800e8098008a01980338132⟩, ⟨0x1babd91e79c1f20eb070032413e080030817c0b4050027810406a02000f006c022005,29,0x155017e04140a70080021601f00930060016c003001800790184063404c800d0034049408d812c025e0588043012a024204480898051⟩, ⟨0x4ca0eb070032414009804382000c205c02c814004001e,46,0x6480ce0130064408380cc00d800740058007005600dc01d803f014202740c8018f01d0056c09180a8025805940c48086031404a80908112022602c40518067026405840af812202b4062c0c1816202c6004403d8000⟩, ⟨0x26507583801920a004c021c10006102e01640a0020,43,0x1c8017802e02ba006c0420027003c0074003802b007600fc04e80590324004403d81090214043c074015b024604b0043018a0254048408901130146019c099016102be04880ad018b0000060c0b10163⟩, ⟨0x7583801920a004c021c10006102e01640a0020,34,0x1580070076007401f8036008602740288104015605580c9816102be04880ad018b0146019c074015b024604c8043018a0000060c0b10163025404840890113⟩, ⟨0xd91e6e03e011007c83ac1920b004c02400c205d02c8140082005,19,0x45c0860118012602d80510006008000ac01e015901d0047808f812502bc04900120095⟩, ⟨0x1bd7d9189383e00f9075838019209804802000c205d02c8140040005,34,0x2000a200760584009815f001804880ad019500f2016c02e807d00be00680ad8123023604b00978002001c02180c5009500f6056005f00ad0224044c0950121⟩, ⟨0x6c8f3701f008803e41d60c904c024010e06102e81640a0041,6,0x3c8195004203a00000024⟩, ⟨0x3ac1c00c9050026010e08003081640a0020,62,0x65007900f0041c066001b00d800e4013000b005600ec04c004001b4028804a016102be04880ad019702ae0144082019602a0051009e014802a8054c0a88110017404340888158017a02f80568095004802bc0ca018a000003a0095012102b6048c0890113015004b00b1016302ca060c05e0189⟩, ⟨0x1d60e0064828013008003081640a0020,41,0x155029c03000858126011002d8030003000f200f801e807b018402ac05500b100ce02a404e0086007e01000160182007403180cc00e8024a04a80908112022604bc099016202c605940c18189⟩, ⟨0xcf306a02200f906482e011e0880438140040011,11,0x41c035006d00f2001000d8014019e00a80038000⟩, ⟨0x37afa9dcf309941f20eb06c032414009904381840be05c02800f0040011,22,0x2c0098009203200cd013d0274011809c8136003a03600800011021a01ec09600cb016205680038000⟩, ⟨0x3757a9dcf309c01f20eb0648280132087030817c0b805902800f0040011,17,0x1d006c010c04e8051020802ac0ab019b025404840540162014605840038000⟩, ⟨0x3757b23cf309c04ca0f907583601920a004c821c0c205f02800f4040011,29,0x49020401680cd0110018404f409d0152025204e409b01370172060005e80be01b0040003f810d00f604b00b100bc019602c40ad0087⟩, ⟨0x1babd9183e41d60c9060028013209004381840be05c02c8140080020,32,0x19c032004c010000b001e80288104003e05580ce80350338001c015815902b4057c045808a0212042808780e80254048408900a802c4000006580b1⟩, ⟨0x6eaf6479b80d406781f20eb07003241700a004c821c10006102f81400820350100078036011,15,0x2600af819102440668024804a00a004b00b10000019602c40230045⟩, ⟨0x6eaf6479b80ff06f835019e07c83ac1c00c905c028013209004382000c205c028010406a020,27,0x49805b010300140308021802700ae067c00e8007005605640740125025802c4033813202c4021809501210224044c0088000⟩, ⟨0xdd5ec8c3fc1d00e406f83500f907583801b00c905c02a413c09004382000c205f028013c0820350100078036011,22,0x9300ef020601e00c680c2031c003404c809a003404b00978162000002c4043012a024204480898045⟩, ⟨0xcc83ac1d00de06c035019e0c905c0280132087,7,0x45807180d201b8047006980cb⟩, ⟨0x1babd9189941f20eb07003601920a004c824010e08003081700ac050020808003c011,42,0xd0819101300688050809d020e0114036001d0016001c091812c0162019c0990162010c04a80908112022600440000145029a05840af812202b4068009e813902aa050409d013601b00400086807b⟩, ⟨0x19e8cdc86a033c14007c83781920c005c028013e09a04b022010e08002080f004001e,11,0x1a8083806c00e001e4030005e019e0220026004e⟩, ⟨0x6f5f53a221075832413605c01e0080028005,12,0x228024404a00250012007408100e9008c047808c8147⟩, ⟨0xdd5ec8c4ca0f907583801b00c9050026412008704001840b8056028010404001e,39,0x69006a804f0026068c00d015b024604bc0658002001c02c40338132034a057c091015a034004f409c8155028204e809b0100026e0360086801100f6021809501210224044c0000162⟩, ⟨0x6eaf64626507c83ac1c00d8064828013209004382000c205c02b0140082020,47,0x1bc038812900d8040c0838094016c03380d1011600d0032006900a101300274061005800b2015c0d3016102be04880ad01a0027a05540a0813a027204d806c0100021a01ec0918125022604cc06980cb0162019c0990162⟩]
def os : List (Nat × Nat) := [(367,0x33700eb07003401920a0048821c10006102e01640a0020), (368,0x37afac8cdc09c01f20eb06c03381980a004c824410e06102f8170078020), (369,0x337027007c83ac1bc0d80500264122088043810404001e), (370,0x19b807583801920a0048821c10006102e01640a0020), (371,0x1babd91e6e41f20eb06803241800b805002641220870400104062020), (372,0x6eaf6479b907c83ac1b00d00648300140099048821c10006102f813c082020), (373,0x3757b23cdc83e41d60d806803241800a004c824410e080030817c082020), (374,0x7583801920a0048821c10006102e01640a0020), (375,0x3ac1c00c9050024410e08003081640a0020), (376,0x7203881b00c803e41d60d806a03401920c60600280122088), (377,0x6eaf6479b80ff06f836c0f9075838013c09904982000c205c02c8140082020), (378,0xe7072038c1c40d806401f20eb06f03601ac0d406803241800a004f8244110086), (379,0xcdc03ac1c00c9050024410006102e01640a0020), (380,0x3ac1c00c9050024410006102e01640a0020), (381,0x1d60e0064828012208003081640a0020), (382,0x1babd9183e41d60d8068032416a0a004c821c102061), (383,0x6eaf6460f907583601a00c9060028013209104382040c2040), (384,0x375627008003e41d60d8050026410e07c), (385,0x1babd9183e41d60d80648300140099048821c102061), (386,0x1b23ca483ac180040), (387,0xeb070032414009103081640a0020), (388,0x6f5c1d60e004c024010007903081640a0020), (389,0xd4e83e01d60e0064828010e08003081640a0020), (390,0x1bd713283601800a9050027c13208704001e40be05c02080f004000c), (391,0x6eac1d60e006c02a414009f04c821c10007903081700ac0540280104040011), (392,0x3e01d60e0064828010e08003081640a0020), (393,0x1f00eb070032414008003081640a0020), (394,0xdeb83ac1c009804802000c20590280100040005), (395,0x1bd7cdc03ac1c009804802000c205c02c8140040005), (396,0x7583801a00c9050026010e08003081700b6059028008003c014), (397,0x2800c004001f80b404101e00d406002e010007803600a), (398,0xdd5ec8c1f20eb06c03401920c005c02a412008704001840be05a028013c0820350100078036011), (399,0x9941d60e0068032414009804382000c205c02c814004001e), (400,0x37afa9d070034419208003081700b605001e0080028005), (401,0x1babd91e79c1f20eb070032413e080030817c0b4050027810406a02000f006c022005), (402,0x4ca0eb070032414009804382000c205c02c814004001e), (403,0x26507583801920a004c021c10006102e01640a0020), (404,0x7583801920a004c021c10006102e01640a0020), (405,0xd91e6e03e011007c83ac1920b004c02400c205d02c8140082005), (406,0x1bd7d9189383e00f9075838019209804802000c205d02c8140040005), (407,0x6c8f3701f008803e41d60c904c024010e06102e81640a0041), (408,0x3ac1c00c9050026010e08003081640a0020), (409,0x1d60e0064828013008003081640a0020), (410,0xcf306a02200f906482e011e0880438140040011), (411,0x37afa9dcf309941f20eb06c032414009904381840be05c02800f0040011), (412,0x3757a9dcf309c01f20eb0648280132087030817c0b805902800f0040011), (413,0x3757b23cf309c04ca0f907583601920a004c821c0c205f02800f4040011), (414,0x1babd9183e41d60c9060028013209004381840be05c02c8140080020), (415,0x6eaf6479b80d406781f20eb07003241700a004c821c10006102f81400820350100078036011), (416,0x6eaf6479b80ff06f835019e07c83ac1c00c905c028013209004382000c205c028010406a020), (417,0xdd5ec8c3fc1d00e406f83500f907583801b00c905c02a413c09004382000c205f028013c0820350100078036011), (418,0xcc83ac1d00de06c035019e0c905c0280132087), (419,0x1babd9189941f20eb07003601920a004c824010e08003081700ac050020808003c011), (420,0x19e8cdc86a033c14007c83781920c005c028013e09a04b022010e08002080f004001e), (421,0x6f5f53a221075832413605c01e0080028005), (422,0xdd5ec8c4ca0f907583801b00c9050026412008704001840b8056028010404001e), (423,0x6eaf64626507c83ac1c00d8064828013209004382000c205c02b0140082020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22d913489643421910c48384132058f287903961c58e2470a35f1ad8d646ae3421a00c906463151860bf45b82da15c0ac455a29a14c0a4c51c28d1420a004e626f132098c38e1be0b185841aa0d3068032c18e0bb05c028c14009e04e024410607e03e80a4050026 else (if page<2 then 0x3da9e90f467963ca1d9cea27443761b50da46bf3589abccc265b32d1950ca66513281920c505722b11530a8a53429914c4a5e52a2939470a2e51228793d49e44ec27413949c24dc26713149724b725a92cc95c4ab253929893c497247923091048023e11e48c245d else 0x660b291944c6062d31658b0c5062230a9842bfd5c4ae0565ab2158c2c2d60cafb5782bbd5d8ae356aab4d590ab955c2ac5560aa6552aa51526a91548297d4b2a4c525a89143ca0750327cd3be9b94a2a3f51f68f6474239d1a68b344a22250e885a42ca14509e7f6)) else (if page<4 then 0x7b3bc59df8ef577a3bcdde2ef0777bbaddc6ed07673b35d88eb6754ba85d2ae74738b9b1ca2e2970937d1bcaddb6ed375dbaadcf6e0b6f1b52da26cc3635b0cd816bf35bdad4d676b0357daaed4f6a4351da80d2c6953479a22d0f68633e59eccf5675333d98ccc5 else (if page<5 then 0x9c8ce4271738a9bdcdda6e73729b8cdc26cf34a994cc425e12e8967cb1e56b27b933498a4c325f929c94a48f242920c90247b23c91dc8ea459224905c66e31b1808b5c5a628913a892c49222110287cc356165087841c1fa0cf04e8234075f70fad7d3be89ee6f6a else 0x5472a3751aa8a544aa2350da78d3ba9d34e3a6a52128e7472a38d1be8d946ba32d18e8c3449a1d50e2855427a135096849409a04501a7bf3db9eccf627af3d69e8cf4278f3c69df4ee67593a0))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 35, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 355) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg355 : ∀ k : Fin 1, 5299 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5342 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (355+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 356) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg356 : ∀ k : Fin 11, 5342 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5405 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (356+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 367) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5405, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs355 : i < 355
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs356 : i < 356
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
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4]
  by_cases h : i<5405
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5405 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5405) hj
    change Sat f (wantedMask (i-5405))
    rw [q]
    exact outGood f good _ hj
