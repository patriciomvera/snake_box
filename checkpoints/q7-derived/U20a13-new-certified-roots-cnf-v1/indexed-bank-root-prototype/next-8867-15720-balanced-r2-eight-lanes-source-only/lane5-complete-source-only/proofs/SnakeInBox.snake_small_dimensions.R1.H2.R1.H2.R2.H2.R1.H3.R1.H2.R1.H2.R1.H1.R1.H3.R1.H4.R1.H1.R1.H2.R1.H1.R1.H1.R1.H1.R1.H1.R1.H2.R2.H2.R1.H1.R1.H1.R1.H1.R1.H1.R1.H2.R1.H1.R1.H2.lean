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
def ws : List Nat := [0x4600b00380100064028008, 0x46006e035010007c032008, 0x112009, 0x184042011, 0x2080c4052011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x4600b004101b807c032014, 0xd4032015, 0x154032015, 0xca483ac130018, 0x184042019, 0x12700e4052019, 0x3c80e406a019, 0x2080e406e019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0xcf037814009f04d025811c01e, 0x21d07f03801ac0be050027c12601e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x6eac1fc07a03b018408201f, 0x30817c0ae01f, 0x6b241fc0fc07002000b001f, 0x30817c0b601f, 0x3f81840be01f, 0xa0020008203e01e00e0060020, 0xb0038010006102e01600a0020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x37afb23d3704041f20eb06082a414008003f814008003e01b80d4052021, 0x184082021, 0x30817c0b2021, 0x36460f80758278100021, 0xd403a01700b00548298110028, 0x13286a01d00b00548298110028, 0x4b2028, 0x6c8c2f00f107583041780b805802a414008002c010006a029, 0x2aa12701e4072029, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0x3881b40a2031, 0xda03d01780b805a82c8128034, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1f407a035, 0xdd58aa81f808003881940c2035, 0x3c81d40ca035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x3f81e40ee037, 0x5e010007903b01d00b0038, 0x172039, 0x375629013809984b024e0be03f81f808003a01700a203c, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01b00b803c, 0x1f408203d, 0xbf03f810007f03b01b80bc03e, 0xbf03f810007f03d01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xe004001820b50548280122040, 0x3e41e20eb06082a4140040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0xe004001820be05e02c0140040, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1babd9183e41d60e806082e016a0b005002040c2041, 0x1e00eb070024c102041, 0x808304142041, 0x6082fc172041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x9c0182041, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x30814409e049, 0x3081640a2049, 0x3881840a2049, 0x3081640aa049, 0xe603b01b80d0066832811804c, 0x7e83ac1a00bc050024c12204c, 0x7301d80d0066832818804c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x3881840a204d, 0x9c419a04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x30817c0a204f, 0x3f81840be04f, 0x5801c008003081780b0050, 0xdebec8c52027012c09382020f9075830417e08003881840bc050, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0x4081c40c2051, 0x3881bc0da051, 0x1a2051, 0x194907581680ac054, 0x3c81840b2055, 0x1840ba055, 0x3e81e40ea055, 0x1aa055, 0xd7b6b241ac056, 0x3c81840b2057, 0x3f81840be057, 0x5e010007903b01d00d0058, 0x3c81dc0ea059, 0x1b2059, 0xd926bdc1b405a, 0x1840ba05b, 0x3f81840be05b, 0x3f81f40f605b, 0x1f40c205d, 0x6eaf59010007582f014009a04a02440c205d, 0xdd584001e20eb07403400c205d, 0x1ba05d, 0x3f81ec0ee05f, 0x1be05f, 0x37560fc04001e80e8061, 0x4081f40f2061, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1ac908003ac1820a903f01f00f0070, 0xd9184001d60d0058024810c070, 0x4001e20ec07403601a00c906202c0110070, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x10007e83c41d60d0054824411007c, 0x1bab07c03c41d60d006082d016007c, 0xfe04001fa0fa076037017807c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0x6eac2000eb06f03041780b805b82c014007e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x1148248114086, 0x6520114086, 0x31c0ae04f024011e086, 0x34c0e605b02b814e086, 0x38c0e606b032018e086, 0xc803041520a00488238118088, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0x6401a00cd0580280122088, 0xcc03041520a004c8258128088, 0x3300c105a826412c088, 0xd403a01700b00548298148088, 0x548264122089, 0x6482a4122089, 0x64831c18a089, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x9903980eb06e034019a08c, 0x33412208d, 0x14208d, 0x17a08d, 0x1ba08d, 0x12706781bc09f04d025812208e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x5f827c12e08f, 0x93c17e08f, 0x6601700a904c8258128091, 0x6601700b5054826412c091, 0x6c034019a0b505802a4132091, 0x3300d805a82a4132091, 0xc8034019e0cd058028013e091, 0x304142091, 0x6082c4152091, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x6c93592093, 0x6601b00b8050026412c094, 0x2d4132095, 0x5f827c136097, 0x3641ae097, 0x304142099, 0x6082e4152099, 0x24e0808304172099, 0x8a01f40de06e036c19409a, 0x49e09e, 0x6082fc16e09f, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x1ba0a1, 0x1a407202d01580a5, 0x6082e41620a9, 0x7883041620a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x3e80f807a83901a80b4, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x30417a0b5, 0x4ce0b6, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x3f41820bd, 0x15509c01820bd, 0x1ba0bd, 0x8083fc1820bf, 0x7f83dc1be0bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x6c832418e0c5, 0x1c407203501980c5, 0x7381dc0de068033c1940c6, 0x1d60cb, 0x3f41ba0cd, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6d436460eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae119, 0x37ae141, 0x37ae161, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x43a18f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x45019f, 0x4421a5, 0x43a1a7, 0x44a1a9, 0x4521a9, 0x4421b5, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4521c7, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x44a1f9, 0x4501f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x3591a9d, 0x1acb, 0x3755b23, 0x1b25, 0x15507002000c105c02c0140040, 0x155093838010006082a4122040, 0x6f5c1d60e006082a410e061, 0x7381d60de067833419208e, 0x6b2043a0eb066832414009a04b02380c205f, 0xca483ac120010, 0x9c01d60de06c02e01520a004c8248110086, 0xca484041d60c1030817c0b2019, 0xd91e6e033c101075830417c0a004981840be059, 0x65242020eb06081840ba059, 0x6eaf37021d08003ac17c0a004d02580c205f, 0x65241d60c105c82a40c2059, 0x2700b004041d60e006082c015208603081640a0020, 0x1ac810e83ac1ac09e04802180c205f, 0x1a6f0cc02e015209f04c81e40c2059, 0x2c010107583801820b0054824810c06102c8140082020, 0xdeb83ac1c00c105482400c2050, 0x10007583041520910430184080021, 0x1bd708003ac1c00c105481840a0040, 0x2c010007583801820a9048821810006102e01640a0041]
def ts : List Step := [⟨0x16008003ac1c00c1054824410c08003081640a0041,23,0x30006380c80242028800581420280004404e8073010401d403f808502c2056408281080298042405280b5⟩, ⟨0xb004001d60e006082a412208604001840a0041,22,0x4180cd018e03240510140013603cc04100850040007c0b101050210053008480a5016a0314012014d⟩, ⟨0xdeb84001d60e006082a40c2050,64,0x402bc00080a70072005800580ee01b0030006c80c70190036c0a3012f0250048409380a3024c042809e0139026e04e0018014901d0014007000f30294038c04c009e01400238049004d009c013c026016300480580089811501c80394078810302080414083010f029804240528150016a0318062815e⟩, ⟨0x1bd7d91ea7035010107583041600a9053028011007f03081640aa05002000f806e021,17,0x280046038804c005800e8017808600a10064050c00b8018022204200258149⟩, ⟨0xdebec8f4dc29008083e41d60c105f82a414006102f0140080021,24,0xd800a4049802301f0043c08680a10064050c00b81110210012c02280a001ec053001c0016028c042800c00e4⟩, ⟨0x364617807582000fe07903881bc06e035,9,0x36011400cc045808c020604100880107⟩, ⟨0x1bd707583801820a903081640a0040,73,0x9e010203e4039809200f2059c0220042007602500b30165014e00e006b8016028c04280a480a0029403d802280cd009004a409380a30168048808f8120019e030c07580320160050c0058017004a003000c015a02b201f40810115022c046007200e50208041c04a810f0298043808480a502a002d406300c502bc02840b200f400960444084014d⟩, ⟨0x329216008083ac1c00c103081600a0020,12,0xf4028003980fc00ea01fc010001f0298042403580a1⟩, ⟨0x8083ac1820a904c8248122086030817c08001e,48,0xfc01e006a814a00f4020005d0149014002a408500f6017c034006881460090030000a81450258048008d8154016602900518100028e042c0a60109014a02d406300c501e8021c06a00b0019e03ac0a1801702220420025814d⟩, ⟨0xdeb83ac1c00c105481840a0040,50,0x3380bd00d4004c050001601ec0518024010a025c04900a48123023e052806080cd019003240b500eb028603500058017001800600b4808700d605a007a004b022a044408401480218053008480a502a002d406300c502bc02840b2014d⟩, ⟨0x6f5c1d60e006082a40c2050,32,0x2ac04900a3011f021402b40580149001605280aa80cd018e0320010815d02ae05a402b002402d602840b200c5018c057808a8109014a054005a814d⟩, ⟨0x2000eb06082e01520860308144080011,29,0x5f01b402e00a70063025e04d0066813c0270023c07380dd012400140038105020c04000878111021005200860109014a02d4039014d⟩, ⟨0x100075830415208603081640a2040,31,0x2b0058806300b001940a50091019a04e808e80a3025a04b002480c5018c054c0b6815900b805200860109014a02d403900f400960444084014d⟩, ⟨0x10007583041520860308144080011,36,0x1e40404074811200c604f40a08144019a032c09c00eb011e039c06f00dc01c002480b68005000e040c0828106021e05200860109014a02d403900f400960444084014d⟩, ⟨0x4602000eb06803041520920488218080020,28,0x40004055800b006200e805f80df01a6005c0a3004a029c053c02301450258046c05980a3014a02d407a004b0222042006300c5⟩, ⟨0x1ac80e084001d60d605802a414009104301840be051,25,0xac00c602c403280a8012203fc09d011d026a04c4096812b020804180800109014a02d4039008700ce01a40a4010c⟩, ⟨0x6b202000eb06b0304152086030817c0a2040,20,0x140007406c001701ac01280a781710298042407a004b0222042006300c502a605bc05280b5⟩, ⟨0xdeb84001d60e006082a40c2040,42,0x4d0046011204bc04a013c008e02440490070004405c804180cd0198031c064817002be0314063015302de05b807a004b022604540838095021e0444084014c021c04240528150016a01c80b6014d⟩, ⟨0xe706381fe0f7075833c19a0c906082fc120086,5,0x151014c03dc06c00e5⟩, ⟨0xe706382fc0f7075833c19a0c906082fc12008604001f40bc05b,10,0x408044014005d0022814c0212029405a8097⟩, ⟨0x3980eb068033417a04c,5,0x5f01ea02e40828100⟩, ⟨0x3f01ce0e0066031c17e08003ac1d00cf06683241820bc05c02c014009604a024010c08003e81840bc059,14,0xba80f000e6026000880100024002c06c80ce0212029405a807d⟩, ⟨0x3980eb068033414204c,5,0x5f01b402e00828100⟩, ⟨0x5f82000eb06082a412008604001840b2051,44,0x2ee056403700c8018e046409a8137024204f809c812f0278019c00300e100c4032c04e014c028205d80bc0063019a023c0a4010c026804e007380dd0124001c084810f020a04180028153014a02d4039014d⟩, ⟨0xdeb84001d60e006082a4120061,78,0xf0004001a002c01380ce014e02c807e80bf00a6011406b80ff02a405600ad8087004405e40bc014600820138085008400c202700a480e100ce018c0a500620250048409a81270268050406680cc0196031c06400c9027204dc09c008f01ce03740490006000a001c0a98114022a04600728104020a0418080010f029004300a60109014a054005a807202d800900b9814d⟩, ⟨0x4001d60b0054828012409104301840a2048,18,0x5600b100c801640a4810a028c01940a2811b011e02cc0518109014a02d4039014b⟩, ⟨0xdebe5243f810007583341820bf05e02a412609103081640a2041,57,0x39001e03b800f00a0005c020401f8088012c03bc071007301300044008001200160244060013b027c0484020811e0238018004e00ac00cc045008b80e401ca03c40a6010900e4015c01200c6018a01f4036806f02b203200638149016201600a500cd00b80430022814d⟩, ⟨0x6f5f29222108003ac1820bf05e02a412609103081640a2041,25,0x9001c2024803280fe00c605f00980141020604140878148021201c8063007d019602c402c014a019a0170086014d⟩, ⟨0x6c8f59022008003ac1600a004882200c2051,9,0x6500c602440560138023605200860072⟩, ⟨0x6c8f59022908003ac1600a004882200c2051,9,0x6500c60244056013a023a05200860072⟩, ⟨0x1bd7ca484001d60c105e02a412609103081640a2041,16,0x1b205f40ac817e025a05fc05880580294017008600cd018a0318084814d⟩, ⟨0x6f5c2000eb06082a412208603081640a2041,34,0x7500ec01e6060007780e20130004800580c0024404fc0bf813d02fc02c402c014a019a032c06380c802f6056402e007d0206043008480a5016a0318062814d⟩, ⟨0x2000eb05802a414009204882180c2051,7,0x1740bd808f0212029405a8072⟩, ⟨0xd37652423010007583041780b805802800c205f02c010403e019,14,0x4000a007201cc04f801a0038007407200e501e205300848087⟩, ⟨0x69bb29222808c04001d60cf06082f01700a904d0258128091030817c0b0041,13,0xbd002600580c1800b0180049409100c6018a05180850087⟩, ⟨0x23010007583041780b8054824410c06102f81600a2041,30,0x5400b101fe05fc09b01320308019c03480870208041808001480218042405280b500e4032406400c7019805240a500cd03040314063014d⟩, ⟨0x1bd708003ac1c00c105e02e0152061,33,0x5800b402c40300099013c01440270022030a020c08981150218053008480a5016a01c8012018102e60324063814a019a060806280c602f405b00a8014d⟩, ⟨0xd91eb202c010007583801820bd058028013409603081600a2041,26,0x328063012202d809b813302b00088027008201d6027807600f300a803d405c8148021805300390024028c04280a4814a⟩, ⟨0x6f5c2000eb0700304152061,59,0x2ac05e811a00ce0058001015800d2002000000220012013401800390016025002980de01be034c070003d030c020c0c38146021405240a500cd018e0320064818203020314063017a004805cc089811501c803940788107012a0520086014c021c04240528150016a01c80b6014d⟩, ⟨0xeb05c02a412408603c81840b201e,14,0x85015c028c00540a281200166028c0a3810b0016004805280b5⟩, ⟨0x10107883ac1820a905002180c2059,50,0x17803002540524090014a019c033406500c70190062400c805500960510019007c006e02580440081001601cc009007900e8056403e80e401ca03c408881080142025007c0107012a0438089009e01f2028007d014c0212029405a814d⟩, ⟨0xdeb83ac1c00c10548280120061,78,0x53802701ae02c800a00ff00c201880ad806700c603340660128026a049c0518134027204dc09c00e6011a00ac01e807b00780218044007600ee01cc00b807a0100007404380220314045408b00e5020804140830100022204200a4010c00e402840018005000c037404a00f8020e025408700a001f4020804f00f90124001c0a9816c021e06200a60109014a054005a814d⟩, ⟨0x6f5c1d60e006082a4120061,42,0x43003c0110003801b803200440510009004b00160148069018b0104028004f0112012803e807c80f80124001c0018153022a04580838095021e0444084014c021c04240528150016a05b00508188⟩, ⟨0x1d60d005802a41400920488218098048,14,0x5600b100c801640a4810a028c051408d80b30146029405a814b⟩, ⟨0xca487002fc10107583401820a904982440e206102f0164098040,40,0x86020404580a001ec0114039804800220040005808a018400d4075803202880278089006001e8012c08181040220041c08881080298042405080c6018a01f40ac8063019a0520086014d⟩, ⟨0x37ae101075830415209104301840b2051,59,0xb0021802d00e2010004080a001f601cc04c004100220040009009e001601800600176031c04b80908134023c047008d80aa016202dc02c014900c6052806680c70190063403280930314056402e006d00dc045c08c010f029004300a6010d0212029405a807201420318062814d⟩, ⟨0xcbb87381d609103f81840be051,17,0xbd01780054034001d00d2021c0830100028e042c0390149021405180a2814b⟩, ⟨0x1d60b0054828012409104301c40c2051,4,0x31a019402e8072⟩, ⟨0x4041d60e006082a412409104301840b0051,34,0x62006400d0016802d8059002a038400d80e601f403e40490191029405240850146028a04e008d80b30146043c0a3810b0212029405a807201420318062814b⟩, ⟨0x6eaf59010107583041700a904d0258122071030817c0a2040,31,0x28000e80f6002c012005e812e02a4047808d00ac0162018c02c006500ba01c806300c5028c04280a4814a01e8012c088810800ce01a40a4010c⟩, ⟨0x3647ac808083ac1820b8054826812c091030817c0a2040,26,0x9b0125017802ec05e8016002e007405000fa0124064c0338069010e0418080010f029004300a60072028c04280a4814a⟩, ⟨0x65244e016007583801820a9049824410007103081780b0051,32,0x1600300570121004403ac08e0082028802b004f011201620180031805800ca01740a4010c0298042403900c6018a03200a500cd01e80444084014d⟩, ⟨0xdeb83ac1c00c105c02a40c2040,60,0x28035c08f80ed015a02c001f000b002e00a4013000c003000dc0150034004400c80410144013c044804a00fa01f203e004901950328040808a8116022e041c04a810f0298043808480a5016a028406300c50192032006380cc019a06480c7818c031005b00a800f400960444084014d⟩]
def os : List (Nat × Nat) := [(354,0x16008003ac1c00c1054824410c08003081640a0041), (355,0xb004001d60e006082a412208604001840a0041), (356,0xdeb84001d60e006082a40c2050), (357,0x1bd7d91ea7035010107583041600a9053028011007f03081640aa05002000f806e021), (358,0xdebec8f4dc29008083e41d60c105f82a414006102f0140080021), (359,0x364617807582000fe07903881bc06e035), (360,0x1bd707583801820a903081640a0040), (361,0x329216008083ac1c00c103081600a0020), (362,0x8083ac1820a904c8248122086030817c08001e), (363,0xdeb83ac1c00c105481840a0040), (364,0x6f5c1d60e006082a40c2050), (365,0x2000eb06082e01520860308144080011), (366,0x100075830415208603081640a2040), (367,0x10007583041520860308144080011), (368,0x4602000eb06803041520920488218080020), (369,0x1ac80e084001d60d605802a414009104301840be051), (370,0x6b202000eb06b0304152086030817c0a2040), (371,0xdeb84001d60e006082a40c2040), (372,0xe706381fe0f7075833c19a0c906082fc120086), (373,0xe706382fc0f7075833c19a0c906082fc12008604001f40bc05b), (374,0x3980eb068033417a04c), (375,0x3f01ce0e0066031c17e08003ac1d00cf06683241820bc05c02c014009604a024010c08003e81840bc059), (376,0x3980eb068033414204c), (377,0x5f82000eb06082a412008604001840b2051), (378,0xdeb84001d60e006082a4120061), (379,0x4001d60b0054828012409104301840a2048), (380,0xdebe5243f810007583341820bf05e02a412609103081640a2041), (381,0x6f5f29222108003ac1820bf05e02a412609103081640a2041), (382,0x6c8f59022008003ac1600a004882200c2051), (383,0x6c8f59022908003ac1600a004882200c2051), (384,0x1bd7ca484001d60c105e02a412609103081640a2041), (385,0x6f5c2000eb06082a412208603081640a2041), (386,0x2000eb05802a414009204882180c2051), (387,0xd37652423010007583041780b805802800c205f02c010403e019), (388,0x69bb29222808c04001d60cf06082f01700a904d0258128091030817c0b0041), (389,0x23010007583041780b8054824410c06102f81600a2041), (390,0x1bd708003ac1c00c105e02e0152061), (391,0xd91eb202c010007583801820bd058028013409603081600a2041), (392,0x6f5c2000eb0700304152061), (393,0xeb05c02a412408603c81840b201e), (394,0x10107883ac1820a905002180c2059), (395,0xdeb83ac1c00c10548280120061), (396,0x6f5c1d60e006082a4120061), (397,0x1d60d005802a41400920488218098048), (398,0xca487002fc10107583401820a904982440e206102f0164098040), (399,0x37ae101075830415209104301840b2051), (400,0xcbb87381d609103f81840be051), (401,0x1d60b0054828012409104301c40c2051), (402,0x4041d60e006082a412409104301840b0051), (403,0x6eaf59010107583041700a904d0258122071030817c0a2040), (404,0x3647ac808083ac1820b8054826812c091030817c0a2040), (405,0x65244e016007583801820a9049824410007103081780b0051), (406,0xdeb83ac1c00c105c02a40c2040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 354 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x42320fd0307fa3ec1ef0f767b93c89e30f167783ae9d60ea274d3a39c40d346803189884c16602300155ca9c54329a14b4a5052328f138497e4bc25d92e096449524192048fe47a23a90b085042620d106482840c1fd8e0c70236219b0cd066232018d88b43aa1ca else (if page<2 then 0x5482a3950ea83534a9854baa59529a949498a4851aa8c5450a19507a83941aa08502a7f93e89f24f8a79d3809b44d9a6c135299e4cba51928293f49ea4ed26e936474a3a11ce8e647223791a48bf45f22f51788ba45a228d1428a044ea2610fe86c435a1a50a2849 else 0x70337edbeadf26f0b781bb2dd36e83711b54d946c9b60dad2d656a9b535a84d4069db4d5a5eca9653326192cc93648b241910c6d62d30f986cc2e614b06582cbf45f82fad7bcbd35e32f11782bbd5ddaed96f8b765b52d29652b28566ab1d574aad555aaa552ea93)) else (if page<4 then 0x866c30215f0ac855c2a61510a7849424210d085842420a0ed05882bc12e08b03481740ae0550078034009ff6fe47e4bf0df84fbb7dbbebdf56fa97b83d69e8cf3979abcade1ceed771bb79d9cec174ab9f9cf6e74739b9c9ce0e6f737390dc7ae3971a38c5c5ee2d else (if page<5 then 0x9cace5270f3859c24e0e7053819c04d4e6a134b9a54cee671333998ccc265f32d9964c5660b30497e4bde5e72f09774bb65d92eb9754b8a5c32e096fcb7a5b12cb9624ada51524990147823b91cf8e0c6fa37b1bc8ddc6ea3711b78db46d63691a68cf4616233108 else 0x2a4d523a905476a3751aa89543aa054fea7d53e69ed4f5a78d3a69d14e5a68d2b67f53f99f9cfba7d93ea9efcf767b73c39d94e8273f39e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 14, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5123 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 334) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg334 : ∀ k : Fin 1, 5240 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 5301 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (334+k.val)-5240) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 335) : 5240 ≤ seedRef (i) ∧ seedRef (i) < 5301 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-5240) := by
  have h := origin3Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5240 ≤ i) (hi : i < 5301) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-5240) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5240+(i-5240)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-5240) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg335 : ∀ k : Fin 4, 5301 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 5357 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (335+k.val)-5301) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 339) : 5301 ≤ seedRef (i) ∧ seedRef (i) < 5357 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-5301) := by
  have h := origin4Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5301 ≤ i) (hi : i < 5357) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-5301) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5301+(i-5301)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-5301) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg339 : ∀ k : Fin 15, 5357 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5415 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (339+k.val)-5357) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 354) : 5357 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-5357) := by
  have h := origin5Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5357 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-5357) := by
  simpa only [show 5357+(i-5357)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-5357) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5415, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs335 : i < 335
  · by_cases hs334 : i < 334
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
  · by_cases hs339 : i < 339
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6]
  by_cases h : i<5415
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5415 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5415) hj
    change Sat f (wantedMask (i-5415))
    rw [q]
    exact outGood f good _ hj
