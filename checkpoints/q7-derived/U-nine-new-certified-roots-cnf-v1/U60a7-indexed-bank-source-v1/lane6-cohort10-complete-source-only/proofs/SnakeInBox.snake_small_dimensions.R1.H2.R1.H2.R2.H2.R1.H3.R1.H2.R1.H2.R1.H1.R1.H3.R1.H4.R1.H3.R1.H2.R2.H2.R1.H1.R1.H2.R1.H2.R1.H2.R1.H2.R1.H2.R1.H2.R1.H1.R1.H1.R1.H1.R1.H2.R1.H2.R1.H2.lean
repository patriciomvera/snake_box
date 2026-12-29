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
def ws : List Nat := [0x82408802400a0030010006, 0x84408802400a0030010006, 0x86408802400a0030010006, 0xb401a006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x1a807402a006, 0x2a80d402a006, 0x1680a404a006, 0x1a80b404a006, 0x26812408a006, 0x2a813408a006, 0x7c01e007, 0x10e007, 0x6f5c0e204f0178080018008, 0x32009, 0xdeb82a40c2009, 0x26010c009, 0x19e80540288130009, 0x8240b803c010007402800c, 0x8400b803c010007402800c, 0xa603300d805c028013408800c, 0x13405a00d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0xa703380dc050027812808c00e, 0x11e00f, 0x460130038010006402c014, 0x46013003701a807c032014, 0x6f5c0b8035016808003a014, 0x9a02d007803801a80c8048014, 0x6f5c0a0030016807c032017, 0x19e8044821c050018, 0x26010c018, 0xcc02e014009904b0250110018, 0x6798130018, 0x492018, 0x37ae05c01a80b403a019, 0x218042019, 0x6798042019, 0x4a015006701a80b4052019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x12402a010c06802c00d4052019, 0x2080e4052019, 0x3c80e4052019, 0x34800b605a00e4052019, 0x3c80e406a019, 0x34800b405401e4072019, 0x308164092019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x348017805b02d010007903b01a00b0019, 0x3c81840b2019, 0x347e0d606401840b2019, 0x6c826412a019, 0x5c8284132019, 0x920132019, 0x21803c01c, 0x33d00a8051027005001c, 0x663413801c, 0x679813801c, 0x1e80d405a01d, 0x3e81840ba01d, 0x50018008002080f0070020, 0xb0038010006102e01600a0020, 0x2180c2021, 0x142021, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x5680f405a025, 0x5681b405a025, 0x14a025, 0x4b815c06e01f00bc054026, 0x1b80bc052027, 0x1dc0ce027, 0x14e027, 0x19e8054028810c028, 0xdb302a010c028, 0xcf302e010c028, 0xcf302e010e028, 0xd4d02a0146028, 0x6798150028, 0x4b2028, 0x1b66cf404a015006a03400e005a029, 0x960062029, 0x3c80e406a029, 0x1b67d4d04001fe0c105181e4072029, 0x3881a4092029, 0xf804001e20ec06801e40d2029, 0x4a805802b, 0x96014602c, 0x6b01d80bc05682a814802c, 0x4ba02c, 0x1c406202d, 0x21d0da02e016a0ad055821806802d, 0xdeb82000fa074030813407802d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0xdb385c01e008003e81a00c202d, 0x6bd42e00ff07803980c202d, 0x3e81c40da02d, 0x56829411a02d, 0x5682ac11a02d, 0x97015a02d, 0x6bd42e00ff07803981c002d, 0x6b817c0af055029811c02e, 0xd0a679c15c02e, 0x684815c02e, 0xa8415e02f, 0xb802000e206e03601a00a0030, 0x1a4005b02d006c034, 0xd20684c4900e006082f4080034, 0xcc05a0218098034, 0xdb302d010c034, 0xda03d01780b805a8290128034, 0x1a40d0986d01e80b805902b4128034, 0x4420f805e02e016a0b0056828c130034, 0xd1f08841f80f805e02e0146034, 0x1b408083f41700b505902b4148034, 0xd20684c168034, 0x68f8168034, 0x6a68168034, 0x99016a035, 0xd20684c16c036, 0x685416c036, 0x68f816c036, 0x6a6816c036, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x6081e4082039, 0x3c81dc0b2039, 0x3c81dc0ea039, 0x4081e40ee039, 0x172039, 0x6f5c10007d03a01b00b803c, 0x17e03f, 0xc80600218090040, 0xcc0600218098040, 0x2000e106e03601a00c105e02e00c0040, 0x1a3f07803000e0040, 0x10007603041780b8056828c118040, 0x8003781820b704f826411c040, 0x1b670e004001e40c105c02b413e040, 0xe004001fa0c105c02b4140040, 0xd4d07002000fd05c02b4140040, 0x7001fe0c105e02e0140040, 0x7002000c105f02e0140040, 0x960182041, 0x29006802c0140092044, 0x1a40ca045, 0x29006802c0140092046, 0x2900680308160092046, 0x33813c092047, 0x1dc0ce047, 0x18e047, 0x1a9c064028810c048, 0xdeb032010c048, 0xd4e68fc190048, 0x6a68190048, 0xa4028810006803281600a0049, 0x1840a2049, 0x29006803381840ae049, 0x6f5f5ea0f004001a00b0049, 0x6a742900f106881a00b0049, 0x36cdb0b03881a80d2049, 0x1b0b07c01c40d2049, 0x35360e506483140a804c, 0xec07403841aa0cd064823011004c, 0x11083b01a00ce066831011804c, 0x1ac8d1f83e019804c, 0x6f5b6cbb37d1f83f419804c, 0xd646a6c19804c, 0x6a7419804c, 0x6b1819804c, 0x1c40a204d, 0xd4e87381fe0f106b834010e04e, 0xd646a6c19c04e, 0x6a7419c04e, 0x1c40a204f, 0x97019e04f, 0x12405c010007103701b00d0050, 0x1c40c2051, 0x7882040e2051, 0x1a3f06603200e2051, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x35380c804c01e40b2055, 0xd63e9041ac056, 0xd7a6b1c1ac056, 0x6c281ac056, 0x3c81dc0ce057, 0xb105181900c2058, 0x5e010007903b01d00d0058, 0xdeb03c41c20dd06602a014409804402180e2058, 0x510218100058, 0x600218100058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x8b42000f807083701a80d00640280130060, 0xf004001fa0e106a8340132060, 0x7803bc10007f03841b80d0067028013c060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x1bd607c01e00cc064, 0x1bd6d9b83980cc064, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0xce065, 0x1ca065, 0x1dc0d2067, 0x3f81c40de067, 0xe6067, 0x3f81e40ee067, 0xd7a81e40e2069, 0x7882040e2069, 0x3617a41d1f83e00e2069, 0x36179e612e03e0150069, 0x37ac06b, 0x1f40ea06d, 0x1de06f, 0x6cdc1f00f207803a80f0070, 0xf803fc1e20ec0740340160070, 0xd7a8404182070, 0x1b0b07c83a4192070, 0x2000f907b03d01e20ee07403601a0070, 0x7c02000f107703941a0070, 0x6d9c1e0070, 0x1b6704081e40e4071, 0xd7a83e0102071, 0x1bd6dc983e0102071, 0xa801e2071, 0xdb381f80f8072, 0xde06d9c1e4072, 0x3482073, 0x1ea075, 0x1ee077, 0x3cc10c078, 0x1b0bd2083e01e4078, 0x1bd6db283f81f0078, 0x6d9c1f0078, 0x1f2079, 0x1fa07d, 0x6bd41fc07e, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x11683401600a20500248110086, 0x4440c80540260112086, 0x4520c80540260112086, 0x110828813a086, 0x10e828813e086, 0x116828813e086, 0x6798144086, 0x6a68144086, 0x3724086, 0x8a41d80d005e02c015a0a40500230110087, 0x87418c0a604b0238110087, 0x43a0e606b03381900a604b0238110087, 0x264112087, 0x324112087, 0x116087, 0x8a41a00b0050025c118087, 0x8b41a00b00538280118087, 0x27c11e087, 0x33c11e087, 0x126087, 0x4f826412e087, 0x5b827c12e087, 0x43a0c6053027c132087, 0x1108278138087, 0xdb03d81820b805b829813e087, 0x1140304142087, 0x31c14e087, 0x12c02e0152087, 0x8c01e20e80738330192087, 0x69041e6087, 0x8a41a00b00500238118088, 0xcc03601700a004c8258128088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00e506c0334192088, 0x11a089, 0x142089, 0x22104f027012408a, 0x8b41b80bc050027412808c, 0x11483b01780b005702b414808c, 0x2480d603c41ca0bc05a82b415408c, 0x11e08d, 0x2b413a08d, 0x14208d, 0x24807282b414a08d, 0x33415a08d, 0x8b41bc0be050027c12c08e, 0x15088741bc0d0067833018c08e, 0x77837c19e08f, 0x166093, 0xea03f41ca0dc06a8348188094, 0x19406a0270130095, 0x19407a8270130095, 0x19406a02d0138095, 0xdb03041700b7059029813e096, 0x6d817c0b805b82c814c096, 0x6d81ec0b805b82c814c096, 0x6b82dc132097, 0x37c13e097, 0x88c1c00c00508278138098, 0x492098, 0x7c83841b2099, 0x6bd445a0e0060028413c09c, 0x13e09d, 0x6082f415a09d, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x6082fc15e09f, 0x37c17e09f, 0x70837c19e09f, 0x1620a1, 0x3841820a1, 0x66341820a1, 0x1a20a1, 0x8841e40f107503a41920a2, 0x22107e83981c80a2, 0x4420fd07c83d41cc0a2, 0x14a0a3, 0x14e0a3, 0x2e01520a3, 0x1660a3, 0x3617a3f12c04041820a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x8c01e80ec07403941880a4, 0x1a407202d01500a5, 0x124039416a0a5, 0x3d41ca0a5, 0x7782bc1560a7, 0x3bc1ce0a7, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x11483e41d80e8072831016a0ad, 0x8881fa0e8072831016a0ad, 0x8c01fa0f1070835416a0ad, 0x7e830417a0ad, 0x1af507083641920ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x3dc0fe077839819c0ae, 0x7883bc19e0af, 0x7883bc1ce0af, 0x11087c01e20ec073838418e0b0, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0xdb389201e20b1, 0x6c81680b3, 0x6c816c0b3, 0x11804001fa0f107283701780b5, 0x7e83e41ea0b5, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0x7e02000f907a03a01ae0b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8842000fd07a03b01b80bc, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x3900e806c032418c0c4, 0x1c406a03301900c5, 0x1c407203501980c5, 0x72835419a0c5, 0x3d41ca0c5, 0x7c83841b20c9, 0x7883b41ca0cd, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7481ac0d3, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x7e83d41ca0d5, 0x70837c1b20d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x70837c1ba0d9, 0x3f41ea0dd, 0x4041e20e1, 0xd7a84041e20e1, 0x1ce0e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83e41ea0e5, 0x11083f81f80e5, 0x3dc1de0e7, 0xd7a83e41e20e9, 0xdb36c2f4820ea, 0x1fa0eb, 0x1b6708083e41e40f1, 0x1fa0f3, 0x35ea0f3, 0xd85e9041fc0fc, 0x1fe0fd, 0x37ae119, 0x408129, 0x410129, 0x37ae129, 0x40a12b, 0x40a12f, 0x412135, 0x37ae141, 0x37ae149, 0x43014d, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x45a199, 0x4421a5, 0x4421ad, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4401b7, 0x4441b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4381c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x45a1cf, 0x4601cf, 0x4421d3, 0x4421d5, 0x43a1df, 0x45a1e1, 0x4521ef, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa844ba249, 0x542259, 0x542265, 0x34839e6, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a3f, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x36c9b0b, 0x37adb67, 0x37adbc1, 0x3c41c20a3, 0x1b0b0f804001f00f107603400d2029, 0xfd07c83b01c20d506082e015a040, 0x6bd41f00a803400d405a029, 0x69034262210e083f41e20e106082e01640ad04e026011a035, 0x690342622107e83c41c20c105c02c815a0a404e026011a035, 0x7e83c41c20c105c02b4152098, 0x8801fa0f107083041700ad, 0x3f41e20e106082e015a070, 0x13206d01e80b805a82c815a094, 0x1980b40430140068030016808001c008, 0x1bd706602a0144086034014006a030016806401c008, 0x6bd347e0d406603200d002400c8050018006, 0xe206802c013409202400a0030010006, 0xd6483f81f00d603a01c40d0019, 0x34820d406401c40d0006, 0x3f41e20e907083041700ad, 0xfd07c03c41c20d706082e015a099, 0x7c02000f807883b01a00a805102180e2069, 0x3f41e20e106683041700ad, 0xfd07c03c41c20c105c02b4132086, 0x9904601f60f007783901c40db06d03641980ca03f41f00f107403841ac0cc06483041780b804c821c0c0040]
def ts : List Step := [⟨0xfd07c03c41c20d806082e015a099,51,0x4500ad01680292057c099811d0224045409f808e03ca06d80b4816402d4071c085017a03f407e40fb01f5035607280e181b1036806f40db81b903a206c00d781aa02c203340e201b80126025c0a280d203a003bc0f68182031806e80f601f8⟩, ⟨0x11088743e00f107783b01ce0e1058027c132087,3,0x4500ad0168⟩, ⟨0x1a3f07e83301900710340160098046,10,0xd2009a015c028405d80b003c207880ee80b1⟩, ⟨0xfd06603201700b605702a010e07103701a00b004c02300f8058024,13,0x4c00ba06840d0019d009a011c029806f03a602040ea81fd⟩, ⟨0x4b80fd07c03301900b805b02b815008703881b80b004c02300f8058024,9,0x1d50142074c05480e103fc077405880b0⟩, ⟨0x19e612e03e01900b8054021c0e2069,6,0xed80a203ba016c0708053⟩, ⟨0x12e03e01900b8054021c0e2069,13,0xf801bc077c0ef01dc014202a40ee81db03ae07540e98200⟩, ⟨0xd0983f81f00d4066032016c0b403881a00c80580120064018006,16,0x6c06a404200f803c8035807680fb03be07800f8800500fe01ec0ea81f4⟩, ⟨0xfd07c03c41c20dd06082e015a099,94,0x5e81e00018076c0f200000144067c0cf01f200900010017803f00a6074c10101f4040207fc00801cf00460278034812a009604cc096815502be03640b2814903f8050404580180258024408e0112021e04540c5013f031607940cd81b6038a03900b4816402d4071c007010a023205e80fd01f903ec07d40d581ca038606c40da01bd036e06e40e881b0035e06a80b080cd038806e00498097028a03480e800ef03da06080c601ba03d807e006481fb⟩, ⟨0x11088743e01ee07e83d41e20ef070837c1ac0c805e02c015a09f04c825810e02c,14,0x2f815802b205940a4810903f8050c08781e5033605900d6810a⟩, ⟨0x4b80fd07c03c41c20c105c02b4132096,48,0x24804a008a82040072009403581cd038a05a40b501c703f407e40fb01f803ea06ac0e501c3036206d00de81b7037207440dd01b0035e06a80fd80d0038806e0049809701a4074007781ed028a06080bb020302c207b00b2018c⟩, ⟨0xfd07c03c41c20c105c02b413e099,38,0x118133007605b80e78149040a07f0089013d03ca05840d501ec036806e40d5816903ea05900b501c7036e03340e201b80126025c0a280d203a003bc0f68182031804280fc8203⟩, ⟨0x7e83e01e20e106082e015a099,32,0x23804b80940140022a08180680203021407e40fb019b03d803480e181b4038806e00b481f502c805a80c101c7036e024c04b81d001de07b40a2818c⟩, ⟨0x3f41e20e106082e015a099,18,0xc58174011c04ec103818202c203480e601b90126025c0e800ef03da05140c601f5⟩, ⟨0x22d114888436c0d006082e016e0b20500270118087,5,0x134021a043808a816a⟩, ⟨0x7e83e41e20e106e83041700ad,61,0x1ef03e0006c05d00df0238009c06300c7020000480110209025405b00aa815e02e005240bd019302fc03240ba817202e804fc0c581e5033606bc0dd01ec037006c40e501b4039806e40b481f502d406080e381b7012605140c601f803d6018403001ce027408200f3809703a003bc0f68164⟩, ⟨0x3f41f20f107083041700ad,44,0x210048409c010f020404940670156030005680b38168032205280b7817601a008280f2819b02c206b00f600d2038606d00e201b802d207d40b2016a0304071c0db8093012e074007781ed028a06300f58208⟩, ⟨0x22110e87c01e20ef076039c1c20b004b0238110087,3,0x4200ad0168⟩, ⟨0xfd07883841b80c105c02b411a087,57,0x118023c01b40660070026005f40b28149041804e00a18142022a04c80350128024e04840f2819b038406a80da01bd035c07140b481f502d4071c0db8060039c04e8104020b02ec05840b20183030e034006780d2038806e0049809703a003bc0f6818c028a06080e081ec⟩, ⟨0xfd07883941c20dc06082e015a087,24,0x2160330083818602b006080b500d2036e06e0049809703a003bc0f681450410082c0bb016103d805900c6020d⟩, ⟨0x7e83c41c20dc06082e015a087,34,0xab0160024a03300b3811a0292083810681e502c206b00f600d2037006e40b481f502c805a80c101c7036e024c04b81d001de07b40a2818c03f007ac104020b⟩, ⟨0x3f41e20e106e03041700ad,53,0x1e9024a05b003d815802dc07640a481dc030005980f9814003a607dc01101010204041010780f3030e05d806800cf03ca066c0b081af03d803480dc81c3036807100dc016903ea05900b50182038e06dc049809703a003bc0f68145031807ac104020b⟩, ⟨0x3481a1307e83c41c20c105c02c815a08d,19,0x7a803d806900c0073809d01ee031604c40c2013f042008200d501d101de07b40d801ec⟩, ⟨0x1b0bd2083f41f00cc03881b80d002d,11,0x19007600b00350065407b00f203b207680cb0198⟩, ⟨0x7e83c41c20c105c02b411a086,35,0x4bc07f0211024206e00e98104042407740ed810503ee07ac0f2820b00c0073809d020803f003900b481f502c805a80c101c7036e024c04b81d001de05140c601ed⟩, ⟨0x7e83c41c20c105c02cc15a086,73,0xf002e02d005680ee03bc031c0b100c900dc05e40c0016702d005ec0a4812601fe018803f00fe02d804bc0b081ad035e06c00dd01ec03a206d00dc01b6037a061010801060024009c01101d503a604100eb021203ba076c08281f703d607941058060039c04e810401f801c805a40fa816402d406080e381b70126025c0e800ef028a06300f68213⟩, ⟨0x3f41e20e106082e015a086,53,0xf70068067c05e802a03d000b003b821400a007500eb021203c407740e981db03ee0088082010503ca066c0d800e402d207d40b2016a0304071c0db8093012e07400a2818c03f007ac03001ce027403bc0f6820b031604c40c2013f042008200d501ec⟩, ⟨0x37ada1307e83c41c20c105c02c815a035,55,0x2fc0f900f7015000200f100a1017a077408581db023802b40eb821103aa06080b5019b036e024c04b81d0028a06300fc020b0308000c0878115027e08400f601e301c407700ef01e003c8004c0ea01d603b407940f5800a001c085403001ce0274082007781ed⟩, ⟨0x1bd607e83c41c20c105c02c815a035,49,0xd300b8026401480570002067800a801400800014014002b007e009002981d3042c00280c10164038e06dc049809703a005140c6020b019604fc1080003001c085403001ce027403bc0f681e301c4004c0ea01d603b407940f58208⟩, ⟨0xdeb03f41e20e106082e01640ad,47,0x6940010016000c0024006002400a602c803280bd03a602bc0ed807b00fa085c00981d403bc07580f001da03c807940fc01eb0196000c007021500c0073809d01ee031604c40c2013f042008200d501d101de07b40d801ec⟩, ⟨0x67983e01b609404001f00f107603401820b805a02c815009f04380d006002d,14,0x9a0113009e01c8023004703cc002402981d2001c07740ed807d⟩, ⟨0x7c036c1b409404001fa0f807a03c41a00cc06082e01640ad054027c12808703881b806802d,14,0x10900e000ee074c10c81dd03b601f003e816400c207b80e880ef⟩, ⟨0xd20e8fc1fa0f806601c40dc02d,5,0x21201c007740ed81d7⟩, ⟨0x6f5f3d00a8051027011208702e00d405a028,3,0x9801e8021⟩, ⟨0xd0983f41e20e106082e01640ad,57,0x4703cc087003f82090238075010881d6043607740ed81d703aa07940dc00cb021e002810d019f043004540988184027e06a80c58210041607ac0fc00e402d207d40b2016a036206d00e381b70126025c0e80145036007b00c60182001c085403001ce0274082007781ed⟩, ⟨0x3f41e20e106082e01640ad,43,0x9801f802403a6087410d019f043006c00d881b401c805a40fa816402d406080e381b70126025c0e80145031807e00f58060039c04e807781ed0416032c0c58131030808200d50115042a04fc10801ec⟩, ⟨0x1fa0f107083041700ad,46,0x8b0193021c0524034815700ec01f80b6016d043c045410a8131027e062c0c2021000c0073809d020802d207d40d881c7037006d00db8093012e07440e800ef03da06c00d781aa03d806080c601e502d405140b20161⟩, ⟨0xdeb6e4f66e0fe07301c40de064,3,0x36c06a00fc⟩, ⟨0x33cc0b405402700d003801a80c805a006,9,0x1a2003e06780200007009000fc02a800a⟩, ⟨0x16c0a8051026010c05c01a80b4050014,11,0xf000e801e033802000f181d400a201400138022⟩, ⟨0xcc05a02180e205c028011006802d,7,0x69800b0065002e078c03a0075⟩, ⟨0x6f5c13008602f01700a003e01c00d406002d,10,0x2800d00380064010003c004c06700138022⟩, ⟨0x12e05380e206e027812808c00e,3,0x6805b80b6⟩, ⟨0x3041700a304c82180fc07202b010006c028,27,0x6d80d98096026a05c409b814f0182077407e807f03aa076c07881d300a80144029014c029c05400a98152028c05440ad814d⟩, ⟨0x36ce0c1056828c10007e03c81d00e406803080e4052026,31,0x24009f012b02c600f8057804100b4018c045017700940124033004601fa06a00cf80f101e0078c0a80151010a07780a9805e00b0056c0a68089⟩, ⟨0x7b030414608604001f80f207403901a00c205601c80d804c018,34,0x4a007a036c01e40d801b3036404d809b808203ae076c0ae80c203ba01d40aa022700b208980ae01cd0044009407c814b029805380a30151010a056c0a68089⟩, ⟨0x10c07903b819c0c2039,41,0x78036a057004a81cd01fa01cc09d00f103a608980288052005c00c0018822801a4056c0428146018805340a9015102a0032006380f901b0037007a00dd01b4020c02700c30112021c0430088⟩, ⟨0xb802000e206e03601a00c2030,2,0x3880b9⟩, ⟨0x690410007703401840b0049,8,0x1aa027405180a4013605480d201da⟩, ⟨0x1af50f884001fe0c105c02b410e040,13,0x13e0246025404901170372071c0e481c60332077c0860111⟩, ⟨0xd2089203e010007883b81d80e506802000fa07603701a00b0050,21,0xc501c603d805c018f01d405a40d401a903b407740ed81d80236031c0a9016b03be07780ee01d9⟩, ⟨0x1a4112402000fa06e03401840b0049,48,0x194010c062804501ec03440cb818d045a07200df81c003020440059817f016a0300058009c014a002c06b80d50456029c04c00a3014c029004d81a4034e06a40ed000e0236031c0a9019a03ba076c0ec00fa03be07780ee01d9⟩, ⟨0x2480b802000fa07103701a00c202d,3,0x1a005c00b9⟩, ⟨0x37af9e805102600c2009,2,0x98011⟩, ⟨0x2210e403c81ca0d806002881100860380130090040,9,0x1200290023c046008d03aa074c0820190⟩, ⟨0x1a9b11087201e40e506c03241440a103c01c00a804c,11,0x3940740148023e02a80f081dd03b6051c0910190⟩, ⟨0x8b44420ff07603941c00a205082180e006102c813005a019,36,0x1d2039c09e0181031006140ca00ac01f005f003601df017c077805801dc035000e004f80a00464040c0df010503aa074c0820147025203240808033006403d401b818e⟩, ⟨0x1f007f83b01cc0c8051028410c078038018409002d,12,0x328039807c006703be07780ee01a8013e02800a38144⟩, ⟨0x8843e00ff07903c41d80ea0648288142070,4,0x1cc05200a38144⟩, ⟨0x45822107f83b01ca0d8051028410c07803801840ac054026012005a019,34,0xbc0139031202ac01d0188015e05cc06081de01d0061405e01df01ca03ac11a8102037806ec1190234039607200f081dd03b604140910129020203d40c70190⟩, ⟨0x4420fc07603941440a104302000e006102600f005a019,22,0x21002d0346023002b00a0028a03481190233037c08d80c90044020a032401a8033006403d401b80c7⟩]
def os : List (Nat × Nat) := [(507,0xfd07c03c41c20d806082e015a099), (508,0x11088743e00f107783b01ce0e1058027c132087), (509,0x1a3f07e83301900710340160098046), (510,0xfd06603201700b605702a010e07103701a00b004c02300f8058024), (511,0x4b80fd07c03301900b805b02b815008703881b80b004c02300f8058024), (512,0x19e612e03e01900b8054021c0e2069), (513,0x12e03e01900b8054021c0e2069), (514,0xd0983f81f00d4066032016c0b403881a00c80580120064018006), (515,0xfd07c03c41c20dd06082e015a099), (516,0x11088743e01ee07e83d41e20ef070837c1ac0c805e02c015a09f04c825810e02c), (517,0x4b80fd07c03c41c20c105c02b4132096), (518,0xfd07c03c41c20c105c02b413e099), (519,0x7e83e01e20e106082e015a099), (520,0x3f41e20e106082e015a099), (521,0x22d114888436c0d006082e016e0b20500270118087), (522,0x7e83e41e20e106e83041700ad), (523,0x3f41f20f107083041700ad), (524,0x22110e87c01e20ef076039c1c20b004b0238110087), (525,0xfd07883841b80c105c02b411a087), (526,0xfd07883941c20dc06082e015a087), (527,0x7e83c41c20dc06082e015a087), (528,0x3f41e20e106e03041700ad), (529,0x3481a1307e83c41c20c105c02c815a08d), (530,0x1b0bd2083f41f00cc03881b80d002d), (531,0x7e83c41c20c105c02b411a086), (532,0x7e83c41c20c105c02cc15a086), (533,0x3f41e20e106082e015a086), (534,0x37ada1307e83c41c20c105c02c815a035), (535,0x1bd607e83c41c20c105c02c815a035), (536,0xdeb03f41e20e106082e01640ad), (537,0x67983e01b609404001f00f107603401820b805a02c815009f04380d006002d), (538,0x7c036c1b409404001fa0f807a03c41a00cc06082e01640ad054027c12808703881b806802d), (539,0xd20e8fc1fa0f806601c40dc02d), (540,0x6f5f3d00a8051027011208702e00d405a028), (541,0xd0983f41e20e106082e01640ad), (542,0x3f41e20e106082e01640ad), (543,0x1fa0f107083041700ad), (544,0xdeb6e4f66e0fe07301c40de064), (545,0x33cc0b405402700d003801a80c805a006), (546,0x16c0a8051026010c05c01a80b4050014), (547,0xcc05a02180e205c028011006802d), (548,0x6f5c13008602f01700a003e01c00d406002d), (549,0x12e05380e206e027812808c00e), (550,0x3041700a304c82180fc07202b010006c028), (551,0x36ce0c1056828c10007e03c81d00e406803080e4052026), (552,0x7b030414608604001f80f207403901a00c205601c80d804c018), (553,0x10c07903b819c0c2039), (554,0xb802000e206e03601a00c2030), (555,0x690410007703401840b0049), (556,0x1af50f884001fe0c105c02b410e040), (557,0xd2089203e010007883b81d80e506802000fa07603701a00b0050), (558,0x1a4112402000fa06e03401840b0049), (559,0x2480b802000fa07103701a00c202d), (560,0x37af9e805102600c2009), (561,0x2210e403c81ca0d806002881100860380130090040), (562,0x1a9b11087201e40e506c03241440a103c01c00a804c), (563,0x8b44420ff07603941c00a205082180e006102c813005a019), (564,0x1f007f83b01cc0c8051028410c078038018409002d), (565,0x8843e00ff07903c41d80ea0648288142070), (566,0x45822107f83b01ca0d8051028410c07803801840ac054026012005a019), (567,0x4420fc07603941440a104302000e006102600f005a019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 507 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1fe0fec7e43e51f18f7c7b63c41e18f0477a3bb1dd0ea472c3721ab0d4c6a034a1a48d1468833e19b8c1c6062f816d0a844e824d0ec872c36a1af0d685b02ac14d09f84801de0ed07203801ba0d505402280ac04001e80c405c02200f807803a01c0078014006001 else 0x456a2750dc86d435a1910c484c41f20d904e81940aa00cfd07de3dc1ed8f287673b31d64eb07523a69d20e7873838e9c14e046f73731b94d6069a333190cc1c6082f49758ba45cb2db16b8b5a5ac2c61628ad255b2a89510a8650f2871424a024f72671284860407) else (if page<3 then 0x663b2f5978cb9644b2118e4c52623b0a5848c23600aed5754ba95d42e9d74cb7c5b72d2d646b1d57fabf15eaae156eab0557eabc55caa7953aa8b542aa0d4f8a4c51ea70937c9b84db26a13329984c225d92c495a4aba4b124892048f24592148c6462a2c115e8ae else 0x7fcbfd5fd8feb7f53f99fa8fce7e6bf1df62fa67d1be71f24f8e7c6bde9ef2f697b33d29e8af3d79dbc8ddaaec875cbad1d2ce8e745ba29ce8e7373639a1ca2e4071e38b1c56e2870fb7f1bd8d8c6c435a1ac6d5e68a3449a12cea674b39d9ccce266eb3599a8cd3)) else (if page<6 then (if page<5 then 0x96ecb465912b995c49c24c325392648ba45b22990748164091ef8ee474237f1a88c9462e3111828bd45da2e716e8acc52a28113d89a44c622b10087c439a1a30cb85d42ca159097848c22e10307f83bc16a0b305682a414208503c81cc0d603501980b4056026ffa else 0xa97d4429cd4dca6cd3329874c2a5f525290547da3e51ce8bb454a29512a869431a17d0b6851425a10d07e82b410a05502280d405a01d00a7f93f79da4eae7433869bfcdae6c73529a8cd4269d34c9a2cd0667133599a4cca66132898b4c4a62330897bcbd65db2e3) else (if page<7 then 0xba5dce6e71737b9adcaae51727b935c96e49723b895c46e2170bb82dc06df36e2b705b46d936b5b4e59aacd365db25589ac3160bb055816c095f7af25782bb55d6ae7d70ab7d5b2ad2566eb33595ac9d646b09583abad5aaad3566ab05572ab755aaa7d51aa7f53d else 0x62f71798bbc5c62df1618a1c4c625711d88cc45e22b107880c31e17f0bd85bc2be1430937cbbe55f1af8b7c4be1df02f7f7bebdedef2f777babdcdee2f6f7b6bdaded2f597abbd35e92f4779cbcdde46f1778abc4de1ef07773bb4dd52e9d74c))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6092 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 37, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 6092 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 485) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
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
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg485 : ∀ k : Fin 7, 6209 ≤ seedRef (485+k.val) ∧ seedRef (485+k.val) < 6271 ∧ seedMask (485+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (485+k.val)-6209) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 485 ≤ i) (hi : i < 492) : 6209 ≤ seedRef (i) ∧ seedRef (i) < 6271 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6209) := by
  have h := origin3Pg485 ⟨i-485,by omega⟩
  rw [show 485+(i-485)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6209 ≤ i) (hi : i < 6271) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6209) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6209+(i-6209)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6209) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg492 : ∀ k : Fin 15, 6271 ≤ seedRef (492+k.val) ∧ seedRef (492+k.val) < 6334 ∧ seedMask (492+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (492+k.val)-6271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 492 ≤ i) (hi : i < 507) : 6271 ≤ seedRef (i) ∧ seedRef (i) < 6334 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6271) := by
  have h := origin4Pg492 ⟨i-492,by omega⟩
  rw [show 492+(i-492)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6271 ≤ i) (hi : i < 6334) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6271) := by
  simpa only [show 6271+(i-6271)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6271) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6334, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs485 : i < 485
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs492 : i < 492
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
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State5]
  by_cases h : i<6334
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6334 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6334) hj
    change Sat f (wantedMask (i-6334))
    rw [q]
    exact outGood f good _ hj
