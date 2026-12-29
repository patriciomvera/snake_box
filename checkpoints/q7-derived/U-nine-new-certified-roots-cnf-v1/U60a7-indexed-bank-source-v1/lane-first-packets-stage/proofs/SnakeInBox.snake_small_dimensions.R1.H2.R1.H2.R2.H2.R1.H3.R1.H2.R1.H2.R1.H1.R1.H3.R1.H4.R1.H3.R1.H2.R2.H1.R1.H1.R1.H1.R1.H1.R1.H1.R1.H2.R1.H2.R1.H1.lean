import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x49802800c004, 0x10e004, 0x1680a404a005, 0x1a80b404a005, 0x3280d404a005, 0x26812408a005, 0x2a812408a005, 0x32813408a005, 0x32815408a005, 0x9302980cc036014009c044006, 0xad810c006, 0x9402a00d003801800a4048008, 0xa403200d00500248118088008, 0xa403200d00580280124088008, 0xae811400a, 0x9602b00d803c01800b404800c, 0x9702b80dc03e01800bc04c00e, 0x9702b80dc03e01800bc05400e, 0x9902c80e403a01b00cc044012, 0xb08124012, 0x9a02d00e803c01a80c8048014, 0x9a02d00e803c01c00d4048014, 0x1c80d4032015, 0x4c80e4032017, 0xcc02e014009904b0250110018, 0xcc03601700a004c8258110018, 0x1c80d4052019, 0x3c80e4052019, 0x1c80dc06a019, 0x2080e406a019, 0x3c80e406a019, 0x3c8104072019, 0x3c8164092019, 0x2c815c0aa019, 0xb3013801c, 0x1e80d405a01d, 0x30817409a01d, 0x3e81840ba01d, 0xb3813c01e, 0x3f80fc05e01f, 0x3f817c0ae01f, 0xb48144022, 0x5681b405a025, 0x3380bc052027, 0x3380dc052027, 0xb60150028, 0x4b2028, 0x5680f405a02b, 0x5681b405a02b, 0x4ba02c, 0x3e80f406a02d, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x5882b414a02d, 0x5e82c415a02d, 0x7682c415a02d, 0x7682f415a02d, 0xd702f81600af055029811c02e, 0x3f81bc0ce02f, 0x3f81c40de02f, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xb803c010007103701b00d0030, 0x1c80dc06a033, 0xdb03d817c0b805b82c812c036, 0xbc03e010007903b01a00b0038, 0xba817403a, 0xe004001820bc05c02c0140040, 0xbc8184042, 0x328134092045, 0xe403a01b00d00648310110048, 0xae03700f806002e81680a804c, 0xe603b01b80d0066831011804c, 0xe603b01b80d0066832818804c, 0x4fa04c, 0xe703781a00cf065031811c04e, 0xbf819c04e, 0x4fe04e, 0x7881c40da051, 0xc101a8054, 0xc281b405a, 0xee03f01ba0da06a033013805c, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x4081fc0e2061, 0xc501c8064, 0xc581cc066, 0x3f81c40de067, 0xc681d406a, 0xf804001e20ec0740340160070, 0x542070, 0x4081f40f2071, 0x4081fc0f2071, 0x7883b4162071, 0xa801e2071, 0xc881e4072, 0xfb03f81ee0f2073035816c076, 0xfc04001f20f40740360170078, 0x5b826412e087, 0x7382dc14e087, 0x67832418e087, 0x6c8354132095, 0x492098, 0x7c8304172099, 0x7e83841ba09d, 0x7f82fc16e09f, 0x7f83841be09f, 0x4b20a8, 0x7483941920a9, 0x4ba0ac, 0x7e830417a0ad, 0x4be0ae, 0x6082fc16e0af, 0x4ca0b4, 0x7f83e41ee0b7, 0x8083f41c20c1, 0x7283541920c5, 0x7c83841b20c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x4fa0cc, 0x7e83841ba0cd, 0x7f83841be0cf, 0x7083741b20d5, 0x7c83841b20d5, 0x7e83841ba0d5, 0x8083f41f20e1, 0x8083fc1f20e1, 0x7e83c41da0e5, 0x7e83e41ea0e5, 0x5420f0, 0x8083f41f20f1, 0x410127, 0x37ae12d, 0x37ae12f, 0x40c133, 0x414133, 0x414135, 0x37ae135, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x41815d, 0x37ae171, 0x37ae179, 0x4441a5, 0x44c1af, 0x4441b7, 0x4481c1, 0x4501c1, 0x4441c9, 0x43c1cd, 0x4481cd, 0x4401cf, 0x4381dd, 0x4381e1, 0x4481e1, 0x4541e1, 0x4441f9, 0x412207, 0x41a20b, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x9704b0248, 0x15009f84f826412f09744b0248, 0xa844b8248, 0x6d43672317, 0x34a9a3f, 0x35b9ac7, 0x3615af5, 0x3671b23, 0x36cdb51, 0x3729b7f, 0x37adbc1, 0xe005, 0x86005, 0x86007, 0x8600b, 0x86013, 0x9c02e007, 0x11c02e007, 0x64012005, 0xa4012005, 0x124012005, 0x1e00b, 0x5600b, 0x7401a005, 0xb401a005, 0xbc03e00f, 0x11e00f, 0xa2009, 0x162031, 0x1a2051, 0x3a013, 0x7601d, 0xb601d, 0x3e013, 0x7601f, 0xb601f, 0xb600b, 0xb603b, 0x8403e019, 0xc405a029, 0x1c406202d, 0x1c40a204f, 0x14409a049, 0x1c40a204d, 0x1c40a2049, 0x1c40c2051, 0xba05b, 0xb604b, 0xce065, 0xd6065, 0xe6065, 0xd6067, 0xe6067, 0xce043, 0xe606b, 0xd6043, 0xe6043, 0x1ca065, 0x1a40ca045, 0x1b40ca045, 0x1d40ca045, 0x1a40ce027, 0x19c08e027, 0xfe07d, 0xfa073, 0xfa06b, 0xfa05b, 0xfa03b, 0xfe073, 0xfe06b, 0xfe05b, 0xfe03b, 0xe605b, 0xe603b, 0xd605b, 0xd603b, 0x1fa07d, 0x1f40ea05d, 0x2040fe05f, 0x1860a3, 0x324112087, 0x33415a08d, 0x33c11e087, 0x16208f, 0x16208d, 0x1620a1, 0x1a20b1, 0x13e09d, 0x13a093, 0x13a08b, 0x17609d, 0x1b609d, 0x13e08b, 0x17609f, 0x1b609f, 0x1b60bb, 0x3841820a1, 0x2c415a0a9, 0x3041620ad, 0x3c41620ad, 0x3041620a9, 0x3c41620a9, 0x3c41820b1, 0x34419a0c9, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x1ca0c3, 0x1ca0a3, 0x1d60e7, 0x1e60e7, 0x1ce0a3, 0x1e60eb, 0x1d60a3, 0x1e60a3, 0x3b41d20e5, 0x3d41d20e5, 0x3a41ca0c5, 0x1fe0fd, 0x1fa0f3, 0x1fa0eb, 0x1fa0db, 0x1fa0bb, 0x1fe0f3, 0x1fe0eb, 0x1fe0db, 0x1fe0bb, 0x1e60db, 0x1e60bb, 0x1d60db, 0x1d60bb, 0x6501a80b404e0254124014, 0x6901680ac0540294144024, 0x12a015, 0x13e01f, 0x14e027, 0x166033, 0x172039, 0x17a03d, 0x18a045, 0x192049, 0x1ba05d, 0x1be05f, 0x1d2069, 0x1da06d, 0x1ee077, 0x36fe323, 0x6f041fc07e, 0x198e1618aec56e004, 0x69c34862eb, 0x35edacb, 0x6bdb592305, 0x6c935ee30b, 0xd656a7419804c, 0xd7a6b741ac056, 0xdbf6d9c1e0070, 0x6e541f0078, 0x6b2b4e22f3, 0x6dfb6a231b, 0x6dfb64a315, 0x36e9ab4067014809c04a005, 0x36edab6067014809c04a005, 0x36e9ab60e5064831c18a087, 0x36edab40e5064831c18a087, 0x337198d, 0x66eb31a2cf, 0x337598f, 0x66f331e2cf, 0x66eb31a2cd, 0x66f331e2cd, 0x679b3722d9, 0x33cd9bb, 0x67a33762d9, 0x679b3722d3, 0xcf466e45b22d3, 0x67a33762d3, 0xd0b66ec5b22d3, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0xd0a679c15802c, 0x342d9e705702b005c02c, 0x347da13, 0x3481a15, 0x3485a17, 0x69bb4822eb, 0x3535a6f, 0x6a6b4da2f3, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x3591a9d, 0x6b2b53a2ff, 0x35e9ac9, 0xd7b6b241ac056, 0x6bd358e305, 0x6c2b5ba30b, 0x3645af7, 0x6c8b5ea30b, 0x366db0b, 0x6ce3616315, 0x36a1b25, 0x6dfb64a317, 0x6d43646315, 0xdbf6c8c62e315, 0x6d9366e31b, 0x36c9b39, 0x6d9b67231b, 0x6d9366e317, 0x3721b65, 0x6e4b6ca323, 0x3725b67, 0x6e536ce323, 0x1b94db28c8c1e0070, 0xdeb6e4c1fc07e, 0x3781b95, 0xde06e4c1f0078, 0x4440c20510248114086, 0x8981a00b00500238118088, 0x8901b40ba04f027012408a, 0x10d037817c0a004f825811c01e, 0x112037817c0a004f825811c01e, 0x114037817c0a004f825811c01e, 0x11103d01d80e80728310148064, 0x11303d01d80e80728310148064, 0x10e04001fa0f4076037017807c, 0x11404001fa0f4076037017807c, 0x11604001fa0f4076037017807c, 0x1acad378bcc190048, 0x6f5c08802400a0030010005, 0x6f5c0a00300100038018008, 0xdeb82700b803c010007402800c, 0xdeb82780bc03e010007c02c00e, 0xdeb83980ec06e034019c08c026, 0xd916c2c1c0060, 0x1b24d7a8c2c1c0060, 0x6e541f807c, 0xde06e4c1f807c, 0x1b9307e03e00f8078, 0x37adb9107f03f00fc07c, 0xd20684c16c036, 0xd366954180040, 0x1a6ed1f8bac180040, 0x6f0772a0f3, 0x6f0772a073, 0xa801e20b1, 0xa804b8258, 0x6bdc1fe065, 0x198c049022810c05b, 0x33702cf, 0x33702cd, 0x66e859e2cd, 0x67985b22d3, 0x12c04a00d00300148098048008, 0x66e013c09c, 0xcc60aec124086, 0x33180a3, 0x9601620af, 0x663018600a, 0x36a20ff, 0xc58628073, 0xdca6c8c1fe0e4, 0x116043, 0x1b66d858c6c0cc064, 0xdeb6b7417607d, 0xcdd663403c01c, 0x27c0a601b00ca05c0280134018005, 0x6ce417607d, 0x1b94d918c6c0e4064, 0x1b94d9c83c81d4067, 0x1b5107f03f01d407c, 0x6e5367231618a03c81d40e4, 0x6d441fc0fd, 0x97025806c01e00b404800c, 0x66e0124004, 0x5a4087, 0x6cdc17605b, 0x372a05b, 0x6c8c0c805b, 0x4440e806c03401920c6061028812408a, 0x4c80e403a01b00cc044012, 0x1b66d858c6c1cc0e4, 0x372a322, 0x6e4c614073, 0x1910c586280e6, 0xd6e8c681e60da, 0xc586280eb, 0xd858c8c63430a, 0x337005b, 0xcf366e0044004, 0xcf366e010c022, 0x372a0db, 0x6f5b72605b, 0xcc7007400c004, 0x288084022009002800c004, 0xcdd663413c09c, 0x337400b, 0x3374023, 0x67a3374043, 0xb385980db, 0xcdd0078038013, 0x66e003c01c, 0x6e576720bb, 0x37adb67, 0x6b1819804c, 0xbf829c0ce033816c0a000e, 0xcdd0078038004, 0xe907283240c205b, 0x3b01c20de06a83341920c405002300c004c, 0x21a07283781b00d706a031812c056, 0x5300e206c02d813408800c, 0x15009f84f812805401e40d006701800a4048008, 0x66e812605b, 0xff074839419205b, 0xe9072832411605b, 0xdb26c274de31b, 0x35382eb16c8b4c18405b, 0x7f03e01e00ec07283101620a804501a00c005b, 0xd4e69bc5d62d315d83080b6004, 0x1acad4e853019807102e012805a00c, 0xcdd038414205b, 0x33742fe0b803f41e80f007603701a00cd06202f01600a00470230110071034019c0b602d, 0x5a60e9072832416a05b, 0xde003940b6023, 0xfe07c03941760b405401a00b602d, 0x1b64074839419205b, 0x1d20e5064816c084029, 0x1a70d20e6e85fc2eb0b803f41e00ec06e034019a0c405e82c015a0a0044021c0f2071034019c0b602d]
def ts : List Step := [⟨0xe907283240b6042,88,0x1a4076c02700fb018607ac0f8807c03d403e80880194036203e40f480af034403040b5816103c407700d9816a02d205740ac81e602ae00b40f80162027c05180230114023a01c006480cc01ae03600e5005b01e604480bf013f02de070007101e703c8077408f011c008807b80f6002903da045401881a0010a01b80378138019c05fc03c81bf032e03ac0c1013c03c603bc03d008f012002480e7017c03de01880788113⟩, ⟨0x74839419205b,46,0xf4016302d205840b5815d015e05600d881dc01bc02d40f9004403dc07b001481ed001c079009e01e302fc016c03101bf01e603c407780ce019a033006480e20224044c08a0115027001e801881a0010a01e4037006f⟩, ⟨0x6a734de2eb169830803c01c,22,0x800026004405400a9013d002600280070000000205680d800b8016e02d805a8162008c04f80b38166⟩, ⟨0x36cfaf51918c6c62e05a,8,0x2e002c002900ac039a051c0bf013b⟩, ⟨0x1af518d83940cc05a,16,0x16002b00b80147038a02c803101c403ea05f40d8805901c4044408980af⟩, ⟨0x2e012807802a00fe07903881a00ce029,17,0x1e1009e013006900c4006600a801f804000b4017c03800d100620680042806e⟩, ⟨0xda883f81d407c,2,0xdd01b8⟩, ⟨0x6bd46340e5,16,0x3f006b405600b002e00724031005901d4037c06e005b0222044808980af⟩, ⟨0xcdd022c03c01c,5,0x1a5004c00880828102⟩, ⟨0xcdd036c03c01c,5,0x1a5004c00880838104⟩, ⟨0xdb383f81e407d,6,0xbf018100c404f007480e8⟩, ⟨0xd3783940e605a,11,0x5a40b5816703ec011802d80e101be03740890114⟩, ⟨0xdeb83980ec06e034019c02e007,3,0x64c05c80ba⟩, ⟨0x1b66d378c2c1ca067,12,0x2d605c00b480b002ce05e4023005b01bc03700890114⟩, ⟨0x69bc6340e5,9,0x16702d201180b580e003f2016c0890114⟩, ⟨0xdb369bc6160e5,8,0x36207fc071020002dc02b80b40164⟩, ⟨0x6b2b53a0ec06f03701940c9062021c0e2051,13,0x9c014a013404d00fb00ce012c027014201a40350063016a⟩, ⟨0x6e4c2e00fe07e03c0100071034019c0a002d,7,0x65c09e003600b400f801f80d1⟩, ⟨0x3781b9307e03e0102071,3,0x1780c10197⟩, ⟨0x37260fe07e03e0102071,5,0x19800be03a009e0204⟩, ⟨0xb803c00fa07903881a00a002d,4,0x7c017801b00d1⟩, ⟨0x11603f41e80ec07083701820ad,4,0x31a01d803880f5⟩, ⟨0x1a40cf384a02000c105e02c01540a805002380d006702000b4052005,20,0x12a029c01d809800e601140ae019a026400ac01601300016069c05e000200dc05840ad80d0⟩, ⟨0x9402a00f206801680a4032005,5,0x1b001602f000100d0⟩, ⟨0x1b94d378c2c1ca05a,5,0x17e00c408040fe8113⟩, ⟨0x19ba051010800c004,7,0x75806501cf03a0053c0e901d3⟩, ⟨0x6798144004,5,0x156039600a40e98154⟩, ⟨0xd7be9bc1ca0da,12,0x28e04ec0b98062028207f402901c002de03880898200⟩, ⟨0x24c086004,3,0x5b80b6⟩, ⟨0x6bd74de30b07283200d0050024811004e008,10,0x73800c03ec02380e001d902e008040710200⟩, ⟨0xd84e9bc1ca0da06603200e2068016809c018005,25,0x1ce02f8023c03101e001e201481078005017a00cc069816b031c05080b4813f03ca059c10682000226011805a8114⟩, ⟨0x1bd6db2eb741e40bb,10,0x31017c01da065c0cc81b20166048c093817b⟩, ⟨0xd7a8ba81fe0e5,13,0x1b602e0065802900f201d803380220127024c047c07101f9⟩, ⟨0x1b6507f03f01e403b,7,0x5f00cb8062027803c807800ec⟩, ⟨0x6bd41ca0bb,13,0x1d8036c02c006e817003ec01480df010802e202bc07101f9⟩, ⟨0x6bd45d40e5,19,0x5c00db00520302048809e021301e403c00670044042808480bb81f9022603880b880af⟩, ⟨0x372a03b,6,0x8f813c032c060407600f0⟩, ⟨0xd918c6c1c803b,13,0x120032e018809e017e035e05f40bc80b001d803c00790216⟩, ⟨0xd7a8c6c1c803b,11,0x84c0940126024401480b8021702ee05c405780ce⟩, ⟨0x6bd41c803b,13,0xb002e005e0029021302540494090811900b6086007a00ce⟩, ⟨0x35ea2ea,19,0x6e4056017503f007600da80b002e001480df012b0252049c0840044043208540b880af⟩, ⟨0x6d441fc0ea,8,0x164051c0c0805b027803a807401f8⟩, ⟨0x364a0fe,13,0x1c602e805200bf00b2032c07f008c8116043606e80588173⟩, ⟨0xdb28c281fc0eb,11,0x5f00cb8062027803c407780eb00a404a80908119⟩, ⟨0x372a30a,3,0x1480e681bf⟩, ⟨0xd9cec2c64630a,4,0x2f205f80e4821e⟩, ⟨0x6c2f5ee0fe,14,0x8b81c600c4087c0d700ac02ea086c10e8141043805e0058016f⟩, ⟨0x35ee0ff,8,0xa405040e00173034206b4093016f⟩, ⟨0x6e5364631618a0ba81d405b,7,0x6e409480e20088070006700b0⟩, ⟨0x6bdf4822f3,24,0x4260110094012202100148111016302ce02b00ba8169043605ac10f021d015e0504110021c044205e0058016f⟩, ⟨0x1b94d9c8c586280f2,5,0x11100b206e40db81c8⟩, ⟨0xda06102e814409e04e0248114086,3,0x2980c28183⟩, ⟨0x4b815c06e01f00c005e00b,3,0x4405f80be⟩, ⟨0x4b010007e83e41e80ec07403841b80d806803040f0060,13,0x69015201a80380064040e028405400a60140027c02a0109⟩, ⟨0x8003e41e80e806c03041780b805802800f0040,5,0xa6012e02840228064⟩, ⟨0x8003f41d00e507083601aa0d00648280110060,8,0x14c027c04c80540090020003b8135⟩, ⟨0x36ec1ca0c9063831410e067014809c04a005,2,0xa6014a⟩, ⟨0x1ca0c9063831410e067014809c04a005,3,0x52c0a4822a⟩, ⟨0x685b3ce25807882c405c02c,3,0x57c08601ab⟩, ⟨0xdca83e01000760340124082019,7,0x10c00f8020028a024c0598181⟩, ⟨0xa401a00ca0580280134092008,3,0x340238135⟩, ⟨0x2580f804001e20e806802f4160070,6,0x1d00700062068002e005d⟩, ⟨0xdeb6e4c1fc0fc,4,0x1d0065c0c000b3⟩, ⟨0x1ac60a603300d806502e0140018005,3,0x6d00ed007b⟩, ⟨0x82816807403900f00740350120088028012,7,0x48020813100280054046008b⟩, ⟨0x2000fc07083781b40d005f02c015a0a004f827012c08e04401800b801e,12,0xfc014c07d005500ac061004f009d014e02900c40186⟩, ⟨0xcc03541700a004c8258110018,3,0x1a000c8018⟩, ⟨0x6d9361606a,7,0x72002d817a02ee05c80b88178⟩, ⟨0x2480f804001e20e806802c00fa06d,6,0x55803100c200d802e0139⟩, ⟨0x3ec0fe07b83941ac0b6,4,0xc604e80888113⟩, ⟨0x3280d405a027012a092,2,0x96012e⟩, ⟨0xa801820b1,5,0x1a000dc01c0086810b⟩, ⟨0x13405a01d007803801a80b4028005,2,0xa8003⟩, ⟨0x35e9ac706b03500b2019,5,0x2100a2050c0b680ae⟩, ⟨0x1820b1,3,0x21411c810f⟩, ⟨0x9601620a9,5,0x1a000e00214085010e⟩, ⟨0x33cc2d9,6,0xe601bd02a606980e98154⟩, ⟨0xd7a8c8c6360a3,15,0x16006c817500b205c00fa821e037e051c0bf013b0386045408c00af⟩, ⟨0x6bd46360a3,16,0x2ea05c002c0147038a036c0590062038808fc0be81c3022a046008d80af⟩, ⟨0x6bd41b40a3,17,0x17602e004ec029006200b2016007980df01b8036802d8240022a046008d011b⟩, ⟨0x66eb31a0bb,3,0x7440830103⟩, ⟨0x347f9ba060028c084040,16,0x366032c0640044048406700b3816902d609040ea8151029c01180d500f8⟩, ⟨0x337003b,3,0x75c06580c8⟩, ⟨0x33700bb,3,0x6a00830103⟩, ⟨0x6d446460f2,6,0xcb01fc02fc06e80d680b1⟩, ⟨0xda86c8c6340e4,7,0x16c06d01c800b002b00ba80b0⟩, ⟨0x1b23d6e8c681c80da,12,0x1da04f0031019703f805f412301ba035a02c412381c7⟩, ⟨0x1b231910c6c1e40e4,7,0x5d402c014701b602c803101c4⟩, ⟨0x1b7edb3ec934de30b17989601fe0f0058819404802000a0038010005,33,0x1de00fa01440a10195009c0638004013401a8035806900d5031e064001c80c100e000c40d00144010a031407e80fe02d607640a0016902d404fc0a08167⟩, ⟨0x6dfb6cfb24d37e8533ce30b17989601e40b103e819406a02000a0038010005,12,0x1e00c801a80c102bc043012501fc018a02200ec8004⟩, ⟨0x6f5f649a1407882c413c06501f00e406a019,73,0x1de026e01440a10195031c0648004013401a8035806a8017031e06400348060018202a402e815e00e0067c08600c501fa03f800b016b019e0308013015c035602ec09f8140028201480e501d50348068c0b48167033801101228244008c06b00a681d2000806f008081a802ae00a412181d402c0056c11f001d0478074c0aa815d005a08f4017001a⟩, ⟨0x1a4007903901680b104f00e406a019,101,0x1c20114005005100e5010e063c0178009018200440080070006200f40d00144010a0930013813c023e0658125806600b2001006c8058033c06040ba817303ea05f8123013b0492031400b019a0038032806780c2004c05700d580b4017606f00d4800e020404040d40089011a07640bc8248015c05a00b2819b015a02c00b8016b02d2059c0ce0044048a091002301ac029a074802901ca03aa06900d181570052090c0ea016002b608f800e823c03a605540ae8161005a08f4017001a⟩, ⟨0xd2003901680b104f00e406a019,45,0xd900b2016005601750436049008c8117049a02c00b8016b02d2059c0ce0044048a091002301ac029a074802901ca03aa06900d181570052090c0ea016002b608f800e823c03a605540ae8161005a08f4017001a⟩, ⟨0x36fdb6713209784b00f004f01fc0dc06801f00e406002b00f806401c005,22,0x34801701540648026004f01ee03500690040032000c00608070006206800a20085019e02ec04901d9⟩, ⟨0x1a4013203f81ca0b104f00e406a019,119,0x2900c581df02d80778099806b00ce01e00140137001e05080ca804e031c064809a005001a8035806900d500ca005c0c7819000d2000c06080a900ba05780380083010c067c086024f01cc00440080084004e00f00cb013c03f8031407e80fe002c01c80cd001c019e0308013015c035602ec0de01a9001c040808081a803020514105001e03ec08000b581690276022004481d9040201480b5013f041a07540d201a302ce01180d6014d03a405cc123006203fa06700220245048807280ab8029048607500b0015b047c007411e01d302aa05740b0802d047a00b800d0113⟩, ⟨0xd0a679c2580f105881f406a005,10,0xdd80360064000c060805d02bc01c00cf810c⟩, ⟨0x69001680b104f00e406a019,90,0x53009f03820154041006700fa01e003d0195009c063806b00d201aa06400608031034005100428251032c047c128017302d40220123013b027e07640a28062041a080410501fd022609380d480bb001c06f006100cf0204040401301a8018a03f807f8074003c05700d58052039407540d201a302d605a40b3819c008809141220046035805340ab8029048605800ad823e003a08f00e981d203a80554016823d005c00680ae8161⟩, ⟨0x1b95d7a8c2c1700b705902c413e09603f01e00c0036,18,0xc380a600da02580ca804202e601b003a8246027806740a281c4030203f007f012f⟩, ⟨0x1af5d6ee9bc2680da05c02dc1680b104f82580fa07802e816807803601a809003a014,21,0x1c6022e02b00ba81fc02fc051c0bc8248035e082805902530262005007b002501d002c00b80052⟩, ⟨0x3729b23d6ee9bc1b405a,13,0x117038c0924056017502fc051c0bc8248041402c802900b0⟩, ⟨0x17007802d00fe07c03901c40dc06502e816808a03c01d00d406002d0110050024005,13,0x910092028c02b82320080002000380e501c600d00018136⟩, ⟨0x1b24d6569bc61630417989741fa0f9072837016207c032018008a005,26,0x30051031c01fc03d00540314028005380a803180634040819501fc03fc0b5816902ce00dc01c003900e000c409a0084⟩, ⟨0xd926b2b4de3141858c105e625d0b803f41f20f005a02c40fe07c03901c40ba05a02280e806a02f0110074028005,27,0x29804d8189009404e00a1003f0048015c06b02570108016012b003d018a03f407f8167018e00dc011803900e000c409a0136⟩, ⟨0x1bd7d6ee9bc5e625d07803681700b705a02c413e09603c016807403601a80bc04402000e8050010005,39,0x51012c017900b603b80a0013f02780880090811f032c09500c8818f012402340b700b0020003000cf0145027605cc0ba8246038806740c0825502e005ac0b4816700a4000c0118031⟩, ⟨0xd6ee9bc5e625807803681700b705a02c413e09603c016807403601a80bc04402000e8050010005,11,0x68012c80850166060412a817002d605a40b38052⟩, ⟨0x1bd7d656a746280fd07c83a01b80b405882b01500a203880f005a02400a0030010005,19,0x4b40c48094014c026c02500840284016001980e40272003c09a018f018a03f407f8088⟩]
def os : List (Nat × Nat) := [(498,0xe907283240b6042), (499,0x74839419205b), (500,0x6a734de2eb169830803c01c), (501,0x36cfaf51918c6c62e05a), (502,0x1af518d83940cc05a), (503,0x2e012807802a00fe07903881a00ce029), (504,0xda883f81d407c), (505,0x6bd46340e5), (506,0xcdd022c03c01c), (507,0xcdd036c03c01c), (508,0xdb383f81e407d), (509,0xd3783940e605a), (510,0xdeb83980ec06e034019c02e007), (511,0x1b66d378c2c1ca067), (512,0x69bc6340e5), (513,0xdb369bc6160e5), (514,0x6b2b53a0ec06f03701940c9062021c0e2051), (515,0x6e4c2e00fe07e03c0100071034019c0a002d), (516,0x3781b9307e03e0102071), (517,0x37260fe07e03e0102071), (518,0xb803c00fa07903881a00a002d), (519,0x11603f41e80ec07083701820ad), (520,0x1a40cf384a02000c105e02c01540a805002380d006702000b4052005), (521,0x9402a00f206801680a4032005), (522,0x1b94d378c2c1ca05a), (523,0x19ba051010800c004), (524,0x6798144004), (525,0xd7be9bc1ca0da), (526,0x24c086004), (527,0x6bd74de30b07283200d0050024811004e008), (528,0xd84e9bc1ca0da06603200e2068016809c018005), (529,0x1bd6db2eb741e40bb), (530,0xd7a8ba81fe0e5), (531,0x1b6507f03f01e403b), (532,0x6bd41ca0bb), (533,0x6bd45d40e5), (534,0x372a03b), (535,0xd918c6c1c803b), (536,0xd7a8c6c1c803b), (537,0x6bd41c803b), (538,0x35ea2ea), (539,0x6d441fc0ea), (540,0x364a0fe), (541,0xdb28c281fc0eb), (542,0x372a30a), (543,0xd9cec2c64630a), (544,0x6c2f5ee0fe), (545,0x35ee0ff), (546,0x6e5364631618a0ba81d405b), (547,0x6bdf4822f3), (548,0x1b94d9c8c586280f2), (549,0xda06102e814409e04e0248114086), (550,0x4b815c06e01f00c005e00b), (551,0x4b010007e83e41e80ec07403841b80d806803040f0060), (552,0x8003e41e80e806c03041780b805802800f0040), (553,0x8003f41d00e507083601aa0d00648280110060), (554,0x36ec1ca0c9063831410e067014809c04a005), (555,0x1ca0c9063831410e067014809c04a005), (556,0x685b3ce25807882c405c02c), (557,0xdca83e01000760340124082019), (558,0xa401a00ca0580280134092008), (559,0x2580f804001e20e806802f4160070), (560,0xdeb6e4c1fc0fc), (561,0x1ac60a603300d806502e0140018005), (562,0x82816807403900f00740350120088028012), (563,0x2000fc07083781b40d005f02c015a0a004f827012c08e04401800b801e), (564,0xcc03541700a004c8258110018), (565,0x6d9361606a), (566,0x2480f804001e20e806802c00fa06d), (567,0x3ec0fe07b83941ac0b6), (568,0x3280d405a027012a092), (569,0xa801820b1), (570,0x13405a01d007803801a80b4028005), (571,0x35e9ac706b03500b2019), (572,0x1820b1), (573,0x9601620a9), (574,0x33cc2d9), (575,0xd7a8c8c6360a3), (576,0x6bd46360a3), (577,0x6bd41b40a3), (578,0x66eb31a0bb), (579,0x347f9ba060028c084040), (580,0x337003b), (581,0x33700bb), (582,0x6d446460f2), (583,0xda86c8c6340e4), (584,0x1b23d6e8c681c80da), (585,0x1b231910c6c1e40e4), (586,0x1b7edb3ec934de30b17989601fe0f0058819404802000a0038010005), (587,0x6dfb6cfb24d37e8533ce30b17989601e40b103e819406a02000a0038010005), (588,0x6f5f649a1407882c413c06501f00e406a019), (589,0x1a4007903901680b104f00e406a019), (590,0xd2003901680b104f00e406a019), (591,0x36fdb6713209784b00f004f01fc0dc06801f00e406002b00f806401c005), (592,0x1a4013203f81ca0b104f00e406a019), (593,0xd0a679c2580f105881f406a005), (594,0x69001680b104f00e406a019), (595,0x1b95d7a8c2c1700b705902c413e09603f01e00c0036), (596,0x1af5d6ee9bc2680da05c02dc1680b104f82580fa07802e816807803601a809003a014), (597,0x3729b23d6ee9bc1b405a), (598,0x17007802d00fe07c03901c40dc06502e816808a03c01d00d406002d0110050024005), (599,0x1b24d6569bc61630417989741fa0f9072837016207c032018008a005), (600,0xd926b2b4de3141858c105e625d0b803f41f20f005a02c40fe07c03901c40ba05a02280e806a02f0110074028005), (601,0x1bd7d6ee9bc5e625d07803681700b705a02c413e09603c016807403601a80bc04402000e8050010005), (602,0xd6ee9bc5e625807803681700b705a02c413e09603c016807403601a80bc04402000e8050010005), (603,0x1bd7d656a746280fd07c83a01b80b405882b01500a203880f005a02400a0030010005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 498 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1b00d7c6a23501a08cec6743391998cb465832b1948c946423101878ba05ce2c41608aa450825e12b094c49224511f08f43ee1f60f807b43d81eb0f5079c3c01dc0dc05fc2d616a0b0857820410106c032c1540a805281f80f007003781b00d606a03401940ae049 else 0x413a0950208084021ff4ff87fa3e61ef4f3e7873bc9de0ee276e3b11d68e4671a38a9bbcdc86ae31f98f8c685e72ef973cb9c5c12df96f8b7a5b72ce9624b0e5822a49508a8254029194709d24d625512a494648e246122890a469214905c7f63d31da8e906d8362) else (if page<3 then 0x6b6b5b1accd656b2357dabcd4b6a4b519a84d3e69db4cda56d2268c343d9eac0258d2c6162eb12588ac4161eb0e5852c255d8ab25582ab9544a8253ea9f14e2a6052fa92146aa164d6265d2b293a499a4991e48ee474239d1ca8de462a1b10d685b42d212d094829 else 0x73539a1cc6e5f72c3955c96e3e716b899c3ee1d70e386dc34e1970c385dc2ce1570a384dc24e117043809bf8dfa6fbb7c9bdeded6f637a9bd2de86f2b791bc6de26efb779bbaddb6ecb761b92dc76dbb685b40d9c6cdb665b30d976cab63db1cd886be35e5ae0d6f)) else (if page<6 then (if page<5 then 0x8044005fdefb77b5bd8debef5e7aebd71eaaf537a83d3de9af4b7a4bd1de82f3a77a3bcdde4ef17783bbdddceed7763baddd4ee97743b39d9aecc7653b21d8cec5761bb09d82ec075fbaf9d7aeb37533a95d48ea37513a85d32e7d73c39ddcece74739b9c9ce2e70 else 0x894449a24b122890c47e23d11d88d446222f11688ac44a22310c885c42620d10588243fe1fd0fa87c43de1eb0f387843a21c90e086fc37a1b90d986c435a1a90d3868433e19d0cd86543161870c2860c2fa17b052828c10a08303981bc0ce05102280f4072019009) else (if page<7 then 0x9694b4658d2c59614afe57b2bb95ccad65692b1956ca9a52528693fc9de4ed27393949c24df26d935c99e4cb264931c97e4bd24091fc8b245722190f486a42120f90748364112058f5475639d1c08d946ae3351998cb461e30d1758ba45ca2d11638a2c4be25b12a else 0x27cf3e69f2cf867c13df9eacf527a53d09e4cf0a7833b99dace9e72d3929c64e2e6f936d9ad4d2e68d3439a0cd0266932b9944c9a64131698acc4261d30b9854c2260b302980cbfe5f72fa97a4bae5b32d3))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 52, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 180) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
  by_cases hh64 : i<64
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg180 : ∀ k : Fin 64, 3390 ≤ seedRef (180+k.val) ∧ seedRef (180+k.val) < 3790 ∧ seedMask (180+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (180+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg244 : ∀ k : Fin 42, 3390 ≤ seedRef (244+k.val) ∧ seedRef (244+k.val) < 3790 ∧ seedMask (244+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (244+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 180 ≤ i) (hi : i < 286) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh244 : i<244
  · have h := origin1Pg180 ⟨i-180,by omega⟩
    rw [show 180+(i-180)=i by omega] at h
    exact h
  · have h := origin1Pg244 ⟨i-244,by omega⟩
    rw [show 244+(i-244)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg286 : ∀ k : Fin 47, 3790 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 4190 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (286+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 333) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg333 : ∀ k : Fin 64, 4190 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 4590 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (333+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg397 : ∀ k : Fin 7, 4190 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 4590 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (397+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 404) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  by_cases hh397 : i<397
  · have h := origin3Pg333 ⟨i-333,by omega⟩
    rw [show 333+(i-333)=i by omega] at h
    exact h
  · have h := origin3Pg397 ⟨i-397,by omega⟩
    rw [show 397+(i-397)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg404 : ∀ k : Fin 46, 4590 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 4839 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (404+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 450) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg450 : ∀ k : Fin 27, 4839 ≤ seedRef (450+k.val) ∧ seedRef (450+k.val) < 4976 ∧ seedMask (450+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (450+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 450 ≤ i) (hi : i < 477) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg450 ⟨i-450,by omega⟩
  rw [show 450+(i-450)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg477 : ∀ k : Fin 4, 4976 ≤ seedRef (477+k.val) ∧ seedRef (477+k.val) < 5013 ∧ seedMask (477+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (477+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 477 ≤ i) (hi : i < 481) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5013 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4976) := by
  have h := origin6Pg477 ⟨i-477,by omega⟩
  rw [show 477+(i-477)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5013) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg481 : ∀ k : Fin 4, 5013 ≤ seedRef (481+k.val) ∧ seedRef (481+k.val) < 5054 ∧ seedMask (481+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (481+k.val)-5013) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 481 ≤ i) (hi : i < 485) : 5013 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5013) := by
  have h := origin7Pg481 ⟨i-481,by omega⟩
  rw [show 481+(i-481)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5013 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-5013) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5013+(i-5013)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-5013) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg485 : ∀ k : Fin 13, 5054 ≤ seedRef (485+k.val) ∧ seedRef (485+k.val) < 5096 ∧ seedMask (485+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (485+k.val)-5054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 485 ≤ i) (hi : i < 498) : 5054 ≤ seedRef (i) ∧ seedRef (i) < 5096 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-5054) := by
  have h := origin8Pg485 ⟨i-485,by omega⟩
  rw [show 485+(i-485)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5054 ≤ i) (hi : i < 5096) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-5054) := by
  simpa only [show 5054+(i-5054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-5054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5096, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs404 : i < 404
  · by_cases hs286 : i < 286
    · by_cases hs180 : i < 180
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
    · by_cases hs333 : i < 333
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
  · by_cases hs477 : i < 477
    · by_cases hs450 : i < 450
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
    · by_cases hs481 : i < 481
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs485 : i < 485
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 106 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 42, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<106) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<106) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9]
  by_cases h : i<5096
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5096 < 106 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5096) hj
    change Sat f (wantedMask (i-5096))
    rw [q]
    exact outGood f good _ hj
