import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x198e009002800c004, 0xd8504d807603801b80a4032004, 0x10e004, 0xcc60248114004, 0xe005, 0x82408802400a0030010005, 0x6f5c08802400a0030010005, 0xd406402a814009202400c8050018005, 0xdebe6e80aa0440120064018005, 0x6f5c0aa0490120064018005, 0x8240aa04901a8090018005, 0xb401a005, 0x1a806402a005, 0x3481a130da03d01700b2056806402a005, 0x9402a005, 0x49012806001a00c00410148098032005, 0xd4d69002680b401d80a4032005, 0xdeb82600ce06102480e0032005, 0x1680a404a005, 0x1a80a404a005, 0x11404a005, 0x4a015003801680a404c005, 0x9401a007003501800a404c005, 0x2a009401c409203801a80a404c005, 0x9401a00ce03801b80b4052005, 0x25806c01d80b4052005, 0x342812c05600ec052005, 0x1ac6d4d05201e20d10338134052005, 0xd63053019807102e012405a005, 0x66302300980308154070005, 0x37ac0d40660114076005, 0x2a812408a005, 0x2a813408a005, 0x290068026812408c005, 0xd850330098005, 0x114835c19e0a604b022010e006, 0x25c06e01d80bc04c007, 0x3380a404e007, 0x1a9acdd82b8052007, 0x26c07601d80e006e007, 0x33812408e007, 0x23009802c00dc06a0220100064014008, 0x372598c07c836413007201c0080028008, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x9401c40ce03801b80a4048008, 0x128054019c07003501800a404c008, 0x9402a00d003801800a404c008, 0x5200d00500248118088008, 0x5200e206802c0124088008, 0x5200d006102c012408c008, 0xa401c40d006702c015c092008, 0x290110048014009, 0x6a68130009, 0x7600b, 0xd4d04b81520a704380f805400e, 0x6200f, 0x76013, 0x46013006102480e0032014, 0x9a01d007803801a80c8048014, 0x12a015, 0x4d807c03801b80c804c016, 0x2b80dc032017, 0x12e017, 0x1b00b805a82b414609d04c8220068018, 0xcc03601700a004c8258110018, 0x1b506e03601780b804e8264128018, 0x6a68130018, 0x184042019, 0x6e4c1f00a803380ec04c019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x28009902080ec052019, 0x4b014002080ec052019, 0x1400400104076019, 0x1c00a0030417c0b805a82b4076019, 0x5200d006702b8140092019, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0xa2021, 0x19e805102600c2021, 0x76023, 0x4b00e204d01e00b4054024, 0x4b815c06e01f00bc054026, 0x685025c0ae03700ec060026, 0x4d80ec03e01c00dc064026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0xcdd05200d00670268124052027, 0xd0a679c35c0eb043819c052027, 0x1a40cf386b81820aa047019c052027, 0x35340c105f819c052027, 0x14e027, 0x43819c076028, 0x54019c076028, 0x12400e4062029, 0x1c4062029, 0x960062029, 0x2080e406a029, 0x685025c08f043819c076029, 0x34819c092029, 0x36cc0a303501a4092029, 0x3881a40ce029, 0x960152029, 0x7602b, 0x2000e5068830416a0ad054829808002c, 0x2290d606a81a00cd05e02c015a0a9052028010e02c, 0x6b01d80bc056829011802c, 0x6a683580ec05e02a814802c, 0x4ba02c, 0xdeb03c019804f026812407602d, 0x5682ac11a02d, 0x7682b415602d, 0xa804c8258124013809802e, 0xa804c8258124033809802e, 0xa804c8258124033009c02e, 0xd0a679c35c0eb054823810e02e, 0xd0a679c35c0be055029810e02e, 0xd0a679c35c0be055029811c02e, 0x6b81dc0be057829811c02e, 0xd0a679c35c0ee05f029811c02e, 0x5f02e016e0af051827c12c02e, 0x8741fe0b805b82bc14602e, 0xd0a679c15c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0x96415e02f, 0x82031, 0x76033, 0xd4d03f41f20c105c028c080034, 0x7983401820b805a82b41480a00470230110034, 0xd20684c1fa0f907602e01640ad0550290112034, 0xda03d01780b805a8290128034, 0x1b407a02f01700b505682a4128034, 0x22805e02e016c0b5052027c130034, 0x4420f805e02e016a0b0056828c130034, 0xd0986d01700ad0518274132034, 0xda03f41f20b805a82b4146034, 0x6a683680f305e02e0148034, 0xd20684c168034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x3b819c0ae037, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x64021809003b, 0x3941c20d70548298130096047021c09003b, 0x6a701d20e5054826009003b, 0x2e40ce03b, 0xdeb03900ce03b, 0xd603b, 0xdb283c00e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0x6f5810c03b, 0xcc6827813803b, 0xcf4030414203b, 0xcdd84001fa0c105c02b414603b, 0x6a6b37412c05a82a414a03b, 0x1b9308083e418203b, 0x1bd608083e418203b, 0x7c836419203b, 0x8083e419203b, 0xdb283c01a203b, 0x6e4c1d603b, 0x6f581d603b, 0x6e4c1e603b, 0xcc683f81f803b, 0xdc983f81f803b, 0xdeb03f81f803b, 0x331e03b, 0x33cc03b, 0x361603b, 0x36ce03b, 0x6f5b72603b, 0xd484001ca0c105c02b410e040, 0x2000e806082d415a0a90530280110040, 0xe004001820b505682a4140040, 0x6a6838010005e02e0140040, 0x1fe0f906082dc146040, 0x6a68180040, 0x26412e09201c0040, 0x960182041, 0x994182041, 0x6681b409a045, 0x18a045, 0x1dc0ce047, 0x6a68190048, 0x1c40a2049, 0x1d00e506683241600ad050023810e04c, 0xe603b01a00cd065031011804c, 0x22107f03f01e40d0066832011804c, 0x77833c19604f, 0x77834419e04f, 0x2e807c03c01d40c8054, 0x6c281a8054, 0x1aa055, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x7303901c007e03e01c80d4060, 0xdb3038010c060, 0xf003f41f20e106c0334140060, 0x6cd81c0060, 0x6e481c0060, 0x37240f207503981c8064, 0xce065, 0x1bc0d2067, 0x1dc0d2067, 0x1dc0de067, 0x1ce067, 0x1d2069, 0x1b6407503981c806a, 0xdb26cdc1d406a, 0x1da06d, 0x1de06f, 0x3fc1e00e607201f00e4070, 0xf804001e20e506802b4152070, 0x12c07c02000f10740334160070, 0x23008003f81f80f207883a0160070, 0x13209604901f008003fc1e20ec0740338198070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x6e481e0070, 0x542070, 0xa801e2071, 0x1b9208c83e41b2072, 0xdc96d941e4072, 0x1ee077, 0x4041f00e106081f80f8078, 0x1b9307c01f80f8078, 0x1bc007e03e00f8078, 0x1a9a05c02a410c078, 0x1bd607f03f00fc07c, 0x6bd40fc07c, 0x6f041fc07e, 0x202081, 0x6a68144086, 0xd8502e0152086, 0x6a681ca086, 0x1a9a11083f81f8086, 0x3724086, 0x2a4112087, 0x324112087, 0x8a41a00b0050025c118087, 0x8b41a00b00538280118087, 0x2bc11e087, 0x1188278138087, 0x146087, 0x5782a414e087, 0xd403a01700b505782b4152087, 0x37ae1a907802e0152087, 0xd483c81e20ea06c0354192087, 0x6a6b376087, 0x8b41a00b00500238118088, 0x118834015a0a9050027411c088, 0xd403a01700b00548298148088, 0x11e089, 0x324132089, 0x22104f027012408a, 0x22d04f027012408a, 0x353408b, 0x6b01d80bc05802b414608c, 0x2480d603c41ca0bc05a82b415408c, 0x2b413a08d, 0x33415a08d, 0x1a208d, 0x9644520f007303381820b805a82bc15a0a6050027c12c08e, 0x6b81dc0be05782a814c08e, 0x36c1b207b03c81820be05b829812c092, 0x3534093, 0x19406a0270130095, 0x5a8274132095, 0x37413a095, 0x6c835418a095, 0x6d817c0b805b82c814c096, 0xdb03fc1f20be05c02dc14c096, 0x5b827c132097, 0x492098, 0x28413e099, 0x6d81ec0be05b82d4146099, 0x7c83841b2099, 0x7e837419a09d, 0x5f82dc15e09f, 0x6082fc16e09f, 0x4520f207503981c80a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x6a6b3760a2, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x1ca0a3, 0x13206d01e80bc05c02d41640a4, 0x8841e80ec07403941880a4, 0x8a41e80ec07403941880a4, 0x7282b41520a5, 0x124039416a0a5, 0x4b20a8, 0x7e02000f9072836016a0a9, 0x7c83a41920a9, 0x7c83a41ca0a9, 0x6a815c0ab, 0x1d60ab, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x11483e41d80e8072831016a0ad, 0x8881fa0e8072831016a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x6082fc16e0af, 0x7f82fc16e0af, 0x1820b1, 0x6c816c0b3, 0x7a83941aa0b5, 0x7c83d41ca0b5, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x8842000fd07a03b01b80bc, 0x26412e09201c00c0, 0x8083e41c20c1, 0x22108083e41ca0c1, 0x8083e41e20c1, 0x8083fc1e20c1, 0x8841e80dc06c03581aa0c4, 0x1c406a03301900c5, 0x3a41ca0c5, 0x3d41ca0c5, 0x7c83841b20c9, 0x7c83a41ca0c9, 0x7e83741aa0cd, 0x7c83641ae0d5, 0x7c83841b20d7, 0x7c83dc1d20d9, 0x3f41da0dd, 0x7c83c41d20e5, 0x3d41d20e5, 0x1e60e5, 0x11083f81f80e5, 0xa841de0e9, 0x21d07f03f01e40ea, 0x1da0eb, 0x1fa0f3, 0x1fe0f3, 0x6f5b47e0f3, 0x41a119, 0x42a119, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x41212d, 0x41812d, 0x37ae12d, 0x42212f, 0x37ae12f, 0x408135, 0x412135, 0x420135, 0x37ae135, 0x40a137, 0x41a137, 0x420137, 0x37ae137, 0x418141, 0x420141, 0x37ae141, 0x422149, 0x42a149, 0x37ae149, 0x41214d, 0x412175, 0x442195, 0x438199, 0x4401a9, 0x4441a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x4401af, 0x4461af, 0x4521af, 0x4581af, 0x4421b3, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4441b7, 0x4501b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4421cd, 0x45a1e1, 0x4461f1, 0x4521f1, 0x4401f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x6f584ba1ae05b823407602e, 0x15002b00d003b01c00a404c005, 0x1e40ce03b, 0xf107482a40f003b, 0x14006000ec052019, 0xdeb06a016e0ad054821c0ce03b, 0x36c0f305f02e016e0a6, 0x9202500a803380e0052005, 0x9402dc13006701d80e0052005, 0x6f5816e0ad054819c08003b, 0x5b82a413006701d80e4052005, 0xe004a01780b7054019c08003b01800a4048008]
def ts : List Step := [⟨0x9402fc16e09803380ec052005,44,0x22803b004e80bb02f6016008a80dc00d6044009e802d025205180300112023606c00c88192033c07040a0013f0182024002381b1035a02e00090072035204e40e00049008801900df0123006c06c80da00b9⟩, ⟨0xfc04001f20f4034819c076029,9,0xae0190054003480e0036406d005c809c⟩, ⟨0xdeb08843f010007c83d01d80e807282f01700b7052026012a03b,15,0x49c0a9811c02b403d808f814e015c04d40a90150014802940c601a2⟩, ⟨0xdeb04a016e09803380ec052005,89,0x7300f000880af815901ec05340b100d00242046800381010192028006400ec02bc056c0b20168038801f003a810300f406d8040805b00c200b40e1803d011202b40a581380146027405380bb02da0290052809e035e046c06d809c037002440a400a9035c06c00058197033006780ca819f033406740d401a10382050009f80c10120011c0d881ad0170004803901a902720700024804400c806f80918036036406d005c81c2⟩, ⟨0x1b0a15009904b02480e603bc1d80c4046013005c005,6,0x6580ce019a01dc03b0022⟩, ⟨0x37ae22d0e606d035c12807483941820be05402600ce03b01a00c0052005,54,0x858100019c0320041007800ba03140e30168000c01d003e803d00be016c0308089005a05940ad80e0013800d80488148015206b80058012028004fc0c480e3003205e403901a9027204e004801ad0170048c097013300d003f00d801b1036406d005c817b⟩, ⟨0x9904b02480f804001fe0f107603a0198070,2,0x7500e9⟩, ⟨0x132096049022911108842000ec07403941980c405a81e00e003b,9,0x1c801d8059c0510143028404fc0d481a6⟩, ⟨0x1bd70da039418a0bc05c02d41480340120030010005,5,0x3d011200180ae00c6⟩, ⟨0x1bd711688a43981b409403941820be05402600ce03b01a00c0052005,43,0x32801100200190002000480d0029404d80e501c700d004b809c00fc026602700220036029002a40d701b0001600480a0013f012006c40d901b4017206b405c019502f6038c00c817900e406a409c8123⟩, ⟨0xdc909603e00f90740334182070,4,0x2ae039c0760148⟩, ⟨0x25811688843e01b609704b01d80e807203341820be05e02dc15a06701d80b4052024,33,0xcc03780400081010b00ac02800e600f401f002d4034012d025803e808981160148029404b006d01be02700dc0148015206b80d801b1036406d005c8192⟩, ⟨0x1f00a403f81f80ec07403040e006702680ec052005,13,0xeb0036055c07600f4016a02900d901b4017206e007c00a5⟩, ⟨0x6a684420fd07303901700b50568260080034,6,0x460086025805200a000c1⟩, ⟨0x26412c092045a2210f806d829012e09603f01d00e406082f81780b703380ec052005,19,0x7200ac00e5039c015801101cd0148028404b006d0172037c09f801201c6006403901a9⟩, ⟨0x22110e83fc1cc0e405c02dc15e02e,2,0x3f812d⟩, ⟨0x4a016e09803380ec052005,54,0x2f016901fa074404081bc00b6018401680e003a0073c0e5818902f605e40e281c2033406980ca81a3033006800ce819f033c07040a00012027e01c80d481390380024004880c1008e012403201be035a02e00d801b101be02700918044006c06c80da00b9⟩, ⟨0x16e09803380ec052004,32,0x16802a809f80c00158030c0d481ba02720618023002501ea029c05300fa01fc000c0000002007400dc05b8112023602700dc0123008806c80da00b9⟩, ⟨0x6f584421f80a604001fa0f907a03b01ca0bc05c02dc14809804a80ec05a005,16,0x38057c06400ec023805780b2011e038806c80da00b90176063006a0153⟩, ⟨0x9601fa0b704c019c076029,79,0x35c0ae801e000a032006c000a003a0344067803c0018011c04481d4035006900cc01a103400678009000b013001c806181a90148025804280db013800d80c5018b02de05d402801ac00a4014409c012302960500008017d01c403c005d80a102da06bc0d680b8013c02c805481ae015a06e80c281740088028c0dc0145013a05d800d017702e407480e981b0036206c80da00b9⟩, ⟨0x1fa0b704c019c076029,41,0x1c4011402480d40198018806400c7013c037e06ec09c81d5028a027005381380246052c04e8140003405dc0d8001002fa05c80d880ad037406140ba0044036406d005c80a3037005d80e901d3⟩, ⟨0xb704c019c076029,48,0x2c00340069001f006400d006400ec01a605780b2015102a4070c0d401a1009a05380a600b603ac02b40dd014b002000680c280a3013a02ec0c4017d02ee05d00bb017502e407480e981b0036202700dc0044006c06c80da00b9⟩, ⟨0x19c076028,5,0xfb00c4018c05c809c⟩, ⟨0x37241f808003e41ca0b505482600ce03b,36,0x9c014c0c3802b030400fc02c80c801a403c407780ae01a6053c0a9013a0386028404b8085013800d8024004400b8024c0eb81b1036406d005c81ad0170076009e014b⟩, ⟨0xdeb030416a0ad05482600ce03b,28,0x18804d005f0149034206600cb81a8034e07640a0014b0138075c0ec00a9035c06c00d881b2036802e405d80ad014606e009b809d⟩, ⟨0x6f581820ad05482600ce03b,42,0x8680bc0070021001c801601ba01640c0017a02e805f00bf00100120076809b8097010a01b4024004400b8024c0eb81b1036406d00d680b803b003fc00100fb013802e40a4013c013a02b405181b8⟩, ⟨0xac05482600ce03b,26,0x2c818101ba05e00db801a012e02140d800480088017004981d7036206c80da01ad0170000807d809c017206ac03601d8⟩, ⟨0x12e05701b8076026,10,0x2b8080012e01b405c01b0036206c80da00b9⟩, ⟨0xa404001ca0c105c02d415e0ad0548290130068023010007602c,29,0x22004201bc04d806e020e06480c8819f033c02f805e01b3036a03dc05280a40004052005481ae036006c40d901b40280041807d80b9⟩, ⟨0x2900e907282a4130078034011808803b,16,0x19203b001880a2013604f00dc81b3036a03dc05280a4006c06c80da00b9⟩, ⟨0x4001ca0c105482600ce03b,58,0x8b807001cc051007701a5032404200c7818e021a077c00a002c010807780dc003601fe06ac0360148031202ac0850179028000400bf80c7003003740010176020c077406f00590306025c0240044010a05ec0ed81dc00b8024c0eb81b1036406d00d680b803b003ec04e00b9⟩, ⟨0x6f5f53410007403981c80c105c02d415a0a9053029014008703400e0052026,21,0xe8011e03b8096012d033000580840190031c021008680bd01fe041400101ab00d805200bb0140⟩, ⟨0xf007303900e003b,5,0xb101c203b004f809e⟩, ⟨0x6e4c2000c105482600ce03b,55,0x410086008b025604a805980b101fe041403401400140005803281e20372078408301dd01bc05ec055810a02f200400bf80a9035c06c00dc01e001be037402c8183012e0214024004400b8024c0eb81b1036406d00d680b8000403ec04e00b903b005d80ed81dc⟩, ⟨0x4b20f3078035c1a00c105a82bc15a0a6052025811c088043819c076034,22,0x8c004f004604540cc8087011e014402900df013804280020002015206b80d801b1036406d005c8140⟩, ⟨0xeb05e02a414808e04380ec05c02c,12,0x324064c0388079027c05a805c01b0036206c80da00b9⟩, ⟨0x37260c105482600ce03b,6,0xf180ac01e6029005281b8⟩, ⟨0x10107c83941820b80548298148088,5,0x18e021a055809e0148⟩, ⟨0x1ca0c105482600ce03b,80,0x1d8042408680d3005c034004d80c80052004c00e8011008a024406c80c201e401300f380f903c0059801b8055036606d407b80a5014806e0091803601fe01400290051029005c00c30072020c079404181dd01bc01b000c00dd00b2060c04b805c010a012004981d7035a02e00bb0140015600400bf8044000404280bc806802f6076c0ee01d8036006c40d901b401f6027005c81e6⟩, ⟨0x1bd708083e41c80c104c019c076005,21,0x1101aa03200aa80af0148029404f00a101be012004981d7036206b405c01d8008806c80da00b9⟩, ⟨0xc105482600ce03b,70,0xf20017019002c00f1013b037207840f480f401f005ac0b600da01c207a00f301e5010604180ee80d20030010006f009501ba0500055803e00b20040034018302fe05ec0bc817603b602a405200a5013c025c04281ae0360036c06f81b80090011002e009303ae06c40d680b801fe000808500fb013806c80da00b9035601b00ec01dc⟩, ⟨0x5482600ce03b,52,0x134055001d81060122003803901dd01a40058016000f0030010006f009501ba01a001f0059013a05e80c0817302dc06180c28184010806e806081ea000403ec04b80850360027009180360090011002e009303ae06c40d901b4017206b405c01d8⟩, ⟨0x7282600ce03b,67,0x15006c802a02c205440068149035006600cb81a1033c02fc06900ad0152050004a80f1009606e80a5801000b2061405180bb02fa06000ba017602e405c400a8050000404b807e013300a201480508097010a06b80d8009c037000d8024004400b8024c0eb81b1036406d005c81ad01700760039013f035204e40f58123⟩, ⟨0x2600ce03b,19,0x40de818302ec02740f601eb0090024c0eb8044024606b405c01b1036406d005c81d8⟩, ⟨0x50016e06701d80d0032004,21,0xb4010c03000dd004a013807600f680030224046c07d01b2036802e407980fe000402900dc00a5⟩, ⟨0x37ae0a803380ec070004,56,0xfc04a009100a8008207b809f8094015c043c0d5002700480320076809001ba0370034806b005e00c00d680b8036202700f6803500aa019809c817602f6060c0c300030224046c07d0026036406d005c80a6004a000001b80b70074076007980fe000402900dc00a5⟩, ⟨0xd805b82b411006701d80d0030004,32,0x334063409000420250048809200a8008202700f680030224046c0130000006e02dc01d00a603b004c009900fa000402400d881b2036802e40d680b8⟩, ⟨0x1dc0be05c02dc1640af055029812c08e,4,0x328066c08c8120⟩, ⟨0xd805f82dc15a06701d80d0030004,40,0x86058c08e808e0110050405400b40250051c04e01ed0006044808d8026000000dc05b803a014c076007980fe014806e0052812f026204c807d0002012006c40d901b4017206b405c01f0⟩, ⟨0x37ae0d805b82b40ec06701d80d0030004,41,0x8d022206600910196032607c408c81f201c80168014006a0132043c08701f0013c02e80d680b80224046c04e01ed004c02980128000006e02dc01d01d8026004c409900fa000406c80da00b9⟩, ⟨0x14806c819c076004,28,0x6600a003500d60132049805700d3013c02e80f6803503b001540000037016e00e807d01b2036802e407980fe000402900dc00a5⟩, ⟨0xdeb82dc15a06701d80d0030004,33,0x19500f60670012012501bc03c408701f303e407c004801ad017006c00d881ed02f600940000037016e00e80ec0130026203e800101b2036802e40fa0189⟩, ⟨0xdeb82dc15a06701d80e4030004,23,0x2d006000aa0158030403381f5013807600018112023603e80d901b40172029807980fe000402900dc00a5⟩]
def os : List (Nat × Nat) := [(450,0x9402fc16e09803380ec052005), (451,0xfc04001f20f4034819c076029), (452,0xdeb08843f010007c83d01d80e807282f01700b7052026012a03b), (453,0xdeb04a016e09803380ec052005), (454,0x1b0a15009904b02480e603bc1d80c4046013005c005), (455,0x37ae22d0e606d035c12807483941820be05402600ce03b01a00c0052005), (456,0x9904b02480f804001fe0f107603a0198070), (457,0x132096049022911108842000ec07403941980c405a81e00e003b), (458,0x1bd70da039418a0bc05c02d41480340120030010005), (459,0x1bd711688a43981b409403941820be05402600ce03b01a00c0052005), (460,0xdc909603e00f90740334182070), (461,0x25811688843e01b609704b01d80e807203341820be05e02dc15a06701d80b4052024), (462,0x1f00a403f81f80ec07403040e006702680ec052005), (463,0x6a684420fd07303901700b50568260080034), (464,0x26412c092045a2210f806d829012e09603f01d00e406082f81780b703380ec052005), (465,0x22110e83fc1cc0e405c02dc15e02e), (466,0x4a016e09803380ec052005), (467,0x16e09803380ec052004), (468,0x6f584421f80a604001fa0f907a03b01ca0bc05c02dc14809804a80ec05a005), (469,0x9601fa0b704c019c076029), (470,0x1fa0b704c019c076029), (471,0xb704c019c076029), (472,0x19c076028), (473,0x37241f808003e41ca0b505482600ce03b), (474,0xdeb030416a0ad05482600ce03b), (475,0x6f581820ad05482600ce03b), (476,0xac05482600ce03b), (477,0x12e05701b8076026), (478,0xa404001ca0c105c02d415e0ad0548290130068023010007602c), (479,0x2900e907282a4130078034011808803b), (480,0x4001ca0c105482600ce03b), (481,0x6f5f53410007403981c80c105c02d415a0a9053029014008703400e0052026), (482,0xf007303900e003b), (483,0x6e4c2000c105482600ce03b), (484,0x4b20f3078035c1a00c105a82bc15a0a6052025811c088043819c076034), (485,0xeb05e02a414808e04380ec05c02c), (486,0x37260c105482600ce03b), (487,0x10107c83941820b80548298148088), (488,0x1ca0c105482600ce03b), (489,0x1bd708083e41c80c104c019c076005), (490,0xc105482600ce03b), (491,0x5482600ce03b), (492,0x7282600ce03b), (493,0x2600ce03b), (494,0x50016e06701d80d0032004), (495,0x37ae0a803380ec070004), (496,0xd805b82b411006701d80d0030004), (497,0x1dc0be05c02dc1640af055029812c08e), (498,0xd805f82dc15a06701d80d0030004), (499,0x37ae0d805b82b40ec06701d80d0030004), (500,0x14806c819c076004), (501,0xdeb82dc15a06701d80d0030004), (502,0xdeb82dc15a06701d80e4030004)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 450 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x20a0fe87e63a31cb0e246d633a1590a584e8268128092c47e22611288704302150f987b83501980c986443101850ac049c22a10e086040c2020fb07783a41b00d2065831c18c0c205c02dc13e096048022410c08303781a40c606202d80b004e0240110084026002 else 0x4c4a61530097f4bb25a52c89594aa254d28893c48123891a88c645da2cd142896439213d09c8313fc1fc8fe07ee3c61e2cefc7673b29d8cec475c3ac9d5ce9e74c3a39c18dde6b5358186cbbc5b42d915ccace5662919484a325152891434a084c725f12c888c42d) else (if page<3 then 0x60e30317f0bf45d0ae8173cb9d5ce2e6d734b995cc2e5972ab925c82e3d71cb8d5c2ae11702b805bf2ded6f4b795bc2ddd6e4b715b82db56d8b6b5ab2d556a8b4e5a52d2551aa7d53d29b9484a3e51e28b9446a2050fa8354149fd4fda7a53b29c74d9264d32498f else 0x90fc80e4031fc8f6c7923731b18d3c69a30517e8bdc5e22ef1608afc572275139891c45a2230ff87ac35e1510a584e42060ff07882dc1560a104e8124079f50fa77bebd11e52f0b7803b55d9eebf75cb91dc8ad896bfb5959f6cf266c32fd962c8c64530e186cc25)) else (if page<6 then (if page<5 then 0xad1567ab39592ac7d5beac352fa90544aa2150ba7d53d29d94e7a7353969c74e2a70d37e93f49ca455196871429a13cff67d13e39e94f227773b79ccce1a6d13579aacd2267132c9934c7662130d97ecbd25a32b895a4aaa54928694249ee4eb26a91fc89e44d221 else 0xbe8df3af997cbbe25f06f7b7b9bdc5ec2f5d7adbd65eaef5579dbcdde66eff77ebbedd9aec1758ba1dd06e7973bb8d5c56e0d6f9b685aded6968ab4459c2cd7662b30597acb5652b1cd8a6c51624b0dd832c0f605afbd7cebb95d5ae1d70ab6d5b5ad5d6aab4f5a6) else (if page<7 then 0xd0368173ed9f3cf967b73d99e4cd6661f2db96ccb5e5ab2d1967cb365972c9962caa654b299945ca0e4c726191ac74e34719f8cec66e32f1958bac5ce2df1698b2c5662a71518a7c536283135898c4ae253107878c2f6033009802c00dfc6fdd7edbec5f56fa97d2 else 0x3419a0b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 54, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6522 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 438) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg438 : ∀ k : Fin 1, 6522 ≤ seedRef (438+k.val) ∧ seedRef (438+k.val) < 6565 ∧ seedMask (438+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (438+k.val)-6522) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 438 ≤ i) (hi : i < 439) : 6522 ≤ seedRef (i) ∧ seedRef (i) < 6565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6522) := by
  have h := origin1Pg438 ⟨i-438,by omega⟩
  rw [show 438+(i-438)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6522 ≤ i) (hi : i < 6565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6522+(i-6522)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6522) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg439 : ∀ k : Fin 1, 6565 ≤ seedRef (439+k.val) ∧ seedRef (439+k.val) < 6609 ∧ seedMask (439+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (439+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 439 ≤ i) (hi : i < 440) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg439 ⟨i-439,by omega⟩
  rw [show 439+(i-439)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg440 : ∀ k : Fin 10, 6609 ≤ seedRef (440+k.val) ∧ seedRef (440+k.val) < 6669 ∧ seedMask (440+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (440+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 440 ≤ i) (hi : i < 450) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg440 ⟨i-440,by omega⟩
  rw [show 440+(i-440)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6669, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs439 : i < 439
  · by_cases hs438 : i < 438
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
  · by_cases hs440 : i < 440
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4]
  by_cases h : i<6669
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6669 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6669) hj
    change Sat f (wantedMask (i-6669))
    rw [q]
    exact outGood f good _ hj
