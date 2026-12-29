import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x6e480ca004, 0x10e004, 0xe005, 0x85408802400a0030010005, 0x92041a0650248050018005, 0x1b0a10483e41b209901a8090018005, 0xb401a005, 0x41204401680a4028005, 0x2a806402a005, 0x2a80d402a005, 0xd4d69002680b401d80a4032005, 0x5200ca06102480a4032005, 0x198c12e04601c009802c0100040005, 0x1680a404a005, 0x1a80a404a005, 0x3280b404a005, 0x1bd7dc96a681e00ae01d80b404c005, 0x3481a1309402d816806803380c0052005, 0x1e00ac03800ec052005, 0x342812c05600ec052005, 0x5200ca0580278124052005, 0xd63053019807102e012405a005, 0x2a812408a005, 0x32812408a005, 0x32815408a005, 0x29006702c0134092005, 0x5200f206502c0140092005, 0x9702900650308160092005, 0x2900710328160092005, 0xd6305201a20680338160092005, 0x5200f20680328184092005, 0xd850330098005, 0x1b0a0a4036419009903401580a0005, 0x24c06601b00b804e006, 0x8540a00300100038018008, 0xa401a00ce05702a8124088008, 0x5200d006102b8124088008, 0xa401c40d006702c015c092008, 0xdeb83c01000710338160092008, 0x290110048014009, 0x198e0248048014009, 0x6a68130009, 0x7600b, 0x4b015803c01680a804800c, 0x6200d, 0x25c0ae03700ec05e00e, 0xa200f, 0x11e00f, 0x76013, 0x9a02d007803801a80c8048014, 0x22805401a0070030015, 0x12a015, 0x40a07601f00dc04c016, 0x4d815207601d80dc052016, 0x2b80dc032017, 0x4c80e4032017, 0x19ba0cc03601aa0b80500220076018, 0xcf40260076018, 0x1ce0d806b82e014c0a004c823810e018, 0x1ce0d806b82e01520a004c823810e018, 0xd806302e014c0a004f826410e018, 0xd806b833c1700a6050026410e018, 0x1d00d8064831816e0a9050026410e018, 0x11883601700b5050026410e018, 0x8b41aa0c905c026410e018, 0x198c07402dc16a0ad054827410e018, 0x198c11483e41ce0d706a82a410e018, 0xcc02e014009904b0250110018, 0xcc03841b00b804c8250110018, 0x39c1b00d0064831816a0a90500264128018, 0x6a68130018, 0x492018, 0x3c80e4052019, 0x28009902080ec052019, 0x4b014002080ec052019, 0x4d80f205701f00dc064019, 0x29006802b813c092019, 0x6c82e4132019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x2b807c03001740a801c, 0x7601d, 0x7601f, 0x353414006001e4076020, 0xa2021, 0x7081840b2021, 0x19e805102600c2021, 0x6a6843012805401c80d406801c00b4052022, 0x76023, 0x5d02680b403e01e00c803c01c00d4064024, 0x8340e806c0340194088024, 0x8600e806c0340194088024, 0x4b815c07103380ec05e026, 0x4d80ec03e01c00dc064026, 0x3380dc052027, 0x34819e705b02b8052027, 0x5c02a410e028, 0x4b2028, 0xc405a029, 0x15005c0100071033814005e029, 0x1c4062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x685025c08f043819c076029, 0xf905c82a4076029, 0x34280fe07e02b0076029, 0x348194092029, 0x34819c092029, 0x2c4092029, 0x3c81a40ca029, 0x960152029, 0x7602b, 0x6b01d80bc056829011802c, 0xd0a679c15802c, 0x4ba02c, 0x97006202d, 0xdeb6b181e00d1030012407602d, 0x36819409a02d, 0x3881b40ca02d, 0xd0a679c15c02e, 0x96415e02f, 0x68502e012e07802b81000710338140076030, 0x1a1409702a414e087038819c076030, 0x76033, 0x69034262480e004001c00c105c0280080034, 0x11082f01700b605a8290128034, 0xd20684c168034, 0x4ca034, 0x3c81d40ca035, 0xd20684c16c036, 0x3b819c0ae037, 0x9240b2039, 0x9640d2039, 0x7a03b, 0x7e03b, 0x2800c103c818408203b, 0x1bd6d4d01980c803b, 0xd2004d016c0b405601e40ca03b, 0x1bd607801c00cc03b, 0x2e40ce03b, 0xdeb03900ce03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0x38414203b, 0x19ba07c82e415203b, 0x1bd608083e418203b, 0x7c836419203b, 0x8083e419203b, 0x6f581d603b, 0x8083e41e203b, 0x331e03b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x1a14cf384b81520a7043819c09e03e, 0x8003fc1f20e8073836018c0c105c0298140040, 0xe004001f20c105a82b4140040, 0x7e83e41d00d806082d4140040, 0x6a42000f907903a81d00d806082e0140040, 0x1c907f03f01e40ea06082e0140040, 0x6a68180040, 0x26412e09201c0040, 0x4081e40c2041, 0x6a68190048, 0x1840a2049, 0x1c40a2049, 0x3c81640ae049, 0x1b0acdd066017008804381840b2049, 0x1a9072834019a0ad054828010e04c, 0x11083b01b80d0067033411804c, 0x2dc07e03801bc0cc04e, 0x6b1819c04e, 0x5c01e008003881b00d0050, 0x1c40c2051, 0x359022906402b41520a004702200e2051, 0xd630330190051, 0x1a2051, 0x1b0a06c82640ac054, 0x6c281a8054, 0x2a012e05e01c008003c81940b0055, 0x1aa055, 0x6c281ac056, 0x1b2059, 0x1fe0f907883a01c20d805c02800e0060, 0x25c12402e4132060, 0x5400ff07c83c41c20d805c02a4140060, 0x4001fa0f907403841b00d506802e0140060, 0x4001f20f407403841b80d806802e0140060, 0x2a012e03e4172060, 0x6e481c0060, 0x9601c2061, 0xce065, 0x6b182900e7063821c0d0065, 0x1b92db207201d40d8064821c0e0065, 0x1b6407503980d4066, 0x36c80ea074832415206a, 0x36c80f107503a415206a, 0x36c80f907503a415206a, 0x1da06d, 0x1de06f, 0xf804001e20e506802b4152070, 0x23007903c41dc0ea0740384160070, 0x7c02000ff07883a019e070, 0x7c01e20ee07603a01a0070, 0x7c02000f107703a01a0070, 0x6e481e0070, 0x542070, 0xa801e2071, 0xdc96d941e4072, 0x1ea075, 0x1b9307c01f80f8078, 0x1bd607c01f80f8078, 0x1bd607f03f00fc07c, 0x6bd40fc07c, 0x202081, 0xd8502e0152086, 0x970112087, 0x9642000f107603941a00b00500238118087, 0x1d00d005c02d415e0ad0548280118087, 0xe806302dc1600a9052026411c087, 0x29c11e087, 0x4620e706782a412c087, 0xf8834019a0b0050026412e087, 0x5b826412e087, 0x6a01d00b805782a4148087, 0x5b82a414e087, 0x7382a414e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x73832418e087, 0x3900f10738360192087, 0x6a6b376087, 0x8c41a00b00500238118088, 0xd403a01700b00548298148088, 0x2000f9074039c1b00d006482e014e088, 0x2a4132089, 0x11e08d, 0x33415a08d, 0x1a208f, 0x6a82d4132095, 0xdb03fc1f20b805b829813e096, 0x492098, 0x5c82d4152099, 0x6082e416a099, 0x25c1240380172099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x7083741aa09d, 0x6f5b47e0a3, 0x8841e80ec07403941880a4, 0x7282b41520a5, 0x7282d41520a5, 0x4b20a8, 0x2c415a0a9, 0x2000f906c03541a00c906302e016a0a9, 0x7e02000f9072836016a0a9, 0x7483941920a9, 0x7c83a41ca0a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x76839419a0ad, 0x7e83b41ca0ad, 0x1820b1, 0xfc04001f20e806c03541700b5, 0x7c83d41ca0b5, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x1c406a03301900c5, 0x6c83441920c7, 0x7083641aa0c9, 0x7c83a41ce0c9, 0x7083741aa0cd, 0x7883bc1ce0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x7c83841b20d5, 0x7e83e41ea0d5, 0x7c83c41d20e7, 0x11083f81f80e7, 0x5420f0, 0x6f5b47e0f3, 0x41a115, 0x41a119, 0x41a127, 0x41a129, 0x432129, 0x40812d, 0x41212d, 0x41812d, 0x42812d, 0x43212d, 0x37ae12d, 0x40a12f, 0x41812f, 0x37ae12f, 0x41a135, 0x432135, 0x37ae135, 0x41a137, 0x432137, 0x37ae137, 0x410141, 0x432141, 0x37ae141, 0x408149, 0x410149, 0x41a149, 0x430149, 0x37ae149, 0x42a14d, 0x42a15d, 0x40a16f, 0x408171, 0x430171, 0x41a175, 0x41a179, 0x440199, 0x450199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4421ad, 0x43a1b7, 0x4401c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x4601c9, 0x4461f1, 0x4521f1, 0x4601f1, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x1bd608083c418203b, 0x15002b00d003b01c00a404c005, 0x1e40ce03b, 0x37ac1f807c83d01d00e106c02e016a03b, 0x2210fc04001f20e807283601700b7, 0xf107482a40f003b, 0x14006000ec052019, 0xdeb06a016e0ad054821c0ce03b, 0x6f5816e0ad054819c08003b, 0xdeb86a415a0a90338100076034, 0x19c076028, 0x12e05701b8076026, 0x2600ce03b, 0xe406c819c076005, 0x28413203b, 0x14008083a01ca0c904b01c00ce03b, 0xdc96c282900f906c82640ce005, 0x26c097043819c076037, 0xfc03e41e20e506c02e016a03b, 0x2a00ce03b, 0x1bd711808a41e20b5052019c076026, 0x33013606c019c076018, 0xd403e41ca0b805b82b4152087, 0x66425c0f905b82b40ce03b, 0xdeb83600ce03b, 0x12e06c02d815c0ad053819c076038, 0x19806c02b40ce03b]
def ts : List Step := [⟨0xcc03600ce03b,56,0x1a40354059815900f802880ad806b01e2045c05280a60132044c08a8107009205c40050180027404c409b8134025804ac0968063002601cc0c2808802cc059c0b4016902ea05e407981770002037c04680a0024a05940b1809f01420270086808e02fc024c0c1816d⟩, ⟨0xd805a82b00ce03b,40,0x16a01ec00900de018a03a00be810b02dc045408380a1021a0238049818302da053c0a5015d029606180318073013e04c40958146025e004c00080df02fc02340b3016702d005a40500175⟩, ⟨0x6c02b00ce03b,43,0x2640b780a80022019c043005a0100061c0a38134025204b40068063002601cc04a008700fa058c04f816602ce05a00b480c700e005d400080df011a0280086808e02fc024c0c1816d029205740a58186⟩, ⟨0x6c02d00ce03b,40,0xb4051c09a01320308019800700800128021c03e80c702ea0004078810901e605dc0740106021a0238049816d010605c80c4014f0294061806f817e011a060c0b3816802d202800b1809f⟩, ⟨0x3600ce03b,50,0xa2813100c8017405b00d5013603780be810b031201e4072006001d003c40b90106021206200ae814f029605280c3010d012602380508183013e05a806e8095012805980b3816802d205b40bc80df011a0280079817702c201c00bf0175⟩, ⟨0x4bc0ce03b,14,0xbd8093014204fc099813202da05dc00080df02fc0234050018a⟩, ⟨0x1f20b605a82b40ce03b,57,0x3300fe001c0a900740148043c04c80a901500204023806800cc00d802f0034027004f809e81410280008c042006d002c02f405580ba0202040804d0100011001f40138059005400c00bc8177020c05e00c5000101be02340bf005f0106059c0b401690140058c04f8175⟩, ⟨0x1b92d85096429010007283641900b0056828013208e043819c052008,16,0x40009405680d501c203d4088801f0032007403680ab02d005a400080be⟩, ⟨0x2000b605a82b40ce03b,60,0x2fe00400aa015300e803a003f00a902e802a0040804700d0019801b803500bc021005e80fe01fe04300c6808800fa009c02c802a006005e40bb807000d2062c0b30109020c05e00c5000101be02340bf005f0106059c0b401690140058c04f8175012404e40a080db0318025404a016d⟩, ⟨0x6f5c2020c905682580ce03b,27,0x3c4076007c01ae01940bd010c02cc059c0b4016901e605dc0b0807002ea062c084810602f0062800080df011a02800bf013c⟩, ⟨0xdebee481e00800338160092008,2,0x1300d5⟩, ⟨0xb605a82b40ce03b,57,0x176019e0388069817001ae06400ad00f001ea044400f8019003a01b4055818f01bc06380be01410272024806d818c00be020c04a009502c6027c0b6802700b200a8018017901e605dc0b08070017c05e00c5000100d2062c0ba816602ce05a00b480df011a0280084817e⟩, ⟨0x37ae10105b82b40ce03b,33,0x19002e0024807581810160007c00c801d00da02ac0c780de02d005a40b6802702ea0164015003002f202f80bc018a0002039c06f817e011a02800bb8141⟩, ⟨0x37ae0c805b82b40ce03b,37,0xb00302007c06d0019003a01b40c680ab012802540b6802700b200a8018017902ee01c005f017803140004034818b02ea05980b3816802d2037c04680a0021205f80a08192⟩, ⟨0x1bd705b82b40ce03b,32,0x1a0035c0ac011901d8053807180f10218064c0c900f302ee05840380069031605d40b3016702d005a4084810602f0062800080e901be0234050017e⟩, ⟨0x5a82b40ce03b,61,0xf5023001c808281100224037007c0007009e00cc0208043009204ec00b015102aa054009f0140015602e80a6014d02f6060808a810d013404000b98172012602840ca00e901ce064404a009502da05d40bc80f302ee0140077816802d2014c029018b020c05e00c5000101be0234050017e⟩, ⟨0xdeb02b40ce03b,38,0xb9801100ce00b00188005026a04a80368009027c050005580ba02f6026808000930142021c03e816d02ee06280070080032a059c0b4016902c6027c00080df02fc02340500175⟩, ⟨0x2b40ce03b,31,0x2e4004808400620178033005f0106065009c8136032c00380400195010e022003e8163013e059c0b4016902ea05dc00080df02fc0234050018a⟩, ⟨0xce03b,21,0x17b0126028409f8130025a004c0cb818a0002037c0bf017702ea05b4046816602ce05a00b480a0⟩, ⟨0x37ac0f906c82b013203b,25,0x1b018a02ac081009a021c04fc096802b001e01c4043800600000284045019800e605980b3816802d2028004f80be⟩, ⟨0x1bd606402b015209903c8160076029,51,0x39407300d101a805ac08e8054019802cc05b80b800aa0314009006e0028006800d801c0156025806500d8012204940b281630138023c087013f025a04e8096002b001e01c4043800600000284045019800e605980b3816802d2028004f8179⟩, ⟨0x6f581b20ac0548264076029,45,0xa90102011c00480080154000c05d80180174031407e80ff03340584038010e025c0520096802b001e01c4043800600000284045019800e605980b3816802d2028004f80be01b6066404a8094004e01640150030⟩, ⟨0x37ac0d90560264076029,34,0x23804802bc0160084019b00de023c0488059021c04bc094812d0056003c0388087000c0000050808a033001cc0b3016702d005a4050009f01b6066404a8094⟩, ⟨0x1bd606c82b013203b,21,0x4d008e01840af004e00c40670029005302c805980b3816802d20280082016502c6027c04b010e⟩, ⟨0x10a81940aa02400c8030010005,3,0xc0040018⟩, ⟨0x37ac0e006c82b00f203b,40,0x18022402b80c502c804100b2816300a005880298052024e04b405f017100c4057807c810e008c067409d012c0056003c0388087000c0000050808a033001cc0b3016702d005a4050009f⟩, ⟨0x1bd606c82b00f203b,56,0xf400b401700210164006800e004b009802ac05e811a023e067c0b6004800de0254044007d000404fc0940137025a04c40a2012b017c057c031015e01f2043805d019e005201180ce812e005601c40438006001e01cc0b30167013e0000050808a02d005a40cc00a0⟩, ⟨0xdeb036415803b,33,0x1b018a02ac090009a0126068005d019e005201180ce80be021c04b809f812d0056003c0388087000c0000050808a033001cc0b3016702d005a4050009f⟩, ⟨0x6f581f20d5056016009203b,43,0x1ac05f80620184025c08f009d0244058006280c40118035800d801c01940360048812502ca058c04e008f021c04fc096802b001e01c4043800600000284045019800e605980b3816802d2028004f81a1⟩, ⟨0x15003e41e20e807083601aa0ac0548180076029,13,0x6b0184030408f009d02cc059c0b401690140025c062010e⟩, ⟨0x37ac25907c83841aa0ac0300124076029,53,0xc301bc036408e00b400b80054056807800ec00480d180cd018804200b0808f01380360048812502ca058c0870142028c04bc0d08017012e014404a00bc028604b8015800f00e2021c0030000014201cc0b30167013e0148036008a02d005a40500198⟩, ⟨0x1bd607c83841aa0ac0300124076029,30,0x42805802bc01c00d2006c011e024402c810e025e04a4096802b001e01c4043800600000284045019800e605980b3816802d2028004f81a2⟩, ⟨0xdeb03e4076028,17,0x9800c20138029005302c805980b3816802d202800b1010402ca058c04f8096⟩, ⟨0x6f581f20e106a82b009203b,54,0x17803b00d4008805e80390210015801200ac001603180d2809702c8025806500d8012204940b281630138023c03a810e025c04fc096802b001e01c4043800600e605980b3809f034200a004f00300054005c00000a1034401b00d3008a02d005a40500198⟩, ⟨0x37ac0f906a82b009203b,55,0x52802100af021003f00af00bd0072011c012000b018a069c03601a2002e00a0018002a013c0590028016200a6014806500d8012204940b281630138023c070010e012c04fc096802b001e01c4043800600000284045019800e605980b3816802d2028004f81a6⟩, ⟨0x6f581f20d505c02b0076018,36,0x24604840a48116022e00e00ae0179008000e40b2016602ce0588070010e012c068408d80ca01b00284048812502ca058c04f81980138023c04d80ab035005a00b480a0⟩, ⟨0x37ac0f906a82b015203b,43,0x558064809002b6042808a000a035201a809a012d0056003c0388087000c0000045007302cc059c0d081a601da025808d80ca01b00284048812502ca058c04f81980138023c04d80ab035005a00b480a0⟩, ⟨0x1bd607c835415803b,57,0xa3014e03c807d80a501dc02400bc81710014012809200d601f2011c0b0015e021006a804d811b01da02ac0d401a601940360048812502ca058c04e008f01c0043804b0134025a04e8096002b001e01c4043800600000284045019800e605980b3816802d2028004f81a1⟩, ⟨0x25c10c04a015007903400ec05a029,11,0x11c024015e00b00420047809100b205a00b480a0⟩, ⟨0x6f581aa0c905600ec052018,52,0x1200324022815701ee00fc07d008b007c032c09a01a10190025806500d8012204940b281630138023c09f81ac00de036c0d58095012804a4096812f0056003c0388087000c0000050808a033001cc04f810e02f200e40b2016602ce05a00b480a0⟩, ⟨0x37ac0d505600ec052018,76,0x3e02c403b80ce020603d007b005b009e052401e803a010400f002200bd006400cc06000c5015c001000f0017033402ac0d681790072011c029005302c805880700126034202f0064013f01d406b003780db0356025404a0129025a04bc015800f00e2021c0030000011401cc0b3016702d005a4050010e012c032806c00a1012204940b28163013e066004e008f⟩]
def os : List (Nat × Nat) := [(390,0xcc03600ce03b), (391,0xd805a82b00ce03b), (392,0x6c02b00ce03b), (393,0x6c02d00ce03b), (394,0x3600ce03b), (395,0x4bc0ce03b), (396,0x1f20b605a82b40ce03b), (397,0x1b92d85096429010007283641900b0056828013208e043819c052008), (398,0x2000b605a82b40ce03b), (399,0x6f5c2020c905682580ce03b), (400,0xdebee481e00800338160092008), (401,0xb605a82b40ce03b), (402,0x37ae10105b82b40ce03b), (403,0x37ae0c805b82b40ce03b), (404,0x1bd705b82b40ce03b), (405,0x5a82b40ce03b), (406,0xdeb02b40ce03b), (407,0x2b40ce03b), (408,0xce03b), (409,0x37ac0f906c82b013203b), (410,0x1bd606402b015209903c8160076029), (411,0x6f581b20ac0548264076029), (412,0x37ac0d90560264076029), (413,0x1bd606c82b013203b), (414,0x10a81940aa02400c8030010005), (415,0x37ac0e006c82b00f203b), (416,0x1bd606c82b00f203b), (417,0xdeb036415803b), (418,0x6f581f20d5056016009203b), (419,0x15003e41e20e807083601aa0ac0548180076029), (420,0x37ac25907c83841aa0ac0300124076029), (421,0x1bd607c83841aa0ac0300124076029), (422,0xdeb03e4076028), (423,0x6f581f20e106a82b009203b), (424,0x37ac0f906a82b009203b), (425,0x6f581f20d505c02b0076018), (426,0x37ac0f906a82b015203b), (427,0x1bd607c835415803b), (428,0x25c10c04a015007903400ec05a029), (429,0x6f581aa0c905600ec052018), (430,0x37ac0d505600ec052018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 390 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x246122c91248423f11f08a044f20a90508043fe1f98f247483891c08df867831516c0ac852c27713a09b44d024a12406c82861290938490246122090847823411008684301f60ec074839c1ba0d005f02e016e0ae04c025811408403d81bc0d405f0150090042020 else (if page<2 then 0x504a7993b29b84dba6c931e93348ca40d1dc8e246e2319142896437a16d09c84d41aa0d10628013fc1fd4fe07e93e71f2cf4676a3ae1d3ce9071a38b9c2cdde6bf35a9ac8d6066530d9778b805b42d916b0b54572299948ca4251b269931c9804aa2531274934493 else 0x79b3c01daaecf7613afdd5ee9974c3a31cf0e5b713b7b5b1ed6968534199f6cfa6793129870c36610b07982cc106052edd742b9e5ceae7172eb965c82e3d71cb875c12df96f4b795bc2ddd6e4b715b6adb16d6b685b2ad8d6a4b4a5a4ab855baa8d53d2971484a3e)) else (if page<5 then (if page<4 then 0xa2f51768b9456a26510684f3df9df4e1269133097e4b625a32b59554a9652f286942c9fe4f9276926c93249123e91948a244b2228f6c6e634f1a68be45ee2e91608ae44ea273125890c45a1fb0d7852c2720fd07d83e40f605f0258123fb5f50f947b8bdbdeccf5b else 0xc005ffeffd7f1bf85fb2fb17d7bea5f46fa17cdbe25f02f7d7bdbde5eeef737b8bdbdebef597a6bccde36eff775ba7dd1ae056fcb7c5baadc36cfb5d5ac2d23670b12587abef5ebaead6dab635a7ad3568ab2558bab7d5aaac9561a91d482a21500a45d1968c9462) else (if page<6 then 0xd486a3b51ba7fd3de99b4b3a55d1c68a3447a07d0367cb3db9eccf467973c99accd565b72d996acb4659f2cd965cb2658b2a9952ca6e53328b944ca1e4cf263930c70e37f1a38cfc66e32f16f8a0c4b6257129893c44621b10986cc2fe16f0ad850c1ae03f009803 else 0x3553aa4d51ea73537a98))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 43, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 363) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg363 : ∀ k : Fin 2, 6565 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 6609 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (363+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 365) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg365 : ∀ k : Fin 8, 6609 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 6669 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (365+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 373) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg373 : ∀ k : Fin 3, 6669 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6722 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (373+k.val)-6669) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 376) : 6669 ≤ seedRef (i) ∧ seedRef (i) < 6722 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-6669) := by
  have h := origin4Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6669 ≤ i) (hi : i < 6722) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-6669) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6669+(i-6669)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-6669) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg376 : ∀ k : Fin 3, 6722 ≤ seedRef (376+k.val) ∧ seedRef (376+k.val) < 6777 ∧ seedMask (376+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (376+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 376 ≤ i) (hi : i < 379) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg376 ⟨i-376,by omega⟩
  rw [show 376+(i-376)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg379 : ∀ k : Fin 11, 6777 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 6826 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (379+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 390) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6826 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-6777) := by
  have h := origin6Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6826) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-6777) := by
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6826, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
  · by_cases hs363 : i < 363
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs365 : i < 365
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
  · by_cases hs376 : i < 376
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs379 : i < 379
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<41) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<41) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<6826
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6826 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6826) hj
    change Sat f (wantedMask (i-6826))
    rw [q]
    exact outGood f good _ hj
