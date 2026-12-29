import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xdc903c803c004, 0xe005, 0x6f5c08802400a0030010005, 0x6802a814009204601a8090018005, 0x13401a005, 0x1a806402a005, 0x9402a005, 0x2a80d402a005, 0x11402a005, 0x99026803b01a80a4032005, 0x6f5c09a04901a80a4032005, 0xd4d69002680b401d80a4032005, 0xcc6092023007903080d4032005, 0xdeb82600ce06102480e0032005, 0x5200f20680268124032005, 0x1b0a114852015a0a9050023811006802b8124032005, 0x1a80a404a005, 0x4a00d003801680a404c005, 0x9401a007003501800a404c005, 0x4c824809401a00c003801a80a404c005, 0x12c04a00f206801a80b4052005, 0x4a00f206701b80b4052005, 0x4a015006701c00b4052005, 0x3481a1309402d816806803380c0052005, 0x4a01820bf05b81a00ce03b01c00d4052005, 0x4a015006701c00d4052005, 0x342812c05600ec052005, 0x5200ce04f0268124052005, 0x1b92d8566301f20d906481c8070005, 0xd850330098005, 0x114831814c096047022010e006, 0x114835c19e0a604b022010e006, 0x8c026007002000c8058028008, 0x372598c07c836413007201c0080028008, 0x4601b209701c0080032008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x9401c40ce03801b80a4048008, 0x9402a00f206803380dc052008, 0x1b0a08c02dc12e08703c80e006a008, 0x5200d00500248118088008, 0x5200e206802c0124088008, 0x290110048014009, 0x6a68130009, 0x7600b, 0xcdd00b403c00d, 0x11a00d, 0x6a6825c0ae01f00a804c00e, 0x4200f, 0x6200f, 0x76013, 0x46013006102480e0032014, 0x9a01d007803801a80c8048014, 0x9482d007803801b00d4048014, 0x13409902d007803801b00d4048014, 0x34800b404c021c076015, 0x12a015, 0x40a07601f00dc04c016, 0x12e017, 0x35418c0b80530280132096047022010e018, 0x1b00d706482e014c0a004c823810e018, 0xd4d06601b00b805b828010e018, 0xcc02e014009904b0250110018, 0x66e84b81980ca02e016809c04c8258110018, 0xcc03541700a004c8258110018, 0x6a68130018, 0x492018, 0x104042019, 0x184042019, 0xdeb0300042019, 0x1c80d4052019, 0x2080e4052019, 0x3c80e4052019, 0x28009902080ec052019, 0x2800c002080ec052019, 0xdebe6e813006702a8124070019, 0x25c1240380072019, 0x1c00a0030417c0b805a82b4076019, 0x920132019, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x6a682800c004000f8078020, 0x76023, 0x361413404e826412a07901e00e006a024, 0x4b815c07103380ec05e026, 0x685025c0ae03700ec060026, 0x3380bc052027, 0x3380dc052027, 0x5480e4052027, 0xd0a679c35c0eb043819c052027, 0x35340c105f819c052027, 0x5481a4052027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0x43819c076028, 0x1a4062029, 0x1c4062029, 0xd4d04a015007903380e006a029, 0x3c80e406a029, 0x3c80e406e029, 0x26c07903380ec06e029, 0x5041680a204c00ec070029, 0x37ada9ad1f89741000610268104070029, 0x3c8104072029, 0x685025c08f043819c076029, 0x290079030812408c029, 0x34819c092029, 0x3881a40ce029, 0x3c81a40ce029, 0x960152029, 0x7602b, 0x1ac07582d41600ad052010007602c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x97006202d, 0x97015a02d, 0x68533ce1ae0d502f81580a9053023810e02e, 0xd0a679c35c0eb054823810e02e, 0xd0a679c35c0be055029810e02e, 0x8b017c0b805b82d015e0a604b024811c02e, 0x66417c0af056029811c02e, 0x70417c0af056029811c02e, 0xd0a679c15c02e, 0x6a6815c02e, 0x6202f, 0x82031, 0x76033, 0x11082f01700b605a8290128034, 0xda03d01780b805a8290128034, 0xda03f41f20b505682a4128034, 0x6a683680f305e02e0148034, 0xd20684c168034, 0x3c81d40aa035, 0xd20684c16c036, 0xd4d690016c036, 0x3c81dc0ce037, 0x16e037, 0x9904b81400600104076038, 0x6f5c1820ae0548298148096034019c076038, 0x690337413405a0260076038, 0x5e00f207603a01a00b0038, 0x5e010007903b01a00b0038, 0x7a03b, 0x7e03b, 0x6a701d20e5054826009003b, 0xdeb81e40ce03b, 0x9e04e021c0ce03b, 0x2e40ce03b, 0xdeb03900ce03b, 0xd603b, 0x3440e203b, 0xe603b, 0x1f00f107482a40f003b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x6a6b37412c05a82a414a03b, 0x33740c105f82f416a03b, 0x1bd608083e418203b, 0x8083e419203b, 0xdc983f81f803b, 0xdeb03f81f803b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x37261c006082f01700a003f01f00f0040, 0xd484001ca0c105c02b410e040, 0x11407002000c105f02e010e040, 0x4001d00c105e02d41520a60520280110040, 0xe004001820b505682a4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0xdeb68fc180040, 0x6a68180040, 0x4081e40c2041, 0x994182041, 0x18a045, 0x18e047, 0x6a68190048, 0x14409e049, 0x1c40a2049, 0x4c825c06001e40b2049, 0x3b01b80d006683101600a0047023011004c, 0x6b1819c04e, 0x6c281a8054, 0x6c281ac056, 0x3c81840b2057, 0x1b2059, 0x7303901c007e03e01c80d4060, 0x26412e0920180060, 0x6e481c0060, 0x2c40e0064, 0xce065, 0x1bc0d2067, 0x1ce067, 0x1d2069, 0x4001e20ec07403401700a90530290110070, 0x6e481e0070, 0x1b9208c83e41b2072, 0x1ea075, 0xf807581f80f8078, 0x1bd607c01f80f8078, 0x1bd60808384182078, 0x1f2079, 0x6bd40fc07c, 0x202081, 0xd8502e0152086, 0x25c112087, 0x264112087, 0x2a4112087, 0x970112087, 0x114838419a0ad054828011c087, 0x25c11e087, 0x2bc11e087, 0xdb02f81700b705902a412c087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x29c12e087, 0x6b82dc12e087, 0x146087, 0x6a01d00b805782a4148087, 0x5b82a414e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x6b832418e087, 0x6b833c18e087, 0x6a6b376087, 0x8801a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0xd403a01700b00548298148088, 0x2b413a08d, 0x33415a08d, 0x8b42020ff050027c12c08e, 0x6b81dc0be05782a814c08e, 0x3534093, 0x5a8274132095, 0xdb03fc1f20b805b829813e096, 0x6d817c0b805b82c814c096, 0x6d81ec0b805b82c814c096, 0x6d81ec0be05c02dc14c096, 0x492098, 0x5e82d415a09d, 0x6082f415a09d, 0x6082f416a09d, 0x8a41f20f207503a41520a2, 0x4420f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x6f5b47e0a3, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x124039416a0a5, 0x6d81ec0be05c02dc1640a6, 0x4b20a8, 0x2c415a0a9, 0x7e02000f9072836016a0a9, 0x7483941920a9, 0x7c83a41920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x7c83c41d20a9, 0x6a81580ab, 0x1d60ab, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x7883b41ca0ad, 0x1620af, 0x6082fc16e0af, 0x1820b1, 0x6c81680b3, 0x1e60b3, 0x4ca0b4, 0xfc03f41f20e807083601700b5, 0x7c83d41ca0b5, 0x7f83e41ee0b7, 0xfc03f41f20e807283841b00b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3fc1ee0bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x3a41ca0c5, 0x3c41a20c9, 0x3c41a20cd, 0x7083741aa0cd, 0x3c41c20d1, 0x3ec0fe07c03dc1cc0d6, 0x8083e41c20d9, 0x8083fc1f20e1, 0x3b41d20e5, 0x4420fe07c83d41e40e5, 0x1e60e5, 0x21d07f03f01e40ea, 0x22307f03f01e40ea, 0x1de0eb, 0x1ee0f3, 0x6f5b47e0f3, 0x4041fe0f7, 0x41a119, 0x42a119, 0x37ae119, 0x408129, 0x41a129, 0x422129, 0x428129, 0x40812d, 0x41212d, 0x41812d, 0x42212d, 0x37ae12d, 0x40a12f, 0x42212f, 0x37ae12f, 0x41a133, 0x408135, 0x412135, 0x41a135, 0x420135, 0x428135, 0x432135, 0x37ae135, 0x40a137, 0x420137, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x41a149, 0x422149, 0x42a149, 0x37ae149, 0x41a179, 0x430179, 0x45a195, 0x438199, 0x440199, 0x450199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4521ab, 0x4521ad, 0x43a1af, 0x4521af, 0x4421b3, 0x4501b3, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4501b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4621c1, 0x4421cb, 0x43a1f7, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x9744b2249, 0x9944ba259, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x4902290e502dc14e0a004401e40ce03b, 0x6f584ba1ae05b823407602e, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0x37241a807282d41520a605202640e0064, 0x37ac1a907883941700ad050026408003b, 0x1bd608083c418203b, 0x15002b00d003b01c00a404c005, 0x1d00d005b82b41520a6052028013209603c819c07602e, 0x97030417e0b7038819c076029, 0x2520b705a82c015a0a60500238110079038819c076019, 0x94034016e0b505802b414c0a405002381100790338100076038, 0x130079038819c076037, 0x5a8280130079038019c08003b, 0x16a0a004b01e40ce03b, 0x5081e40ce03b, 0x16a09803c819c08203b]
def ts : List Step := [⟨0xb503c819c08203b,57,0x9a031a03b40b0808301f803c403a00a3003400480130015027e04ec01c80f600b2022c04b008901c003840cc806a0102024c0c20185030c062005500c9012e060004c0000026c060c0c080a900a402ac0150054005800c803780610074038c06c00dd032e06600508095⟩, ⟨0x4a01780b805b02d41600a4050025011c08c04401c40d003b01c00a404c005,5,0x83002403b4031809a⟩, ⟨0xb504c81e40ce03b,54,0xc7018d019c066c07880a30034009809f813b007203f807b00590116019804b008901c003840498184030a06180c400aa0192025c0c00098000004d802900ab00540150016003200de018401d00e301b003740cb81980142046405a819a030606040548095⟩, ⟨0x5400b505601e40ce03b,37,0xb100fa01fc02e00580320025c000013600a402ac03780e301ba0120020806101fc0258071008a032a06580ce0185030c062005501970330028405a819a030606040548095⟩, ⟨0xb505681e40ce03b,30,0xc9819401c6036006e8197023202d40c181810152041c07d80980090010403080a1012a02680450195032c06680cc019c030a06180c400aa⟩, ⟨0x5a81e40ce03b,6,0xbe019d0226067807d819c⟩, ⟨0x5601e40ce03b,60,0x11a02d802e007c00fe00f801c002700b00180035808f001600d800b8012002a05440a2014a028e04f009c0140027e050406d8076003401cc08980920308025c0c0002a00a800b0019006f033004700328010010e067c0c28186031002a80000136030606040548052015601840508095⟩, ⟨0x4c825c06002e014c0a004c823810e07903b01a008c04101d80e0052018,17,0xc2007802ec06180c400d802440ac8155016e0548063008d030c06200550042⟩, ⟨0x4b812805b826411c0790338104076018,51,0x568048014d0110015406080c4007e010001f003d02be056c03d80180342024807a80970300066008e001001b20384073806400be017803f8058002402040328087033e06140000136030606040548052015601bc03080a1012a06180c400aa⟩, ⟨0x25c09402dc13208e03c819c08203b,20,0x2a20524024800b034406140c301880154000009b0183030202a402900ab00c2028404a819f⟩, ⟨0x70417c0b805b82d014c096,6,0x7c011a02de05ac0b90173⟩, ⟨0x12e04a016e09904701e40ce03b,40,0x2e203e80798137009e02a007e8115016802c40d20018016a068c02880970300000009b018300a402ac037819803400384073806400ca021c0cf8185030202a40308186031002a80508095⟩, ⟨0x9702500b704c81e40ce03b,25,0x1200b0020003f00de034a0610000013603060148055806f00ca021c0cf8185030c06200550181015201840508095⟩, ⟨0x4b80b704c81e40ce03b,61,0x29017c064805d80ce0218043806f80e8023404240b7816302d605ec0ae015e02ba010801f0005001000e00ab8144006a04f809d81a601c202300490097013000a802a002c006401bc0cc011c00ca0040043819f030a06180c400aa000004d80c18181015201480558061034003640508095⟩, ⟨0xb604c81e40ce03b,46,0x73002f031c04380408031019c041800b8025004c051409e815000b2019c044809300e2025c04c002a00a800b0019006f033001940080087033e06140c301880154000009b0183030202a402900ab00c2028404a81a0⟩, ⟨0x2500f104c81e40ce03b,42,0x3480b7003a031c094812b031c0644073010e012e0660070810601300680073806400fe01600088065010e067c0c28000026c060c0c080a900a402ac0378075034e06a003080a1012a06180c400aa⟩, ⟨0x12804c81e40ce03b,56,0x31603b80b5015e0080030400180bd017604300c8809a019c06a406f007f009c017802c00e7021404180be801100c8005004b809800de06600328010010e067c0c28186031002a800001360306060405480ab00c2068006c80e1014200b403a81a70350060004a8052⟩, ⟨0x4c81e40ce03b,68,0x5002f006000bb01d603a809600ba024800ec07c00f9031404680bc016f02ee05ac0ae015e02ba0304021003e00d6001c00280080070055c0a20035027c04ec0d500e1011806a006c80920308032c04b80d400540150016003200de06600328010010e067c0c28186031002a80000136030606040548052015601840508095⟩, ⟨0x11485201ca0e105c02dc15a0a9050026011c08703c81a0076005,15,0x3804a001d01d003700b1818703120354050009f008206180c400aa⟩, ⟨0x1e40ce03b,62,0x2500b6003003e008d017002d806b001380600114004c0638067001801ac032014f0272051409e8156029005300a58068011e010407d81ab03400194043811c033e0660037802a00c2000002800980142040c05581360300025402880320058014802a0183030202a40c20185030c06200550097⟩, ⟨0x37ac1f807c83d01d00e106c02e016a03b,3,0x2a0090811d⟩, ⟨0x1bd6dc966303520f907283841b20b8056826010e07201c0064028008,5,0xad008a010c0968021⟩, ⟨0xdeb6e483f01a907c83a01ca0e105c02dc15a09804380ec070014,16,0x246047c09700a8024006bc04d8041005601400760186031002a80290051⟩, ⟨0x2210fc04001f20e807283601700b7,5,0x11f0260048c0910131⟩, ⟨0x1bd6dc907e01ca0b705682a413008703380ec070014,31,0x4e001981520176014c05280a601ac06c40108044018e06c00b080e8021e027804d80920126025c0d68041005601400760186031002a80290051⟩, ⟨0xdebec281e80e807282e016e0ad054828011c0870120050010005,16,0x25200740778004005c000805c8104022c03a40b2016101d003680850106⟩, ⟨0xdc907e01ca0b705682a4140098047021c0ce03b01c00d4052005,40,0x17e04a8079001d0182031c04d000a009600340670094024e04bc04e010f0366034001a014e03640248041018703120354050009f012e06b401580ec002000140208186031002a806d010a⟩, ⟨0xf107482a40f003b,2,0x88009c⟩, ⟨0x14006000ec052019,5,0x4a016c06180c400aa⟩, ⟨0x1bd70e004a016e0ad034019c07603801a80a4032005,11,0x13400c01b6001605500a70185030c06200550097⟩, ⟨0x22809402dc15a09804381a00ce03b01c00d4052005,12,0x364026005581b7000a01040c30188015400640ba8179⟩, ⟨0x11404a016e09804381a00ce03b01c00d4052005,23,0x2b80528018017006d80048151013c05280a00143028200680dc01750308061404b81ad008206180c400aa⟩, ⟨0x35c1aa09402dc158087034019c07603801a80a4032005,19,0x6d800c015100f401600a00111032000680548184030a06180c400aa01ce05fc0380019⟩, ⟨0xdeb06a016e0ad054821c0ce03b,6,0x8780e8013c026004b81ad⟩, ⟨0x36c0f305f02e016e0a6,3,0x42008d8135⟩, ⟨0x9402dc14009804381a00ce03b01c00d4052005,47,0x6d004e810001fe06f0039007701e005e80b78018017005f8082817602e405cc0db0009001601ac0db8154029c05180dd810a037405a80b4016702c606e4073807001b400640c201850196025c0d68041030c062005500e5⟩, ⟨0x22907c02dc16a0ad054828010e06701d80a4032006,38,0xf018c01c4013c0b900f1009a03b80c9009a019c06d407800a301ce036802880520196025c0760163013a050c0358146030806140c30188015404640db015401a4028004f81ad⟩, ⟨0x9202500a803380e0052005,4,0xea05ec00b0109⟩, ⟨0x11483e016e0b5054828010e06701d80a4032005,13,0x1a028606f8069009f014006100c28186031002a80d68001⟩, ⟨0x24811483e416a0ac054821c0d006701d80e0052005,25,0xe6020e03fc03f8098026c016c02c0143032000680c18181015206100c28186031002a804b817f00e003940b1816a⟩, ⟨0x22905b82d41520a004c021c0d006701d80e0052005,39,0x6c060001d003e039006e00c2018a003c00680bb021a043c03580f002b00518082810a037607040e00163013e028004c809b03080614065809701f601040c301880154000406d00e7⟩, ⟨0x37ae1c009402dc16a0ad05302600d006701d80e0052005,30,0x30020004600c001d0080005e023803f011800b801340db0154028c04e80498071015206100c28097008200ac0c30188015404140df80fb⟩, ⟨0x1f80e006d836812807c82dc15a09804381a00ce03b01c00d0052005,36,0x1ee0088067804f008a048407e01140150021004280380364047808780980156070c082805100a4026c04b8041005603b007381bf01f6021c0c28186031002a80c080a9⟩, ⟨0xfc070036c1b409403e416e09804381a00ce03b01c00d0052005,39,0x1e00b4816602c005840780118022e06d8035810f020e01fc0a88144013001600a0013f0286064000d01c40308025c020817f00e0036807381bf01f6021c0c28186031002a80c080a9⟩, ⟨0x4a016e0a004c021c0d006701d80e0052005,25,0x1a0386050c06901c502f205d40b8016e0384021c0de809f014006040548184030a06180c400aa035a039c0df80fb⟩, ⟨0x66303f012d06482a40ce03b01c00a4032005,16,0x216029800e000b013c0260055814a0286050404d8185030c062005501ad⟩, ⟨0x6f581d00c905682a414c0a404401c00ce03b,10,0x668128014c0458067009e013002ac04b81ad⟩, ⟨0xe004b016e0b505682a410e06903380ec052019,24,0x9a04600db005702a805180e400a30308061404b80ec01b4039c066005d00dc018806500bb00da06180c400aa⟩, ⟨0x8a016e0a904c021c0d206701d80e0052005,23,0x6c804c00ab029c002c01b81c90034071c0bc817503080614020805001d8014802880bb00da06180c400aa⟩, ⟨0x6a016e0ad054829410e06701d80a4032005,8,0x16053808281bb030a06180c400aa⟩, ⟨0x16e0a904c021c0d206701d80e0052005,25,0x107001602600a50143028200680e580f002c60728064006e019806100c280c9012e03ec0208186031002a806d00e7⟩, ⟨0x12805b826010e06701d80e0052005,31,0x7140dc817a02e805bc0b6816302ca05880b001610376006804f014202a8054c0db00a2038c07300c10184030a06b40208186031002a80df80fb⟩, ⟨0x9402dc13006701d80e0052005,6,0x6b81cd037e02a804b80fb⟩, ⟨0x6f5816e0ad054819c08003b,12,0x15a06ec052809e013006b405b01860310035c04b80aa⟩, ⟨0xdeb86a415a0a90338100076034,30,0x9980d1024c049405900b0010c05d00b680e902c4058404f80a0035a02880c1018401ae025c0828114016c021c0c28186031002a80c080a9⟩, ⟨0x7c03c016e0b505682a40ce04001d80a4032006,20,0x16206480ba80ce037c02740d680a2030406100c280d7012e045005b0186031002a80a301cf⟩, ⟨0x1c009703c01780b70338100076029,16,0x324033805880ac013e028004b81ad014402d80c10184030a06180c400aa⟩, ⟨0x2dc15a0a903381000760340148098032006,45,0x5601e8064803c81120268033809900a7010c05a8081010102da05c80ba817303a4043c0e881b501e007400358146039e04500828184019606b40438185030202a408c80b6030c062006d00e701ca035c04b80aa⟩, ⟨0x5b82a413006701d80e4052005,41,0xae02e802900b18162015e03c00878107013c026006981430098006808981d301d8016807380da01ae025c0d680fb0002021c02301810152046405100b6008e01040c10184030a06180c400aa⟩, ⟨0xe004a01780b7054019c08003b01800a4048008,24,0x28c063c02b80ce019401b8012011800b802c405980ac013e028004b81ad014402d80c10184030a06180c400aa⟩]
def os : List (Nat × Nat) := [(410,0xb503c819c08203b), (411,0x4a01780b805b02d41600a4050025011c08c04401c40d003b01c00a404c005), (412,0xb504c81e40ce03b), (413,0x5400b505601e40ce03b), (414,0xb505681e40ce03b), (415,0x5a81e40ce03b), (416,0x5601e40ce03b), (417,0x4c825c06002e014c0a004c823810e07903b01a008c04101d80e0052018), (418,0x4b812805b826411c0790338104076018), (419,0x25c09402dc13208e03c819c08203b), (420,0x70417c0b805b82d014c096), (421,0x12e04a016e09904701e40ce03b), (422,0x9702500b704c81e40ce03b), (423,0x4b80b704c81e40ce03b), (424,0xb604c81e40ce03b), (425,0x2500f104c81e40ce03b), (426,0x12804c81e40ce03b), (427,0x4c81e40ce03b), (428,0x11485201ca0e105c02dc15a0a9050026011c08703c81a0076005), (429,0x1e40ce03b), (430,0x37ac1f807c83d01d00e106c02e016a03b), (431,0x1bd6dc966303520f907283841b20b8056826010e07201c0064028008), (432,0xdeb6e483f01a907c83a01ca0e105c02dc15a09804380ec070014), (433,0x2210fc04001f20e807283601700b7), (434,0x1bd6dc907e01ca0b705682a413008703380ec070014), (435,0xdebec281e80e807282e016e0ad054828011c0870120050010005), (436,0xdc907e01ca0b705682a4140098047021c0ce03b01c00d4052005), (437,0xf107482a40f003b), (438,0x14006000ec052019), (439,0x1bd70e004a016e0ad034019c07603801a80a4032005), (440,0x22809402dc15a09804381a00ce03b01c00d4052005), (441,0x11404a016e09804381a00ce03b01c00d4052005), (442,0x35c1aa09402dc158087034019c07603801a80a4032005), (443,0xdeb06a016e0ad054821c0ce03b), (444,0x36c0f305f02e016e0a6), (445,0x9402dc14009804381a00ce03b01c00d4052005), (446,0x22907c02dc16a0ad054828010e06701d80a4032006), (447,0x9202500a803380e0052005), (448,0x11483e016e0b5054828010e06701d80a4032005), (449,0x24811483e416a0ac054821c0d006701d80e0052005), (450,0x22905b82d41520a004c021c0d006701d80e0052005), (451,0x37ae1c009402dc16a0ad05302600d006701d80e0052005), (452,0x1f80e006d836812807c82dc15a09804381a00ce03b01c00d0052005), (453,0xfc070036c1b409403e416e09804381a00ce03b01c00d0052005), (454,0x4a016e0a004c021c0d006701d80e0052005), (455,0x66303f012d06482a40ce03b01c00a4032005), (456,0x6f581d00c905682a414c0a404401c00ce03b), (457,0xe004b016e0b505682a410e06903380ec052019), (458,0x8a016e0a904c021c0d206701d80e0052005), (459,0x6a016e0ad054829410e06701d80a4032005), (460,0x16e0a904c021c0d206701d80e0052005), (461,0x12805b826010e06701d80e0052005), (462,0x9402dc13006701d80e0052005), (463,0x6f5816e0ad054819c08003b), (464,0xdeb86a415a0a90338100076034), (465,0x7c03c016e0b505682a40ce04001d80a4032006), (466,0x1c009703c01780b70338100076029), (467,0x2dc15a0a903381000760340148098032006), (468,0x5b82a413006701d80e4052005), (469,0xe004a01780b7054019c08003b01800a4048008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 410 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x256929893847b23890b47fc3f31f40ea47503a31cb0e246d63591980c8060e2b214b09d049623f11b08c043821810a87f83dc1d90ac054c24e10207583a41be0de06e83501a60d1066031c18a0b8052028013e09e04b025412808b045022410607103400b0048014 else (if page<2 then 0x4c9263d2f49794b825a52c89614a4a3b91c48e046e22b9142896439a1c909c844418a06d014809401a008ff27f73f81fbcf1677e3be1de4ed27673b19d80eb87593a61d20e206ef333986cbbc5b42d916acace5602a51488a4251b28c9448a0c504281134c98e4b0 else 0x6b6b4459f6cf6679336597ec8c62530d9868c1d60db069830c0c5fbafd57e8be85d0ae7973ab9b5cd2e4171cb895c2ae056fcb7a5bcade16eeb755b92dc56dab6c5b5ada96d2b565a52d25576ab854eaa6d534a9454829f54f4a5651f28f141ea0a504a76538e996)) else (if page<5 then (if page<4 then 0xa6ad20e903480a13cf9e7c93e39efceee7333689b0cd226712d195a4ace5632aa94c4a5a50d28593e49da4eb253929494249b24b92348fe475238911487e43b21c8f6c6e634f19d8c5c5f22f31748afc4e618307882dc13a0490177d43e59e52f0076c3b55d7ee27 else 0xbdbdebaf5b7acbd55e76f37799bc2ddfeef9767bb15d82e83740b9d5cc2e27704b755b3ed9b6aeb445986cc164db135892c4761cb0657debd95e5aef5766bab5c2ae0d6d6b5d5a6ad1567ab37596ac95646b1f58bab7d592ac3539a97d482a3f510a80538e9c54dd) else (if page<6 then 0xcaa654f29d94dca6651728793ac71e33f19b8ccc65e32b1778bac5be2d31658aec5662a314b8a2c4e626b131897c4b6257129893c43e21b109883c3de1bf0d9804c0160070017f1bf75fb6fd97d5be95f46fa17cfbe75f36f997cbbe3df12f837bebdedeeaf737b8 else 0x33a19cece6e71f3839bfcdee6f336b9accd566a732798fcc3e5ff2db96ccb5e5ab2d1967cb365972c9962))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 10, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6522 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 394) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg394 : ∀ k : Fin 4, 6522 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6565 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (394+k.val)-6522) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 398) : 6522 ≤ seedRef (i) ∧ seedRef (i) < 6565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6522) := by
  have h := origin1Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6522 ≤ i) (hi : i < 6565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6522+(i-6522)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6522) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg398 : ∀ k : Fin 12, 6565 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 6609 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (398+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 410) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6609, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs394 : i < 394
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs398 : i < 398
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<6609
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6609 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6609) hj
    change Sat f (wantedMask (i-6609))
    rw [q]
    exact outGood f good _ hj
