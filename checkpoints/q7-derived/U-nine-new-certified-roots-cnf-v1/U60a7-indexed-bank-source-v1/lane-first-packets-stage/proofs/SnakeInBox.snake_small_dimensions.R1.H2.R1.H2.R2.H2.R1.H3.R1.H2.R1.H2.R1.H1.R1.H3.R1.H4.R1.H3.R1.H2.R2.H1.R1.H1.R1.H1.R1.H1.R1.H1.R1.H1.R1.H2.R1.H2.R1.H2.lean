import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x186022009002800c004, 0xa3009002800c004, 0x49802800c004, 0x22c00c004, 0x10e004, 0x1680a404a005, 0xad810c006, 0x3380a404e007, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0xae811400a, 0x9601b007803001680a804800c, 0x5681b405a00d, 0xa703380bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x9902c80e403a01b00cc044012, 0xa903480e405a02a014c084012, 0xb08124012, 0xaa03500e805c02c01540a4014, 0x3c80e4052019, 0x3c81840b2019, 0xae03700f806002e816809801c, 0xb3013801c, 0xb3813c01e, 0xb003800c205e02e01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0xb48144022, 0x5681b405a025, 0x3380bc052027, 0x1c80dc052027, 0x3380dc052027, 0xb403a00f00690330190090028, 0xd402e01600a90530290110028, 0xb60150028, 0x3c80e406e029, 0x4ba02c, 0x3881b409a02d, 0x4be02e, 0xb803c00e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0x7a82d414a035, 0x7a82f416a035, 0x4081e40ea039, 0xba817403a, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0xe004001820be05e02e0160040, 0x4081c40c2041, 0x4081e40c2041, 0xa203100c8054026012008a042, 0xbc8184042, 0xaa03500e805c02c01540a4044, 0xab03580ec05e02c015c0a4046, 0xe403601a00c90630310110048, 0xe503a81b40cc065830811404a, 0xe503a81b40ce065830811404a, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066831011804c, 0xbf819c04e, 0xb0038010006102f01700b0050, 0xe903c81b40d40698308124052, 0xea03d01b80d806a8310128054, 0xea03d01b80d806a8348188054, 0xc101a8054, 0x3c81840b2055, 0x3c81840b2057, 0x3c81dc0ce057, 0x4081e40c2059, 0xc281b405a, 0x4081e40e2061, 0xa401c2061, 0xc501c8064, 0xc581cc066, 0xf403c01d20e60720320150068, 0xf403e01e00e90730390190068, 0xc681d406a, 0x542070, 0x7883bc1d2071, 0xc881e4072, 0x5b827c12e087, 0xd603b01780b005682a814808c, 0x6082e416e099, 0x6c835c192099, 0x7e837419a09d, 0x4b20a8, 0x7c83a41720a9, 0x7483941920a9, 0x4ba0ac, 0x7e830417a0ad, 0x6082fc16e0af, 0x74832418e0c5, 0x7683341960c5, 0x6b833c1920c7, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x77837c19e0cb, 0x7e83741aa0cd, 0x5420f0, 0x37ae129, 0x424145, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x4401a9, 0x4381ad, 0x43c1ad, 0x4341af, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4381c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4341cb, 0x4381cd, 0x43c1cd, 0x4481cd, 0x4441d5, 0x42a213, 0x43a21b, 0x44221f, 0x44a223, 0x45a22b, 0x522258, 0x6d43672317, 0x34a9a3f, 0x3505a6d, 0x3531a83, 0x35b9ac7, 0x3615af5, 0x3671b23, 0x37adbc1, 0x16005, 0x26005, 0x46005, 0x86005, 0x16007, 0x26007, 0x46007, 0x86007, 0x4600b, 0x8600b, 0x46013, 0x86013, 0x86023, 0x11402a005, 0x124012007, 0xa4012005, 0x124012005, 0x4200f, 0x1a009, 0x42009, 0x62009, 0xa2009, 0x62021, 0xa2021, 0x142021, 0x1a2051, 0x3e01d, 0x3a013, 0x3a00b, 0x7601d, 0xb601d, 0x3e013, 0x3e00b, 0x7601f, 0xb601f, 0x76013, 0xb6013, 0x7600b, 0xb600b, 0xb603b, 0x184042019, 0x184082021, 0x4a023, 0x4e023, 0xc405a029, 0x1c406202d, 0x7a03b, 0x7602b, 0x1840a204f, 0x1840a204d, 0x1c40c2051, 0xba05b, 0xbe05b, 0xb6053, 0xb604b, 0xce065, 0xd6065, 0xe6065, 0xca023, 0xd6067, 0xe6067, 0xce023, 0xe606b, 0x1ca065, 0x1bc0ce047, 0x1bc0ce027, 0x19c08e027, 0xfe07d, 0xfa073, 0xfa06b, 0xfa05b, 0xfa03b, 0xfe073, 0xfe06b, 0xfe05b, 0xfe03b, 0xe605b, 0xe603b, 0xd605b, 0xd603b, 0x1860a3, 0x324132089, 0x15608b, 0x19608b, 0x33415a08d, 0x33c15e08f, 0x142089, 0x1a6093, 0x13e09d, 0x13a093, 0x13a08b, 0x17609d, 0x1b609d, 0x13e093, 0x13e08b, 0x17609f, 0x1b609f, 0x176093, 0x17608b, 0x30414209f, 0x3041620ad, 0x17a0bb, 0x18a0c3, 0x1960c3, 0x34419e0c9, 0x34419a0c9, 0x1b60d3, 0x1b60cb, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x1ca0c3, 0x1ca0a3, 0x1d60e7, 0x1e60e7, 0x1ce0a3, 0x1e60eb, 0x1d60c3, 0x1e60c3, 0x3b41d20e5, 0x3d41d20e5, 0x3a41ca0c5, 0x3a41ca0a5, 0x3b41ca0c5, 0x1de0eb, 0x1d60cb, 0x1ea0f3, 0x1fe0fd, 0x1fa0f3, 0x1fa0eb, 0x1fa0db, 0x1fa0bb, 0x1fe0f3, 0x1fe0eb, 0x1fe0db, 0x1fe0bb, 0x1e60db, 0x1e60bb, 0x1d60db, 0x1d60bb, 0x3f41ea0bd, 0x7101c80d40660314184044, 0x7101c80d40640314184044, 0x11600b, 0x12a015, 0x14e027, 0x166033, 0x172039, 0x18e047, 0x192049, 0x1a6053, 0x1b2059, 0x1b605b, 0x1ba05d, 0x1d2069, 0x202081, 0x6e436c6323, 0x6f041fc07e, 0x198e1618aec56e004, 0x69c34862eb, 0x6b1b5322ff, 0x360dadb, 0x6c235b630b, 0x6cd360e315, 0xd7a6b741ac056, 0xdb16c1c636317, 0x337198d, 0x66eb31a2cf, 0x337598f, 0x66f331e2cf, 0x66eb31a2cd, 0xcde663459e2cd, 0x66f331e2cd, 0xcdf663c59e2cd, 0x33cd9bb, 0x67a33762d9, 0x679b3722d3, 0xcf466e45b22d3, 0x33d19bd, 0x67a33762d3, 0xd0b66ec5b22d3, 0x342d9bf, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34d9a41, 0x69b347e2eb, 0x34dda43, 0x69bb4822eb, 0x6a0b4aa2f3, 0x3535a6f, 0x6a6b4da2f3, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x6b235362ff, 0xd636a6419804c, 0x1ac8d4c8bfc19804c, 0x3591a9d, 0xd646a6c19804c, 0x35b5a99, 0x6b73532305, 0x35e9ac9, 0x6bd358e305, 0x3611add, 0x6c2b5ba30b, 0x1b0ad6d8c2c1ac056, 0x3669b09, 0x6cdb612315, 0x366db0b, 0x6ce3616315, 0x6d43646315, 0x36c5b37, 0x6d9366e31b, 0x6d8b66a317, 0xdb26cd4636317, 0x36c9b39, 0x6d9b67231b, 0x6d9366e317, 0xdb36cdc636317, 0x6e4b6ca323, 0x1b92db18c8c1e0070, 0x3725b67, 0x6e536ce323, 0x1b94db28c8c1e0070, 0xdeb6e4c1fc07e, 0x3781b95, 0xde06e4c1f0078, 0x4340c20510248114086, 0x115037817c0a004f825811c01e, 0x8b01fc0fc07903a81b40ba, 0x10f04001fa0f4076037017807c, 0xd4d6a0c190048, 0x6f5c08802400a0030010005, 0x8500e406a0330190084022, 0xd9a6c1c1c0060, 0x6e541f807c, 0xde06e4c1f807c, 0x1b9307e03e00f8078, 0x37adb9107f03f00fc07c, 0x3781b9107e03e00f8078, 0xd20684c16c036, 0x1a6ed1f8bac180040, 0x6f0772a0f3, 0x6f0772a073, 0x5a4043, 0xc586280c3, 0xc58628043, 0x610288084022009002800c004, 0xcdd08681840a200f0070014004, 0xa804b8258, 0x21a061028813e086, 0x3081440650248048014009, 0x12c07002000c105f02e01600a0, 0x12f06b81dc0be05802bc14c08e, 0x198c049022810c05b, 0x33702cf, 0x33702cd, 0x66e859e2cd, 0x6630130018, 0x12c04a00d00300148098048008, 0xcc60aec124086, 0x33180a3, 0xb3859800b, 0x9601620af, 0x663018600a, 0xc58628073, 0x3535a830a4039c18e08703401940a0008, 0x66e013e086, 0x198c049022810c004, 0x116043, 0x116023, 0xcf3027004401f, 0x1a821758b4c08400a, 0x1ac6d4c853019806c0328140094005, 0x67a008601f, 0x186023, 0xd4d00e804601f, 0x6a6b3d02eb166810804400a, 0xdb16c240d4064, 0x6f5b6ce07d, 0x35042f3175810804400a, 0xd4d6a0c2000e106f034018c0c405002640c0048, 0x33cd9ba04f027004401e, 0xcdd663403c01c, 0x6ce417607d, 0x1b94d9c83c81d4067, 0x1b5107f03f01d407c, 0x66e0124004, 0xd4d66ec5d60c2, 0x1b94db28c8c162070, 0x6a680ce05b, 0x372a05b, 0x1b64cc68c6c0ce05b, 0xf703f81de0ea073034415c06e]
def ts : List Step := [⟨0x2a407202d01500a6005,4,0x220484046008e⟩, ⟨0x5700f806002e816809801c,2,0x920016⟩, ⟨0x1da0d40658314094044,11,0x1f803a0078023000e402f010601bc03c807b0108⟩, ⟨0x7101d20d40638314184044,3,0x464082005d⟩, ⟨0x4c80e403a01b00cc044012,2,0x8011d⟩, ⟨0xa841de0e9,3,0x140032004f⟩, ⟨0x1ac07a83b016a0b005682a8118035,3,0x14c016002b⟩, ⟨0x7b81fc0ef073034415c06e,2,0xda8107⟩, ⟨0x3a40f206a034c184092,3,0xfc09080f5⟩, ⟨0x3880e406a034418a044,4,0x1e8046008c80f1⟩, ⟨0x1e80d403c01d20e607203201600a605202200d0028,4,0x440160026804c⟩, ⟨0x19e6cdd0278138022,2,0xcf81aa⟩, ⟨0x1d207903501a60c2,2,0xdf00e2⟩, ⟨0x1b66d858c6c1cc0e4,7,0x308025804a02d405840b00168⟩, ⟨0x4580fe07a83a81b40bd,4,0x2ea045c0780109⟩, ⟨0xde06c2c6360ea07303900f8067,9,0x17c021605b40d681c302c205c402500c2⟩, ⟨0x7602f01700b005682a81520a60520230110028,5,0x7f00d801b80110053⟩, ⟨0x1bc0d6e8c8c6360ea07303900fe067,13,0x17c021a05ac023816402b8057c0e2804a019c0354061015b⟩, ⟨0xde06e4f66e32305881f00e006a,6,0x270164021806c40be0171⟩, ⟨0x372a322,4,0xa206080c18171⟩, ⟨0x6e4c614073,8,0x25005f0088810d008e035c06980cf⟩, ⟨0xc886340db,5,0xc9009c014408a8113⟩, ⟨0xda86c2c6440eb,10,0x4181610096012806380c400a203fc07e00f8⟩, ⟨0x6e4c1e606b,6,0x94017c021e042c06800d4⟩, ⟨0x1910c586280e6,6,0x2500f9018401440258199⟩, ⟨0x6f5b6ce322,9,0xd300a205c0085810a02f8069c0b6808a⟩, ⟨0xd6e8c681e60da,17,0x16102b8020c02381ae0096012806c80d0018c030c027010f021603fc07e80f9⟩, ⟨0xc586280eb,5,0xc20096012807e00f8⟩, ⟨0x1b0b1918c281f806b,17,0xf70094012c0b0816902ce05ac0be01280222011c06c80d401a003180618160⟩, ⟨0x1b0b1918c686140fc,15,0x7440b0816902ce05ac0be012801aa03440238115022001380e90160⟩, ⟨0xd858c8c63430a,6,0x6c8047009c043408601d3⟩, ⟨0xc686140fd,5,0xd9008e0138086810c⟩, ⟨0x37adb091918c281f806b,16,0x1ee0128025815f02ca058c093817e0222011c06c80d401a00318061815e⟩, ⟨0x337005b,7,0x38c00c0017031e064005480ad⟩, ⟨0x1bd6dc883f81f803b,3,0x5f806b00d2⟩, ⟨0xcf366e0044004,6,0xe080e4033606bc0020139⟩, ⟨0xcf366e010c022,11,0x2c0ca00e501c807040cd8139026206580c78190⟩, ⟨0x6d436462f2,6,0x1a8186030a020c0b10089⟩, ⟨0xc586282f2,3,0xd40c30185⟩, ⟨0x372a0db,6,0x67012802f605c40868111⟩, ⟨0x32816c092009,8,0x62c06280010162026404d80af⟩, ⟨0x6f5b72605b,6,0x85017002f8034406a808a⟩, ⟨0xd4d66ec1d603a,4,0x5c06c008b0100⟩, ⟨0x19becc782ec03c01c,5,0x1380030005c07500e6⟩, ⟨0x6a6b3762eb,9,0x1c0346036c09f01b0028805180a5814d⟩, ⟨0x19ba0450078038004,8,0x322006000b80e801c806700d58004⟩, ⟨0xcc7007400c004,9,0x120252000800580a7014c000c0030004⟩, ⟨0x288084022009002800c004,2,0x187⟩, ⟨0x1a9a17580e800c004,15,0x79400081a4034402ac05501e303c804cc0f10144028c052c001814d⟩, ⟨0x66f331e0bb,7,0x29400b8018026e04d007300ea⟩, ⟨0x35340bb009002800c004,22,0xa700350290068c0a3001c030805100a0813d03ce04a40008012000c00100a3814a029a03b00058003⟩, ⟨0x1a9acc68278138013,19,0x53801a814801b6051800e0144028204f409b0018002e02a80530096012a051c0a5014d⟩, ⟨0xd4d02ec00c004,27,0x53801a814801b6051800e0144028204f409b0018002e02ac0538094012607a00f4819c01d803a807300030008051c0a5014d⟩, ⟨0x1a9ad20810800c004,11,0xd180b0015c00d4017014e029605200a681ea⟩, ⟨0xd4d66f331e0ba,10,0x718018002e02b0054002e03c404dc09a0133⟩, ⟨0xd4d00e800c004,3,0xb80f301ea⟩, ⟨0x1a9acde02e800c004,11,0x480948002001602c005701ec03da000c0030004⟩, ⟨0xcdd663413c09c,5,0xa50030005c0990135⟩, ⟨0xd4166ec084022,13,0x14c006a021006d81450038050809f0139028805180a40085⟩, ⟨0x1a8205d810804400a,11,0x5300420035028a06600a101ef038203a807301f0⟩, ⟨0x350598c04e010804400a,15,0x4ec0c80142002e05140540084005c05300d00035003806600ca81f1⟩, ⟨0x1a82175810804400a,5,0xdb003800d40d001a8⟩, ⟨0x35059e6175010804400a,13,0x18f003004ec071801c03e406540d580ac015000b80f88139⟩, ⟨0x337400b,5,0x1e3023402ac053808b⟩, ⟨0xd416798084022,4,0x3e807cc0fa8139⟩, ⟨0x3374023,12,0x2520048003000b000400100cf00950122023409981f5⟩, ⟨0x6a0b3cc022,5,0x13b03b2061004701f6⟩, ⟨0x35059e6,3,0x7e00fb8139⟩, ⟨0x67a3374043,7,0x78c0f201a2033a02480470133⟩, ⟨0x6a0b374022,19,0x6ac05600a8033000b801a81f103f407d40a2014602900524042814c010805140a101f9⟩, ⟨0x3504022,8,0x30807c009f01fb028805180a40085⟩, ⟨0x3505a55,5,0x350346025c0fe014c⟩, ⟨0x1a82,5,0x1fd010805140a101f9⟩, ⟨0x1a98,2,0x4301fe⟩, ⟨0x1ada,2,0xab81ff⟩, ⟨0x1b06,2,0x960200⟩, ⟨0x6d43646023,8,0x1ee012c025008302c4022406280c8⟩, ⟨0xb385980db,5,0xa50030005c07580e7⟩, ⟨0xcc7836c08403b,38,0xc28166006a057c0af015002b60554043815902a202200a68160029405900a3816b028005f009c004e00a204a000c001701b4036006b00d2015802a007380eb021a04440898115⟩, ⟨0x66f331e0db,3,0x80c09b8134⟩, ⟨0x35342eb04f0270084022,10,0xa4814e028a00d40a10198038207bc0fa81e2⟩, ⟨0x67981b6022,4,0x38204e407380eb⟩, ⟨0x6f5b7260db,6,0x67017c02e00434088808a⟩, ⟨0x1a9ad1f83cc08403a,6,0xa4814e005c00d408a0101⟩, ⟨0x35342eb166810804400a,5,0x144028c06940a5814d⟩, ⟨0x35342d31678b3408400a,13,0x148029c051801a8144033004f809b0141028e05280a68191⟩, ⟨0x37ada9a166816c084022,26,0x2701300096049c07f005100380450105817e00300458089010e01d400b810501b2015a02c405900d101aa035c06c8201⟩, ⟨0x1a9a175816c084022,15,0x5140a48142029c04ec01a801c033006540d581e2015202b405881d7⟩, ⟨0x1b35d4d016c084022,29,0x16602d605f002580fe0038082c02700510250006000b81160228044808700ea01cc00b810681b2015202b405880b201a2035406b80d9⟩, ⟨0xcdd0078038013,4,0x6078c048008c⟩, ⟨0x66e003c01c,5,0xe30030005c0c78190⟩, ⟨0x25806c01d80b4048009,5,0xc017402e404e809f⟩, ⟨0x6e576720bb,3,0x5ec0d6010e⟩, ⟨0x353400b,4,0x3da02c0047808b⟩, ⟨0x2d007803581a4090028,4,0x4203180618125⟩, ⟨0x37adb67,4,0x39e05b80b8808a⟩, ⟨0x6cd01c0060,2,0xbd0201⟩, ⟨0x1a9a0a4039c18e08703401940a0008,2,0xcd01fe⟩, ⟨0x6a682000e106f034018c0c405002640c0048,2,0xd481fe⟩, ⟨0x361030b,2,0x968200⟩, ⟨0x6b1819804c,2,0xa981ff⟩, ⟨0xd640bfc19804c,2,0xaa01ff⟩, ⟨0xd63053019806c0328140094005,2,0xd081ff⟩, ⟨0x6a68190048,2,0xbb81fe⟩, ⟨0x3668315,2,0x970201⟩, ⟨0xd850c2c1ac056,2,0xae8200⟩, ⟨0x358c2ff,2,0x9581ff⟩, ⟨0x35b8305,2,0xac01ff⟩, ⟨0x6d88636317,2,0x980201⟩, ⟨0x1bc0db28c8c1f00f007001840b6009,12,0x340120035017203be05bc0b5809e014002f805f81b3⟩, ⟨0x2c00e003c81840b6009,7,0x11800c801a0140027805f00bf⟩, ⟨0x5801c0079030816c0a0020,5,0x460032006805f00bf⟩, ⟨0x6a685d605b,8,0x3f40510106814603ee052c0f1014d⟩, ⟨0x1af4d6e85581ac079033816c0b0046,5,0x45006e04bc05f80c0⟩, ⟨0xdebebd35ba2fe064831c0f206702d81600a000e,9,0xe007a017c113811f017e03040338069⟩, ⟨0xbf829c0ce033816c0a000e,6,0x65800e001e00f405f80c1⟩, ⟨0x19ba09404001ca0c105e02c01500a0034016c08003001680a404c008,13,0x7000fc00c00c4011e000a002800400fa01f602a405680b1⟩, ⟨0x1bd7d7a6b774802fe07483941920c105e026410207903381840b6050,55,0x2000390077031800e002a005c00aa06000a1822700400078066822a045001180930120024a0410012806500d208900a1013b027c008c09e0144028c075c00e00c801f6028405180b401de01680c4806400c0037007982290138089403500490104015c02c8067⟩, ⟨0x1bd7d7a69bb3180fd074839419207903381840b6050,79,0x1700a18180005e0078012011e0326002400280720310020003f007700ea00e002f812f0088048801f022b01e608a406e005b01de06040c900b40166028c050809c044a048007d01250208009402d018900c8018005480ad016202f805f806500ce089003500490104015c0a90159010e0544113013e028a050809d8023027805100a3014b005c043805901d70038032007d8059⟩, ⟨0xd7a6b7731830407e83b01a00cf066832418808c03c81840b204c,16,0xfe01e803b003c00700370031805f032401080978015008601100910120⟩, ⟨0x6f5f3743040e483f41e80ec07283341780a804081e40d005b02c00b4052008,26,0x4c0013006c00b4021000900c600140bb018800fe01f803b007501f403ec05480ad016202f806000d100ca01a005b8126⟩, ⟨0x19bacc604a02000e907283241820bc04481e40ce05b0210100052008,23,0x1400481e50028001c0c9022a01b8038407d8125015e02c406400b7004a03bc02d018900c8018002b8059⟩, ⟨0xdebebd35bb98c06c8324150079034019c0b605801800a4048008,10,0x2a82270324033400a01930012015c0328069⟩, ⟨0x33740ec07282f01600ad05202300b6004,11,0x14c03680dd00fc078c0c400fa01f602a405680b1⟩, ⟨0x6f5f6c9af418a03f41d20e506481e40c205b,82,0x2f8227007003341180193000a08c4117822e00b603bc0c08033024c006c11680df02ac00f405e00bb0148028805b822c0046051409e013e0284051009d81460038052c0da00c802a0012c0ee018602cc048007b80fb024a04080820103020a009402d018900c8018005f00bf03ae013806c80f802aa0194034822400d40124041005700b205480ac815a02bc056c0438151044c00b808700b2⟩, ⟨0x37ae0c403301900b6054026012004802200a0030010005,8,0xcc01f401a017902f0023806b80d9⟩, ⟨0x1bd7d4e0bac4340e506202480de05b02a01300900270120050018008,20,0x29605400a300350288067409f017303100010119801c019802d806500fa01f602a405680b1⟩, ⟨0x68585b221a07282480b6004,11,0x700cf013f02e6062000200fa01f602a405680b1⟩, ⟨0x1bd7de06e4f66c0e907283240c205b,91,0x6ac116813f04520070119808d046a008c004023402360388020004100f8020003f007b00f200f003180df01e801080ab004302440270013000d003a00f811280290054012005e80b802de08c80af815b02b4021c0a90151044c08900a3812a005c04380be01720240032807d8125020404100818061004a01680c4806400c002a405680b2017c02fc06881b300a2035c07c80490104015c02c814f02aa0564044016000ca019c035006b⟩, ⟨0xd370b645a605b,17,0x1910030005c07500e6005c052c0a30144027e04f005480ad0164075c0a3814a⟩, ⟨0x66e817605b,7,0x64400c001701d4039805480ad⟩, ⟨0xde06e4b591a6ecf3e6e82e00e9072832417006102d80d8052027,95,0x5d0029018a01dc018800c018d0322038000b803a01ba015801d805302ec01e8037007800de020403f807e00e601c4038003101be03d002e005b02ac05fc0c08197004c012001901260286009c014002a003c033005e804b02d8049c0b301a602bc056c0438180028c05440a58226005c08e006500f701f403ec09281020208040c082806100b402a405680b201820344091804e01b203e00b5805101ae03e40a28142016e00940c4806400c0015c02c811c⟩, ⟨0x37afbc0dc96b201d20e506481840b6005,63,0xa802400cc017a05fc025816c024e05980d3015e02b6021c0870151005c05380a58148028c051009f0239003e04780c98009000a02dc04d0023046e054009d80350038023804680ca01ee03e807d812500c200940c4806400c0015c02c80b201a2075c02700d901f00554032806b02d6014406b80f9⟩, ⟨0x1b6407282ec0b6004,32,0x12400d40f6814e02a2021c0a4015b028c05780a20166027a012c09b01b4031c006000b80ed01d803a807300f701f402a405680b2009c036407c0004⟩, ⟨0xcdd0078038004,6,0xc88018002e03a407281e3⟩, ⟨0xdebef0366c0e907283240c205b,37,0x23c027c05100a3014b0038054006401dc009605980af815e02b6021c0a88226005c08ec11d016b046c03dc07d80a9015a02c802880d701f2013806c80f802aa05640440160⟩, ⟨0x1b35cf466ec2c012807e03e01ca0a803401840b602d,26,0xb5817d02cc08900258008016e032005b00b50046007009d013e01ee03ec068805101ae03e402700d901f001240410057⟩]
def os : List (Nat × Nat) := [(438,0x2a407202d01500a6005), (439,0x5700f806002e816809801c), (440,0x1da0d40658314094044), (441,0x7101d20d40638314184044), (442,0x4c80e403a01b00cc044012), (443,0xa841de0e9), (444,0x1ac07a83b016a0b005682a8118035), (445,0x7b81fc0ef073034415c06e), (446,0x3a40f206a034c184092), (447,0x3880e406a034418a044), (448,0x1e80d403c01d20e607203201600a605202200d0028), (449,0x19e6cdd0278138022), (450,0x1d207903501a60c2), (451,0x1b66d858c6c1cc0e4), (452,0x4580fe07a83a81b40bd), (453,0xde06c2c6360ea07303900f8067), (454,0x7602f01700b005682a81520a60520230110028), (455,0x1bc0d6e8c8c6360ea07303900fe067), (456,0xde06e4f66e32305881f00e006a), (457,0x372a322), (458,0x6e4c614073), (459,0xc886340db), (460,0xda86c2c6440eb), (461,0x6e4c1e606b), (462,0x1910c586280e6), (463,0x6f5b6ce322), (464,0xd6e8c681e60da), (465,0xc586280eb), (466,0x1b0b1918c281f806b), (467,0x1b0b1918c686140fc), (468,0xd858c8c63430a), (469,0xc686140fd), (470,0x37adb091918c281f806b), (471,0x337005b), (472,0x1bd6dc883f81f803b), (473,0xcf366e0044004), (474,0xcf366e010c022), (475,0x6d436462f2), (476,0xc586282f2), (477,0x372a0db), (478,0x32816c092009), (479,0x6f5b72605b), (480,0xd4d66ec1d603a), (481,0x19becc782ec03c01c), (482,0x6a6b3762eb), (483,0x19ba0450078038004), (484,0xcc7007400c004), (485,0x288084022009002800c004), (486,0x1a9a17580e800c004), (487,0x66f331e0bb), (488,0x35340bb009002800c004), (489,0x1a9acc68278138013), (490,0xd4d02ec00c004), (491,0x1a9ad20810800c004), (492,0xd4d66f331e0ba), (493,0xd4d00e800c004), (494,0x1a9acde02e800c004), (495,0xcdd663413c09c), (496,0xd4166ec084022), (497,0x1a8205d810804400a), (498,0x350598c04e010804400a), (499,0x1a82175810804400a), (500,0x35059e6175010804400a), (501,0x337400b), (502,0xd416798084022), (503,0x3374023), (504,0x6a0b3cc022), (505,0x35059e6), (506,0x67a3374043), (507,0x6a0b374022), (508,0x3504022), (509,0x3505a55), (510,0x1a82), (511,0x1a98), (512,0x1ada), (513,0x1b06), (514,0x6d43646023), (515,0xb385980db), (516,0xcc7836c08403b), (517,0x66f331e0db), (518,0x35342eb04f0270084022), (519,0x67981b6022), (520,0x6f5b7260db), (521,0x1a9ad1f83cc08403a), (522,0x35342eb166810804400a), (523,0x35342d31678b3408400a), (524,0x37ada9a166816c084022), (525,0x1a9a175816c084022), (526,0x1b35d4d016c084022), (527,0xcdd0078038013), (528,0x66e003c01c), (529,0x25806c01d80b4048009), (530,0x6e576720bb), (531,0x353400b), (532,0x2d007803581a4090028), (533,0x37adb67), (534,0x6cd01c0060), (535,0x1a9a0a4039c18e08703401940a0008), (536,0x6a682000e106f034018c0c405002640c0048), (537,0x361030b), (538,0x6b1819804c), (539,0xd640bfc19804c), (540,0xd63053019806c0328140094005), (541,0x6a68190048), (542,0x3668315), (543,0xd850c2c1ac056), (544,0x358c2ff), (545,0x35b8305), (546,0x6d88636317), (547,0x1bc0db28c8c1f00f007001840b6009), (548,0x2c00e003c81840b6009), (549,0x5801c0079030816c0a0020), (550,0x6a685d605b), (551,0x1af4d6e85581ac079033816c0b0046), (552,0xdebebd35ba2fe064831c0f206702d81600a000e), (553,0xbf829c0ce033816c0a000e), (554,0x19ba09404001ca0c105e02c01500a0034016c08003001680a404c008), (555,0x1bd7d7a6b774802fe07483941920c105e026410207903381840b6050), (556,0x1bd7d7a69bb3180fd074839419207903381840b6050), (557,0xd7a6b7731830407e83b01a00cf066832418808c03c81840b204c), (558,0x6f5f3743040e483f41e80ec07283341780a804081e40d005b02c00b4052008), (559,0x19bacc604a02000e907283241820bc04481e40ce05b0210100052008), (560,0xdebebd35bb98c06c8324150079034019c0b605801800a4048008), (561,0x33740ec07282f01600ad05202300b6004), (562,0x6f5f6c9af418a03f41d20e506481e40c205b), (563,0x37ae0c403301900b6054026012004802200a0030010005), (564,0x1bd7d4e0bac4340e506202480de05b02a01300900270120050018008), (565,0x68585b221a07282480b6004), (566,0x1bd7de06e4f66c0e907283240c205b), (567,0xd370b645a605b), (568,0x66e817605b), (569,0xde06e4b591a6ecf3e6e82e00e9072832417006102d80d8052027), (570,0x37afbc0dc96b201d20e506481840b6005), (571,0x1b6407282ec0b6004), (572,0xcdd0078038004), (573,0xdebef0366c0e907283240c205b), (574,0x1b35cf466ec2c012807e03e01ca0a803401840b602d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 438 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x26d130895248a24411f08f6466221907c82e41520110047fc3fb1fd0f4c79c39b1cb0d806be35e1a38ca46422ef1738b845ba2c41618b0455228413589a84ce25311e88e83f81ea0b885842be15e08404101ec0d4065829814a0a304781f80ca0570250124090047 else (if page<2 then 0x587ac39618a9253ea9f14f6a75538a9c14dea63530a97d4bca5d51928b5458a214cba5a52a094949d245d1a086b403a008ffa7fc3ef1f44f8c7793b89db8ec47613ad1c48de46ed32f18d8b9e5c92de9674b2058b2c39608ab454728e144ca044ff27713a49d04e6 else 0x6f0377dbbcdda6ebb741b9adc96e3b705b80dbf6df3685b40d9f6cf3675b38d9b6cd3665b30d976cb3655b28d8f6c6b629b12d886c3b619b04d7f6b33595ac6d566a6352da94d496a43519a8ad446a1b509a82d4069fb4eda44d18687b4099fccf56012ca5624b10)) else (if page<5 then (if page<4 then 0x7633b15d86ec2760bb01d7eebe75ebaf1d76eb37583ab5d56ea77513a49cf6e7973c39ddcece7573a39cdce4e7173839bdccae5b72ab949ca2e4d71f3875c38e1b70d3865c30e1770b3855c28e137093845c10e0570237c9bd8deb6f4b7a1bcede56f2378dbc4de1 else 0x86a434e1a30d0867c33a19b0c6862c3121870c2860c2fa17b03680f403a01700a802c005fdefb77d7bd95ebcf5c7adbd69eaef557aa3d3de9af4b7a3bd19e86f4277e3bd1de6ef2778bbc1ddeeee776bbb1dd6eea774bba1dc8ee2770bb45d9eece766bb31d92ec7) else (if page<6 then 0x908c84241f20e906c81a3b51b28d4465e3291768a1c4be25b12a894449a24b124891448223f11e88ec47223711a88cc45e225111887c43a215109884441a20910388144021fd0fd87e43ee1f50f887bc3d61e70f287843ba1d90ea87443921c10dc86cc3621ad0d5 else 0x25bb2d79694b425992c8962caee5732b4956cab255529d94e4a6e52d293948ca4251d28c945ca1e50d28494049e24ef27393949c64e126f935c9a24cb264931c97e49724a923c90a481234918c8c245f22d91648ae44321a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg128 : ∀ k : Fin 11, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 139) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg139 : ∀ k : Fin 64, 3390 ≤ seedRef (139+k.val) ∧ seedRef (139+k.val) < 3790 ∧ seedMask (139+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (139+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg203 : ∀ k : Fin 57, 3390 ≤ seedRef (203+k.val) ∧ seedRef (203+k.val) < 3790 ∧ seedMask (203+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (203+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 139 ≤ i) (hi : i < 260) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh203 : i<203
  · have h := origin1Pg139 ⟨i-139,by omega⟩
    rw [show 139+(i-139)=i by omega] at h
    exact h
  · have h := origin1Pg203 ⟨i-203,by omega⟩
    rw [show 203+(i-203)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg260 : ∀ k : Fin 45, 3790 ≤ seedRef (260+k.val) ∧ seedRef (260+k.val) < 4190 ∧ seedMask (260+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (260+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 260 ≤ i) (hi : i < 305) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg260 ⟨i-260,by omega⟩
  rw [show 260+(i-260)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg305 : ∀ k : Fin 64, 4190 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 4590 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (305+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg369 : ∀ k : Fin 9, 4190 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 4590 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (369+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 378) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  by_cases hh369 : i<369
  · have h := origin3Pg305 ⟨i-305,by omega⟩
    rw [show 305+(i-305)=i by omega] at h
    exact h
  · have h := origin3Pg369 ⟨i-369,by omega⟩
    rw [show 369+(i-369)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg378 : ∀ k : Fin 60, 4590 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 4839 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (378+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 438) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4839, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs260 : i < 260
  · by_cases hs139 : i < 139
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
  · by_cases hs305 : i < 305
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs378 : i < 378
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
theorem osLen : os.length = 137 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 64, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg128 : ∀ k : Fin 9, wantedMask (128+k.val)=outMask (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<137) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · by_cases hh128 : i<128
    · have h := outPg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
    · have h := outPg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<137) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<4839
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4839 < 137 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4839) hj
    change Sat f (wantedMask (i-4839))
    rw [q]
    exact outGood f good _ hj
