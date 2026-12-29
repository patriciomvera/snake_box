import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x2, 0xd7c6ad009400a003, 0xd7d6ad809400a003, 0xdda6b1020c016003, 0xddb6b1820c016003, 0xdda6bd020c046003, 0xddb6bd820c046003, 0xdde6ad021c106003, 0xddf6ad821c106003, 0x61028812408a0430210084022009002800c004, 0xad0108004, 0x82021008802400a0030010005, 0xc403201500980448218108008, 0xdf26b1026c03600b, 0xdf36b1826c03600b, 0x8e811600b, 0xc6033015809c046822810800c, 0xaf011800c, 0xca02d013809804a8248108014, 0xca035013809804a8248108014, 0xca035016809804a8248108014, 0xca035016809c04a8248108014, 0x91012a015, 0x91812e017, 0x1a, 0xdb46b9017403a01b, 0xdb56b9817403a01b, 0xdf66b9027c13601b, 0xdf76b9827c13601b, 0x93813e01f, 0xe3a6bd038c0c6023, 0xe3b6bd838c0c6023, 0xd202d01580a80528288108024, 0xd203901580a80528288108024, 0xd203901680a80528288108024, 0xd203901680ac0528288108024, 0xd7e6be00a404e025, 0xd7f6be80a404e025, 0x95014a025, 0xdba6bf019c0c6027, 0xdbb6bf819c0c6027, 0x95814e027, 0x96815602b, 0xb7015802c, 0xb7815c02e, 0xd803c01800b105702b0150030, 0x988166033, 0x99816e037, 0x9a0172039, 0x9b017a03d, 0x9b817e03f, 0x9c8186043, 0xe203501980c80628308108044, 0xe203901980c80628308108044, 0xe203901a80c80628308108044, 0xe203901a80cc0628308108044, 0x9d018a045, 0x9d818e047, 0xa803400e00600288138098048, 0x9e0192049, 0x9e819604b, 0xbf019804c, 0xa081a6053, 0xa101aa055, 0xc181ac056, 0xa181ae057, 0xa201b2059, 0xa281b605b, 0xdb66da01840be05d, 0xdb76da81840be05d, 0xa301ba05d, 0xdd26db01fc0f605f, 0xdd36db81fc0f605f, 0xa381be05f, 0x62, 0xe3a6e5038c0e6063, 0xe3b6e5838c0e6063, 0xe3c6dd03941c6063, 0xe3d6dd83941c6063, 0xa601d2069, 0xa701da06d, 0xa781de06f, 0xc801e0070, 0xe526e503ec0f6073, 0xe536e583ec0f6073, 0xa881e6073, 0xc901e8074, 0xa901ea075, 0xc981ec076, 0xa981ee077, 0xca01f0078, 0xaa01f2079, 0x7a, 0x7d83ac17607b, 0x7d83cc17607b, 0x7e83ec17607b, 0x7f83ec17607b, 0x7d83ac1b607b, 0x7d83cc1b607b, 0x7e83ec1b607b, 0x7f83ec1b607b, 0x7e83ec1d607b, 0x7f83ec1d607b, 0x7e83ec1e607b, 0x7f83ec1e607b, 0x7f83f41f607b, 0xe546e903f41f607b, 0xe556e983f41f607b, 0xcb81fc07e, 0xac0202081, 0x82, 0xdf26ed026c126083, 0xdf36ed826c126083, 0xe3a6ed038c186083, 0xe3b6ed838c186083, 0x85, 0xe206ef032418e087, 0xe216ef832418e087, 0x9a, 0xe186fb030417e09f, 0xe196fb830417e09f, 0x72838c18a0a5, 0x7483941c60a5, 0x7683941c60a5, 0x7a83941c60a5, 0x73838c18e0a7, 0x74839c1c60a7, 0x77839c1c60a7, 0x7b839c1c60a7, 0x7d83ac1c60ab, 0x7d83cc1c60b3, 0xfd03f81f80fb07903a81b40ba, 0xe5470c03f41820bd, 0xe5570c83f41820bd, 0x7e83ec1ba0bd, 0x7e83ec1da0bd, 0x7e83ec1ea0bd, 0x8083f41f60bd, 0x7f83ec1be0bf, 0x7f83ec1de0bf, 0x7f83ec1ee0bf, 0x8083fc1f60bf, 0xe3c71003941920c5, 0xe3d71083941920c5, 0x7483941c60c5, 0x7683941c60c5, 0x7a83941c60c5, 0x74839c1c60c7, 0x77839c1c60c7, 0x7b839c1c60c7, 0x7d83ac1c60cb, 0x7d83cc1c60d3, 0x7e83ec1da0dd, 0x7e83ec1ea0dd, 0x8083f41f60dd, 0x7f83ec1de0df, 0x7f83ec1ee0df, 0x8083fc1f60df, 0xe2, 0x7a83b41ca0e3, 0x7783a41ce0e3, 0x7b83a41ce0e3, 0x7b83bc1ce0e3, 0x7d83b41d60e3, 0x7d83bc1d60e3, 0xe5271d03ec1d60e3, 0xe5371d83ec1d60e3, 0x7d83d41e60e3, 0x7d83dc1e60e3, 0x7e83ec1ea0ed, 0x8083f41f60ed, 0x7f83ec1ee0ef, 0x8083fc1f60ef, 0x8083f41f60f5, 0x8083fc1f60f7, 0xfa, 0x408151, 0x418151, 0x44c1b1, 0x4581b1, 0x23b, 0x245, 0x247, 0x24f, 0x255, 0x257, 0x25b, 0x263, 0x267, 0x269, 0x26d, 0x26f, 0x273, 0x275, 0x277, 0x279, 0x27b, 0x283, 0x285, 0x287, 0x289, 0x28b, 0x28d, 0x28f, 0x299, 0x29d, 0x29f, 0x2a3, 0x2a5, 0x2a7, 0x2a9, 0x2b1, 0x32342b5, 0x64cb2362b7, 0x7a42b9, 0x2ce02b9, 0xff07a62bb, 0x65232622bb, 0x652b2662bb, 0x328c2bb, 0x5a22ce22bd, 0x2d0c2bd, 0x5a7ad0e2bf, 0x5a82d122bf, 0x12788ea2c3, 0x65e32c22c3, 0x5ad2d3a2c5, 0x5b2ad662c7, 0x5b32d6a2c7, 0x66432f22c9, 0x668b3162cd, 0x66a33222cd, 0x1640ace2cf, 0x16e8b222d1, 0x5bdadbe2d1, 0x1790b762d3, 0x675b37e2d3, 0x5c3adee2d5, 0x5c4adf62d5, 0x5caae262d7, 0x67ab3a62d9, 0x67b33aa2d9, 0x5cf2e4a2db, 0x67f33ca2dd, 0x67fb3ce2dd, 0x68033d22dd, 0x684b3f62df, 0x68533fa2df, 0x685b3fe2df, 0x1bf8daa2e1, 0x5d42e722e1, 0x5d4ae762e1, 0x5d52e7a2e1, 0x68a34222e5, 0x68bb42e2e5, 0x68fb44e2e7, 0x1e80eee2e9, 0x5dfaece2e9, 0x5e1aede2e9, 0x695347a2eb, 0x696b4862eb, 0x697348a2eb, 0x1fc8f922ed, 0x2070fe62ef, 0x211903a2f1, 0x21c108e2f3, 0x6a234e22f3, 0x5f0af562f5, 0x5f22f622f5, 0x6a7b50e2f9, 0x5fbafae2fb, 0x6ac35322fd, 0x6acb5362fd, 0x6ad353a2fd, 0x6b1b55e2ff, 0x26292c2301, 0x6012fda301, 0x601afde301, 0x6b83592305, 0x6bcb5b6307, 0x6bd35ba307, 0x6bdb5be307, 0x28b1406309, 0x60eb046309, 0x295945a30b, 0x6c235e230b, 0x6c3b5ee30b, 0x618b09630f, 0x619309a30f, 0x6cd363a315, 0x6cf364a315, 0x6d2b666317, 0x6d4b676317, 0x2dc168e319, 0x62330ea319, 0x2e696e231b, 0x6d8b69631b, 0x6da36a231b, 0x2fb178631f, 0x62eb14631f, 0x630315231f, 0x6deb6c6321, 0x6df36ca321, 0x6dfb6ce321, 0x30f982a323, 0x6e436f2323, 0x6e5b6fe323, 0x634b176325, 0x635317a325, 0x63a31a2327, 0x63ab1a6327, 0x63b31aa327, 0x6ea3722329, 0x6eab726329, 0x6eb372a329, 0x34219be32d, 0x6efb74e32d, 0x6f0b75632d, 0x6f5b77e32f, 0x6f6378232f, 0x645b1fe331, 0x6463202331, 0x8483fd, 0x898425, 0x8e844d, 0x98c49f, 0x9dc4c7, 0xa2c4ef, 0xa7c517, 0xacc53f, 0xc185e5, 0xc6860d, 0xcb8635, 0xd0865d, 0xd58685, 0xda86ad, 0xe4c6ff, 0xe9c727, 0xeec74f, 0xf907a1, 0x1130871, 0x1180899, 0x11d08c1, 0x12208e9, 0x1270911, 0x12c0939, 0x136498b, 0x13b49b3, 0x14049db, 0x14fca57, 0x154ca7f, 0x159caa7, 0x15ecacf, 0x163caf7, 0x168cb1f, 0x1784b9b, 0x1828bed, 0x18ccc3f, 0x191cc67, 0x196cc8f, 0x19bccb7, 0x1a60d09, 0x1ab0d31, 0xd59, 0x2d0d671, 0x2d39687, 0x2d3d689, 0x2d6969f, 0x2d6d6a1, 0x2d916b3, 0x2d956b5, 0x2d996b7, 0x2dbd6c9, 0x2dc16cb, 0x2dc56cd, 0x2de96df, 0x2ded6e1, 0x2e196f7, 0x2e51713, 0x2e71723, 0x2e79727, 0x2e8172b, 0x2ecd751, 0x2ed1753, 0x2f39787, 0x2f55795, 0x2f817ab, 0x2f917b3, 0x2fad7c1, 0x2fbd7c9, 0x2fd97d7, 0x2fdd7d9, 0x30a183b, 0x30bd849, 0x30c184b, 0x30c584d, 0x30c984f, 0x30cd851, 0x30e985f, 0x30ed861, 0x30f1863, 0x30f5865, 0x30f9867, 0x312587d, 0x314588d, 0x31a18bb, 0x31ad8c1, 0x31d18d3, 0x31d58d5, 0x31d98d7, 0x31fd8e9, 0x32018eb, 0x32058ed, 0x3231903, 0x1919, 0x326191b, 0x328d931, 0x3291933, 0x32b9947, 0x32bd949, 0x32c194b, 0x32ed961, 0x3315975, 0x331d979, 0x334198b, 0x334d991, 0x337d9a9, 0x33d59d5, 0x33d99d7, 0x33f59e5, 0x34019eb, 0x34059ed, 0x34219fb, 0x342da01, 0x3431a03, 0x344da11, 0x345da19, 0x3479a27, 0x3489a2f, 0x34b5a45, 0x34e1a5b, 0x34e5a5d, 0x3511a73, 0x353da89, 0x355da99, 0x3569a9f, 0x3589aaf, 0x3595ab5, 0x35c1acb, 0x35e1adb, 0x35edae1, 0x360daf1, 0x3639b07, 0x3649b0f, 0x3665b1d, 0x3695b35, 0x36a5b3d, 0x36d1b53, 0x36f1b63, 0x36fdb69, 0x374db91, 0x3759b97, 0x377dba9, 0x3785bad, 0x37b1bc3, 0x1bd9, 0x6081840a2049022810c084]
def ts : List Step := [⟨0x3a41ca0c5,2,0x48009e⟩, ⟨0x3a41ca0a5,2,0x3d009e⟩, ⟨0x3d41da0e5,2,0x4f809e⟩, ⟨0x3b41ca0c5,2,0x48809e⟩, ⟨0x3b41ca0a5,2,0x3d809e⟩, ⟨0x3d41ca0c5,2,0x49009e⟩, ⟨0x3d41ca0a5,2,0x3e009e⟩, ⟨0x39418a0a5,2,0x3c809e⟩, ⟨0x3bc1d20e7,2,0x50009e⟩, ⟨0x3dc1d20e7,2,0x50809e⟩, ⟨0x3a41ce0c7,2,0x49809e⟩, ⟨0x3a41ce0a7,2,0x3f009e⟩, ⟨0x3dc1de0e7,2,0x51009e⟩, ⟨0x3bc1ce0c7,2,0x4a009e⟩, ⟨0x3bc1ce0a7,2,0x3f809e⟩, ⟨0x3dc1ce0c7,2,0x4a809e⟩, ⟨0x3dc1ce0a7,2,0x40009e⟩, ⟨0x39c18e0a7,2,0x3e809e⟩, ⟨0x1da0eb,3,0x28c057809e⟩, ⟨0x1de0eb,3,0x290057809e⟩, ⟨0x1d60cb,3,0x258057809e⟩, ⟨0x1d60ab,3,0x204057809e⟩, ⟨0x1ea0f3,3,0x29c057809e⟩, ⟨0x1ee0f3,3,0x2a0057809e⟩, ⟨0x1e60d3,3,0x25c057809e⟩, ⟨0x1e60b3,3,0x208057809e⟩, ⟨0x1fe0fd,3,0x1a4057805c⟩, ⟨0x1fa0f3,3,0x19c057805c⟩, ⟨0x1fa0eb,3,0x194057805c⟩, ⟨0x1fa0db,3,0x18c057805c⟩, ⟨0x1fa0bb,3,0x17c057805c⟩, ⟨0x1fe0f3,3,0x1a0057805c⟩, ⟨0x1fe0eb,3,0x198057805c⟩, ⟨0x1fe0db,3,0x190057805c⟩, ⟨0x1fe0bb,3,0x180057805c⟩, ⟨0x1e60db,3,0x188057805c⟩, ⟨0x1e60bb,3,0x178057805c⟩, ⟨0x1d60db,3,0x184057805c⟩, ⟨0x1d60bb,3,0x174057805c⟩, ⟨0x7e81fc0fc07903a81b40ba,2,0x4180af⟩, ⟨0x4041fa0f5,2,0x5680af⟩, ⟨0x4041fa0ed,2,0x5500af⟩, ⟨0x4041fa0dd,2,0x4d00af⟩, ⟨0x4041fa0bd,2,0x4480af⟩, ⟨0x3f41ea0ed,2,0x5480af⟩, ⟨0x3f41ea0dd,2,0x4c80af⟩, ⟨0x3f41ea0bd,2,0x4400af⟩, ⟨0x3f41da0dd,2,0x4c00af⟩, ⟨0x3f41da0bd,2,0x4380af⟩, ⟨0x3f41ba0bd,2,0x4300af⟩, ⟨0x4041fe0f7,2,0x5700af⟩, ⟨0x4041fe0ef,2,0x5600af⟩, ⟨0x4041fe0df,2,0x4e80af⟩, ⟨0x4041fe0bf,2,0x4680af⟩, ⟨0x3fc1ee0ef,2,0x5580af⟩, ⟨0x3fc1ee0df,2,0x4e00af⟩, ⟨0x3fc1ee0bf,2,0x4600af⟩, ⟨0x3fc1de0df,2,0x4d80af⟩, ⟨0x3fc1de0bf,2,0x4580af⟩, ⟨0x3fc1be0bf,2,0x4500af⟩, ⟨0x568004,2,0x50073⟩, ⟨0xd31,2,0xb5016b⟩, ⟨0xd09,2,0xb48210⟩, ⟨0x376dac600b,3,0x100370000⟩, ⟨0x3769ac400b,3,0xc0370000⟩, ⟨0x376daf6023,3,0x180370000⟩, ⟨0x3769af4023,3,0x140370000⟩, ⟨0x6beb56c04a005,2,0x10000⟩, ⟨0x6be356804a005,2,0x8000⟩, ⟨0x37cdac600b,3,0x3803b0018⟩, ⟨0x37c9ac400b,3,0x3403b0018⟩, ⟨0x6dab5cc0ba01d,2,0xd0018⟩, ⟨0x6da35c80ba01d,2,0xc8018⟩, ⟨0x38edb96073,3,0x13004f004a⟩, ⟨0x38e9b94073,3,0x12c04f004a⟩, ⟨0x38edaf6023,3,0x7c04f004a⟩, ⟨0x38e9af4023,3,0x7804f004a⟩, ⟨0x6ddb5fc0ce027,2,0x14004a⟩, ⟨0x6dd35f80ce027,2,0x13804a⟩, ⟨0x394db96073,3,0x150057805c⟩, ⟨0x3949b94073,3,0x14c057805c⟩, ⟨0x6e9b6dc0fe05f,2,0x24005c⟩, ⟨0x6e936d80fe05f,2,0x23805c⟩, ⟨0x377dab6087,3,0x200370000⟩, ⟨0x3779ab4087,3,0x1c0370000⟩, ⟨0x37cdbb6093,3,0x1c003b006e⟩, ⟨0x37c9bb4093,3,0x1bc03b006e⟩, ⟨0x37ddae609f,3,0x7003b0018⟩, ⟨0x37d9ae409f,3,0x6c03b0018⟩, ⟨0x38edbb60c3,3,0x1c804f006e⟩, ⟨0x38e9bb40c3,3,0x1c404f006e⟩, ⟨0x38f5b760e5,3,0x13804f004a⟩, ⟨0x38f1b740e5,3,0x13404f004a⟩, ⟨0x394dc760eb,3,0x298057809e⟩, ⟨0x3949c740eb,3,0x294057809e⟩, ⟨0x3955ba60fd,3,0x1ac057805c⟩, ⟨0x3951ba40fd,3,0x1a8057805c⟩, ⟨0x1903,2,0xce819e⟩, ⟨0x18ed,2,0xce0234⟩, ⟨0x18d7,2,0xcc8235⟩, ⟨0x18c1,2,0xcb0236⟩, ⟨0x1bc3,2,0xe801d1⟩, ⟨0x1bad,2,0xe78238⟩, ⟨0x1b97,2,0xe68239⟩, ⟨0x41008802400a0030010005,2,0x58073⟩, ⟨0x3040c20510248114086,2,0xe90073⟩, ⟨0x6201900a804c022410c008,2,0x60073⟩, ⟨0x6301980ac04e023411400c,2,0x80073⟩, ⟨0x6501a80b404e0254124014,2,0xa8073⟩, ⟨0x6501a80b404c0254124014,2,0xa0073⟩, ⟨0x6501a809c04c0254124014,2,0x98073⟩, ⟨0x65016809c04c0254124014,2,0x90073⟩, ⟨0x6901c80b40560294144024,2,0x118073⟩, ⟨0x6901c80b40540294144024,2,0x110073⟩, ⟨0x6901c80ac0540294144024,2,0x108073⟩, ⟨0x6901680ac0540294144024,2,0x100073⟩, ⟨0x7101c80d40660314184044,2,0x1b8073⟩, ⟨0x7101c80d40640314184044,2,0x1b0073⟩, ⟨0x7101c80cc0640314184044,2,0x1a8073⟩, ⟨0x7101a80cc0640314184044,2,0x1a0073⟩, ⟨0x11600b,2,0x780b4⟩, ⟨0x12a015,2,0xb00b5⟩, ⟨0x12e017,2,0xb80b6⟩, ⟨0x13e01f,2,0xe80b7⟩, ⟨0x14a025,2,0x1300b8⟩, ⟨0x14e027,2,0x1480b9⟩, ⟨0x15602b,2,0x1500ba⟩, ⟨0x166033,2,0x1700bb⟩, ⟨0x16e037,2,0x1780bc⟩, ⟨0x172039,2,0x1800bd⟩, ⟨0x17a03d,2,0x1880be⟩, ⟨0x17e03f,2,0x1900bf⟩, ⟨0x186043,2,0x1980c0⟩, ⟨0x18a045,2,0x1c00c1⟩, ⟨0x18e047,2,0x1c80c2⟩, ⟨0x192049,2,0x1d80c3⟩, ⟨0x19604b,2,0x1e00c4⟩, ⟨0x1a6053,2,0x1f00c5⟩, ⟨0x1aa055,2,0x1f80c6⟩, ⟨0x1ae057,2,0x2080c7⟩, ⟨0x1b2059,2,0x2100c8⟩, ⟨0x1b605b,2,0x2180c9⟩, ⟨0x1ba05d,2,0x2300ca⟩, ⟨0x1be05f,2,0x2480cb⟩, ⟨0x1d2069,2,0x2780cc⟩, ⟨0x1da06d,2,0x2800cd⟩, ⟨0x1de06f,2,0x2880ce⟩, ⟨0x1e6073,2,0x2a80cf⟩, ⟨0x1ea075,2,0x2b80d0⟩, ⟨0x1ee077,2,0x2c80d1⟩, ⟨0x1f2079,2,0x2d80d2⟩, ⟨0x202081,2,0x3680d3⟩, ⟨0x3081440920450218084022009002800c004,2,0x48073⟩, ⟨0x19be32d,2,0x9d8211⟩, ⟨0x315231f,2,0x960237⟩, ⟨0x31aa327,2,0x9b8235⟩, ⟨0x3202331,2,0xa0819e⟩, ⟨0x36fe323,2,0x99023a⟩, ⟨0x372a329,2,0x9d0239⟩, ⟨0x375632d,2,0x9e8238⟩, ⟨0x378232f,2,0x9f81d1⟩, ⟨0x3234004,2,0x10780d4⟩, ⟨0xff05762b9,2,0x6b00d8⟩, ⟨0x10905762b9,2,0xa10275⟩, ⟨0x11305762b9,2,0xa18276⟩, ⟨0x11d05762b9,2,0xa20277⟩, ⟨0x24f0b0c5762b9,2,0x13c00e0⟩, ⟨0x2630b0c5762b9,2,0xa28279⟩, ⟨0x2770b0c5762b9,2,0xa3027a⟩, ⟨0x28b0b0c5762b9,2,0xa3827b⟩, ⟨0x29f0b0c5762b9,2,0xa4027c⟩, ⟨0x2b30b0c5762b9,2,0xa4827d⟩, ⟨0x5901678b0c5762b9,2,0x74027e⟩, ⟨0xb742d11678b0c5762b9,2,0x74827f⟩, ⟨0x17905a62d11678b0c5762b9,2,0x758280⟩, ⟨0xc685e5,2,0xa5014b⟩, ⟨0xcb85e5,2,0x141014c⟩, ⟨0xd085e5,2,0x141814d⟩, ⟨0xd585e5,2,0x142014e⟩, ⟨0xda85e5,2,0x142814f⟩, ⟨0x1bf8bca2e1,2,0x14300f9⟩, ⟨0x1c98bca2e1,2,0xa80287⟩, ⟨0x1d38bca2e1,2,0xa88288⟩, ⟨0x1dd8bca2e1,2,0xa90289⟩, ⟨0x3d017945d22e1,2,0x1450100⟩, ⟨0x3e417945d22e1,2,0xa9828b⟩, ⟨0x7f22f28bb45d22e1,2,0x83028c⟩, ⟨0x10385e51778bb45d22e1,2,0x83828d⟩, ⟨0x2118bca2f11778bb45d22e1,2,0x84028e⟩, ⟨0x226108e2f3,2,0xaa0109⟩, ⟨0x11d0899,2,0xaa8156⟩, ⟨0x1220899,2,0x1488157⟩, ⟨0x1270899,2,0x1490158⟩, ⟨0x12c0899,2,0x1498159⟩, ⟨0x2629132301,2,0x14a0113⟩, ⟨0x13b498b,2,0xad015b⟩, ⟨0x140498b,2,0x14b015c⟩, ⟨0x28b1316309,2,0x14b811a⟩, ⟨0x29f945a30b,2,0xae811c⟩, ⟨0x2a9945a30b,2,0xaf0299⟩, ⟨0x2b3945a30b,2,0xaf829a⟩, ⟨0x2bd945a30b,2,0xb0029b⟩, ⟨0x2c7945a30b,2,0xb0829c⟩, ⟨0x2dc163e319,2,0xb10125⟩, ⟨0x5cd2c7c636319,2,0x14f0127⟩, ⟨0x5e12c7c636319,2,0xb1829f⟩, ⟨0xbec58f8c7c636319,2,0x9502a0⟩, ⟨0x30f97da323,2,0xb20130⟩, ⟨0x31997da323,2,0xb282a2⟩, ⟨0x32397da323,2,0xb302a3⟩, ⟨0x32d97da323,2,0xb382a4⟩, ⟨0x33797da323,2,0xb402a5⟩, ⟨0x2dbd6b3,2,0xb88174⟩, ⟨0x62330be319,2,0xc70126⟩, ⟨0x62eb11a31f,2,0xca012b⟩, ⟨0x63a3176327,2,0xca8135⟩, ⟨0x645b1d2331,2,0xcd0140⟩, ⟨0x65832662bb,2,0xd200da⟩, ⟨0x66fb3222cd,2,0xd500e7⟩, ⟨0x67b337e2d3,2,0xd600ec⟩, ⟨0x34319ed,2,0xd781b2⟩, ⟨0x345d9ed,2,0x15781b4⟩, ⟨0x69cb48a2eb,2,0xdc8105⟩, ⟨0x6a2348a2eb,2,0xdd02b1⟩, ⟨0x6d4b64a315,2,0xe40122⟩, ⟨0x6e436c6323,2,0xe50131⟩, ⟨0x6efb72232d,2,0xe6013c⟩, ⟨0x10203400e00600288138098048,2,0x58003a⟩, ⟨0x10603400e00600288138098048,2,0x58803a⟩, ⟨0x11303c01800b105702b0150030,2,0x59002d⟩, ⟨0x11603c01800b105702b0150030,2,0x59802d⟩, ⟨0x5a1811800c,2,0x6e8011⟩, ⟨0xb4459c411800c,2,0x880dc⟩, ⟨0x6f041fc07e,2,0x139806c⟩, ⟨0xdeb6efc1fc07e,2,0x36013e⟩, ⟨0x44c17945e62f11778bb45d22e1,2,0x148028f⟩, ⟨0x5162264612301,2,0x14a8298⟩, ⟨0x17d8a2d18f8c6c63230b,2,0x14e82a1⟩, ⟨0x337945a32318f8c6c63230b,2,0x15302c0⟩, ⟨0x2d0c2b9,2,0x6b816c⟩, ⟨0xb440ae411800c,2,0x6b82bb⟩, ⟨0xb4f0ae411800c,2,0xb702c3⟩, ⟨0x16a015f8ae411800c,2,0x6f82c3⟩, ⟨0x16b615f8ae411800c,2,0xb802c5⟩, ⟨0x2dc16b5,2,0xba8172⟩, ⟨0x5b82d662c7,2,0xba80e3⟩, ⟨0x2dc56b7,2,0xbb0173⟩, ⟨0x5b8ad6a2c7,2,0xbb00e4⟩, ⟨0x2de96b3,2,0x1538177⟩, ⟨0x5bdad662d1,2,0x15380ea⟩, ⟨0x5ca2df62d5,2,0xbd00ee⟩, ⟨0xb955bec5ae2d5,2,0x7700ef⟩, ⟨0xba05bec5ae2d5,2,0xbe82ce⟩, ⟨0x5d42e462e1,2,0xbd80fa⟩, ⟨0x5d52e4e2e1,2,0xbe00fc⟩, ⟨0xbaa5c945c22db,2,0x7e00f2⟩, ⟨0x5da2e762e1,2,0xbf80fb⟩, ⟨0x5dfaea22e9,2,0xbf0101⟩, ⟨0x5e72ede2e9,2,0xc00102⟩, ⟨0x2f81795,2,0xc08182⟩, ⟨0x5f0af2a2f5,2,0xc0810b⟩, ⟨0x2fad795,2,0x16b0184⟩, ⟨0x2fbd7b3,2,0xc28183⟩, ⟨0x5f7af622f5,2,0xc2810c⟩, ⟨0x6012fae301,2,0xc30114⟩, ⟨0x601afb2301,2,0xc38115⟩, ⟨0xc035f5c6022fb,2,0x8a810e⟩, ⟨0x30cd83b,2,0xc68188⟩, ⟨0x6233092319,2,0xc482a8⟩, ⟨0x30ed84b,2,0xc7818a⟩, ⟨0x30f184d,2,0xc8018b⟩, ⟨0x61e309630f,2,0xc8011f⟩, ⟨0x30f584f,2,0xc8818c⟩, ⟨0x61eb09a30f,2,0xc88120⟩, ⟨0x3125867,2,0xc90193⟩, ⟨0x645b1a6331,2,0xcb82ab⟩, ⟨0xc8b62ec662327,2,0x15582aa⟩, ⟨0x32018d5,2,0xcd8198⟩, ⟨0x64031a6327,2,0xcd8136⟩, ⟨0x3260004,2,0x13a019f⟩, ⟨0x64c856e004,2,0x13a00d5⟩, ⟨0x652056e004,2,0xd082eb⟩, ⟨0xcb00aec56e004,2,0x17582ac⟩, ⟨0x32b9931,2,0xd101a0⟩, ⟨0x32b82bb,2,0xd100db⟩, ⟨0x657b2622bb,2,0xd180d9⟩, ⟨0x657856e004,2,0xd182ec⟩, ⟨0xcbb0aec56e004,2,0xd282ed⟩, ⟨0x19781618aec56e004,2,0x7082ed⟩, ⟨0x198e1618aec56e004,2,0xd382f3⟩, ⟨0x33202c91618aec56e004,2,0x7282f3⟩, ⟨0x3341975,2,0xd301a8⟩, ⟨0x668b2ea2cd,2,0xd300e6⟩, ⟨0x334c2c91618aec56e004,2,0xd482f5⟩, ⟨0x66f859a2c91618aec56e004,2,0x15682f5⟩, ⟨0x34019d5,2,0xd701ab⟩, ⟨0x68033a62d9,2,0xd700f0⟩, ⟨0x68bb3aa2d9,2,0x15800f1⟩, ⟨0x68bb37e2d3,2,0x15802ae⟩, ⟨0x34219e5,2,0xd681b0⟩, ⟨0x684b3ca2df,2,0xd680f6⟩, ⟨0x344d9e5,2,0x17f01b3⟩, ⟨0x68a33ca2e5,2,0x17f00fd⟩, ⟨0x34799e5,2,0x18001b5⟩, ⟨0x68fb3ca2e7,2,0x18000ff⟩, ⟨0x69533ca2eb,2,0x1810103⟩, ⟨0x34e1a45,2,0xdc01b7⟩, ⟨0x69c34862eb,2,0xdc0104⟩, ⟨0x6a7b4e22f3,2,0xdd810a⟩, ⟨0x6a7b48a2eb,2,0xdd82b2⟩, ⟨0x3589a99,2,0xde01be⟩, ⟨0x6b1b5322ff,2,0xde0112⟩, ⟨0x3595a9f,2,0xdf81bd⟩, ⟨0x6b2b53a2fd,2,0xdf8111⟩, ⟨0x35edacb,2,0xe101c0⟩, ⟨0x6bdb592305,2,0xe10116⟩, ⟨0x360dadb,2,0xe081c3⟩, ⟨0x6c235b630b,2,0xe0811d⟩, ⟨0x6c935ee30b,2,0xe2811e⟩, ⟨0x3665b07,2,0xe201c6⟩, ⟨0x6cd360e315,2,0xe20121⟩, ⟨0x6d2b60e317,2,0x1890123⟩, ⟨0x6da3676317,2,0xe48124⟩, ⟨0x6da364a315,2,0xe482b3⟩, ⟨0xdeb6ea41fc07e,2,0xe702bd⟩, ⟨0x1bd6dc88cb41fc07e,2,0x15a82bd⟩, ⟨0xcfe679415802c,2,0x1580f3⟩, ⟨0xcff679c15802c,2,0x1580f4⟩, ⟨0xd0067a415802c,2,0x1580f5⟩, ⟨0xd0a67f415c02e,2,0x1600f7⟩, ⟨0xd0b67fc15c02e,2,0x1600f8⟩, ⟨0xd09679415c02e,2,0x1602ff⟩, ⟨0xd586a6419804c,2,0x1e810f⟩, ⟨0xd596a6c19804c,2,0x1e8110⟩, ⟨0xd656a7419804c,2,0x1e830c⟩, ⟨0xd796b6c1ac056,2,0x200117⟩, ⟨0xd7a6b741ac056,2,0x200118⟩, ⟨0xd7b6b7c1ac056,2,0x200119⟩, ⟨0xdbd6d8c1e0070,2,0x29012d⟩, ⟨0xdbe6d941e0070,2,0x29012e⟩, ⟨0xdbf6d9c1e0070,2,0x29012f⟩, ⟨0xc6962ec1e8074,2,0x2b0133⟩, ⟨0xc6a62f41e8074,2,0x2b0134⟩, ⟨0x63541ec076,2,0x1370058⟩, ⟨0xc80634c1ec076,2,0x2c02e9⟩, ⟨0x1916c5d8cc41ec076,2,0x2c02e7⟩, ⟨0x6e541f0078,2,0x138805a⟩, ⟨0xdd46e441f0078,2,0x2d0138⟩, ⟨0xdd56e4c1f0078,2,0x2d0139⟩, ⟨0x619b046309,2,0x16f011b⟩, ⟨0x342d9d5,2,0xd882fa⟩, ⟨0x685b3a62d9,2,0xd882fb⟩, ⟨0xd0b67a415802c,2,0xd8831b⟩, ⟨0x691342e2e5,2,0xdb00fe⟩, ⟨0x69133aa2d9,2,0xdb02fc⟩, ⟨0x691337e2d3,2,0xdb02fd⟩, ⟨0x6b2b50e2f9,2,0x185810d⟩, ⟨0x6b2b4e22f3,2,0x1858307⟩, ⟨0x6b2b48a2eb,2,0x1858308⟩, ⟨0x6d8b66a31b,2,0xe38128⟩, ⟨0xdb16c1c636317,2,0x940314⟩, ⟨0x6dfb6a231b,2,0xe58129⟩, ⟨0x6dfb676317,2,0xe58315⟩, ⟨0x6dfb64a315,2,0xe58316⟩, ⟨0x28b465a32318f8c6c63230b,2,0x13602c1⟩, ⟨0x37cdbb400b,2,0x1098218⟩, ⟨0x37c9bb600b,2,0x10c8212⟩, ⟨0x38edbb4023,2,0x10a821e⟩, ⟨0x38e9bb6023,2,0x10f8214⟩, ⟨0x1afed5a014809c04a005,2,0x10b8025⟩, ⟨0x1afcd5b014809c04a005,2,0x10b0024⟩, ⟨0x36e9ab4067014809c04a005,2,0x1108344⟩, ⟨0x36edab6067014809c04a005,2,0x1100345⟩, ⟨0x1b6ed72030817c0ba01d,2,0x10d8045⟩, ⟨0x1b6cd73030817c0ba01d,2,0x10d0044⟩, ⟨0x3749ae407f030817c0ba01d,2,0x1128348⟩, ⟨0x374dae607f030817c0ba01d,2,0x1120349⟩, ⟨0x394dc74073,2,0x10e8222⟩, ⟨0x3949c76073,2,0x111821c⟩, ⟨0xe216ad032418e087,2,0x1138075⟩, ⟨0xe206ad832418e087,2,0x1130074⟩, ⟨0xe196b9030417e09f,2,0x1158078⟩, ⟨0xe186b9830417e09f,2,0x1150077⟩, ⟨0x3951ae40fd06082fc17a09f,2,0x420350⟩, ⟨0x3955ae60fd06082fc17a09f,2,0x1a88085⟩, ⟨0x38f1ab40e5064831c18a087,2,0x47034e⟩, ⟨0x38f5ab60e5064831c18a087,2,0x1a7808f⟩, ⟨0x36e9ab60e5064831c18a087,2,0x1178355⟩, ⟨0x36edab40e5064831c18a087,2,0x1170354⟩, ⟨0x3749ae60fd06082fc17a09f,2,0x1198353⟩, ⟨0x374dae40fd06082fc17a09f,2,0x1190352⟩, ⟨0x2d382b9,2,0x161016d⟩, ⟨0x5a7857e2b9,2,0x16100de⟩, ⟨0x5a7011800c,2,0xb682ba⟩, ⟨0x2dc169f,2,0xb782c7⟩, ⟨0x5b8ad3e2c7,2,0xb782ca⟩, ⟨0x5b82d3a2c5,2,0x16380e2⟩, ⟨0x16e215f8ae411800c,2,0x16482c6⟩, ⟨0x5c3adc22d5,2,0xbc00ed⟩, ⟨0x5c32d662d1,2,0xbc82cc⟩]
def os : List (Nat × Nat) := [(467,0x3a41ca0c5), (468,0x3a41ca0a5), (469,0x3d41da0e5), (470,0x3b41ca0c5), (471,0x3b41ca0a5), (472,0x3d41ca0c5), (473,0x3d41ca0a5), (474,0x39418a0a5), (475,0x3bc1d20e7), (476,0x3dc1d20e7), (477,0x3a41ce0c7), (478,0x3a41ce0a7), (479,0x3dc1de0e7), (480,0x3bc1ce0c7), (481,0x3bc1ce0a7), (482,0x3dc1ce0c7), (483,0x3dc1ce0a7), (484,0x39c18e0a7), (485,0x1da0eb), (486,0x1de0eb), (487,0x1d60cb), (488,0x1d60ab), (489,0x1ea0f3), (490,0x1ee0f3), (491,0x1e60d3), (492,0x1e60b3), (493,0x1fe0fd), (494,0x1fa0f3), (495,0x1fa0eb), (496,0x1fa0db), (497,0x1fa0bb), (498,0x1fe0f3), (499,0x1fe0eb), (500,0x1fe0db), (501,0x1fe0bb), (502,0x1e60db), (503,0x1e60bb), (504,0x1d60db), (505,0x1d60bb), (506,0x7e81fc0fc07903a81b40ba), (507,0x4041fa0f5), (508,0x4041fa0ed), (509,0x4041fa0dd), (510,0x4041fa0bd), (511,0x3f41ea0ed), (512,0x3f41ea0dd), (513,0x3f41ea0bd), (514,0x3f41da0dd), (515,0x3f41da0bd), (516,0x3f41ba0bd), (517,0x4041fe0f7), (518,0x4041fe0ef), (519,0x4041fe0df), (520,0x4041fe0bf), (521,0x3fc1ee0ef), (522,0x3fc1ee0df), (523,0x3fc1ee0bf), (524,0x3fc1de0df), (525,0x3fc1de0bf), (526,0x3fc1be0bf), (527,0x568004), (528,0xd31), (529,0xd09), (530,0x376dac600b), (531,0x3769ac400b), (532,0x376daf6023), (533,0x3769af4023), (534,0x6beb56c04a005), (535,0x6be356804a005), (536,0x37cdac600b), (537,0x37c9ac400b), (538,0x6dab5cc0ba01d), (539,0x6da35c80ba01d), (540,0x38edb96073), (541,0x38e9b94073), (542,0x38edaf6023), (543,0x38e9af4023), (544,0x6ddb5fc0ce027), (545,0x6dd35f80ce027), (546,0x394db96073), (547,0x3949b94073), (548,0x6e9b6dc0fe05f), (549,0x6e936d80fe05f), (550,0x377dab6087), (551,0x3779ab4087), (552,0x37cdbb6093), (553,0x37c9bb4093), (554,0x37ddae609f), (555,0x37d9ae409f), (556,0x38edbb60c3), (557,0x38e9bb40c3), (558,0x38f5b760e5), (559,0x38f1b740e5), (560,0x394dc760eb), (561,0x3949c740eb), (562,0x3955ba60fd), (563,0x3951ba40fd), (564,0x1903), (565,0x18ed), (566,0x18d7), (567,0x18c1), (568,0x1bc3), (569,0x1bad), (570,0x1b97), (571,0x41008802400a0030010005), (572,0x3040c20510248114086), (573,0x6201900a804c022410c008), (574,0x6301980ac04e023411400c), (575,0x6501a80b404e0254124014), (576,0x6501a80b404c0254124014), (577,0x6501a809c04c0254124014), (578,0x65016809c04c0254124014), (579,0x6901c80b40560294144024), (580,0x6901c80b40540294144024), (581,0x6901c80ac0540294144024), (582,0x6901680ac0540294144024), (583,0x7101c80d40660314184044), (584,0x7101c80d40640314184044), (585,0x7101c80cc0640314184044), (586,0x7101a80cc0640314184044), (587,0x11600b), (588,0x12a015), (589,0x12e017), (590,0x13e01f), (591,0x14a025), (592,0x14e027), (593,0x15602b), (594,0x166033), (595,0x16e037), (596,0x172039), (597,0x17a03d), (598,0x17e03f), (599,0x186043), (600,0x18a045), (601,0x18e047), (602,0x192049), (603,0x19604b), (604,0x1a6053), (605,0x1aa055), (606,0x1ae057), (607,0x1b2059), (608,0x1b605b), (609,0x1ba05d), (610,0x1be05f), (611,0x1d2069), (612,0x1da06d), (613,0x1de06f), (614,0x1e6073), (615,0x1ea075), (616,0x1ee077), (617,0x1f2079), (618,0x202081), (619,0x3081440920450218084022009002800c004), (620,0x19be32d), (621,0x315231f), (622,0x31aa327), (623,0x3202331), (624,0x36fe323), (625,0x372a329), (626,0x375632d), (627,0x378232f), (628,0x3234004), (629,0xff05762b9), (630,0x10905762b9), (631,0x11305762b9), (632,0x11d05762b9), (633,0x24f0b0c5762b9), (634,0x2630b0c5762b9), (635,0x2770b0c5762b9), (636,0x28b0b0c5762b9), (637,0x29f0b0c5762b9), (638,0x2b30b0c5762b9), (639,0x5901678b0c5762b9), (640,0xb742d11678b0c5762b9), (641,0x17905a62d11678b0c5762b9), (642,0xc685e5), (643,0xcb85e5), (644,0xd085e5), (645,0xd585e5), (646,0xda85e5), (647,0x1bf8bca2e1), (648,0x1c98bca2e1), (649,0x1d38bca2e1), (650,0x1dd8bca2e1), (651,0x3d017945d22e1), (652,0x3e417945d22e1), (653,0x7f22f28bb45d22e1), (654,0x10385e51778bb45d22e1), (655,0x2118bca2f11778bb45d22e1), (656,0x226108e2f3), (657,0x11d0899), (658,0x1220899), (659,0x1270899), (660,0x12c0899), (661,0x2629132301), (662,0x13b498b), (663,0x140498b), (664,0x28b1316309), (665,0x29f945a30b), (666,0x2a9945a30b), (667,0x2b3945a30b), (668,0x2bd945a30b), (669,0x2c7945a30b), (670,0x2dc163e319), (671,0x5cd2c7c636319), (672,0x5e12c7c636319), (673,0xbec58f8c7c636319), (674,0x30f97da323), (675,0x31997da323), (676,0x32397da323), (677,0x32d97da323), (678,0x33797da323), (679,0x2dbd6b3), (680,0x62330be319), (681,0x62eb11a31f), (682,0x63a3176327), (683,0x645b1d2331), (684,0x65832662bb), (685,0x66fb3222cd), (686,0x67b337e2d3), (687,0x34319ed), (688,0x345d9ed), (689,0x69cb48a2eb), (690,0x6a2348a2eb), (691,0x6d4b64a315), (692,0x6e436c6323), (693,0x6efb72232d), (694,0x10203400e00600288138098048), (695,0x10603400e00600288138098048), (696,0x11303c01800b105702b0150030), (697,0x11603c01800b105702b0150030), (698,0x5a1811800c), (699,0xb4459c411800c), (700,0x6f041fc07e), (701,0xdeb6efc1fc07e), (702,0x44c17945e62f11778bb45d22e1), (703,0x5162264612301), (704,0x17d8a2d18f8c6c63230b), (705,0x337945a32318f8c6c63230b), (706,0x2d0c2b9), (707,0xb440ae411800c), (708,0xb4f0ae411800c), (709,0x16a015f8ae411800c), (710,0x16b615f8ae411800c), (711,0x2dc16b5), (712,0x5b82d662c7), (713,0x2dc56b7), (714,0x5b8ad6a2c7), (715,0x2de96b3), (716,0x5bdad662d1), (717,0x5ca2df62d5), (718,0xb955bec5ae2d5), (719,0xba05bec5ae2d5), (720,0x5d42e462e1), (721,0x5d52e4e2e1), (722,0xbaa5c945c22db), (723,0x5da2e762e1), (724,0x5dfaea22e9), (725,0x5e72ede2e9), (726,0x2f81795), (727,0x5f0af2a2f5), (728,0x2fad795), (729,0x2fbd7b3), (730,0x5f7af622f5), (731,0x6012fae301), (732,0x601afb2301), (733,0xc035f5c6022fb), (734,0x30cd83b), (735,0x6233092319), (736,0x30ed84b), (737,0x30f184d), (738,0x61e309630f), (739,0x30f584f), (740,0x61eb09a30f), (741,0x3125867), (742,0x645b1a6331), (743,0xc8b62ec662327), (744,0x32018d5), (745,0x64031a6327), (746,0x3260004), (747,0x64c856e004), (748,0x652056e004), (749,0xcb00aec56e004), (750,0x32b9931), (751,0x32b82bb), (752,0x657b2622bb), (753,0x657856e004), (754,0xcbb0aec56e004), (755,0x19781618aec56e004), (756,0x198e1618aec56e004), (757,0x33202c91618aec56e004), (758,0x3341975), (759,0x668b2ea2cd), (760,0x334c2c91618aec56e004), (761,0x66f859a2c91618aec56e004), (762,0x34019d5), (763,0x68033a62d9), (764,0x68bb3aa2d9), (765,0x68bb37e2d3), (766,0x34219e5), (767,0x684b3ca2df), (768,0x344d9e5), (769,0x68a33ca2e5), (770,0x34799e5), (771,0x68fb3ca2e7), (772,0x69533ca2eb), (773,0x34e1a45), (774,0x69c34862eb), (775,0x6a7b4e22f3), (776,0x6a7b48a2eb), (777,0x3589a99), (778,0x6b1b5322ff), (779,0x3595a9f), (780,0x6b2b53a2fd), (781,0x35edacb), (782,0x6bdb592305), (783,0x360dadb), (784,0x6c235b630b), (785,0x6c935ee30b), (786,0x3665b07), (787,0x6cd360e315), (788,0x6d2b60e317), (789,0x6da3676317), (790,0x6da364a315), (791,0xdeb6ea41fc07e), (792,0x1bd6dc88cb41fc07e), (793,0xcfe679415802c), (794,0xcff679c15802c), (795,0xd0067a415802c), (796,0xd0a67f415c02e), (797,0xd0b67fc15c02e), (798,0xd09679415c02e), (799,0xd586a6419804c), (800,0xd596a6c19804c), (801,0xd656a7419804c), (802,0xd796b6c1ac056), (803,0xd7a6b741ac056), (804,0xd7b6b7c1ac056), (805,0xdbd6d8c1e0070), (806,0xdbe6d941e0070), (807,0xdbf6d9c1e0070), (808,0xc6962ec1e8074), (809,0xc6a62f41e8074), (810,0x63541ec076), (811,0xc80634c1ec076), (812,0x1916c5d8cc41ec076), (813,0x6e541f0078), (814,0xdd46e441f0078), (815,0xdd56e4c1f0078), (816,0x619b046309), (817,0x342d9d5), (818,0x685b3a62d9), (819,0xd0b67a415802c), (820,0x691342e2e5), (821,0x69133aa2d9), (822,0x691337e2d3), (823,0x6b2b50e2f9), (824,0x6b2b4e22f3), (825,0x6b2b48a2eb), (826,0x6d8b66a31b), (827,0xdb16c1c636317), (828,0x6dfb6a231b), (829,0x6dfb676317), (830,0x6dfb64a315), (831,0x28b465a32318f8c6c63230b), (832,0x37cdbb400b), (833,0x37c9bb600b), (834,0x38edbb4023), (835,0x38e9bb6023), (836,0x1afed5a014809c04a005), (837,0x1afcd5b014809c04a005), (838,0x36e9ab4067014809c04a005), (839,0x36edab6067014809c04a005), (840,0x1b6ed72030817c0ba01d), (841,0x1b6cd73030817c0ba01d), (842,0x3749ae407f030817c0ba01d), (843,0x374dae607f030817c0ba01d), (844,0x394dc74073), (845,0x3949c76073), (846,0xe216ad032418e087), (847,0xe206ad832418e087), (848,0xe196b9030417e09f), (849,0xe186b9830417e09f), (850,0x3951ae40fd06082fc17a09f), (851,0x3955ae60fd06082fc17a09f), (852,0x38f1ab40e5064831c18a087), (853,0x38f5ab60e5064831c18a087), (854,0x36e9ab60e5064831c18a087), (855,0x36edab40e5064831c18a087), (856,0x3749ae60fd06082fc17a09f), (857,0x374dae40fd06082fc17a09f), (858,0x2d382b9), (859,0x5a7857e2b9), (860,0x5a7011800c), (861,0x2dc169f), (862,0x5b8ad3e2c7), (863,0x5b82d3a2c5), (864,0x16e215f8ae411800c), (865,0x5c3adc22d5), (866,0x5c32d662d1)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 467 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x27a138491a48423d118c8c4441211908884242020e0fd07cc3d01d90dc86c63461900c545b42d916c0ad85302971490a4452028f1450a244c0233119085042620c0e886802ea1740b985c81c20e006903441a00ac02c015808c03f01f00d4068026012803c01c000 else 0x3ac1d5ceac7473a31d14e8871d38e1becc8664231618acc546213101834c1860430017fcbfc5fd2fe17ecbf45f92fc17dcbec5f52fa17ccbe45ee2f697b0bca5e32ee9768ba85d32e916f0b6a5ab2ce15f4af85702b7956ca7a53c29d94c0a5652a290946ca0a4fc) else (if page<3 then 0x5a12d05680b3f59cacbd64cb255922c5962ab1451ca8e127893b438a1c10de86a434a1a10ce85842ba1590aa854429a1490a2850427a13108a844421a109082840411200cfe67f23f89f74fb87db3e79f38f727b83db9ed8f6a7b43d99ec8f627b03d71e18eda759 else 0x5d2ae91742b9d5ce2e6d734b995cc2e5d72cb955ca2e49722b905c6ae2570eb855c02df56f8b775bb2dcd6e4b6f5b72db56d8b695b3ad996cab645b1ad896c2b605afad796b8b5b5ad2d656b0b575ab2d556a8b535a92d456a0b4f5a72d35698b485a3ad1968ab44)) else (if page<6 then (if page<5 then 0x61530a5850c26612b091846c22610b08183ec1e60eb071832c1860bb05982ac14608b04181ac0a604b015808c035ffaff97f4bf45f9afbd7d8beb5f52f997cabe45f1af897b4bd95ec2f557a8bd35e92f35798bc65e1af0977cbba5db2ec9762bb05d6aeb1752ba8 else 0x63ab1d18e2c6f636b1b18ccc64631b1898c2c6062fb1798bac5c62db1658b0c5762b31558a8c5362931458a0c4f6273135898c4b6253125890c476233115888c436213105880c3f61f30f5878c3b61d30e5870c3761b30d5868c3361930c5860c2f61730b5858c2b) else (if page<7 then 0x686b429a12d06682b4059facfc67c33d19e0cef675b3a99d2ce6672b3919c2ce066fb35d9a4ccf6673331996cc9664331d98ccc5662330d984cc065fb2f997acbc65db2e996ecb0657b2b1956caa654b2a194eca6652b291946ca26473235918c88643b20d8fcc7d else 0x38fda7ad3c69d34e1a6ed3469834b5a58d28692347da3cd1a68b3455a24d11))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3390 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3390 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3390 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 3390 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 18, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 3390 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 466) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg466 : ∀ k : Fin 1, 3390 ≤ seedRef (466+k.val) ∧ seedRef (466+k.val) < 3790 ∧ seedMask (466+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (466+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 466 ≤ i) (hi : i < 467) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  have h := origin1Pg466 ⟨i-466,by omega⟩
  rw [show 466+(i-466)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<3790, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs466 : i < 466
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 400 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 64, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg128 : ∀ k : Fin 64, wantedMask (128+k.val)=outMask (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg192 : ∀ k : Fin 64, wantedMask (192+k.val)=outMask (192+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg256 : ∀ k : Fin 64, wantedMask (256+k.val)=outMask (256+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg320 : ∀ k : Fin 64, wantedMask (320+k.val)=outMask (320+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg384 : ∀ k : Fin 16, wantedMask (384+k.val)=outMask (384+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<400) : wantedMask (i)=outMask (i) := by
  by_cases hh192 : i<192
  · by_cases hh64 : i<64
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := outPg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := outPg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := outPg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := outPg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<400) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<3790
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-3790 < 400 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-3790) hj
    change Sat f (wantedMask (i-3790))
    rw [q]
    exact outGood f good _ hj
