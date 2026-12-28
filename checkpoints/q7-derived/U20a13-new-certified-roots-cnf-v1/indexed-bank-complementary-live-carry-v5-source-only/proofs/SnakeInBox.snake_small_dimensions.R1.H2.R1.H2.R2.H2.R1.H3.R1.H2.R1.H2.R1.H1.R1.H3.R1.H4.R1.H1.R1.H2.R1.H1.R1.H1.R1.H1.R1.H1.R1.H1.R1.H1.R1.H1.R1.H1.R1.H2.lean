import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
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
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm
namespace Q7RupNew
open ReplayFast
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Replay.Sat f m) : Bad f m := by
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
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Replay.Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Replay.Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)

theorem strip_sound {f : Nat → Bool} {m a : Nat} (h : Replay.Sat f m) (hb : Bad f a) :
    Replay.Sat f (outside m a) := by
  obtain ⟨i,hi,he⟩ := h
  cases b : a.testBit i
  · exact ⟨i,outside_bit hi b,he⟩
  · exact False.elim (hb i b he)
def rup : Nat → Store4 → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get4 s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store4) (h : Good4 f s)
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
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store4) (h : Good4 f s)
    (a code : Nat) (ok : rup n s a code = true) : Replay.Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok


structure Step where
  slot : Nat
  word : Nat
  count : Nat
  code : Nat
def val (word : Nat) := Replay.readBits 64 word
def run : Nat → Store4 → List Step → Bool × Store4
  | _, s, [] => (true, s)
  | depth, s, t::ts =>
    if rup t.count s (val t.word) t.code = true then
      run depth (put4 depth s t.slot (val t.word)) ts
    else (false, s)
theorem run_good {f : Nat → Bool} (depth : Nat) (s : Store4) (h : Good4 f s)
    (ts : List Step) (ok : (run depth s ts).1 = true) :
    Good4 f (run depth s ts).2 := by
  induction ts generalizing s with
  | nil => simpa [run] using h
  | cons t ts ih =>
    by_cases he : rup t.count s (val t.word) t.code = true
    · simp only [run, he, if_true] at ok ⊢
      exact ih _ (put4_sound depth h t.slot (rup_sound t.count s h (val t.word) t.code he)) ok
    · simp [run, he] at ok
def writes : Nat → Store4 → List Step → Store4
  | _, s, [] => s
  | depth, s, t::ts => writes depth (put4 depth s t.slot (val t.word)) ts

theorem run_writes (depth : Nat) (s : Store4) (ts : List Step)
    (ok : (run depth s ts).1 = true) : (run depth s ts).2 = writes depth s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    by_cases he : rup t.count s (val t.word) t.code = true
    · simp only [run, he, if_true] at ok ⊢
      change _ = writes depth (put4 depth s t.slot (val t.word)) ts
      exact ih _ ok
    · simp [run, he] at ok

theorem writes_good {f : Nat → Bool} (depth : Nat) (s : Store4) (h : Good4 f s)
    (ts : List Step) (ok : (run depth s ts).1 = true) :
    Good4 f (writes depth s ts) := by
  rw [← run_writes depth s ts ok]
  exact run_good depth s h ts ok


def fitsCarry (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i,w)::t => (get4 s i == val w) && fitsCarry s t

def carry (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i,w)::t => put4 depth (carry depth s t) i (val w)

def checkCarry (depth : Nat) (s : Store4) (ts : List Step) (a : List (Nat × Nat)) : Bool :=
  let z := run depth s ts
  z.1 && fitsCarry z.2 a

theorem carrySound {f : Nat → Bool} {depth : Nat} {s r : Store4}
    (hs : Good4 f s) (hr : Good4 f r) {a : List (Nat × Nat)}
    (ok : fitsCarry r a = true) : Good4 f (carry depth s a) := by
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i,w⟩
    simp only [fitsCarry, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact hr i

theorem checkedCarry {f : Nat → Bool} (depth : Nat) (s : Store4) (hs : Good4 f s)
    (ts : List Step) (a : List (Nat × Nat)) (ok : checkCarry depth s ts a = true) :
    Good4 f (carry depth s a) := by
  simp only [checkCarry, Bool.and_eq_true] at ok
  exact carrySound hs (run_good depth s hs ts ok.1) ok.2

end Q7RupNew

namespace U13CarryPilot
open Replay ReplayFast
def bankIn : Nat → Nat := (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<55 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x380103180103080804030101804020100804030508000183010104b0018002010180601008070503018060100c0404018060180305018070080403033e07010180403008070503018040300c0404018040380403031e0701018040201c03030e0701018040201c0303060701018040201008070507010185010201890103201008040242201008040a0201804020100f0503018040300807030204080008080202018419d40203018419d302030c01030404018003011010400301380820030120200202380802023c0402023e021003012020020210100202700802021c0402021e020803012020020230010310100202700c020238010318010308080202780402023e01031e01030e010306020403012020020230010310100202700e02023801031808020278060202061ad20203061ad102033c01031c01030c0103040402027c0202030400020100,331) else (if page<2 then (0x380103080802023e01030e0103060220030120200202380103180802023e01031e0103060210030120200202300103101002023e01031e01030e0208030120200202300103101002023801031801030808020301018040201008060107080001c020100806010181070104b0018002010180601008070503018060100e0404018060180305018070080601053c07010180403008070503018040300e0404018040380305018070080601051c07010180402018070503018040201e0404018040380305018060180601050c070101804020100f0503018040201e0404018040300305018060100e0105040701018040201008070306080010100202180103080802021c01030c0103040440030130100202380103080802023c01030c01030404200301380103180802020404100301300103101002020c0408030120200202300103101004050400,328) else (0x18001034001030804020202021c030110300202301aa80203301aa702032020020220010310100202380103180810030140010320010308020e03014001032004020202020c030108380202202002022001030818020230010310100202300103100808030140010320010310020603014001032004020202020409040001c02010080705060201c020100f040401c02018030501c030020601e010080703027c0701018060100807033e0701018060100807050602018060100f0404018060180305018070080703023c0701018040300807031e0701018040300807050602018040300f0404018040380305018070020601c030080703021c0701018040201807030e0701018040201807050602018040201f0404018040380305018060180703020c070101804020100f0306070101804020100f050602018040201f0404018040300305018060100f030204080800180103080802021e01030e01030602400301301020070400,361))) else (if page<4 then (0x20010304023e030120010304080202020638030140010304021e030102061803014040020260200202201002027c041003010180020e030101800808030120200202300103100c0403014001032002020d040004b00180020101c0201c030306780701018060100c03033e0701018060100c03090602018060100f04040180601c0305018070020601e0100c030306380701018040300c0309180701201c06060830201c06090301c0201c03030608070101804020100f03020c080003af0180020140400202701002027c0402027e02200b040004b001800201018060100c030503018060100e04040180601c020109380701300c020a1820300c020a0a0201c0300c020109180701018040201c0309080a080003af0180020110100202180103080840030120010310010308023e03012001031001030804020202023c0301404002027001033010020278010338010308082003010180010340010310010308021e090400,358) else (if page<5 then (0x18040300f0505030180403f03050180700f030204180701018040201f03060810080003af01800201101002021e01030e0240030120010310010302043c03012001031001030208020204043803011c1ab802031c1ab7020340010310010302041c03010404180301404002021030020260010320200202201002027e021003010c1ac802030c1ac702030180010340010320040c030101800103400103200802020404080301023e020220200202201e020210100202300103100e020f040001c020100e01057c070101c020100f040401c0201e030501c030020601e0100e010504780701018060100e01053c0701018060100e01090602018060100f04040180601e03050180700e010504380701018040300e0109180701018040201e01050c0701018040201e01090602018040201f04040180403e0305018060020601c0201e010504080e080003af01800201602002027c01031c044003010180023e0d0400,355) else (0x40010320020215040004b00180020101c0201c03030e70070101806018040311300701018040380403031e0701018040380403110602018040380704040180403c0305018078020601c0380403030e100701018040201807030214080003af0180020160200202780802027c0402027e024013040004b001800201180402123020180402120a0201e018040201113007010180403804030503018040380604040180403c020111100701018040201806010512080003af01800201101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c03014001031008020202060202040418030120101003014001032004020202020c030104040811040004b00180020101c020100f03027c070101c020100f0306060201c020100f05050301c0201f030501c030020601e0100f030204780701018060100f03023c0701018060100f03060602018060100f0505030180601f03050180700f030204380701018040300f03021c0701018040300f030618100800,410)))) else (if page<9 then (if page<7 then (0x20010308010302043c0301040c30030140400202780103380802027e01033e022003010180010340010308041c03010180010340010308100202040c1003014040020260010320200202200103081802027e0208030101800103400103200404030120200202200103021e02023808020238010318060217040001c020180601057c070101c0201807040401c0201e030501c038020601e0180601050c70070101806018060111300701018040380601051c0701018040380601110602018040380704040180403e0305018078020601c0380601050c100701018040201e01050416080003af0180020120010304023e0301020e300301404002027c042003010180010340010304021e03010180010340100202020e1003014040020260200202201802027c0408030101800206030120200202380103180404150400,317) else (if page<8 then (0x1c010020010304083803010808300301400103041002020808100301404002026001032020040301018219d60203018219d501800302027e02024040020260200202201e02027c0402023c01031c02021b040001c0201c0309087007010180601c0201113007010180403c020109181a080003af01800201180840030120010308023e030120010308043c030120010308100202020e0202040c30030120200202380820030140010308021e03014001030804020202021c030140010308100202020e0202040c10030120180803014001032004020202020419040004b00180020101c020180703027c070101c0201807030e060201c020180705050301c0201f030501c038020601e0180703020c700701018060180703023c07010180601807030e060201806018070505030180601f03050180780703020c300701018040380703021c07010180403807030e06020180403f03050180780703020c1018080003af0180170300,360) else (0x404180301400103021002020808100301403e0202601e021f040004b1010104b00180020101c0201e01050478070101c0201e01050c060201c0201e0109050301c0201f030501c03e020601e01e010504087007010180601e0105043807010180601e01050c06020180601e010905030180601f030501807e010504083007010180403e01050c06020180403f030501807e01050408101e0800202002023c01031c040180030140010320010304027e030140010320010304080202020678030140010320010304100202020e02020808700301404002021c0440030120010304023e0301200103040838030120010304100202020e0202080830030120600202402002023c0420030140010304021e0301400103040802020206180301400103041002020808100301047c0202403c020220200202601c0403014001032002021d0400,324))) else (if page<11 then (if page<10 then (0x602040030120023e0301018001032008020202063803010180010320100202020e0202080830030140402003010180010340021e0301018001034008020202061803010180010340100202020e020208081021040004b00180020101c0201f0306087007010180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007010180403f0302041807010180403f03020c06020180403f030605030180403f05040401807f020601c03f030204081020080003af0102202002023e01031e020180030140010320047c030140010320010302080202040478030140010320010302100202040c020208087003011e0240030120010302043c0301200103020838030120010302100202040c02020808300301400103202002023e0220030140010302041c03014001030208181f0400,325) else (0x3008080301400103100103020404030140400202300103020e02027801033801030808020238010308060227040004b00180020101c030080601057c070101c0300807040401c0300e030501c038020601f0080601051c60070101807008060121200701018040380601050c26080003af0180020110010308010304023e0301021e20030140400202780103380802027c01033c010304041003010180010340010308020e0301300808030140010310010304020603014040020270010330100202300103040c02027801033801030808020238010308040403010180010340010310010308020225040004b00180020101c0300807040401c0300c030501c038020601f0080403031e60070101807008040321200701018040380403030e0701018040300807030224080004b001800201080402222030080402220a0201f008040201212007010180403008040303220800,339)) else (if page<12 then (0x4001031001030804020202027c030140010310010308200202021e0202041c600301080840030110010308023e030110010308043c030110010308200202021e0202041c20030140010310300202380810030140010308020e03014001030804020202020c030140010308380202301002027001033001030808080301400103100206030140010310040429040004b1010104b00180020101c030080703027c070101c0300807031e060201c030080705050301c0300f030501c038020601f0080703021c600701018070080703023c07010180700807031e060201807008070505030180700f03050180780703021c200701018040380703020c0701018040300f03020428080003af0180020110010308010302043c0301041c20030140400202780103380802027e01033e021003010180010340010308040c270400,318) else (0x1c0300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e010504182007010180403e010504082e080003af018002010c0440030110010304083803011001030420020208182003013010042d040004b00180020101c0300c0309186007010180700c0303063807010180700c03031e06020180700f030501807c030306182007010180403c030306082c0800019019c80203019019c70203301002023c01030c0402023e01030e010302020180030140010310010304010302206003011001030401030208380301081820030110700202403002023c0402023e021003014001030408080301441a940203441a93400302403c020230100202700c02023e01030e02040301403e020230100202700e02023c01030c0402027c02022b04002a010003af01023010020238010308080180030140010310010308027e290400,333))))) else (if page<20 then (if page<16 then (if page<14 then (0x3af01800201101020030140400202780103380802027e01033e0204030140400202780103380802027c01033c04020204010302020233040004b00180020101c0380403040401c03806030501c03c020111106032080003af0180020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c020208182003014040020210301003010180010340020e0301018001034004020202020c030101800103400802020206020204040831040001c0300f03020478070101c0300f03021c060201c0300f0306050301c0300f05040401c03f020601f00f030204186007010180700f0302043807010180700f03021c06020180700f030605030180700f05040401807f030204182007010180403f0302040830080003af018002010e0240030110010302083803011001030220020208182003013e0210030140010302080803013010022f040004b001802e0300,347) else (if page<15 then (0x400103083802023e020803014001030204040301400103023e02023808020278060237040004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c106007010180780601050c3007010180780601051c060201807807030501807e01050c102036080003af0102380802023c010304040180030140010308010304027e030140010308010304100202020e70030140010304200202021e020210106003010404400301080103041030030108010304200202101020030140380803017c19dc02037c19db7c0302400103043c020238080202780103380404030140010308020235040004b1010104b00180020101c0380403030e70070101c0380403031e060201c038040311050301c03807030501c03c020601f80403030e106007010180780403030e3007010180780403031e060201807807030501807c03030e1020340800,353) else (0x180010304010302202003013e02043b040004b00180020101c03c0201091860070101807c0201090830070101807c03030501807e020601fc0201090810203a080003af0180020108023e03010804020202023c0301301a980203301a97020308100202020e0202040c30030108200202021e0202041c02021010200301404002020838080301018001034002060301018001034004020202020439040004b00180020101c0380703020c70070101c0380703021c060201c03807030e050301c0380705040401c03f020601f80703020c106007010180780703020c3007010180780703021c060201807807030e05030180780705040401807f03020c102038080003af0102380802023e010306020180030140010308010302047c030140010308010302100202040c70030140010308010302200202041c020210106003010602400301080103021030030108010302200202101020370400,346))) else (if page<18 then (if page<17 then (0x4b1010104b00180020101c03f0302040870070101c03f03020418060201c03f03020c050301c03f0306040401c03f05030501ff030204081060070101807f0302040830070101807f03020418060201807f03020c050301807f0306040401807f050408102040080003af018002010180010302043c0301018008020204043803010180010302100202040c020208083003010180010302200202041c020208180202101020030140400202023e023f040004b00180020101c03e0105040870070101c03e01050418060201c03e01050c050301c03e0109040401c03f020601fe010504081060070101807e0105040830070101807e01050418060201807e01050c050301807e0109040401807f020601fe0105040810203e08007c044003010180010304023e0301018008020202063803010180100202020e020208083003014040040301018001034002023d040004b00180020101c03c0303060870070101807c0303060830070101807c03030618060201807c03030e050301807c0309040401807f020601fc0303060810203c08007c0402027e01030202403b0400,415) else (0x18060100e01050446080003af0180020110010308010304021e030120010308010304020e03016020020270010310100202100802027c01031c01030c0408030101800103200103100103040206030110100202100c020218010308080202180103080103040404030120010310010308020245040004b00180020101e0100807040401e0100c030501e018020601f0080403033e400701018060100c0303060701018060100807030244080004b00180020101806010080601050701018060100804030342080003af0180020140027e03014004020202027c03014008020202060202040478030140100202020e0202040c0202080870030140200202021e020208180202101060030102023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020410400,312)) else (if page<19 then (0x1c0402020c01030202024b040004b00180020101e0100c03040401e0100e030501e01c02010938404a080003af01800201080820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020449040004b00180020101e010080703027c070101e0100807033e060201e010080705050301e0100f030501e018020601f0080703023c400701018070080703021c0701018060180703020c0701018060100f03020448080003af0180020110010308010302041c030120010308010302040c030110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060247040004b00180020101e010080601057c070101e0100807040401e0100e030501e018020601f0080601053c40460800,341) else (0x101002021e0210030120010302040c03012001030208080301021e020210100202100103020e024f040004b00180020101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e010504384007010180700e0105041807010180601e010504084e080003af0102101002021c01030c040180030120010310010304027e030120010310010304080202020678030120010304400202023e020208384003010c0420030110010304081803016010100301600103041c020210100202700103100c0403012001031002024d040004b1010104b00180020101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c030306384007010180700c0303061807010180601c030306084c080003af018002012001030401030208080301101002021e0204030160200202101002027c04024b0400,341)))) else (if page<23 then (if page<21 then (0x4b00180020101e018040311304007010180780403030e10540800180802021c0103040402021e01030601030202018003012001030801030401030240400301080103040103021010030108780202601802021c0402021e01030202080301601c020218080202780402021e01030602040301601e020218080202780602021c0103040402027c020253040052010003af0180020110021e03011004020202021c0301100802020206020204041803016020020210101003010180010320020e0301018001032004020202020c030101800103200802020206020204040851040004b00180020101e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f030204384007010180700f0302041807010180601f0302040850080003af018002010e022003011001030208184f0400,321) else (if page<22 then (0x1e01e01050c050301e01e0109040401e01f020601fe010504083040070101807e01050408105e08007c042003010180010304021e0301018001030408020202061803010180010304100202020e020208081003016020040301018001032002025d040004b00180020101e01c0303060870070101807c03030608105c08007c0402027e010302022003011e02045b040004b00180020101e01c0201113040070101807c02010908105a080003af0180020108021e03010804020202021c030108100202020e0202040c100301602002020818080301018001032002060301018001032004020202020459040004b00180020101e0180703020c70070101e0180703023c060201e01807030e050301e0180705040401e01f020601f80703020c304007010180780703020c1058080003af01800201060220030108010302101003011e0208030118080257040004b00180020101e018060111304007010180780601050c1056080003af0180020104042003010801030410100301180804550400,385) else (0x601030202018003017008080301047c0202700c020208080202780402020e01030602040301027e0202700e02020808020278060202061ad20203061ad102030c0103040402027c020263040062010003af0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c0202080870030120400202023e020208380202103040030102021c0301020602020404180301020e0202040c020208081061040004b1010104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204083040070101807f030204081060080003af018002017e022003010180010302041c0301018001030208020204041803010180100202040c0202080810030160200202021e025f040004b00180020101e01e0105040870070101e01e01050438405e0800,330))) else (if page<25 then (if page<24 then (0x1f00f05030501ff03020418204070080003af018002010c1ac802030c1ac702030180010302040c030101800802020404080301020e026f040004b00180020101f00e0105041860070101f00e01050438060201f00e01051c050301f00f020601fe0105041820406e080003af018002017c041003010180010304020e030101800103040802020206080301040c0403011002026d040004b00180020101f00c0303061860070101f00c03030638060201f00c03031e050301f00f020601fc0303061820406c080003af01806b030004b001806a030003af0180020108020e03010804020202020c0301080808030110020603011004020202020469040004b00180020101f0080703021c60070101f0080703023c060201f00807031e050301f0080705040401f00f020601f80703021c204068080006021003010e0208030108080267040004b00180020101f008060121204066080004041003010c0408030108080465040004b00180020101f008040321204064080008080202018419d40203018419d302030c0103040402020e020180630400,406) else (0x1ff0306081020407c080003af010202020180030104010302206003010401030240020220204003017e02040301018219d60203018219d501800302027e02027c0402027c01030202027b040004b1010104b00180020101fc020109081060070101fc0201090830060201fc03020601fe0109081020407a080003af0180020102020479040004b00180020101f80703020c1060070101f80703020c30060201f80703021c050301f807030e040401f80705030501ff03020c10204078080003af018002017e0208030101800103020404030102060277040004b00180020101f80601050c1060070101f80601050c30060201f80601051c050301f807020601fe01050c10204076080003af018002017c04080301018001030402060301040404030108020275040004b00180020101f80403030e1060070101f80403030e30060201f80403031e050301f807020601fc03030e10204074080003af018073030004b0018072030003af0180020102020c03010206020204040871040004b00180020101f00f0302041860070101f00f03020438060201f00f03021c050301f00f0306182040700800,425)) else (if page<26 then (0x30010310100202380103180103080802023e01031e01030e0103060204030101c0201008040201018308000182010003af01800181030004b00180020101ff030204081060070101ff0302040830060201ff03020418050301ff03020c040401ff0306030501ff0504081020400180080003af0180020102047c030102080202040478030102100202040c0202080870030102200202041c0202081802021010600301043c020208380202103002022020407f040004b1010104b00180020101fe010504081060070101fe0105040830060201fe01050418050301fe01050c040401fe0109030501ff0504081020407e080003af0180020104027e030104080202020678030104100202020e0202080870030104200202021e020208180202101060030104400202023e0202083802021030407d040004b1010104b00180020101fc030306081060070101fc0303060830060201fc03030618050301fc03030e040401fc0309081020407c0800,365) else (0x180810030140010320020e03014001032004020202020c03010838020220200202200103081802023010020230010310080803014001032001031002060301400103200402020202040189040001c030080703021c0188080010100202180103080802021e01030e0103060240030130100202380103080802023e01030e01030602200301301aa80203301aa7020320200202380103180802023e01031e0103060210030120200202300103101002023e01031e01030e02080301202002023001031010020238010318010308080201870400018501001010400301380820030120200202380802023c0402023e0210030120200202101002021c0402021e0208030120200401830400,266)))))) else (if page<41 then (if page<34 then (if page<30 then (if page<28 then (0x10010302041c030104041803011030020220200202201010030140010320040c0301400103200802020404080301023e020220200202201e020230100202300103100e02018f040001c0201e01050408018e08001c0440030120010304023e030120010304080202020638030140010304021e030102061803012010100301202002020c1acc02030c1acb0203300103100c040301400103200202018d040001e0100c03030638070101c0201c03030608018c080001c0300c02010918018a080010100202180103080840030120010310010308023e03012001031001030804020202023c03012020020230100202380103080820030140010310010308021e03014001031001030804020202021c030110300202202002022001031010020238081001890400,295) else (if page<29 then (0x200404030120200202200103021e0202380802023801031806020197040001c0380601050c100196080020010304023e0301020e3003013c0420030140010304021e030140010304100202020e10030120180803012020020238010318040403014001032002020195040001c0380403030e100194080001e018040201113001920800101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301181ab80203181ab702034001031008020202060202040418030120101003010c1ac802030c1ac702034001032004020202020c030104040801910400101002021e01030e0240030120010310010302043c030120010310080202040438030140041c018f0400,299) else (0x20e020208083003013c0420030140010304021e03014001030408020202061803014001030410020208081003012020040301400103200202019d0400019c0100200103040838030108083003014001030410020208081003012020040301201e02023c01031c0202019b0400180840030120010308023e030120010308043c030120010308100202020e0202040c30030120200202380820030140010308021e03014001030804020202021c030140010308100202020e0202040c1003012018080301400103200402020202040199040020010308010302043c0301040c300301380820030140010308041c030140010308100202040c10030120200202200103081802023e0208030140040401970400,274))) else (if page<32 then (if page<31 then (0x38010308060201a7040010010308010304023e0301021e200301380810030140020e030130080803014001031001030402060301301002020c1acc02030c1acb0203300103040c020238010308080202380103080404030140010310010308020201a5040001f008040201212001a2080020023e0301200802020206380301020e0202080830030140021e0301020618030140100202020e020208081001a1040001e01f0302040830070101c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e0220030140010302041c030140010302080202040418030140010302100202080810019f040003b1019e02001c0440030120010304023e03012001030408380301200103041030019d0400,300) else (0x10010304200202081820030130100401ad0400100103040103020838030108182003013c0402023e021003014001030408080301301002023e01030e02040301301002023c01030c040201ab040001aa0100080840030110010308023e030110010308043c030110010308200202021e0202041c20030110300202380810030140010308020e03014001030804020202020c0301481a900203481a8f40030208380202301002023001030808080301400103100206030140010310040401a9040003b101a8020010010308010302043c0301041c200301380802023e0103060210030140010308040c03013008080301400103100103020404030130100202300103020e020238010308080201a70400,272)) else (if page<33 then (0x301a9702030801030210300301080103022002021010200301083802023e02080301041ad00203041acf02034001030204040301023e02023808020202060201b7040003b101b60200040440030108010304103003010801030420020210102003010838080301043c0202380804030140010308020201b5040003b101b402001010200301380802023e020403013c04020204010302020201b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c0301400802020206020204040801b104000e0240030110010302083803011001030220020208182003013e02100301400103020808030130100201af04000c0440030110010304083801ad0400,294) else (0x100802021c01030c04080301200103100103040206030110100202100c020218010308080202180103080103040404030120010310010308020201c5040002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c1040003b101c0020002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe01050408102001be080004023e03010206380301020e30030140020201bd040001fc03030608102001bc0800020240030104010302202003013e020401bb040001fc02010908102001ba080008023e030102023c030108100202020e0202040c30030108200202021e0202041c02021010200301083808030140020603014004020202020401b904000602400301301a98103001b70500,318)))) else (if page<37 then (if page<35 then (0xc042003011001030408180301041c020210100202100c04030120010310020201cd040003b101cc02002001030401030208080301101002021e02040301101002021c0402020c010302020201cb0400080820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c9040010010308010302041c030120010308010302040c030110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c7040010010308010304021e030120010308010304020e030110100801c50400,267) else (if page<36 then (0x4100202020e0202080810030120020201dd040002022003011e020401db040008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d90400060220030108010302101003011e0208030118080201d704000404200301080103041010030118080401d5040008010304010302101003011c0402021e01030202080301180802021e01030602040301180802021c010304040201d3040001d2010010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf0400,295) else (0x1ff0285020003b101fe020003b101fc020002020201fb040003b101fa020002020401f90400020404030102060201f704000402060301040404030108020201f504000c1ac802030c1ac704030202020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e03010408020202060803010c1acc02030c1acb0203040c04030110020201ed040008020e03010804020202020c0301080808030110020603011004020202020401e9040006021003010e0208030108080201e7040004041003010c0408030108080401e50400080802020e01030602040301080802020c010304040201e3040001e2010002021c0301020602020404180301020e0202040c020208081001e1040003b101e0020002041c030102080202040418030102100202040c02020808100301021e0201df040004021e03010408020202061801dd0400,335))) else (if page<39 then (if page<38 then (0x1e9010101e7029d020001fb010101f7010101f5010101f1010101eb010101e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb0299020001ff010101fb010101f9010101f3010101f1010101eb029702000281010101fb010101f5010101f1010101ef0295020035c60101028501010281010101fd010101fb010101f7010101f302910200028701010283010101ff010101fd010101f9010101f3028f020002890101028501010281010101ff010101f9010101f7028d0200028d010102890101028501010281010101ff010101fb0289020035d00101028f0101028b010102870101028301010281010101fb0287020035d2010102910101028d01010289010102850101028102850200,278) else (0x1e1010101dd010101d7010101d3010101cf02b3020001e5010101e3010101dd010101db010101d7010101d302b1020035a8010101e7010101e5010101df010101dd010101d9010101d302af020035aa010101e9010101e7010101e1010101df010101d9010101d702ad020001eb010101e9010101e3010101e1010101db010101d702ab020035ae010101ed010101eb010101e5010101e1010101df010101db02a9020001ef010101ed010101e7010101e3010101e1010101db02a7020001f1010101ef010101e9010101e5010101e1010101df02a5020001f5010101f102a1020035b8010101f7010101f3010101f1010101ed010101e9010101e3029f020035ba010101f9010101f5010101f3010101ef029d0200,278)) else (if page<40 then (0x1c9010101c5010101c1010101bf010101bb02c9020001d1010101cb010101c7010101c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020001d9010101d7010101d3010101cf010101c9010101c702bd0200359c010101db010101d9010101d5010101d1010101cb010101c702bb020001dd010101db010101d7010101d1010101cf010101cb02b9020035a0010101df010101dd010101d9010101d3010101d1010101cb02b7020035a2010101e1010101df010101db010101d5010101d1010101cf02b5020001e302b30200,278) else (0x1a9010101a702dd020034fc010101bd010101b7010101b5010101b1010101ab010101a702db020001bf010101b9010101b7010101b1010101af010101ab02d902003580010101c1010101bb010101b9010101b3010101b1010101ab02d702003582010101c3010101bd010101bb010101b5010101b1010101af02d5020001c5010101bf010101bd010101b7010101b3010101af02d3020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c9010101c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf010101b9010101b702cd02002fcc010101cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf02c90200,278))))) else (if page<48 then (if page<44 then (if page<42 then (0x1910101018f02f5020034e6010101a7010101a30101019d0101019b010101970101019302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f0101019b02e9020034f0010101b1010101ad010101a7010101a3010101a10101019b02e7020034f2010101b3010101af010101a9010101a5010101a10101019f02e5020001b5010101b1010101ab010101a7010101a30101019f02e3020034f6010101b7010101b1010101af010101ab010101a7010101a302e1020001b9010101b3010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af02dd0200,278) else (if page<43 then (0x1910101018f038d020001a5010101a10101019d0101019901010197010101930389020001a7010101a30101019f0101019b01010199010101930387020001ab010101a7010101a30101019f0101019b01010197038302000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd02002f9c0101019d0101019901010195010101910101018b0101018702fb020034de0101019f0101019b01010197010101910101018f0101018b02f9020001a10101019d0101019901010193010101910101018b02f7020001a30101019f0101019b0101019502f50200,278) else (0x7b01017901017303a702000189010101870101018101017d01017901017703a50200018d010101890101018303a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b010101870101018101017f039d020001930101018f0101018d010101890101018301017f039b02000195010101910101018f01010189010101870101018303990200019701010193010101910101018b010101890101018303970200019901010195010101930101018d010101890101018703950200019d0101019901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197038d0200,271))) else (if page<46 then (if page<45 then (0x6103bd02007301017101016d01016901016301015f03bb02007501017301016f01016901016701016303b902007701017501017101016b01016901016303b702007901017701017301016d01016901016703b502007b01017901017501016f01016b01016703b302007d01017b01017501017301016f01016b03b102007f01017d01017701017501017101016b03af0200018101017f01017901017701017101016f03ad020001830101018101017b01017901017301016f03ab020001850101018301017d01017901017701017303a9020001870101018501017f03a70200,223) else (0x5d01015701015501014f01014b01014703d302005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015701015303c902006901016301015f01015b01015901015303c702006b01016501016101015d01015901015703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02007101016f01016b01016703bd0200,214)) else (if page<47 then (0x3d01013901013701013303e902004901014501013f01013b01013901013303e702004b01014701014101013d01013901013703e502004d01014901014301013f01013b01013703e302004f01014901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005501014f01014d01014901014301013f03db02005701015101014f01014901014701014303d902005901015301015101014b01014901014303d702005b01015501015301014d01014901014703d50200,214) else (0x20487020002048302002f01012b01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003b01013701013301012d01012901012703f502003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004301013f01013901013701013101012f03ed02004701014303e90200,218)))) else (if page<51 then (if page<49 then (0xc04f102003f04f0020004ef010004e901004801014601012a01011604e702004a01013c0102200c02014401020a0204e50300190101210c02013a090304e4040004e3010004e1010004df010004dd01005601015401015201013801012401010e01010c0c02010c0b04d9030004d7010004d501006001014201012e01013c2202011801014801024601020c160201023a0c1504010a04cf02003d0c02024502160301021a140c0a010d0702021c1f0b04040a020c0a04ce050004c9010004c7010004c5010004c3010004c1010004bf010004bd010004bb010004b901000204af02000204ab02000204a702000204a3020002049f020002049b02000204970200020493020002048f020002048b0200,272) else (if page<50 then (0x172e8805dd0300172dfa0201172df80201172df605d903001728b802011728b605d703001728a402011728a205d50300172dea0201172de80201172de60201172de405d30300172890020117288e05d10300172dd60201172dd40201172dd205cf0300172db00201172dae0201172dac05c9030027ed01011727d805c50300172d9e0201172d9c0201172d9a05c30300172d8a0201172d880201172d8605c1030027c905bd02002d8b0101172cf80201172cf605bb03002cf90101172ce405b703002ce505b5020005b101000205ad02000205ab020005a9010005a7010005a5010005a3010005a10100059f0100059d0100059b0100059901001e01011c01011a05910200058f01000589010005870100058501000581010004ff01003001012e01011404fd020004fb010004f9010004f7010004f501003a04f10200,317) else (0x172fe6068b0300172a960201172a9406890300172fda0201172fd80201172fd60201172fd406870300172fc60201172fc40201172fc20201172fc0068503001729f402011729f202011729f006810300172fb40201172fb20201172fb005ff0300172fa00201172f9e0201172f9c05fd03001729e202011729e005fb0300172f8e0201172f8c0201172f8a05f903001729ce02011729cc05f703001729bc02011729b805f50300172efe0201172efc0201172efa0201172ef805f30300172ee80201172ee60201172ee405f103001729ac05ef03001729960201172994020117299205ed0300172ed80201172ed60201172ed40201172ed205eb0300172982020117298002011728fe05e90300172ec60201172ec40201172ec20201172ec005e70300172eb20201172eb00201172eae0201172eac05e503001728f002011728ee05e30300172ea20201172ea00201172e9e0201172e9c05df0300172e8e0201172e8c0201172e8a05dd0300,364))) else (if page<53 then (if page<52 then (0x152ebb0200152ea70200152ea50200152e910200152e8f0200152df90200152df70200152de10200152dcb0200152dc90200152db50200152db30200152d870200172bd00201172bce06b10300173192020117319006af03001730fe02011730fc02011730fa06ad0300172bc00201172bbe06ab03001730ec02011730ea02011730e806a90300172bac06a70300172b980201172b9606a503001730dc02011730da02011730d802011730d606a303001730c802011730c602011730c402011730c206a10300172b86069f0300172af40201172af2069d03001730b802011730b602011730b402011730b202011730b0069b0300172ae2069903001730a602011730a402011730a202011730a0020117309e06970300173090020117308e020117308c020117308a06950300172ffc0201172ffa0201172ff806910300172ac00201172abe068f0300172aaa0201172aa8068d0300172fec0201172fea0201172fe8068b0300,358) else (0x15338d020015338b02001532f902001532f702001532f502001532e302001532e102001532df02001532cb02001532c902001532c702001532b302001532b1020015329b020032990100153283020015328102001531eb02001531e902001531d502001531d302001531bf02001531bd02001531a902001531a702001531a502001531930200153191020015318f02001530fd02001530fb02001530f902001530e702001530e502001530e302001530cf02001530cd02001530b902001530b702001530a302001530a1020015309f020015308d020015308b020015308902001530870200152ff50200152ff30200152ff10200152fdf0200152fdd0200152fdb0200152fc90200152fc50200152fb30200152faf0200152fad0200152f9b0200152f990200152f970200152eeb0200152ee90200152ed10200152ebd0200,319)) else (if page<54 then (0x1535f902001535f702001535f502001535f302001535e302001535e102001535df02001535dd02001535db02001535cb02001535c902001535c702001535c502001535b502001535b302001535b102001535af020015359f020015359d020015359b0200153599020015358902001535870200153585020015358302001534ef02001534db02001534d902001534d702001534d502001534c502001534c302001534c102001534bf02001534af02001534ad02001534ab02001534a902001534a7020015349902001534970200153495020015349302001534910200153483020015348102001533ff02001533fd02001533fb02001533eb02001533e902001533e702001533e502001533d502001533d302001533d102001533cf02001533bb02001533a702001533a502001533a302001533a10200153391020015338f0200,320) else (0x37d901001537c302001537c102001537ad02001537ab02001537a90200153797020015379502001537930200153791020015378102001536ff02001536fd02001536fb02001536eb02001536e902001536e702001536e502001536e302001536d502001536d302001536d102001536cf02001536bd02001536bb02001536b902001536b702001536b502001536a502001536a302001536a1020015369f020015368f020015368d020015368b02001536890200,179))))))) else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0)
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.u13Bank0 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.u13Bank0).symm
def seedNeed : Nat := 0xfffbfffffefffffffffffffffffffefb7ffffffbffffffffffffffffffffffffffffffffffffffffff3febf9e304bf01c02bffff000fff0178c17c0003ffffdf07ffc2ffffc021b0040077e3ffe00a38e2ffffe7803fc3ffff03f400fc0fff000400100000000001fffff000fff81ffffe000800200004003ffe04080001fffff0000381fff8007e001f81fffa818018400fe040004a09cfffc0061a00bf021fedbf0007e020000201010080383c59af8001000000ffff040fe07c4e03d7640800e8320fffffffbfeb103f80000e059cd9868fc01e00042f79c00000000800282f602fffffff810001d20107a006085fa10c10f3e3820c141c44318fffffff0d80bfe4014140130681820e0d0dfffffffc0c05008017a1001008fa3e01f8602aa03f8003f7f000007cf2914b7f2040014102037980c2301d206600000097d87d90019bd90c003e0040c44080383370fffffffff8000001bc05d503f00711fff881c000fcf80481edf80000205b78803fffffffffffe3fff047e2fbc01f00040020d0f00fb3d2fff94ce83e403f801f85800c00e1007fd9a17fff0020006080000f89a5b40000001fffc0097fffffe27ffffffffff
def seedValue (i : Nat) : Nat := bankIn (if i<3492 then if seedNeed.testBit i then i else 0 else 0)
def build4 : Nat → (Nat → Nat) → Store4
      | 0,v => .tip (v 0)
      | n+1,v => .node (build4 n (fun j=>v (4*j))) (build4 n (fun j=>v (4*j+1))) (build4 n (fun j=>v (4*j+2))) (build4 n (fun j=>v (4*j+3)))
    def Claims4 (f : Nat → Bool) : Store4 → Prop
      | .tip m => Replay.Sat f m
      | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d
    theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
      induction s with
      | tip m => exact fun _ => h
      | node a b c d iha ihb ihc ihd =>
        obtain ⟨ha,hb,hc,hd⟩ := h
        intro i
        rw [get4]
        split <;> split
        · exact iha ha _
        · exact ihb hb _
        · exact ihc hc _
        · exact ihd hd _
    theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
      induction n generalizing v with
      | zero => exact h 0
      | succ n ih => exact ⟨ih _ (fun j=>h (4*j)),ih _ (fun j=>h (4*j+1)),ih _ (fun j=>h (4*j+2)),ih _ (fun j=>h (4*j+3))⟩
def s0 : Store4 := build4 6 seedValue
theorem seedInit (f : Nat → Bool) (h : ∀ j<3492, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.u13Bank0) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · split
        · exact h _ (by assumption)
        · exact h 0 (by decide)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1,0xe005,3,0x433a8000⟩,
⟨8,0x16005,3,0x2033a8000⟩,
⟨11,0x26005,3,0x2c33a8000⟩,
⟨19,0x16007,3,0x4c33a8000⟩,
⟨23,0x26007,3,0x5c33a8000⟩,
⟨29,0x2600b,3,0x7433a8000⟩,
⟨2,0x34012005,2,0x10000⟩,
⟨3,0x54012005,2,0x18000⟩,
⟨4,0x94012005,2,0x20000⟩,
⟨5,0x114012005,2,0x28000⟩,
⟨9,0x9401a005,2,0x48000⟩,
⟨10,0x11401a005,2,0x50000⟩,
⟨12,0x9402a005,2,0x60000⟩,
⟨13,0x11402a005,2,0x68000⟩,
⟨14,0x11404a005,2,0x70000⟩,
⟨15,0x3c012007,2,0x78000⟩,
⟨16,0x5c012007,2,0x80000⟩,
⟨17,0x9c012007,2,0x88000⟩,
⟨18,0x11c012007,2,0x90000⟩,
⟨20,0x5c01e007,2,0xa0000⟩,
⟨21,0x9c01e007,2,0xa8000⟩,
⟨22,0x11c01e007,2,0xb0000⟩,
⟨24,0x9c02e007,2,0xc0000⟩,
⟨25,0x11c02e007,2,0xc8000⟩,
⟨26,0x11c04e007,2,0xd0000⟩,
⟨27,0x1a00b,3,0x6c1838000⟩,
⟨28,0x1e00b,3,0x701838000⟩,
⟨30,0x3600b,3,0x781838000⟩,
⟨31,0x9600b,3,0x7c1838000⟩,
⟨67,0x4401a005,2,0x2181ff⟩,
⟨239,0xb402200d,2,0x7781ff⟩,
⟨240,0x13402200d,2,0x7801ff⟩,
⟨68,0xb401a005,2,0x2201ff⟩,
⟨69,0x13401a005,2,0x2281ff⟩,
⟨245,0x13405a00d,2,0x7a81ff⟩,
⟨32,0x2a013,3,0x8028f8000⟩,
⟨33,0x2e013,3,0x8428f8000⟩,
⟨34,0x36013,3,0x8828f8000⟩,
⟨35,0x66013,3,0x8c28f8000⟩,
⟨70,0x6402a005,2,0x2301ff⟩,
⟨384,0xd4032015,2,0xc001ff⟩,
⟨385,0x154032015,2,0xc081ff⟩,
⟨71,0xd402a005,2,0x2381ff⟩,
⟨72,0x15402a005,2,0x2401ff⟩,
⟨389,0x15406a015,2,0xc281ff⟩,
⟨493,0xec03e01b,2,0xf681ff⟩,
⟨494,0x16c03e01b,2,0xf701ff⟩,
⟨496,0x16c07601b,2,0xf801ff⟩,
⟨499,0x13601b,3,0x7cc3b881ff⟩,
⟨495,0x4201b,3,0x7bc3b881ff⟩,
⟨387,0x36015,3,0x60c3b881ff⟩,
⟨243,0x3600d,3,0x3cc3b881ff⟩,
⟨497,0x7a01b,3,0x7c43b881ff⟩,
⟨498,0xba01b,3,0x7c83b881ff⟩,
⟨388,0x42015,3,0x6103b881ff⟩,
⟨244,0x4200d,3,0x3d03b881ff⟩,
⟨514,0x7a021,3,0x8083b881ff⟩,
⟨516,0xba021,3,0x8103b881ff⟩,
⟨242,0x2a00d,3,0x3c83b881ff⟩,
⟨390,0x7a015,3,0x6183b881ff⟩,
⟨391,0xba015,3,0x61c3b881ff⟩,
⟨246,0x7a00d,3,0x3d83b881ff⟩,
⟨247,0xba00d,3,0x3dc3b881ff⟩,
⟨527,0xba03d,3,0x83c3b881ff⟩,
⟨226,0x4700b803c010006802800c,2,0x7101ff⟩,
⟨517,0x142021,3,0x8143b881ff⟩,
⟨528,0x17a03d,3,0x8403b881ff⟩,
⟨538,0x1ba05d,3,0x8683b881ff⟩,
⟨465,0x8403e019,2,0xe881ff⟩,
⟨335,0x8403e011,2,0xa781ff⟩,
⟨512,0x10404201f,2,0x10001ff⟩,
⟨513,0x18404201f,2,0x10081ff⟩,
⟨334,0x84032011,2,0xa701ff⟩,
⟨466,0x104042019,2,0xe901ff⟩,
⟨467,0x184042019,2,0xe981ff⟩,
⟨336,0x104042011,2,0xa801ff⟩,
⟨337,0x184042011,2,0xa881ff⟩,
⟨515,0x184082021,2,0x10181ff⟩,
⟨36,0x23,4,0x4816b41838000⟩,
⟨53,0x49014806401a00b004a004,2,0x1a8024⟩,
⟨52,0x49014806401a00a004a004,2,0x1a0024⟩,
⟨51,0x49014806401600a004a004,2,0x198024⟩,
⟨640,0x49014806401a00b0050025,2,0x1400024⟩,
⟨97,0x49814c06601b00b804e006,2,0x308024⟩,
⟨96,0x49814c06601b00a004e006,2,0x300024⟩,
⟨95,0x49814c06601700a004e006,2,0x2f8024⟩,
⟨94,0x49814c03601700a004e006,2,0x2f0024⟩,
⟨776,0x5e02d,3,0xc203f68307⟩,
⟨779,0x7602d,3,0xc2c3f68307⟩,
⟨220,0x5a00b,3,0x3703f68307⟩,
⟨781,0xd602d,3,0xc343f68307⟩,
⟨784,0x7602f,3,0xc403f68307⟩,
⟨221,0x5e00b,3,0x3743f68307⟩,
⟨786,0xd602f,3,0xc483f68307⟩,
⟨222,0x7600b,3,0x3783f68307⟩,
⟨793,0xd603b,3,0xc643f68307⟩,
⟨223,0xd600b,3,0x37c3f68307⟩,
⟨214,0x25406a01d00b805800a,3,0x3581838024⟩,
⟨794,0x17603b,3,0xc683f68307⟩,
⟨666,0xc405a025,2,0x14d0307⟩,
⟨777,0xf406202d,2,0x1848307⟩,
⟨249,0xc405a00d,2,0x7c8307⟩,
⟨778,0x1b406202d,2,0x1850307⟩,
⟨667,0xf405a025,2,0x14d8307⟩,
⟨248,0xb404a00d,2,0x7c0307⟩,
⟨668,0x1b405a025,2,0x14e0307⟩,
⟨780,0x1b407a02d,2,0x1860307⟩,
⟨250,0x1b405a00d,2,0x7d0307⟩,
⟨700,0xc405e027,2,0x15e0307⟩,
⟨782,0xfc06202f,2,0x1870307⟩,
⟨300,0xc405e00f,2,0x960307⟩,
⟨783,0x1bc06202f,2,0x1878307⟩,
⟨701,0xfc05e027,2,0x15e8307⟩,
⟨299,0xbc04e00f,2,0x958307⟩,
⟨702,0x1bc05e027,2,0x15f0307⟩,
⟨301,0xfc05e00f,2,0x968307⟩,
⟨785,0x1bc07e02f,2,0x1888307⟩,
⟨302,0x1bc05e00f,2,0x970307⟩,
⟨363,0x4c816407201d00d8066012,2,0xb58024⟩,
⟨362,0x4c816407201d00d0066012,2,0xb50024⟩,
⟨361,0x4c816407201b00d0066012,2,0xb48024⟩,
⟨791,0x1ec07a03b,2,0x18b8307⟩,
⟨789,0xfc076033,2,0x18a8307⟩,
⟨506,0xfc07601b,2,0xfd0307⟩,
⟨792,0x1ec07e03b,2,0x18c0307⟩,
⟨505,0xec06601b,2,0xfc8307⟩,
⟨790,0x1ec076033,2,0x18b0307⟩,
⟨507,0x1ec07601b,2,0xfd8307⟩,
⟨524,0x10407a03b,2,0x10601ff⟩,
⟨521,0xf4076035,2,0x10481ff⟩,
⟨525,0x1f407a03b,2,0x10681ff⟩,
⟨522,0x10407a035,2,0x10501ff⟩,
⟨519,0x10407a02d,2,0x10381ff⟩,
⟨526,0x1f408203d,2,0x10701ff⟩,
⟨518,0xf406a02d,2,0x10301ff⟩,
⟨523,0x1f407a035,2,0x10581ff⟩,
⟨520,0x1f407a02d,2,0x10401ff⟩,
⟨37,0x43,4,0x4a16b428f8000⟩,
⟨57,0x51018806402a013008a004,2,0x1c8025⟩,
⟨56,0x51018806402a012008a004,2,0x1c0025⟩,
⟨55,0x510188064026012008a004,2,0x1b8025⟩,
⟨54,0x510188054026012008a004,2,0x1b0025⟩,
⟨1113,0x51018806402a0130090045,2,0x22c8025⟩,
⟨101,0x51818c06602b013808e006,2,0x328025⟩,
⟨100,0x51818c06602b012008e006,2,0x320025⟩,
⟨99,0x51818c066027012008e006,2,0x318025⟩,
⟨98,0x51818c056027012008e006,2,0x310025⟩,
⟨1114,0x51818c06602b0138090047,2,0x22d0025⟩,
⟨218,0x52819406a02d013809600a,2,0x6d0025⟩,
⟨217,0x52819406a02d013009600a,2,0x6c8025⟩,
⟨216,0x52819406a027013009600a,2,0x6c0025⟩,
⟨1312,0xae055,3,0x148046d051f⟩,
⟨1315,0xb6055,3,0x148c46d051f⟩,
⟨1317,0xe6055,3,0x149446d051f⟩,
⟨367,0xaa013,3,0x5bc46d051f⟩,
⟨1320,0xb6057,3,0x14a046d051f⟩,
⟨1322,0xe6057,3,0x14a846d051f⟩,
⟨368,0xae013,3,0x5c046d051f⟩,
⟨1326,0xe605b,3,0x14b846d051f⟩,
⟨369,0xb6013,3,0x5c446d051f⟩,
⟨370,0xe6013,3,0x5c846d051f⟩,
⟨364,0x2a407202d01580a8012,3,0x5b028f8025⟩,
⟨1327,0x1b605b,3,0x14bc46d051f⟩,
⟨1313,0x1740b2055,2,0x290851f⟩,
⟨1144,0x1640aa045,2,0x23c051f⟩,
⟨1314,0x1d40b2055,2,0x291051f⟩,
⟨401,0x1640aa015,2,0xc8851f⟩,
⟨1145,0x1740aa045,2,0x23c851f⟩,
⟨1316,0x1d40ba055,2,0x292051f⟩,
⟨1146,0x1d40aa045,2,0x23d051f⟩,
⟨400,0x15408a015,2,0xc8051f⟩,
⟨402,0x1d40aa015,2,0xc9051f⟩,
⟨1318,0x17c0b2057,2,0x293051f⟩,
⟨1171,0x1640ae047,2,0x249851f⟩,
⟨1319,0x1dc0b2057,2,0x293851f⟩,
⟨445,0x1640ae017,2,0xde851f⟩,
⟨1172,0x17c0ae047,2,0x24a051f⟩,
⟨1321,0x1dc0be057,2,0x294851f⟩,
⟨446,0x17c0ae017,2,0xdf051f⟩,
⟨1173,0x1dc0ae047,2,0x24a851f⟩,
⟨444,0x15c08e017,2,0xde051f⟩,
⟨447,0x1dc0ae017,2,0xdf851f⟩,
⟨1323,0x17c0ba05b,2,0x295851f⟩,
⟨1221,0x1740b604b,2,0x262851f⟩,
⟨1324,0x1ec0ba05b,2,0x296051f⟩,
⟨1222,0x17c0b604b,2,0x263051f⟩,
⟨1325,0x1ec0be05b,2,0x296851f⟩,
⟨509,0x17c0b601b,2,0xfe851f⟩,
⟨1223,0x1ec0b604b,2,0x263851f⟩,
⟨508,0x16c09601b,2,0xfe051f⟩,
⟨510,0x1ec0b601b,2,0xff051f⟩,
⟨535,0x1840ba05b,2,0x10b81ff⟩,
⟨530,0x1740b604d,2,0x10901ff⟩,
⟨536,0x1f40ba05b,2,0x10c01ff⟩,
⟨533,0x1840ba055,2,0x10a81ff⟩,
⟨531,0x1840ba04d,2,0x10981ff⟩,
⟨537,0x1f40c205d,2,0x10c81ff⟩,
⟨529,0x1740aa04d,2,0x10881ff⟩,
⟨534,0x1f40ba055,2,0x10b01ff⟩,
⟨532,0x1f40ba04d,2,0x10a01ff⟩,
⟨1454,0xce065,3,0x16b848885ad⟩,
⟨1459,0xd6065,3,0x16cc48885ad⟩,
⟨1461,0xe6065,3,0x16d448885ad⟩,
⟨1465,0xd6067,3,0x16e448885ad⟩,
⟨1467,0xe6067,3,0x16ec48885ad⟩,
⟨1469,0xe606b,3,0x16f448885ad⟩,
⟨641,0x16203901a80cc064,4,0x50216b40128024⟩,
⟨1462,0x1ca065,3,0x16d848885ad⟩,
⟨1468,0x1ce067,3,0x16f048885ad⟩,
⟨1455,0x1b40d2065,2,0x2d785ad⟩,
⟨1456,0x1d40d2065,2,0x2d805ad⟩,
⟨1147,0x1a40ca045,2,0x23d85ad⟩,
⟨680,0x1a40ca025,2,0x15405ad⟩,
⟨1460,0x1d40da065,2,0x2da05ad⟩,
⟨1148,0x1b40ca045,2,0x23e05ad⟩,
⟨681,0x1b40ca025,2,0x15485ad⟩,
⟨1149,0x1d40ca045,2,0x23e85ad⟩,
⟨682,0x1d40ca025,2,0x15505ad⟩,
⟨679,0x19408a025,2,0x15385ad⟩,
⟨1463,0x1bc0d2067,2,0x2db85ad⟩,
⟨1464,0x1dc0d2067,2,0x2dc05ad⟩,
⟨1174,0x1a40ce047,2,0x24b05ad⟩,
⟨713,0x1a40ce027,2,0x16485ad⟩,
⟨1466,0x1dc0de067,2,0x2dd05ad⟩,
⟨1175,0x1bc0ce047,2,0x24b85ad⟩,
⟨714,0x1bc0ce027,2,0x16505ad⟩,
⟨1176,0x1dc0ce047,2,0x24c05ad⟩,
⟨715,0x1dc0ce027,2,0x16585ad⟩,
⟨712,0x19c08e027,2,0x16405ad⟩,
⟨796,0xda06b,3,0xc702d68307⟩,
⟨797,0xde06b,3,0xc742d68307⟩,
⟨798,0xf606b,3,0xc782d68307⟩,
⟨795,0xd604b,3,0xc6c2d68307⟩,
⟨1328,0xea073,3,0x14c02d6851f⟩,
⟨1329,0xee073,3,0x14c42d6851f⟩,
⟨1330,0xf6073,3,0x14c82d6851f⟩,
⟨894,0xe6033,3,0xdf82d6851f⟩,
⟨38,0x116087,3,0x9833a8000⟩,
⟨39,0x126087,3,0x9c33a8000⟩,
⟨42,0x12608b,3,0xa833a8000⟩,
⟨1654,0x6081840a2049022810c084,2,0x33b0675⟩,
⟨1655,0x23c112087,2,0x33b8675⟩,
⟨1656,0x25c112087,2,0x33c0675⟩,
⟨1657,0x29c112087,2,0x33c8675⟩,
⟨1658,0x31c112087,2,0x33d0675⟩,
⟨1659,0x25c11e087,2,0x33d8675⟩,
⟨1660,0x29c11e087,2,0x33e0675⟩,
⟨1661,0x31c11e087,2,0x33e8675⟩,
⟨1662,0x29c12e087,2,0x33f0675⟩,
⟨1663,0x31c12e087,2,0x33f8675⟩,
⟨1664,0x31c14e087,2,0x3400675⟩,
⟨1665,0x11a08b,3,0x1a043f68675⟩,
⟨1666,0x11e08b,3,0x1a083f68675⟩,
⟨1667,0x13608b,3,0x1a0c3f68675⟩,
⟨1668,0x19608b,3,0x1a103f68675⟩,
⟨1759,0x2b412208d,2,0x36f8771⟩,
⟨1760,0x33412208d,2,0x3700771⟩,
⟨1764,0x33415a08d,2,0x3720771⟩,
⟨1669,0x12a093,3,0x1a1446d0675⟩,
⟨1670,0x12e093,3,0x1a1846d0675⟩,
⟨1671,0x136093,3,0x1a1c46d0675⟩,
⟨1672,0x166093,3,0x1a2046d0675⟩,
⟨1835,0x2d4132095,2,0x3958771⟩,
⟨1836,0x354132095,2,0x3960771⟩,
⟨1838,0x35416a095,2,0x3970771⟩,
⟨1895,0x2ec13e09b,2,0x3b38771⟩,
⟨1896,0x36c13e09b,2,0x3b40771⟩,
⟨1897,0x36c17609b,2,0x3b48771⟩,
⟨548,0x14209b,3,0x8903b881ff⟩,
⟨544,0x136095,3,0x8803b881ff⟩,
⟨540,0x13608d,3,0x8703b881ff⟩,
⟨549,0x17a09b,3,0x8943b881ff⟩,
⟨550,0x1ba09b,3,0x8983b881ff⟩,
⟨545,0x142095,3,0x8843b881ff⟩,
⟨541,0x14208d,3,0x8743b881ff⟩,
⟨551,0x17a0a1,3,0x89c3b881ff⟩,
⟨552,0x1ba0a1,3,0x8a03b881ff⟩,
⟨539,0x12a08d,3,0x86c3b881ff⟩,
⟨546,0x17a095,3,0x8883b881ff⟩,
⟨547,0x1ba095,3,0x88c3b881ff⟩,
⟨542,0x17a08d,3,0x8783b881ff⟩,
⟨543,0x1ba08d,3,0x87c3b881ff⟩,
⟨553,0x1ba0bd,3,0x8a43b881ff⟩,
⟨1755,0x6701b80bc050026812808c,2,0x36d8771⟩,
⟨1871,0x28413e099,2,0x3a78771⟩,
⟨1803,0x28413e091,2,0x3858771⟩,
⟨1906,0x30414209f,2,0x3b90771⟩,
⟨1907,0x38414209f,2,0x3b98771⟩,
⟨1802,0x284132091,2,0x3850771⟩,
⟨1872,0x304142099,2,0x3a80771⟩,
⟨1873,0x384142099,2,0x3a88771⟩,
⟨1804,0x304142091,2,0x3860771⟩,
⟨1805,0x384142091,2,0x3868771⟩,
⟨1908,0x3841820a1,2,0x3ba0771⟩,
⟨1673,0xa3,4,0xd1224443f68675⟩,
⟨650,0x6901c80b40560294108024,2,0x1450689⟩,
⟨649,0x6901c80b40540294108024,2,0x1448689⟩,
⟨648,0x6901c80ac0540294108024,2,0x1440689⟩,
⟨647,0x6901680ac0540294108024,2,0x1438689⟩,
⟨689,0x6981cc0b6057029c10c026,2,0x1588689⟩,
⟨688,0x6981cc0b6054029c10c026,2,0x1580689⟩,
⟨687,0x6981cc0ae054029c10c026,2,0x1578689⟩,
⟨690,0x6981cc0b605702a014e026,2,0x1590689⟩,
⟨686,0x69816c0ae054029c10c026,2,0x1570689⟩,
⟨803,0x15e0ad,3,0xc8c3f68307⟩,
⟨804,0x1760ad,3,0xc903f68307⟩,
⟨799,0x15a08b,3,0xc7c3f68307⟩,
⟨805,0x1d60ad,3,0xc943f68307⟩,
⟨806,0x1760af,3,0xc983f68307⟩,
⟨800,0x15e08b,3,0xc803f68307⟩,
⟨807,0x1d60af,3,0xc9c3f68307⟩,
⟨801,0x17608b,3,0xc843f68307⟩,
⟨808,0x1d60bb,3,0xca03f68307⟩,
⟨802,0x1d608b,3,0xc883f68307⟩,
⟨1754,0x3540ea05d02b815808a,3,0x1b683f68689⟩,
⟨1972,0x2c415a0a5,2,0x3da07ed⟩,
⟨2030,0x2f41620ad,2,0x3f707ed⟩,
⟨1766,0x2c415a08d,2,0x37307ed⟩,
⟨2031,0x3b41620ad,2,0x3f787ed⟩,
⟨1973,0x2f415a0a5,2,0x3da87ed⟩,
⟨1765,0x2b414a08d,2,0x37287ed⟩,
⟨1974,0x3b415a0a5,2,0x3db07ed⟩,
⟨2032,0x3b417a0ad,2,0x3f807ed⟩,
⟨1767,0x3b415a08d,2,0x37387ed⟩,
⟨1989,0x2c415e0a7,2,0x3e287ed⟩,
⟨2033,0x2fc1620af,2,0x3f887ed⟩,
⟨1790,0x2c415e08f,2,0x37f07ed⟩,
⟨2034,0x3bc1620af,2,0x3f907ed⟩,
⟨1990,0x2fc15e0a7,2,0x3e307ed⟩,
⟨1789,0x2bc14e08f,2,0x37e87ed⟩,
⟨1991,0x3bc15e0a7,2,0x3e387ed⟩,
⟨1791,0x2fc15e08f,2,0x37f87ed⟩,
⟨2035,0x3bc17e0af,2,0x3f987ed⟩,
⟨1792,0x3bc15e08f,2,0x38007ed⟩,
⟨880,0x6c81e40ba05b02cc124032,2,0x1b80689⟩,
⟨879,0x6c81e40ba05a02cc124032,2,0x1b78689⟩,
⟨878,0x6c81e40b605a02cc124032,2,0x1b70689⟩,
⟨2038,0x3ec17a0bb,2,0x3fb07ed⟩,
⟨2036,0x2fc1760b3,2,0x3fa07ed⟩,
⟨1900,0x2fc17609b,2,0x3b607ed⟩,
⟨2039,0x3ec17e0bb,2,0x3fb87ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a1 : List (Nat × Nat) := [(1,0xe005),(2,0x34012005),(3,0x54012005),(4,0x94012005),(5,0x114012005),(8,0x16005),(9,0x9401a005),(10,0x11401a005),(11,0x26005),(12,0x9402a005),(13,0x11402a005),(14,0x11404a005),(15,0x3c012007),(16,0x5c012007),(17,0x9c012007),(18,0x11c012007),(19,0x16007),(20,0x5c01e007),(21,0x9c01e007),(22,0x11c01e007),(23,0x26007),(24,0x9c02e007),(25,0x11c02e007),(26,0x11c04e007),(27,0x1a00b),(28,0x1e00b),(29,0x2600b),(30,0x3600b),(31,0x9600b),(32,0x2a013),(33,0x2e013),(34,0x36013),(35,0x66013),(36,0x23),(37,0x43),(38,0x116087),(39,0x126087),(42,0x12608b),(51,0x49014806401600a004a004),(52,0x49014806401a00a004a004),(53,0x49014806401a00b004a004),(54,0x510188054026012008a004),(55,0x510188064026012008a004),(56,0x51018806402a012008a004),(57,0x51018806402a013008a004),(67,0x4401a005),(68,0xb401a005),(69,0x13401a005),(70,0x6402a005),(71,0xd402a005),(72,0x15402a005),(94,0x49814c03601700a004e006),(95,0x49814c06601700a004e006),(96,0x49814c06601b00a004e006),(97,0x49814c06601b00b804e006),(98,0x51818c056027012008e006),(99,0x51818c066027012008e006),(100,0x51818c06602b012008e006),(101,0x51818c06602b013808e006),(214,0x25406a01d00b805800a),(216,0x52819406a027013009600a),(217,0x52819406a02d013009600a),(218,0x52819406a02d013809600a),(220,0x5a00b),(221,0x5e00b),(222,0x7600b),(223,0xd600b),(226,0x4700b803c010006802800c),(239,0xb402200d),(240,0x13402200d),(242,0x2a00d),(243,0x3600d),(244,0x4200d),(245,0x13405a00d),(246,0x7a00d),(247,0xba00d),(248,0xb404a00d),(249,0xc405a00d),(250,0x1b405a00d),(299,0xbc04e00f),(300,0xc405e00f),(301,0xfc05e00f),(302,0x1bc05e00f),(334,0x84032011),(335,0x8403e011),(336,0x104042011),(337,0x184042011),(361,0x4c816407201b00d0066012),(362,0x4c816407201d00d0066012),(363,0x4c816407201d00d8066012),(364,0x2a407202d01580a8012),(367,0xaa013),(368,0xae013),(369,0xb6013),(370,0xe6013),(384,0xd4032015),(385,0x154032015),(387,0x36015),(388,0x42015),(389,0x15406a015),(390,0x7a015),(391,0xba015),(400,0x15408a015),(401,0x1640aa015),(402,0x1d40aa015),(444,0x15c08e017),(445,0x1640ae017),(446,0x17c0ae017),(447,0x1dc0ae017),(465,0x8403e019),(466,0x104042019),(467,0x184042019),(493,0xec03e01b),(494,0x16c03e01b),(495,0x4201b),(496,0x16c07601b),(497,0x7a01b),(498,0xba01b),(499,0x13601b),(505,0xec06601b),(506,0xfc07601b),(507,0x1ec07601b),(508,0x16c09601b),(509,0x17c0b601b),(510,0x1ec0b601b),(512,0x10404201f),(513,0x18404201f),(514,0x7a021),(515,0x184082021),(516,0xba021),(517,0x142021),(518,0xf406a02d),(519,0x10407a02d),(520,0x1f407a02d),(521,0xf4076035),(522,0x10407a035),(523,0x1f407a035),(524,0x10407a03b),(525,0x1f407a03b),(526,0x1f408203d),(527,0xba03d),(528,0x17a03d),(529,0x1740aa04d),(530,0x1740b604d),(531,0x1840ba04d),(532,0x1f40ba04d),(533,0x1840ba055),(534,0x1f40ba055),(535,0x1840ba05b),(536,0x1f40ba05b),(537,0x1f40c205d),(538,0x1ba05d),(539,0x12a08d),(540,0x13608d),(541,0x14208d),(542,0x17a08d),(543,0x1ba08d),(544,0x136095),(545,0x142095),(546,0x17a095),(547,0x1ba095),(548,0x14209b),(549,0x17a09b),(550,0x1ba09b),(551,0x17a0a1),(552,0x1ba0a1),(553,0x1ba0bd),(640,0x49014806401a00b0050025),(641,0x16203901a80cc064),(647,0x6901680ac0540294108024),(648,0x6901c80ac0540294108024),(649,0x6901c80b40540294108024),(650,0x6901c80b40560294108024),(666,0xc405a025),(667,0xf405a025),(668,0x1b405a025),(679,0x19408a025),(680,0x1a40ca025),(681,0x1b40ca025),(682,0x1d40ca025),(686,0x69816c0ae054029c10c026),(687,0x6981cc0ae054029c10c026),(688,0x6981cc0b6054029c10c026),(689,0x6981cc0b6057029c10c026),(690,0x6981cc0b605702a014e026),(700,0xc405e027),(701,0xfc05e027),(702,0x1bc05e027),(712,0x19c08e027),(713,0x1a40ce027),(714,0x1bc0ce027),(715,0x1dc0ce027),(776,0x5e02d),(777,0xf406202d),(778,0x1b406202d),(779,0x7602d),(780,0x1b407a02d),(781,0xd602d),(782,0xfc06202f),(783,0x1bc06202f),(784,0x7602f),(785,0x1bc07e02f),(786,0xd602f),(789,0xfc076033),(790,0x1ec076033),(791,0x1ec07a03b),(792,0x1ec07e03b),(793,0xd603b),(794,0x17603b),(795,0xd604b),(796,0xda06b),(797,0xde06b),(798,0xf606b),(799,0x15a08b),(800,0x15e08b),(801,0x17608b),(802,0x1d608b),(803,0x15e0ad),(804,0x1760ad),(805,0x1d60ad),(806,0x1760af),(807,0x1d60af),(808,0x1d60bb),(878,0x6c81e40b605a02cc124032),(879,0x6c81e40ba05a02cc124032),(880,0x6c81e40ba05b02cc124032),(894,0xe6033),(1113,0x51018806402a0130090045),(1114,0x51818c06602b0138090047),(1144,0x1640aa045),(1145,0x1740aa045),(1146,0x1d40aa045),(1147,0x1a40ca045),(1148,0x1b40ca045),(1149,0x1d40ca045),(1171,0x1640ae047),(1172,0x17c0ae047),(1173,0x1dc0ae047),(1174,0x1a40ce047),(1175,0x1bc0ce047),(1176,0x1dc0ce047),(1221,0x1740b604b),(1222,0x17c0b604b),(1223,0x1ec0b604b),(1312,0xae055),(1313,0x1740b2055),(1314,0x1d40b2055),(1315,0xb6055),(1316,0x1d40ba055),(1317,0xe6055),(1318,0x17c0b2057),(1319,0x1dc0b2057),(1320,0xb6057),(1321,0x1dc0be057),(1322,0xe6057),(1323,0x17c0ba05b),(1324,0x1ec0ba05b),(1325,0x1ec0be05b),(1326,0xe605b),(1327,0x1b605b),(1328,0xea073),(1329,0xee073),(1330,0xf6073),(1454,0xce065),(1455,0x1b40d2065),(1456,0x1d40d2065),(1459,0xd6065),(1460,0x1d40da065),(1461,0xe6065),(1462,0x1ca065),(1463,0x1bc0d2067),(1464,0x1dc0d2067),(1465,0xd6067),(1466,0x1dc0de067),(1467,0xe6067),(1468,0x1ce067),(1469,0xe606b),(1654,0x6081840a2049022810c084),(1655,0x23c112087),(1656,0x25c112087),(1657,0x29c112087),(1658,0x31c112087),(1659,0x25c11e087),(1660,0x29c11e087),(1661,0x31c11e087),(1662,0x29c12e087),(1663,0x31c12e087),(1664,0x31c14e087),(1665,0x11a08b),(1666,0x11e08b),(1667,0x13608b),(1668,0x19608b),(1669,0x12a093),(1670,0x12e093),(1671,0x136093),(1672,0x166093),(1673,0xa3),(1754,0x3540ea05d02b815808a),(1755,0x6701b80bc050026812808c),(1759,0x2b412208d),(1760,0x33412208d),(1764,0x33415a08d),(1765,0x2b414a08d),(1766,0x2c415a08d),(1767,0x3b415a08d),(1789,0x2bc14e08f),(1790,0x2c415e08f),(1791,0x2fc15e08f),(1792,0x3bc15e08f),(1802,0x284132091),(1803,0x28413e091),(1804,0x304142091),(1805,0x384142091),(1835,0x2d4132095),(1836,0x354132095),(1838,0x35416a095),(1871,0x28413e099),(1872,0x304142099),(1873,0x384142099),(1895,0x2ec13e09b),(1896,0x36c13e09b),(1897,0x36c17609b),(1900,0x2fc17609b),(1906,0x30414209f),(1907,0x38414209f),(1908,0x3841820a1),(1972,0x2c415a0a5),(1973,0x2f415a0a5),(1974,0x3b415a0a5),(1989,0x2c415e0a7),(1990,0x2fc15e0a7),(1991,0x3bc15e0a7),(2030,0x2f41620ad),(2031,0x3b41620ad),(2032,0x3b417a0ad),(2033,0x2fc1620af),(2034,0x3bc1620af),(2035,0x3bc17e0af),(2036,0x2fc1760b3),(2038,0x3ec17a0bb),(2039,0x3ec17e0bb)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := Q7RupNew.carry 6 s0 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : Q7RupNew.checkCarry 6 s0 p1 a1 = true := by decide +kernel
def p2 : List Q7RupNew.Step := [
⟨1899,0x2ec16609b,2,0x3b587ed⟩,
⟨2037,0x3ec1760b3,2,0x3fa87ed⟩,
⟨1901,0x3ec17609b,2,0x3b687ed⟩,
⟨1915,0x30417a0bb,2,0x3bd8771⟩,
⟨1912,0x2f41760b5,2,0x3bc0771⟩,
⟨1916,0x3f417a0bb,2,0x3be0771⟩,
⟨1913,0x30417a0b5,2,0x3bc8771⟩,
⟨1910,0x30417a0ad,2,0x3bb0771⟩,
⟨1917,0x3f41820bd,2,0x3be8771⟩,
⟨1909,0x2f416a0ad,2,0x3ba8771⟩,
⟨1914,0x3f417a0b5,2,0x3bd0771⟩,
⟨1911,0x3f417a0ad,2,0x3bb8771⟩,
⟨1674,0xc3,4,0xd14244446d0675⟩,
⟨1121,0x7101c80d40660314108044,2,0x230868a⟩,
⟨1120,0x7101c80d40640314108044,2,0x230068a⟩,
⟨1119,0x7101c80cc0640314108044,2,0x22f868a⟩,
⟨1118,0x7101a80cc0640314108044,2,0x22f068a⟩,
⟨1155,0x7181cc0d6067031c10c046,2,0x241868a⟩,
⟨1154,0x7181cc0d6064031c10c046,2,0x241068a⟩,
⟨1153,0x7181cc0ce064031c10c046,2,0x240868a⟩,
⟨1152,0x7181ac0ce064031c10c046,2,0x240068a⟩,
⟨1156,0x7181cc0d6067032018e046,2,0x242068a⟩,
⟨1211,0x7281d40da067032c11404a,2,0x25d868a⟩,
⟨1210,0x7281d40da066032c11404a,2,0x25d068a⟩,
⟨1209,0x7281d40ce066032c11404a,2,0x25c868a⟩,
⟨1335,0x1ae0d5,3,0x14dc46d051f⟩,
⟨1336,0x1b60d5,3,0x14e046d051f⟩,
⟨1337,0x1e60d5,3,0x14e446d051f⟩,
⟨1331,0x1aa093,3,0x14cc46d051f⟩,
⟨1338,0x1b60d7,3,0x14e846d051f⟩,
⟨1339,0x1e60d7,3,0x14ec46d051f⟩,
⟨1332,0x1ae093,3,0x14d046d051f⟩,
⟨1340,0x1e60db,3,0x14f046d051f⟩,
⟨1333,0x1b6093,3,0x14d446d051f⟩,
⟨1311,0x1e6093,3,0x14d846d051f⟩,
⟨1334,0x3a40f206d03581a8092,3,0x1c9c46d068a⟩,
⟨1831,0x3741b20d5,2,0x46d88da⟩,
⟨2177,0x3641aa0c5,2,0x44088da⟩,
⟨2267,0x3d41b20d5,2,0x46e08da⟩,
⟨1846,0x3641aa095,2,0x39b08da⟩,
⟨2178,0x3741aa0c5,2,0x44108da⟩,
⟨2268,0x3d41ba0d5,2,0x46e88da⟩,
⟨2179,0x3d41aa0c5,2,0x44188da⟩,
⟨1845,0x35418a095,2,0x39a88da⟩,
⟨1847,0x3d41aa095,2,0x39b88da⟩,
⟨2269,0x37c1b20d7,2,0x46f08da⟩,
⟨2196,0x3641ae0c7,2,0x44a08da⟩,
⟨2270,0x3dc1b20d7,2,0x46f88da⟩,
⟨1868,0x3641ae097,2,0x3a608da⟩,
⟨2197,0x37c1ae0c7,2,0x44a88da⟩,
⟨2271,0x3dc1be0d7,2,0x47008da⟩,
⟨1869,0x37c1ae097,2,0x3a688da⟩,
⟨2198,0x3dc1ae0c7,2,0x44b08da⟩,
⟨1867,0x35c18e097,2,0x3a588da⟩,
⟨1870,0x3dc1ae097,2,0x3a708da⟩,
⟨2272,0x37c1ba0db,2,0x47088da⟩,
⟨2228,0x3741b60cb,2,0x45a08da⟩,
⟨2273,0x3ec1ba0db,2,0x47108da⟩,
⟨2229,0x37c1b60cb,2,0x45a88da⟩,
⟨2274,0x3ec1be0db,2,0x47188da⟩,
⟨1903,0x37c1b609b,2,0x3b788da⟩,
⟨2230,0x3ec1b60cb,2,0x45b08da⟩,
⟨1902,0x36c19609b,2,0x3b708da⟩,
⟨1904,0x3ec1b609b,2,0x3b808da⟩,
⟨1924,0x3841ba0db,2,0x3c20771⟩,
⟨1919,0x3741b60cd,2,0x3bf8771⟩,
⟨1925,0x3f41ba0db,2,0x3c28771⟩,
⟨1922,0x3841ba0d5,2,0x3c10771⟩,
⟨1920,0x3841ba0cd,2,0x3c00771⟩,
⟨1926,0x3f41c20dd,2,0x3c30771⟩,
⟨1918,0x3741aa0cd,2,0x3bf0771⟩,
⟨1923,0x3f41ba0d5,2,0x3c18771⟩,
⟨1921,0x3f41ba0cd,2,0x3c08771⟩,
⟨1470,0x1ce0e5,3,0x16f848885ad⟩,
⟨1471,0x1d60e5,3,0x16fc48885ad⟩,
⟨1472,0x1e60e5,3,0x170048885ad⟩,
⟨1473,0x1d60e7,3,0x170448885ad⟩,
⟨1474,0x1e60e7,3,0x170848885ad⟩,
⟨1477,0x1e60eb,3,0x171448885ad⟩,
⟨1959,0x1e207903a81cc0e4,4,0xf4e24443450689⟩,
⟨2275,0x3b41d20e5,2,0x4890911⟩,
⟨2322,0x3d41d20e5,2,0x4898911⟩,
⟨2180,0x3a41ca0c5,2,0x4420911⟩,
⟨1979,0x3a41ca0a5,2,0x3dd8911⟩,
⟨2323,0x3d41da0e5,2,0x48a0911⟩,
⟨2181,0x3b41ca0c5,2,0x4428911⟩,
⟨1980,0x3b41ca0a5,2,0x3de0911⟩,
⟨2182,0x3d41ca0c5,2,0x4430911⟩,
⟨1981,0x3d41ca0a5,2,0x3de8911⟩,
⟨1978,0x39418a0a5,2,0x3dd0911⟩,
⟨2324,0x3bc1d20e7,2,0x48a8911⟩,
⟨2325,0x3dc1d20e7,2,0x48b0911⟩,
⟨2199,0x3a41ce0c7,2,0x44b8911⟩,
⟨1999,0x3a41ce0a7,2,0x3e78911⟩,
⟨2326,0x3dc1de0e7,2,0x48b8911⟩,
⟨2200,0x3bc1ce0c7,2,0x44c0911⟩,
⟨2000,0x3bc1ce0a7,2,0x3e80911⟩,
⟨2201,0x3dc1ce0c7,2,0x44c8911⟩,
⟨2001,0x3dc1ce0a7,2,0x3e88911⟩,
⟨1998,0x39c18e0a7,2,0x3e70911⟩,
⟨2041,0x1da0eb,3,0x1fe448887ed⟩,
⟨2042,0x1de0eb,3,0x1fe848887ed⟩,
⟨2043,0x1f60eb,3,0x1fec48887ed⟩,
⟨2040,0x1d60cb,3,0x1fe048887ed⟩,
⟨2276,0x1ea0f3,3,0x239048888da⟩,
⟨2277,0x1ee0f3,3,0x239448888da⟩,
⟨2278,0x1f60f3,3,0x239848888da⟩,
⟨2083,0x1e60b3,3,0x208c48888da⟩,
⟨45,0x49022810c084009002800c004,5,0x2d0d141a240128024⟩,
⟨215,0x1d40ba05702b011406a01d00b805800a,3,0x35c3448024⟩,
⟨365,0x1e40da06b035012407202d01580a8012,3,0x5b43450025⟩,
⟨642,0x7903a81cc0e403901a80cc064,5,0x2820d141a240128024⟩,
⟨58,0x568004,2,0x1d068b⟩,
⟨36,0x2d2,3,0xa0c3448024⟩,
⟨37,0x2f2,3,0x116c3450025⟩,
⟨7,0x6b0b56c012005,2,0x38000⟩,
⟨6,0x6b03568012005,2,0x30000⟩,
⟨501,0x37d5ae601b,3,0x7d43b881ff⟩,
⟨500,0x37d1ae401b,3,0x7d03b881ff⟩,
⟨304,0x6c1b59c05e00f,2,0x980307⟩,
⟨303,0x6c1359805e00f,2,0x978307⟩,
⟨511,0x6e3b60c0de02f,2,0x18a0307⟩,
⟨643,0x6e336080de02f,2,0x1898307⟩,
⟨787,0x6e0b6ec0d2065,2,0x2d905ad⟩,
⟨788,0x6e036e80d2065,2,0x2d885ad⟩,
⟨41,0x377dab6087,3,0xa433a8000⟩,
⟨0,0x3779ab4087,3,0xa033a8000⟩,
⟨40,0x6fab7a412208d,2,0x3710771⟩,
⟨1115,0x6fa37a012208d,2,0x3708771⟩,
⟨1457,0x6fab7a4142091,2,0x3878771⟩,
⟨1458,0x6fa37a0142091,2,0x3870771⟩,
⟨810,0x384db060bb,3,0xca83f68307⟩,
⟨775,0x3849b040bb,3,0xca43f68307⟩,
⟨809,0x38fdb760e7,3,0x171048885ad⟩,
⟨1453,0x38f9b740e7,3,0x170c48885ad⟩,
⟨1475,0x1903,2,0x6980d31⟩,
⟨1476,0x339d9b7,2,0x63a0024⟩,
⟨1653,0x33a19b9,2,0x63a8024⟩,
⟨1761,0x33a59bb,2,0x63b0024⟩,
⟨36,0x33a99bd,2,0x63b8024⟩,
⟨1762,0x3505a6b,2,0x64f8025⟩,
⟨1806,0x3509a6d,2,0x6500025⟩,
⟨1807,0x350da6f,2,0x6508025⟩,
⟨37,0x3511a71,2,0x6510025⟩,
⟨1905,0x1bc3,2,0x6d10da3⟩,
⟨2029,0x1bad,2,0x6d00771⟩,
⟨2266,0x1b97,2,0x6ce87ed⟩,
⟨2321,0x1b81,2,0x6cc88da⟩,
⟨2327,0x1b6b,2,0x6ca8911⟩,
⟨3188,0x1b55,2,0x6c80917⟩,
⟨60,0x41008802400a0030010005,2,0x1e068b⟩,
⟨1654,0xc10248114086,4,0xcec1a28344868b⟩,
⟨159,0x6201900a804c0240112008,2,0x4f868b⟩,
⟨158,0x6201900a804c022410c008,2,0x4f068b⟩,
⟨157,0x6201900a8048022410c008,2,0x4e868b⟩,
⟨156,0x620190098048022410c008,2,0x4e068b⟩,
⟨155,0x620150098048022410c008,2,0x4d868b⟩,
⟨235,0x6301980ac048023411400c,2,0x75868b⟩,
⟨380,0x6501a80b404c0254124014,2,0xbe068b⟩,
⟨650,0x3480e405a02b014a024,2,0x145068b⟩,
⟨649,0x3480e405a02a014a024,2,0x144868b⟩,
⟨648,0x3480e405602a014a024,2,0x144068b⟩,
⟨647,0x3480b405602a014a024,2,0x143868b⟩,
⟨1121,0x3880e406a033018a044,2,0x230868b⟩,
⟨1120,0x3880e406a032018a044,2,0x230068b⟩,
⟨1119,0x3880e4066032018a044,2,0x22f868b⟩,
⟨1118,0x3880d4066032018a044,2,0x22f068b⟩,
⟨212,0x112009,2,0x6a0c0a⟩,
⟨224,0x11600b,2,0x700c0b⟩,
⟨260,0x11a00d,2,0x820c0c⟩,
⟨315,0x11e00f,2,0x9d8c0d⟩,
⟨359,0x122011,2,0xb38c0e⟩,
⟨371,0x126013,2,0xb98c0f⟩,
⟨403,0x12a015,2,0xc98c10⟩,
⟨448,0x12e017,2,0xe00c11⟩,
⟨489,0x132019,2,0xf48c12⟩,
⟨683,0x14a025,2,0x1558c22⟩,
⟨716,0x14e027,2,0x1660c23⟩,
⟨825,0x15a02d,2,0x19c8c2c⟩,
⟨843,0x15e02f,2,0x1a58c2d⟩,
⟨877,0x162031,2,0x1b68c2e⟩,
⟨895,0x166033,2,0x1bf8c2f⟩,
⟨1013,0x172039,2,0x1fa8c3c⟩,
⟨1074,0x17e03f,2,0x2190c3d⟩,
⟨1150,0x18a045,2,0x23f0c41⟩,
⟨1177,0x18e047,2,0x24c8c42⟩,
⟨1208,0x192049,2,0x25c0c43⟩,
⟨1224,0x19604b,2,0x2640c44⟩,
⟨1283,0x19e04f,2,0x2818c48⟩,
⟨1310,0x1a2051,2,0x28f0c49⟩,
⟨1348,0x1aa055,2,0x2a20c4a⟩,
⟨1357,0x1ae057,2,0x2a68c4b⟩,
⟨1379,0x1b2059,2,0x2b18c4c⟩,
⟨1422,0x1be05f,2,0x2c70c4d⟩,
⟨1502,0x1d2069,2,0x2ef0c51⟩,
⟨1504,0x1d606b,2,0x2f00c52⟩,
⟨1519,0x1da06d,2,0x2f78c53⟩,
⟨1533,0x1de06f,2,0x2fe8c54⟩,
⟨1544,0x1e2071,2,0x3040c55⟩,
⟨1546,0x1e6073,2,0x3050c56⟩,
⟨1558,0x1ea075,2,0x30b0c57⟩,
⟨1569,0x1ee077,2,0x3108c58⟩,
⟨1578,0x1f2079,2,0x3150c59⟩,
⟨1652,0x202081,2,0x33a0c5c⟩,
⟨45,0x248114086009002800c004,2,0x16868b⟩,
⟨1475,0x31d632b,2,0x67585c3⟩,
⟨1673,0x3202331,2,0x6790d31⟩,
⟨1674,0x367a317,2,0x6690c74⟩,
⟨1675,0x36a631b,2,0x66c0917⟩,
⟨2321,0x36d2321,2,0x66f8911⟩,
⟨2266,0x36fe323,2,0x67188da⟩,
⟨2029,0x372a329,2,0x67487ed⟩,
⟨1905,0x375632d,2,0x6770771⟩,
⟨2327,0x378232f,2,0x6780da3⟩,
⟨58,0x3234004,2,0x1d0c5d⟩,
⟨236,0x5a1811800c,2,0x63180ec⟩,
⟨3082,0x5ad2d0e2c5,2,0x6798c6a⟩,
⟨3083,0x2d902c5,2,0x6358cf4⟩,
⟨3083,0x2dbc2c5,2,0x6058cf6⟩,
⟨3084,0x2dc16b5,2,0x67a8cf7⟩,
⟨3083,0x5bd85a22c5,2,0x6058c72⟩,
⟨3085,0x5c92dee2d7,2,0x67c8c7a⟩,
⟨3086,0x2ea1725,2,0x67e8cff⟩,
⟨3087,0x2ea5727,2,0x67f0d00⟩,
⟨3087,0x5daae4e2e3,2,0x6078c88⟩,
⟨3088,0x5dfaea22e9,2,0x6808c91⟩,
⟨3089,0x5eb2efe2ed,2,0x6820c98⟩,
⟨3090,0x2f89799,2,0x6828d08⟩,
⟨3106,0x5f6af5a2f7,2,0x6838ca5⟩,
⟨3107,0x30397f1,2,0x6878d12⟩,
⟨3116,0x306d80b,2,0x68a0d17⟩,
⟨3117,0x307180d,2,0x68a8d18⟩,
⟨3117,0x309d80d,2,0x6168d1a⟩,
⟨3118,0x311d863,2,0x68e8d20⟩,
⟨3119,0x31a98a9,2,0x6940d2a⟩,
⟨3132,0x65d328e2c3,2,0x69a8c67⟩,
⟨3133,0x3341975,2,0x69d8d3e⟩,
⟨3137,0x3379991,2,0x6a08d45⟩,
⟨1476,0x339d9a1,2,0x6a105c4⟩,
⟨36,0x33d59bd,2,0x120d4a⟩,
⟨3138,0x68633d62dd,2,0x6a98c82⟩,
⟨3139,0x695344e2eb,2,0x6ac8c94⟩,
⟨1762,0x3505a55,2,0x6b106e2⟩,
⟨37,0x353da71,2,0x128d6a⟩,
⟨3140,0x6c235b630b,2,0x6bb8cbf⟩,
⟨3144,0x6d8b66a31b,2,0x6c40cd4⟩,
⟨3145,0x6e436c6323,2,0x6c88ce0⟩,
⟨3146,0x6efb72232d,2,0x6cd0cec⟩,
⟨3147,0x64c010c006,2,0x62f8066⟩,
⟨102,0xc99646c10c006,2,0x330c5e⟩,
⟨3148,0xb7c5b84140020,2,0x1360c73⟩,
⟨620,0xb7b0b14140020,2,0x1360c0b⟩,
⟨3083,0xbe25eb4188044,2,0x2310ca3⟩,
⟨1122,0xbe45ec4188044,2,0x2310ca4⟩,
⟨3149,0xc1a60741b0058,2,0x2aa8cbd⟩,
⟨1365,0xc1b607c1b0058,2,0x2aa8cbe⟩,
⟨1494,0xc4961ec1d0068,2,0x2eb0cd3⟩,
⟨1525,0xc5e62941dc06e,2,0x2fa8cdb⟩,
⟨3153,0xc6962ec1e8074,2,0x3080ce4⟩,
⟨1552,0xc6a62f41e8074,2,0x3080ce5⟩,
⟨2327,0x6f041fc07e,2,0x48b865c⟩,
⟨1628,0xdeb6efc1fc07e,2,0x32e0cef⟩,
⟨1673,0x6404200080,2,0x3448673⟩,
⟨1651,0xc8b63fc200080,2,0x3398cf1⟩,
⟨3154,0x2ded6b5,2,0x6060cf8⟩,
⟨3084,0xb7c5ad4140020,2,0x6060c4c⟩,
⟨3148,0xb875ad4140020,2,0x67d0c0c⟩,
⟨3084,0x1710b5a8b54140020,2,0x63c8c0c⟩,
⟨3084,0x1726b5a8b54140020,2,0x67e0c0c⟩,
⟨3155,0x2ea170f,2,0x6070cfb⟩,
⟨3085,0x5d42dee2d7,2,0x6070c0d⟩,
⟨3086,0xbb55c3c5c62d7,2,0x6078c7b⟩,
⟨3084,0x2ed56b51718b54140020,2,0x6078c0c⟩,
⟨3087,0x5dfaea22e3,2,0x6810c87⟩,
⟨3156,0xbc05d445d22e3,2,0x6438c92⟩,
⟨3157,0x5e62ed62ed,2,0x6818c99⟩,
⟨3156,0x1798ba88bb45d22e3,2,0x64c8c54⟩,
⟨3158,0x5f22f362ef,2,0x6848c9b⟩,
⟨3159,0x303d7f3,2,0x6898d10⟩,
⟨3160,0x607afe2301,2,0x6898cb2⟩,
⟨3161,0x306d7f5,2,0x6160d11⟩,
⟨3116,0x60dafe6301,2,0x6160cb3⟩,
⟨3117,0x613afea301,2,0x6168cb4⟩,
⟨3107,0xc1a5fc41b0058,2,0x6118c4d⟩,
⟨3118,0x311d84d,2,0x6170d1b⟩,
⟨3149,0x30f584f,2,0x68f0d1c⟩,
⟨3164,0x61eb09a30f,2,0x68f0cc5⟩,
⟨3165,0x61f309e30f,2,0x68f8cc6⟩,
⟨3166,0x314d87b,2,0x6908d24⟩,
⟨3167,0x62a30f631d,2,0x6908cda⟩,
⟨3171,0x315187d,2,0x6928d22⟩,
⟨1494,0xc5461ec1d0068,2,0x69285d6⟩,
⟨3166,0x317987b,2,0x6938c5e⟩,
⟨3175,0x62f311e31d,2,0x6938cd9⟩,
⟨1651,0xc8b63a4200080,2,0x6968673⟩,
⟨3178,0x3260004,2,0x1d0d32⟩,
⟨58,0xc99021800c004,2,0x1d0066⟩,
⟨102,0xca4021800c004,2,0x69a003a⟩,
⟨58,0x194a15d821800c004,2,0x630803a⟩,
⟨3169,0x196015d821800c004,2,0x69b803a⟩,
⟨58,0x32c42c115d821800c004,2,0x633003a⟩,
⟨58,0x32f02c115d821800c004,2,0x69d003a⟩,
⟨3174,0x3345977,2,0x69f8d3c⟩,
⟨3179,0x668b2ea2c9,2,0x69f8c6c⟩,
⟨3180,0x3349979,2,0x6a00d3d⟩,
⟨3181,0x66932ee2c9,2,0x6a00c6d⟩,
⟨3137,0x66f32f22c9,2,0x6208c6e⟩,
⟨1476,0x339d975,2,0x61e85c4⟩,
⟨3133,0x66e32ea2cf,2,0x61e8c6f⟩,
⟨3182,0x33d19bb,2,0x3708d49⟩,
⟨1761,0x67ab3762d9,2,0x3708c7e⟩,
⟨3183,0x33f59cf,2,0x6a38d4b⟩,
⟨3186,0x67f339e2dd,2,0x6a38c7f⟩,
⟨3187,0x34219cf,2,0x6378d4f⟩,
⟨3183,0x684b39e2df,2,0x6378c83⟩,
⟨3188,0x344d9cf,2,0x6398d54⟩,
⟨3187,0x68a339e2e5,2,0x6398c89⟩,
⟨3189,0x68bb4022df,2,0x6ac0c86⟩,
⟨3138,0x68bb3d62dd,2,0x6ac0c42⟩,
⟨3190,0x68fb39e2e7,2,0x63a0c8d⟩,
⟨3139,0x695339e2eb,2,0x63a0c43⟩,
⟨3188,0x34b5a2f,2,0x6b08d5d⟩,
⟨3191,0x696b45a2e7,2,0x6b08c90⟩,
⟨3193,0x353da5b,2,0x128d65⟩,
⟨37,0x6a7b4b22f1,2,0x128c9e⟩,
⟨3194,0x3539a6f,2,0x3878d69⟩,
⟨1807,0x6a7b4de2f9,2,0x3878ca9⟩,
⟨3195,0x355da83,2,0x6b38d6b⟩,
⟨3198,0x6ac35062fd,2,0x6b38cac⟩,
⟨3199,0x3589a83,2,0x63d8d6f⟩,
⟨3195,0x6b1b5062ff,2,0x63d8caf⟩,
⟨3202,0x3595a9f,2,0x6b90d6e⟩,
⟨3203,0x6b2b53a2fd,2,0x6b90cae⟩,
⟨3206,0x35b5a83,2,0x63f8d73⟩,
⟨3199,0x6b73506305,2,0x63f8cb5⟩,
⟨3207,0x6bcb506307,2,0x6430cb9⟩,
⟨3140,0x6c2350630b,2,0x6430c44⟩,
⟨3206,0x6be3596305,2,0x6bd8cb8⟩,
⟨3208,0x6c3b5c2307,2,0x6bf8cbc⟩,
⟨3206,0x6c3b596305,2,0x6bf8c86⟩,
⟨3209,0x3669b09,2,0x6c00d84⟩,
⟨3213,0x6cdb612315,2,0x6c00cca⟩,
⟨3216,0x6d33612317,2,0x6448cce⟩,
⟨3144,0x6d8b61231b,2,0x6448c48⟩,
⟨3209,0xdeb6ea41fc07e,2,0x6cf065c⟩,
⟨1628,0x1bd6dc88cb41fc07e,2,0x625065c⟩,
⟨2804,0x11203801800a104f0260120020,2,0x57a026b⟩,
⟨2805,0x11503801800a104f0260120020,2,0x57a826b⟩,
⟨619,0x11703801800a104f0260120020,2,0x57b026b⟩,
⟨2806,0xb5a5a1c128014,2,0xbe8c0a⟩,
⟨381,0x16f60500250040014,2,0xbe826c⟩,
⟨620,0xcd165d4130018,2,0xe80c6b⟩,
⟨3082,0xcd265dc130018,2,0xe80c6d⟩,
⟨464,0xcde65e4130018,2,0xe80c41⟩,
⟨3137,0xcdd668c13c01e,2,0x11c0c70⟩,
⟨3146,0xcde669413c01e,2,0x11c0c71⟩,
⟨568,0xcdc65d413c01e,2,0x11c0c3d⟩,
⟨3133,0xcf3673c150028,2,0x16d0c7c⟩,
⟨3179,0xcf46744150028,2,0x16d0c7d⟩,
⟨730,0xcf566ec150028,2,0x16d06e1⟩,
⟨1058,0xbe45e6c17c03e,2,0x2110c56⟩,
⟨1761,0xd366954180040,2,0x21f0c9c⟩,
⟨3158,0xd37695c180040,2,0x21f0c9d⟩,
⟨37,0xd4f6964180040,2,0x21f0025⟩,
⟨1086,0xd4d6a0c190048,2,0x2518ca7⟩,
⟨3181,0xd4e6a14190048,2,0x2518ca8⟩,
⟨1187,0xd4f69bc190048,2,0x251870f⟩,
⟨1807,0xd596a6c19804c,2,0x2688cad⟩,
⟨3184,0xd586a0c19804c,2,0x2688c7e⟩,
⟨1233,0xd656a7419804c,2,0x2688c83⟩,
⟨3185,0xd646ac419c04e,2,0x27a8cb0⟩,
⟨3196,0xd656acc19c04e,2,0x27a8cb1⟩,
⟨1269,0xd636a0c19c04e,2,0x27a8c7b⟩,
⟨3164,0xc3d61341bc05e,2,0x2c10c5c⟩,
⟨1410,0xc3e613c1bc05e,2,0x2c10c5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a2 : List (Nat × Nat) := [(0,0x3779ab4087),(6,0x6b03568012005),(7,0x6b0b56c012005),(36,0x33d59bd),(37,0xd4f6964180040),(40,0x6fab7a412208d),(41,0x377dab6087),(45,0x248114086009002800c004),(58,0x32f02c115d821800c004),(60,0x41008802400a0030010005),(102,0xca4021800c004),(155,0x620150098048022410c008),(156,0x620190098048022410c008),(157,0x6201900a8048022410c008),(158,0x6201900a804c022410c008),(159,0x6201900a804c0240112008),(212,0x112009),(215,0x1d40ba05702b011406a01d00b805800a),(224,0x11600b),(235,0x6301980ac048023411400c),(236,0x5a1811800c),(260,0x11a00d),(303,0x6c1359805e00f),(304,0x6c1b59c05e00f),(315,0x11e00f),(359,0x122011),(365,0x1e40da06b035012407202d01580a8012),(371,0x126013),(380,0x6501a80b404c0254124014),(381,0x16f60500250040014),(403,0x12a015),(448,0x12e017),(464,0xcde65e4130018),(489,0x132019),(500,0x37d1ae401b),(501,0x37d5ae601b),(511,0x6e3b60c0de02f),(568,0xcdc65d413c01e),(619,0x11703801800a104f0260120020),(620,0xcd165d4130018),(642,0x7903a81cc0e403901a80cc064),(643,0x6e336080de02f),(647,0x3480b405602a014a024),(648,0x3480e405602a014a024),(649,0x3480e405a02a014a024),(650,0x3480e405a02b014a024),(683,0x14a025),(716,0x14e027),(730,0xcf566ec150028),(775,0x3849b040bb),(787,0x6e0b6ec0d2065),(788,0x6e036e80d2065),(809,0x38fdb760e7),(810,0x384db060bb),(825,0x15a02d),(843,0x15e02f),(877,0x162031),(895,0x166033),(1013,0x172039),(1058,0xbe45e6c17c03e),(1074,0x17e03f),(1086,0xd4d6a0c190048),(1115,0x6fa37a012208d),(1118,0x3880d4066032018a044),(1119,0x3880e4066032018a044),(1120,0x3880e406a032018a044),(1121,0x3880e406a033018a044),(1122,0xbe45ec4188044),(1150,0x18a045),(1152,0x7181ac0ce064031c10c046),(1153,0x7181cc0ce064031c10c046),(1154,0x7181cc0d6064031c10c046),(1155,0x7181cc0d6067031c10c046),(1156,0x7181cc0d6067032018e046),(1177,0x18e047),(1187,0xd4f69bc190048),(1208,0x192049),(1209,0x7281d40ce066032c11404a),(1210,0x7281d40da066032c11404a),(1211,0x7281d40da067032c11404a),(1224,0x19604b),(1233,0xd656a7419804c),(1269,0xd636a0c19c04e),(1283,0x19e04f),(1310,0x1a2051),(1311,0x1e6093),(1331,0x1aa093),(1332,0x1ae093),(1333,0x1b6093),(1334,0x3a40f206d03581a8092),(1335,0x1ae0d5),(1336,0x1b60d5),(1337,0x1e60d5),(1338,0x1b60d7),(1339,0x1e60d7),(1340,0x1e60db),(1348,0x1aa055),(1357,0x1ae057),(1365,0xc1b607c1b0058),(1379,0x1b2059),(1410,0xc3e613c1bc05e),(1422,0x1be05f),(1453,0x38f9b740e7),(1457,0x6fab7a4142091),(1458,0x6fa37a0142091),(1470,0x1ce0e5),(1471,0x1d60e5),(1472,0x1e60e5),(1473,0x1d60e7),(1474,0x1e60e7),(1475,0x31d632b),(1476,0x339d975),(1477,0x1e60eb),(1494,0xc5461ec1d0068),(1502,0x1d2069),(1504,0x1d606b),(1519,0x1da06d),(1525,0xc5e62941dc06e),(1533,0x1de06f),(1544,0x1e2071),(1546,0x1e6073),(1552,0xc6a62f41e8074),(1558,0x1ea075),(1569,0x1ee077),(1578,0x1f2079),(1628,0x1bd6dc88cb41fc07e),(1651,0xc8b63a4200080),(1652,0x202081),(1653,0x33a19b9),(1654,0xc10248114086),(1673,0x6404200080),(1674,0x367a317),(1675,0x36a631b),(1761,0xd366954180040),(1762,0x3505a55),(1806,0x3509a6d),(1807,0xd596a6c19804c),(1831,0x3741b20d5),(1845,0x35418a095),(1846,0x3641aa095),(1847,0x3d41aa095),(1867,0x35c18e097),(1868,0x3641ae097),(1869,0x37c1ae097),(1870,0x3dc1ae097),(1899,0x2ec16609b),(1901,0x3ec17609b),(1902,0x36c19609b),(1903,0x37c1b609b),(1904,0x3ec1b609b),(1905,0x375632d),(1909,0x2f416a0ad),(1910,0x30417a0ad),(1911,0x3f417a0ad),(1912,0x2f41760b5),(1913,0x30417a0b5),(1914,0x3f417a0b5),(1915,0x30417a0bb),(1916,0x3f417a0bb),(1917,0x3f41820bd),(1918,0x3741aa0cd),(1919,0x3741b60cd),(1920,0x3841ba0cd),(1921,0x3f41ba0cd),(1922,0x3841ba0d5),(1923,0x3f41ba0d5),(1924,0x3841ba0db),(1925,0x3f41ba0db),(1926,0x3f41c20dd),(1959,0x1e207903a81cc0e4),(1978,0x39418a0a5),(1979,0x3a41ca0a5),(1980,0x3b41ca0a5),(1981,0x3d41ca0a5),(1998,0x39c18e0a7),(1999,0x3a41ce0a7),(2000,0x3bc1ce0a7),(2001,0x3dc1ce0a7),(2029,0x372a329),(2037,0x3ec1760b3),(2040,0x1d60cb),(2041,0x1da0eb),(2042,0x1de0eb),(2043,0x1f60eb),(2083,0x1e60b3),(2177,0x3641aa0c5),(2178,0x3741aa0c5),(2179,0x3d41aa0c5),(2180,0x3a41ca0c5),(2181,0x3b41ca0c5),(2182,0x3d41ca0c5),(2196,0x3641ae0c7),(2197,0x37c1ae0c7),(2198,0x3dc1ae0c7),(2199,0x3a41ce0c7),(2200,0x3bc1ce0c7),(2201,0x3dc1ce0c7),(2228,0x3741b60cb),(2229,0x37c1b60cb),(2230,0x3ec1b60cb),(2266,0x36fe323),(2267,0x3d41b20d5),(2268,0x3d41ba0d5),(2269,0x37c1b20d7),(2270,0x3dc1b20d7),(2271,0x3dc1be0d7),(2272,0x37c1ba0db),(2273,0x3ec1ba0db),(2274,0x3ec1be0db),(2275,0x3b41d20e5),(2276,0x1ea0f3),(2277,0x1ee0f3),(2278,0x1f60f3),(2321,0x36d2321),(2322,0x3d41d20e5),(2323,0x3d41da0e5),(2324,0x3bc1d20e7),(2325,0x3dc1d20e7),(2326,0x3dc1de0e7),(2327,0x6f041fc07e),(2804,0x11203801800a104f0260120020),(2805,0x11503801800a104f0260120020),(2806,0xb5a5a1c128014),(3082,0xcd265dc130018),(3083,0xbe25eb4188044),(3084,0x2ed56b51718b54140020),(3085,0x5d42dee2d7),(3086,0xbb55c3c5c62d7),(3087,0x5dfaea22e3),(3088,0x5dfaea22e9),(3089,0x5eb2efe2ed),(3090,0x2f89799),(3106,0x5f6af5a2f7),(3107,0xc1a5fc41b0058),(3116,0x60dafe6301),(3117,0x613afea301),(3118,0x311d84d),(3119,0x31a98a9),(3132,0x65d328e2c3),(3133,0xcf3673c150028),(3137,0xcdd668c13c01e),(3138,0x68bb3d62dd),(3139,0x695339e2eb),(3140,0x6c2350630b),(3144,0x6d8b61231b),(3145,0x6e436c6323),(3146,0xcde669413c01e),(3147,0x64c010c006),(3148,0xb875ad4140020),(3149,0x30f584f),(3153,0xc6962ec1e8074),(3154,0x2ded6b5),(3155,0x2ea170f),(3156,0x1798ba88bb45d22e3),(3157,0x5e62ed62ed),(3158,0xd37695c180040),(3159,0x303d7f3),(3160,0x607afe2301),(3161,0x306d7f5),(3164,0xc3d61341bc05e),(3166,0x317987b),(3167,0x62a30f631d),(3169,0x196015d821800c004),(3171,0x315187d),(3174,0x3345977),(3175,0x62f311e31d),(3178,0x3260004),(3179,0xcf46744150028),(3180,0x3349979),(3181,0xd4e6a14190048),(3182,0x33d19bb),(3183,0x684b39e2df),(3184,0xd586a0c19804c),(3185,0xd646ac419c04e),(3186,0x67f339e2dd),(3187,0x68a339e2e5),(3188,0x34b5a2f),(3189,0x68bb4022df),(3190,0x68fb39e2e7),(3191,0x696b45a2e7),(3193,0x353da5b),(3194,0x3539a6f),(3196,0xd656acc19c04e),(3199,0x6b73506305),(3202,0x3595a9f),(3206,0x6c3b596305),(3207,0x6bcb506307),(3208,0x6c3b5c2307),(3209,0xdeb6ea41fc07e),(3213,0x6cdb612315),(3216,0x6d33612317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := Q7RupNew.carry 6 s1 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : Q7RupNew.checkCarry 6 s1 p2 a2 = true := by decide +kernel
def p3 : List Q7RupNew.Step := [
⟨3165,0xd906c241c0060,2,0x2cb0cc7⟩,
⟨3195,0xd916c2c1c0060,2,0x2cb0cc8⟩,
⟨1430,0xd926c341c0060,2,0x2cb0cc9⟩,
⟨1564,0xc75634c1ec076,2,0x30e0ce6⟩,
⟨2029,0x6e541f0078,2,0x3f68628⟩,
⟨3197,0xdd46e441f0078,2,0x3140ce7⟩,
⟨1576,0xdd56e4c1f0078,2,0x3140ce8⟩,
⟨1475,0x63ac1f407a,2,0x2e1862f⟩,
⟨1583,0xc8063a41f407a,2,0x3178cea⟩,
⟨1905,0x6eac1f807c,2,0x3b88645⟩,
⟨3198,0xde06ea41f807c,2,0x3228ced⟩,
⟨1605,0x37adb9107f03f00fc07c,2,0x322865c⟩,
⟨1628,0x31a987d,2,0x6178c63⟩,
⟨3167,0x63530f631d,2,0x6178c5f⟩,
⟨1494,0xc6a61ec1d0068,2,0x61785d6⟩,
⟨464,0xcf565e4130018,2,0x1201d0⟩,
⟨36,0xcf5669413c01e,2,0x120c4a⟩,
⟨3119,0x696b42e2e5,2,0x63a0c8c⟩,
⟨3146,0x696b4022df,2,0x63a0c75⟩,
⟨3138,0x696b3d62dd,2,0x63a0c42⟩,
⟨3171,0x3595a5b,2,0x6410c79⟩,
⟨37,0xd656964180040,2,0x6410025⟩,
⟨1187,0xd6569bc190048,2,0x64104a3⟩,
⟨3188,0x6c935ee30b,2,0x6c18cc2⟩,
⟨3189,0x6c935c2307,2,0x6c18c88⟩,
⟨3193,0x6c93596305,2,0x6c18c86⟩,
⟨0,0xdde6b0821c012005,2,0x7⟩,
⟨6,0xddf6b0021c012005,2,0x148006⟩,
⟨0,0x3779b2008701c8064012005,2,0x5c8000⟩,
⟨6,0x377db2208701c8064012005,2,0x300ba⟩,
⟨7,0x1b04d73017807c03600f,2,0x978124⟩,
⟨41,0x1b06d72017807c03600f,2,0x980123⟩,
⟨7,0x1be8d82017807c03600f,2,0xfa0007⟩,
⟨41,0x1bead83017807c03600f,2,0xfa8029⟩,
⟨185,0xe3e6e0839c0d2065,2,0x2d68313⟩,
⟨186,0xe3f6e0039c0d2065,2,0x1948314⟩,
⟨185,0x38f9b200e703c81a40ca039,2,0x1f800b9⟩,
⟨186,0x38fdb220e703c81a40ca039,2,0x5d03f1⟩,
⟨291,0x1ba6d8203f81ec0de02f,2,0x14185fc⟩,
⟨292,0x1ba4d8303f81ec0de02f,2,0xff85fb⟩,
⟨291,0x72a36081fa07f03e81ec0de02f,2,0x31a8123⟩,
⟨292,0x72ab60c1fa07f03e81ec0de02f,2,0x31b0124⟩,
⟨6,0xe0e6c882dc12e08701c8064012005,2,0x34f0006⟩,
⟨0,0xe0f6c802dc12e08701c8064012005,2,0x34f8000⟩,
⟨303,0x3805b200b50548294072035,2,0x1c987b2⟩,
⟨304,0x3801b220b50548294072035,2,0x3d88394⟩,
⟨500,0xe0f6c102fc1760b7,2,0x1838837⟩,
⟨501,0xe0e6c182fc1760b7,2,0x1950836⟩,
⟨186,0xe0e6c883dc1ce0b703c81a40ca039,2,0x41f80ba⟩,
⟨185,0xe0f6c803dc1ce0b703c81a40ca039,2,0x42000b9⟩,
⟨511,0x5c3ad6a2d5,2,0x6290c78⟩,
⟨643,0x5d42d6a2d7,2,0x6290c0d⟩,
⟨775,0x2e1c2d50500250040014,2,0x63c017d⟩,
⟨381,0x2ea02d70500250040014,2,0x606817d⟩,
⟨787,0xbcd5dac5da2e9,2,0x6498c9a⟩,
⟨788,0xbed5dfc5ee2ed,2,0x6088c22⟩,
⟨809,0x17c4bbf8bb4188044,2,0x6088c0b⟩,
⟨810,0x5fcaf8a2f7,2,0x6868ca6⟩,
⟨915,0xbfa5f145f62f7,2,0x6530cab⟩,
⟨916,0x2fe97c9,2,0x6858d0e⟩,
⟨1008,0x30697f3,2,0x62b8d16⟩,
⟨1009,0x60d2fe2301,2,0x68b0c58⟩,
⟨1365,0x1836bf88c041b0058,2,0x62c0555⟩,
⟨1453,0xc3d60dc1bc05e,2,0x68c8c5c⟩,
⟨1531,0x623b06a30d,2,0x6170cc3⟩,
⟨1410,0xc6a613c1bc05e,2,0x32e0582⟩,
⟨1532,0x31d18bd,2,0x6948d2b⟩,
⟨1564,0xc7562f41ec076,2,0x694861c⟩,
⟨1589,0xc7462ec1e8074,2,0x6958c51⟩,
⟨1590,0x322d8eb,2,0x6970d2f⟩,
⟨1628,0x63ac200080,2,0x6970689⟩,
⟨1583,0x18e908003e810007a,2,0x344862f⟩,
⟨1673,0x328c004,2,0x6350d33⟩,
⟨1694,0x6520576004,2,0x6350c60⟩,
⟨1695,0x651810c006,2,0x6998c4b⟩,
⟨1969,0xca40aec10c006,2,0x6258c60⟩,
⟨1970,0x32e9949,2,0x69b0d38⟩,
⟨2102,0x65db2922c3,2,0x69b0c68⟩,
⟨2103,0xcbb651c5862c1,2,0x6320c68⟩,
⟨2111,0x65db2922c1,2,0x69c8c65⟩,
⟨2112,0xcbc65245862c1,2,0x6328c69⟩,
⟨3083,0x197615d821800c004,2,0x69c8c61⟩,
⟨3085,0x3371977,2,0x6330d43⟩,
⟨3089,0xcdd65dc13c01e,2,0x6330c41⟩,
⟨3106,0xcdc65d4130018,2,0x6a1826c⟩,
⟨620,0x337597504f026003c018,2,0x1360c41⟩,
⟨3118,0x3375979,2,0x6360d44⟩,
⟨3137,0xcf565e413c01e,2,0x6360024⟩,
⟨3147,0xcdd65dc130018,2,0x6a20c0a⟩,
⟨36,0x33d597704f026003c018,2,0x6050024⟩,
⟨3082,0x33cd9bb,2,0x6a30d48⟩,
⟨3153,0x33cd9b9,2,0x33a8d48⟩,
⟨1653,0xcf466e4150028,2,0x33a8c6b⟩,
⟨3154,0x34259e7,2,0x6a60d50⟩,
⟨3159,0x68533ce2df,2,0x6a60c84⟩,
⟨3160,0x684b39e2dd,2,0x6a80c72⟩,
⟨3164,0xd0a673c5be2dd,2,0x6390c84⟩,
⟨3168,0x34299e9,2,0x6a68d51⟩,
⟨3169,0x685b3d22df,2,0x6a68c85⟩,
⟨3172,0x68533ce2dd,2,0x6a88c80⟩,
⟨3173,0xd0b679c5be2dd,2,0x6400c85⟩,
⟨3174,0x342d9eb,2,0x6a70d52⟩,
⟨3176,0x696b3d62df,2,0x6a70c4a⟩,
⟨3177,0x685b3d22dd,2,0x6a90c81⟩,
⟨3146,0xd2d67a45be2dd,2,0x6408c4a⟩,
⟨3178,0x347da13,2,0x6aa8d5a⟩,
⟨3179,0x69034262e7,2,0x6aa8c8e⟩,
⟨3180,0x68fb39e2e5,2,0x6ad0c73⟩,
⟨3186,0xd20673c5ce2e5,2,0x6398c8e⟩,
⟨3187,0x3481a15,2,0x6ab0d5b⟩,
⟨3192,0x690b42a2e7,2,0x6ab0c8f⟩,
⟨3200,0x69034262e5,2,0x6ad8c8a⟩,
⟨3201,0xd21684c5ce2e5,2,0x6450c8f⟩,
⟨3202,0x3485a17,2,0x6ab8d5c⟩,
⟨3203,0x696b42e2e7,2,0x6ab8c77⟩,
⟨3204,0x690b42a2e5,2,0x6ae0c8b⟩,
⟨3191,0xd2d68545ce2e5,2,0x6458c77⟩,
⟨3205,0x3505a3f,2,0x6af06e2⟩,
⟨3206,0xd3668fc180040,2,0x6af06e1⟩,
⟨1762,0x6a0b39e2eb,2,0x3710c43⟩,
⟨1761,0x1a6cce78bac180040,2,0x62186e1⟩,
⟨3139,0x34d9a41,2,0x6af8d63⟩,
⟨3208,0xd376904180040,2,0x6af8c56⟩,
⟨3210,0x69b347e2eb,2,0x6b18c95⟩,
⟨3158,0x1a6ed1f8bac180040,2,0x64a8c56⟩,
⟨3211,0x34dda43,2,0x6b00d64⟩,
⟨3212,0xd65690c180040,2,0x6b00025⟩,
⟨3214,0x69bb4822eb,2,0x6b20c96⟩,
⟨37,0x1acad208bac180040,2,0x64b0025⟩,
⟨3215,0x3535a6f,2,0x6b30d68⟩,
⟨3217,0x3535a6d,2,0x3870d68⟩,
⟨1806,0xd4e69b4190048,2,0x3870c6d⟩,
⟨3181,0x358da9b,2,0x6b60d70⟩,
⟨3218,0xd646a6c19c04e,2,0x6b60c71⟩,
⟨3219,0xd636a0c19804c,2,0x6b80c70⟩,
⟨3184,0x3591a83067033009c04c,2,0x6380c71⟩,
⟨3185,0x3591a9d,2,0x6b68d71⟩,
⟨3220,0xd656a7419c04e,2,0x6b68c7c⟩,
⟨3221,0xd646a6c19804c,2,0x6b8870f⟩,
⟨1807,0x3595a9b067033009c04c,2,0x3878c7c⟩,
⟨3196,0x35e5ac7,2,0x6ba0d78⟩,
⟨3222,0x6bd358e307,2,0x6ba0cba⟩,
⟨3224,0x6bcb506305,2,0x6bc0c7f⟩,
⟨3199,0xd7a6a0c60e305,2,0x63f8cba⟩,
⟨3225,0x35e9ac9,2,0x6ba8d79⟩,
⟨3226,0x6bdb592307,2,0x6ba8cbb⟩,
⟨3227,0x6bd358e305,2,0x6bc8cb6⟩,
⟨3228,0xd7b6b1c60e305,2,0x65b0cbb⟩,
⟨3229,0x35edacb,2,0x6bb0d7a⟩,
⟨3230,0x6c93596307,2,0x6bb0c75⟩,
⟨3231,0x6bdb592305,2,0x6bd0cb7⟩,
⟨3189,0xd926b2460e305,2,0x65b8c75⟩,
⟨3232,0x3641af5,2,0x6be8d81⟩,
⟨3233,0xd916bd41c0060,2,0x6be8c7b⟩,
⟨3234,0x6c835e630b,2,0x6c08cc0⟩,
⟨3195,0x1b22d798c2c1c0060,2,0x6600c7b⟩,
⟨3235,0x3645af7,2,0x6bf0d82⟩,
⟨3236,0xd926bdc1c0060,2,0x6bf0596⟩,
⟨3237,0x6c8b5ea30b,2,0x6c10cc1⟩,
⟨1430,0x1b24d7a8c2c1c0060,2,0x6608596⟩,
⟨3238,0x3699b21,2,0x6c28d89⟩,
⟨3239,0x6d3b642317,2,0x6c28ccf⟩,
⟨3240,0x6d33612315,2,0x6c48c8d⟩,
⟨3213,0xda76c2462e315,2,0x6468ccf⟩,
⟨3241,0x369db23,2,0x6c30d8a⟩,
⟨3243,0x6d43646317,2,0x6c30cd0⟩,
⟨3244,0x6d3b642315,2,0x6c50ccb⟩,
⟨3245,0xda86c8462e315,2,0x6658cd0⟩,
⟨3246,0x36a1b25,2,0x6c38d8b⟩,
⟨3247,0x6d4b64a317,2,0x6c38cd1⟩,
⟨3248,0x6d43646315,2,0x6c58ccc⟩,
⟨3249,0xda96c8c62e315,2,0x6660cd1⟩,
⟨3250,0x6d4b64a315,2,0x6c60ccd⟩,
⟨1674,0x6c9462e315,2,0x3450ccd⟩,
⟨3251,0xdbd6c2464231b,2,0x6240cdc⟩,
⟨3144,0xdc86c2464631b,2,0x6240c49⟩,
⟨3145,0x36f5b4f,2,0x6c68d92⟩,
⟨3252,0x6df369e321,2,0x6c68cdd⟩,
⟨3253,0x6deb69a31b,2,0x6c90cd5⟩,
⟨3254,0xdbe6d3464231b,2,0x66a8cdd⟩,
⟨3255,0x36f9b51,2,0x6c70d93⟩,
⟨3256,0x6dfb6a2321,2,0x6c70cde⟩,
⟨3257,0x6df369e31b,2,0x6c98cd6⟩,
⟨3258,0xdbf6d3c64231b,2,0x66b0cde⟩,
⟨3259,0x36fdb53,2,0x6c78d94⟩,
⟨3260,0x36a6321,2,0x6c78911⟩,
⟨3261,0x6dfb6a231b,2,0x6ca0cd7⟩,
⟨2321,0x6d4464231b,2,0x4888cd7⟩,
⟨3262,0x3751b7d,2,0x6cb8d9b⟩,
⟨3263,0xdd56df41f0078,2,0x6cb8628⟩,
⟨3264,0x6ea36f6323,2,0x6cd8ce1⟩,
⟨1576,0x1baadbd8c8c1f0078,2,0x6708628⟩,
⟨3265,0x3755b7f,2,0x6cc0d9c⟩,
⟨3266,0x6dfc1f0078,2,0x6cc07ed⟩,
⟨3267,0x6eab6fa323,2,0x6ce0ce2⟩,
⟨2029,0xdbe8c8c1f0078,2,0x67107ed⟩,
⟨3269,0x37adbab,2,0x6cf8da1⟩,
⟨3270,0x6eac1fc07e,2,0x6cf8917⟩,
⟨3271,0xdeb6ea41f807c,2,0x6d08c7e⟩,
⟨2327,0x1ba907f03f00fc07c,2,0x48b8c7e⟩,
⟨2444,0x10902800c00400108078030010,2,0x4c6013c⟩,
⟨316,0x10b02800c00400108078030010,2,0x4c6813c⟩,
⟨2406,0x10202500a803400c0054024004,2,0x4b30032⟩,
⟨2407,0x10302500a803400c0054024004,2,0x4b38032⟩,
⟨2408,0x10502500a803400c0054024004,2,0x4b40032⟩,
⟨2409,0x10802500a803400c0054024004,2,0x4b48032⟩,
⟨50,0x10b02500a803400c0054024004,2,0x4b50032⟩,
⟨2410,0xbbf5d44164032,2,0x1b88c0f⟩,
⟨2445,0x176ab878b5c164032,2,0x1b88c0e⟩,
⟨3086,0x2f317511768ba4164032,2,0x1b88c54⟩,
⟨881,0x5daad6a2d50590280064020,2,0x1b88c0c⟩,
⟨3084,0xc5e623c1d806c,2,0x2f30c67⟩,
⟨1510,0xc6a61ec1d806c,2,0x2f30c5f⟩,
⟨2387,0x102023009802c0080034014004,2,0x4a98031⟩,
⟨2388,0x103023009802c0080034014004,2,0x4aa0031⟩,
⟨2389,0x106023009802c0080034014004,2,0x4aa8031⟩,
⟨2390,0x107023009802c0080034014004,2,0x4ab0031⟩,
⟨2391,0x109023009802c0080034014004,2,0x4ab8031⟩,
⟨49,0x10b023009802c0080034014004,2,0x4ac0031⟩,
⟨2392,0x10102680b403a00f006c02400a,2,0x4bc00d5⟩,
⟨2424,0x10302680b403a00f006c02400a,2,0x4bc80d5⟩,
⟨2425,0x10602680b403a00f006c02400a,2,0x4bd00d5⟩,
⟨2426,0x10802680b403a00f006c02400a,2,0x4bd80d5⟩,
⟨2427,0x10902680b403a00f006c02400a,2,0x4be00d5⟩,
⟨213,0x10b02680b403a00f006c02400a,2,0x4be80d5⟩,
⟨2428,0x40406a01d00b805800a,2,0x4d080d6⟩,
⟨2429,0x40c06a01d00b805800a,2,0x4d100d6⟩,
⟨2465,0x41806a01d00b805800a,2,0x4d180d6⟩,
⟨2466,0x41c06a01d00b805800a,2,0x4d200d6⟩,
⟨2467,0x42806a01d00b805800a,2,0x4d280d6⟩,
⟨214,0x42c06a01d00b805800a,2,0x4d300d6⟩,
⟨2468,0x10202f00f804001e80e806802c,2,0x4ee032b⟩,
⟨2469,0x10302f00f804001e80e806802c,2,0x4ee832b⟩,
⟨2470,0x10602f00f804001e80e806802c,2,0x4ef032b⟩,
⟨2524,0x10802f00f804001e80e806802c,2,0x4ef832b⟩,
⟨2525,0x10a02f00f804001e80e806802c,2,0x4f0032b⟩,
⟨811,0x10b02f00f804001e80e806802c,2,0x4f0832b⟩,
⟨2526,0x40407202d01580a8012,2,0x50e816c⟩,
⟨2527,0x40c07202d01580a8012,2,0x50f016c⟩,
⟨2528,0x41407202d01580a8012,2,0x50f816c⟩,
⟨2529,0x42007202d01580a8012,2,0x510016c⟩,
⟨2589,0x42407202d01580a8012,2,0x510816c⟩,
⟨364,0x43007202d01580a8012,2,0x511016c⟩,
⟨2590,0x10203700f806002e81680a804c,2,0x51f04c9⟩,
⟨2591,0x10303700f806002e81680a804c,2,0x51f84c9⟩,
⟨2592,0x10603700f806002e81680a804c,2,0x52004c9⟩,
⟨2593,0x10803700f806002e81680a804c,2,0x52084c9⟩,
⟨2594,0x10903700f806002e81680a804c,2,0x52104c9⟩,
⟨1225,0x10c03700f806002e81680a804c,2,0x52184c9⟩,
⟨2622,0x20203901a80cc064,2,0x5288281⟩,
⟨2623,0x20603901a80cc064,2,0x5290281⟩,
⟨2624,0x20a03901a80cc064,2,0x5298281⟩,
⟨2625,0x20e03901a80cc064,2,0x52a0281⟩,
⟨2626,0x21403901a80cc064,2,0x52a8281⟩,
⟨641,0x21803901a80cc064,2,0x52b0281⟩,
⟨2627,0x10d0248114086,2,0x5560676⟩,
⟨2641,0x10f0248114086,2,0x5568676⟩,
⟨2642,0x1110248114086,2,0x5570676⟩,
⟨2643,0x1130248114086,2,0x5578676⟩,
⟨2644,0x1150248114086,2,0x5580676⟩,
⟨1654,0x1170248114086,2,0x5588676⟩,
⟨2645,0x10d031814c096047022010e006,2,0x5590067⟩,
⟨2646,0x110031814c096047022010e006,2,0x5598067⟩,
⟨2732,0x111031814c096047022010e006,2,0x55a0067⟩,
⟨2733,0x113031814c096047022010e006,2,0x55a8067⟩,
⟨2734,0x115031814c096047022010e006,2,0x55b0067⟩,
⟨103,0x117031814c096047022010e006,2,0x55b8067⟩,
⟨2735,0x8701980ac048023411400c,2,0x55f00eb⟩,
⟨2736,0x8781980ac048023411400c,2,0x55f80eb⟩,
⟨2737,0x8901980ac048023411400c,2,0x56000eb⟩,
⟨2738,0x8981980ac048023411400c,2,0x56080eb⟩,
⟨2739,0x8a81980ac048023411400c,2,0x56100eb⟩,
⟨235,0x8b81980ac048023411400c,2,0x56180eb⟩,
⟨2740,0x8701a80b404c0254124014,2,0x568017c⟩,
⟨2741,0x8781a80b404c0254124014,2,0x568817c⟩,
⟨2742,0x8881a80b404c0254124014,2,0x569017c⟩,
⟨2743,0x8a01a80b404c0254124014,2,0x569817c⟩,
⟨2750,0x8a81a80b404c0254124014,2,0x56a017c⟩,
⟨380,0x8b81a80b404c0254124014,2,0x56a817c⟩,
⟨2751,0x10d036817409e04d824811401a,2,0x57101ec⟩,
⟨2752,0x10f036817409e04d824811401a,2,0x57181ec⟩,
⟨2753,0x112036817409e04d824811401a,2,0x57201ec⟩,
⟨2754,0x114036817409e04d824811401a,2,0x57281ec⟩,
⟨2755,0x115036817409e04d824811401a,2,0x57301ec⟩,
⟨492,0x117036817409e04d824811401a,2,0x57381ec⟩,
⟨2768,0x8701b80bc050026812808c,2,0x57406db⟩,
⟨2769,0x8781b80bc050026812808c,2,0x57486db⟩,
⟨2770,0x8901b80bc050026812808c,2,0x57506db⟩,
⟨2771,0x8a01b80bc050026812808c,2,0x57586db⟩,
⟨2772,0x8a81b80bc050026812808c,2,0x57606db⟩,
⟨1755,0x8b81b80bc050026812808c,2,0x57686db⟩,
⟨2773,0x4340ea05d02b815808a,2,0x58486da⟩,
⟨2786,0x43c0ea05d02b815808a,2,0x58506da⟩,
⟨2787,0x4480ea05d02b815808a,2,0x58586da⟩,
⟨2788,0x44c0ea05d02b815808a,2,0x58606da⟩,
⟨2789,0x4580ea05d02b815808a,2,0x58686da⟩,
⟨1754,0x45c0ea05d02b815808a,2,0x58706da⟩,
⟨2790,0x10e03b01780b0056829011802c,2,0x5878330⟩,
⟨2791,0x10f03b01780b0056829011802c,2,0x5880330⟩,
⟨2792,0x11203b01780b0056829011802c,2,0x5888330⟩,
⟨2793,0x11303b01780b0056829011802c,2,0x5890330⟩,
⟨2794,0x11603b01780b0056829011802c,2,0x5898330⟩,
⟨816,0x11703b01780b0056829011802c,2,0x58a0330⟩,
⟨2795,0x10d03b817c0b0057829811c02e,2,0x58a833f⟩,
⟨2796,0x11003b817c0b0057829811c02e,2,0x58b033f⟩,
⟨2797,0x11203b817c0b0057829811c02e,2,0x58b833f⟩,
⟨2825,0x11303b817c0b0057829811c02e,2,0x58c033f⟩,
⟨2826,0x11603b817c0b0057829811c02e,2,0x58c833f⟩,
⟨831,0x11703b817c0b0057829811c02e,2,0x58d033f⟩,
⟨2827,0x10d03e817c0bc05d82c813403a,2,0x59c83fa⟩,
⟨2828,0x10f03e817c0bc05d82c813403a,2,0x59d03fa⟩,
⟨2829,0x11203e817c0bc05d82c813403a,2,0x59d83fa⟩,
⟨2830,0x11403e817c0bc05d82c813403a,2,0x59e03fa⟩,
⟨2831,0x11603e817c0bc05d82c813403a,2,0x59e83fa⟩,
⟨1018,0x11703e817c0bc05d82c813403a,2,0x59f03fa⟩,
⟨2832,0x10f03f01800bd05d02d015803c,2,0x59f8409⟩,
⟨2833,0x11203f01800bd05d02d015803c,2,0x5a00409⟩,
⟨2834,0x11403f01800bd05d02d015803c,2,0x5a08409⟩,
⟨2835,0x11603f01800bd05d02d015803c,2,0x5a10409⟩,
⟨1033,0x11703f01800bd05d02d015803c,2,0x5a18409⟩,
⟨2836,0x4340f206d03581a8092,2,0x5bd0536⟩,
⟨2837,0x43c0f206d03581a8092,2,0x5bd8536⟩,
⟨2838,0x4440f206d03581a8092,2,0x5be0536⟩,
⟨2839,0x4500f206d03581a8092,2,0x5be8536⟩,
⟨2840,0x4540f206d03581a8092,2,0x5bf0536⟩,
⟨1334,0x4600f206d03581a8092,2,0x5bf8536⟩,
⟨2841,0x10e03d01b80d806a8310128054,2,0x5c0053e⟩,
⟨2842,0x10f03d01b80d806a8310128054,2,0x5c0853e⟩,
⟨2873,0x11103d01b80d806a8310128054,2,0x5c1053e⟩,
⟨2874,0x11403d01b80d806a8310128054,2,0x5c1853e⟩,
⟨2875,0x11503d01b80d806a8310128054,2,0x5c2053e⟩,
⟨1342,0x11803d01b80d806a8310128054,2,0x5c2853e⟩,
⟨2876,0x10d03d81bc0d806b831812c056,2,0x5c30546⟩,
⟨2877,0x11003d81bc0d806b831812c056,2,0x5c38546⟩,
⟨2878,0x11103d81bc0d806b831812c056,2,0x5c40546⟩,
⟨2879,0x11403d81bc0d806b831812c056,2,0x5c48546⟩,
⟨2880,0x11503d81bc0d806b831812c056,2,0x5c50546⟩,
⟨1350,0x11803d81bc0d806b831812c056,2,0x5c58546⟩,
⟨2881,0x10d03e81bc0dc06d832813405a,2,0x5c90565⟩,
⟨2882,0x10f03e81bc0dc06d832813405a,2,0x5c98565⟩,
⟨2883,0x11203e81bc0dc06d832813405a,2,0x5ca0565⟩,
⟨2938,0x11403e81bc0dc06d832813405a,2,0x5ca8565⟩,
⟨2939,0x11503e81bc0dc06d832813405a,2,0x5cb0565⟩,
⟨1381,0x11803e81bc0dc06d832813405a,2,0x5cb8565⟩,
⟨2940,0x10e03f01c00dd06d035019805c,2,0x5cc056c⟩,
⟨2941,0x10f03f01c00dd06d035019805c,2,0x5cc856c⟩,
⟨2942,0x11203f01c00dd06d035019805c,2,0x5cd056c⟩,
⟨2943,0x11403f01c00dd06d035019805c,2,0x5cd856c⟩,
⟨2944,0x11503f01c00dd06d035019805c,2,0x5ce056c⟩,
⟨1388,0x11803f01c00dd06d035019805c,2,0x5ce856c⟩,
⟨2945,0x21a07903a81cc0e4,2,0x5d507a7⟩,
⟨2946,0x21e07903a81cc0e4,2,0x5d587a7⟩,
⟨2947,0x22207903a81cc0e4,2,0x5d607a7⟩,
⟨2948,0x22607903a81cc0e4,2,0x5d687a7⟩,
⟨2949,0x22c07903a81cc0e4,2,0x5d707a7⟩,
⟨1959,0x23007903a81cc0e4,2,0x5d787a7⟩,
⟨2950,0x10e03d01d80e80728310148064,2,0x5d805c6⟩,
⟨2951,0x10f03d01d80e80728310148064,2,0x5d885c6⟩,
⟨2952,0x11103d01d80e80728310148064,2,0x5d905c6⟩,
⟨2953,0x11303d01d80e80728310148064,2,0x5d985c6⟩,
⟨2954,0x11603d01d80e80728310148064,2,0x5da05c6⟩,
⟨1478,0x11803d01d80e80728310148064,2,0x5da85c6⟩,
⟨2955,0x10d03d81dc0e8073831814c066,2,0x5db05cb⟩,
⟨2962,0x11003d81dc0e8073831814c066,2,0x5db85cb⟩,
⟨2963,0x11103d81dc0e8073831814c066,2,0x5dc05cb⟩,
⟨2964,0x11303d81dc0e8073831814c066,2,0x5dc85cb⟩,
⟨2965,0x11603d81dc0e8073831814c066,2,0x5dd05cb⟩,
⟨1483,0x11803d81dc0e8073831814c066,2,0x5dd85cb⟩,
⟨2111,0xcbb6524120010,2,0xa6883f⟩,
⟨2103,0x1976ca38b0c120010,2,0xa68837⟩,
⟨2112,0x1978ca48b0c120010,2,0xa68840⟩,
⟨58,0x65e0576090043004000c004,2,0xa6803a⟩,
⟨333,0xcba651c124012,2,0xb70c3c⟩,
⟨2102,0xcbb6524124012,2,0xb70836⟩,
⟨2103,0x32ed9470490240024010,2,0xb70837⟩,
⟨366,0x32f19490490240024010,2,0xb70840⟩,
⟨2112,0xbbf5d44170038,2,0x1f08c10⟩,
⟨787,0x179abb58bb4170038,2,0x1f08313⟩,
⟨993,0x5e62ea22ed05c02c8070032,2,0x1f08c0e⟩,
⟨2966,0xbf95f6c19404a,2,0x25e0caa⟩,
⟨915,0x17f4be28bdc19404a,2,0x25e0393⟩,
⟨1212,0xd846a0c1b405a,2,0x2b30c44⟩,
⟨2967,0xd926bdc1b405a,2,0x2b30c74⟩,
⟨2968,0xd906bcc1b405a,2,0x2b30ca2⟩,
⟨2969,0xd916bd41b405a,2,0x2b30ca5⟩,
⟨2970,0x3645af307003680c005a,2,0x2b30c7b⟩,
⟨1382,0x3649af507003680c005a,2,0x2b30596⟩,
⟨1430,0xc2760dc1b805c,2,0x2b68cc4⟩,
⟨1389,0xc4760d41b805c,2,0x2b685fb⟩,
⟨1531,0x81008802400a0030010005,2,0x49f803c⟩,
⟨2367,0x81808802400a0030010005,2,0x4a0003c⟩,
⟨2368,0x82808802400a0030010005,2,0x4a0803c⟩,
⟨2369,0x83808802400a0030010005,2,0x4a1003c⟩,
⟨2370,0x84808802400a0030010005,2,0x4a1803c⟩,
⟨2371,0x85808802400a0030010005,2,0x4a2003c⟩,
⟨60,0x6f5c08802400a0030010005,2,0x4a2803c⟩,
⟨2372,0x101021808c02600b0038010007,2,0x4a30068⟩,
⟨2373,0x104021808c02600b0038010007,2,0x4a38068⟩,
⟨2374,0x105021808c02600b0038010007,2,0x4a40068⟩,
⟨2375,0x107021808c02600b0038010007,2,0x4a48068⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a3 : List (Nat × Nat) := [(0,0xe0f6c802dc12e08701c8064012005),(6,0xe0e6c882dc12e08701c8064012005),(7,0x1be8d82017807c03600f),(36,0x33d597704f026003c018),(37,0x1acad208bac180040),(41,0x1bead83017807c03600f),(49,0x10b023009802c0080034014004),(50,0x10b02500a803400c0054024004),(58,0x65e0576090043004000c004),(60,0x6f5c08802400a0030010005),(103,0x117031814c096047022010e006),(185,0xe0f6c803dc1ce0b703c81a40ca039),(186,0xe0e6c883dc1ce0b703c81a40ca039),(213,0x10b02680b403a00f006c02400a),(214,0x42c06a01d00b805800a),(235,0x8b81980ac048023411400c),(291,0x72a36081fa07f03e81ec0de02f),(292,0x72ab60c1fa07f03e81ec0de02f),(303,0x3805b200b50548294072035),(304,0x3801b220b50548294072035),(316,0x10b02800c00400108078030010),(333,0xcba651c124012),(364,0x43007202d01580a8012),(366,0x32f19490490240024010),(380,0x8b81a80b404c0254124014),(381,0x2ea02d70500250040014),(464,0xcf565e4130018),(492,0x117036817409e04d824811401a),(500,0xe0f6c102fc1760b7),(501,0xe0e6c182fc1760b7),(511,0x5c3ad6a2d5),(620,0x337597504f026003c018),(641,0x21803901a80cc064),(643,0x5d42d6a2d7),(775,0x2e1c2d50500250040014),(787,0x179abb58bb4170038),(788,0xbed5dfc5ee2ed),(809,0x17c4bbf8bb4188044),(810,0x5fcaf8a2f7),(811,0x10b02f00f804001e80e806802c),(816,0x11703b01780b0056829011802c),(831,0x11703b817c0b0057829811c02e),(881,0x5daad6a2d50590280064020),(915,0x17f4be28bdc19404a),(916,0x2fe97c9),(993,0x5e62ea22ed05c02c8070032),(1008,0x30697f3),(1009,0x60d2fe2301),(1018,0x11703e817c0bc05d82c813403a),(1033,0x11703f01800bd05d02d015803c),(1187,0xd6569bc190048),(1212,0xd846a0c1b405a),(1225,0x10c03700f806002e81680a804c),(1334,0x4600f206d03581a8092),(1342,0x11803d01b80d806a8310128054),(1350,0x11803d81bc0d806b831812c056),(1365,0x1836bf88c041b0058),(1381,0x11803e81bc0dc06d832813405a),(1382,0x3649af507003680c005a),(1388,0x11803f01c00dd06d035019805c),(1389,0xc4760d41b805c),(1410,0xc6a613c1bc05e),(1430,0xc2760dc1b805c),(1453,0xc3d60dc1bc05e),(1475,0x63ac1f407a),(1478,0x11803d01d80e80728310148064),(1483,0x11803d81dc0e8073831814c066),(1494,0xc6a61ec1d0068),(1510,0xc6a61ec1d806c),(1531,0x81008802400a0030010005),(1532,0x31d18bd),(1564,0xc7562f41ec076),(1576,0x1baadbd8c8c1f0078),(1583,0x18e908003e810007a),(1589,0xc7462ec1e8074),(1590,0x322d8eb),(1605,0x37adb9107f03f00fc07c),(1628,0x63ac200080),(1653,0xcf466e4150028),(1654,0x1170248114086),(1673,0x328c004),(1674,0x6c9462e315),(1694,0x6520576004),(1695,0x651810c006),(1754,0x45c0ea05d02b815808a),(1755,0x8b81b80bc050026812808c),(1761,0x1a6cce78bac180040),(1762,0x6a0b39e2eb),(1806,0xd4e69b4190048),(1807,0x3595a9b067033009c04c),(1905,0x6eac1f807c),(1959,0x23007903a81cc0e4),(1969,0xca40aec10c006),(1970,0x32e9949),(2029,0xdbe8c8c1f0078),(2102,0xcbb6524124012),(2103,0x32ed9470490240024010),(2111,0xcbb6524120010),(2112,0xbbf5d44170038),(2321,0x6d4464231b),(2327,0x1ba907f03f00fc07c),(2367,0x81808802400a0030010005),(2368,0x82808802400a0030010005),(2369,0x83808802400a0030010005),(2370,0x84808802400a0030010005),(2371,0x85808802400a0030010005),(2372,0x101021808c02600b0038010007),(2373,0x104021808c02600b0038010007),(2374,0x105021808c02600b0038010007),(2375,0x107021808c02600b0038010007),(2387,0x102023009802c0080034014004),(2388,0x103023009802c0080034014004),(2389,0x106023009802c0080034014004),(2390,0x107023009802c0080034014004),(2391,0x109023009802c0080034014004),(2392,0x10102680b403a00f006c02400a),(2406,0x10202500a803400c0054024004),(2407,0x10302500a803400c0054024004),(2408,0x10502500a803400c0054024004),(2409,0x10802500a803400c0054024004),(2410,0xbbf5d44164032),(2424,0x10302680b403a00f006c02400a),(2425,0x10602680b403a00f006c02400a),(2426,0x10802680b403a00f006c02400a),(2427,0x10902680b403a00f006c02400a),(2428,0x40406a01d00b805800a),(2429,0x40c06a01d00b805800a),(2444,0x10902800c00400108078030010),(2445,0x176ab878b5c164032),(2465,0x41806a01d00b805800a),(2466,0x41c06a01d00b805800a),(2467,0x42806a01d00b805800a),(2468,0x10202f00f804001e80e806802c),(2469,0x10302f00f804001e80e806802c),(2470,0x10602f00f804001e80e806802c),(2524,0x10802f00f804001e80e806802c),(2525,0x10a02f00f804001e80e806802c),(2526,0x40407202d01580a8012),(2527,0x40c07202d01580a8012),(2528,0x41407202d01580a8012),(2529,0x42007202d01580a8012),(2589,0x42407202d01580a8012),(2590,0x10203700f806002e81680a804c),(2591,0x10303700f806002e81680a804c),(2592,0x10603700f806002e81680a804c),(2593,0x10803700f806002e81680a804c),(2594,0x10903700f806002e81680a804c),(2622,0x20203901a80cc064),(2623,0x20603901a80cc064),(2624,0x20a03901a80cc064),(2625,0x20e03901a80cc064),(2626,0x21403901a80cc064),(2627,0x10d0248114086),(2641,0x10f0248114086),(2642,0x1110248114086),(2643,0x1130248114086),(2644,0x1150248114086),(2645,0x10d031814c096047022010e006),(2646,0x110031814c096047022010e006),(2732,0x111031814c096047022010e006),(2733,0x113031814c096047022010e006),(2734,0x115031814c096047022010e006),(2735,0x8701980ac048023411400c),(2736,0x8781980ac048023411400c),(2737,0x8901980ac048023411400c),(2738,0x8981980ac048023411400c),(2739,0x8a81980ac048023411400c),(2740,0x8701a80b404c0254124014),(2741,0x8781a80b404c0254124014),(2742,0x8881a80b404c0254124014),(2743,0x8a01a80b404c0254124014),(2750,0x8a81a80b404c0254124014),(2751,0x10d036817409e04d824811401a),(2752,0x10f036817409e04d824811401a),(2753,0x112036817409e04d824811401a),(2754,0x114036817409e04d824811401a),(2755,0x115036817409e04d824811401a),(2768,0x8701b80bc050026812808c),(2769,0x8781b80bc050026812808c),(2770,0x8901b80bc050026812808c),(2771,0x8a01b80bc050026812808c),(2772,0x8a81b80bc050026812808c),(2773,0x4340ea05d02b815808a),(2786,0x43c0ea05d02b815808a),(2787,0x4480ea05d02b815808a),(2788,0x44c0ea05d02b815808a),(2789,0x4580ea05d02b815808a),(2790,0x10e03b01780b0056829011802c),(2791,0x10f03b01780b0056829011802c),(2792,0x11203b01780b0056829011802c),(2793,0x11303b01780b0056829011802c),(2794,0x11603b01780b0056829011802c),(2795,0x10d03b817c0b0057829811c02e),(2796,0x11003b817c0b0057829811c02e),(2797,0x11203b817c0b0057829811c02e),(2825,0x11303b817c0b0057829811c02e),(2826,0x11603b817c0b0057829811c02e),(2827,0x10d03e817c0bc05d82c813403a),(2828,0x10f03e817c0bc05d82c813403a),(2829,0x11203e817c0bc05d82c813403a),(2830,0x11403e817c0bc05d82c813403a),(2831,0x11603e817c0bc05d82c813403a),(2832,0x10f03f01800bd05d02d015803c),(2833,0x11203f01800bd05d02d015803c),(2834,0x11403f01800bd05d02d015803c),(2835,0x11603f01800bd05d02d015803c),(2836,0x4340f206d03581a8092),(2837,0x43c0f206d03581a8092),(2838,0x4440f206d03581a8092),(2839,0x4500f206d03581a8092),(2840,0x4540f206d03581a8092),(2841,0x10e03d01b80d806a8310128054),(2842,0x10f03d01b80d806a8310128054),(2873,0x11103d01b80d806a8310128054),(2874,0x11403d01b80d806a8310128054),(2875,0x11503d01b80d806a8310128054),(2876,0x10d03d81bc0d806b831812c056),(2877,0x11003d81bc0d806b831812c056),(2878,0x11103d81bc0d806b831812c056),(2879,0x11403d81bc0d806b831812c056),(2880,0x11503d81bc0d806b831812c056),(2881,0x10d03e81bc0dc06d832813405a),(2882,0x10f03e81bc0dc06d832813405a),(2883,0x11203e81bc0dc06d832813405a),(2938,0x11403e81bc0dc06d832813405a),(2939,0x11503e81bc0dc06d832813405a),(2940,0x10e03f01c00dd06d035019805c),(2941,0x10f03f01c00dd06d035019805c),(2942,0x11203f01c00dd06d035019805c),(2943,0x11403f01c00dd06d035019805c),(2944,0x11503f01c00dd06d035019805c),(2945,0x21a07903a81cc0e4),(2946,0x21e07903a81cc0e4),(2947,0x22207903a81cc0e4),(2948,0x22607903a81cc0e4),(2949,0x22c07903a81cc0e4),(2950,0x10e03d01d80e80728310148064),(2951,0x10f03d01d80e80728310148064),(2952,0x11103d01d80e80728310148064),(2953,0x11303d01d80e80728310148064),(2954,0x11603d01d80e80728310148064),(2955,0x10d03d81dc0e8073831814c066),(2962,0x11003d81dc0e8073831814c066),(2963,0x11103d81dc0e8073831814c066),(2964,0x11303d81dc0e8073831814c066),(2965,0x11603d81dc0e8073831814c066),(2966,0xbf95f6c19404a),(2967,0xd926bdc1b405a),(2968,0xd906bcc1b405a),(2969,0xd916bd41b405a),(2970,0x3645af307003680c005a),(3082,0x33cd9bb),(3083,0x197615d821800c004),(3084,0xc5e623c1d806c),(3085,0x3371977),(3089,0xcdd65dc13c01e),(3106,0xcdc65d4130018),(3118,0x3375979),(3119,0x696b42e2e5),(3137,0xcf565e413c01e),(3138,0x696b3d62dd),(3139,0x34d9a41),(3144,0xdc86c2464631b),(3145,0x36f5b4f),(3146,0xd2d67a45be2dd),(3147,0xcdd65dc130018),(3153,0x33cd9b9),(3154,0x34259e7),(3158,0x1a6ed1f8bac180040),(3159,0x68533ce2df),(3160,0x684b39e2dd),(3164,0xd0a673c5be2dd),(3165,0xd906c241c0060),(3168,0x34299e9),(3169,0x685b3d22df),(3171,0x3595a5b),(3172,0x68533ce2dd),(3173,0xd0b679c5be2dd),(3174,0x342d9eb),(3176,0x696b3d62df),(3177,0x685b3d22dd),(3178,0x347da13),(3179,0x69034262e7),(3180,0x68fb39e2e5),(3181,0x358da9b),(3184,0x3591a83067033009c04c),(3185,0x3591a9d),(3186,0xd20673c5ce2e5),(3187,0x3481a15),(3189,0xd926b2460e305),(3191,0xd2d68545ce2e5),(3192,0x690b42a2e7),(3193,0x6c93596305),(3196,0x35e5ac7),(3197,0xdd46e441f0078),(3199,0xd7a6a0c60e305),(3200,0x69034262e5),(3201,0xd21684c5ce2e5),(3202,0x3485a17),(3203,0x696b42e2e7),(3204,0x690b42a2e5),(3205,0x3505a3f),(3206,0xd3668fc180040),(3208,0xd376904180040),(3210,0x69b347e2eb),(3211,0x34dda43),(3212,0xd65690c180040),(3213,0xda76c2462e315),(3214,0x69bb4822eb),(3215,0x3535a6f),(3217,0x3535a6d),(3218,0xd646a6c19c04e),(3219,0xd636a0c19804c),(3220,0xd656a7419c04e),(3221,0xd646a6c19804c),(3222,0x6bd358e307),(3224,0x6bcb506305),(3225,0x35e9ac9),(3226,0x6bdb592307),(3227,0x6bd358e305),(3228,0xd7b6b1c60e305),(3229,0x35edacb),(3230,0x6c93596307),(3231,0x6bdb592305),(3232,0x3641af5),(3233,0xd916bd41c0060),(3235,0x3645af7),(3236,0xd926bdc1c0060),(3238,0x3699b21),(3239,0x6d3b642317),(3240,0x6d33612315),(3241,0x369db23),(3243,0x6d43646317),(3244,0x6d3b642315),(3245,0xda86c8462e315),(3246,0x36a1b25),(3247,0x6d4b64a317),(3248,0x6d43646315),(3249,0xda96c8c62e315),(3250,0x6d4b64a315),(3251,0xdbd6c2464231b),(3252,0x6df369e321),(3253,0x6deb69a31b),(3254,0xdbe6d3464231b),(3255,0x36f9b51),(3256,0x6dfb6a2321),(3257,0x6df369e31b),(3258,0xdbf6d3c64231b),(3259,0x36fdb53),(3260,0x36a6321),(3261,0x6dfb6a231b),(3262,0x3751b7d),(3263,0xdd56df41f0078),(3264,0x6ea36f6323),(3265,0x3755b7f),(3266,0x6dfc1f0078),(3267,0x6eab6fa323),(3269,0x37adbab),(3270,0x6eac1fc07e),(3271,0xdeb6ea41f807c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := Q7RupNew.carry 6 s2 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : Q7RupNew.checkCarry 6 s2 p3 a3 = true := by decide +kernel
def p4 : List Q7RupNew.Step := [
⟨2376,0x109021808c02600b0038010007,2,0x4a50068⟩,
⟨2377,0x10b021808c02600b0038010007,2,0x4a58068⟩,
⟨104,0xdeb821808c02600b0038010007,2,0x4a60068⟩,
⟨2378,0x8100b803c010006802800c,2,0x4bf00e2⟩,
⟨2379,0x8180b803c010006802800c,2,0x4bf80e2⟩,
⟨2380,0x8300b803c010006802800c,2,0x4c000e2⟩,
⟨2430,0x8400b803c010006802800c,2,0x4c080e2⟩,
⟨2431,0x8480b803c010006802800c,2,0x4c100e2⟩,
⟨2432,0x8580b803c010006802800c,2,0x4c180e2⟩,
⟨226,0x6f5c0b803c010006802800c,2,0x4c200e2⟩,
⟨2433,0x10202b00d803c01800b404800c,2,0x4d380e4⟩,
⟨2434,0x10302b00d803c01800b404800c,2,0x4d400e4⟩,
⟨2435,0x10602b00d803c01800b404800c,2,0x4d480e4⟩,
⟨2436,0x10702b00d803c01800b404800c,2,0x4d500e4⟩,
⟨2471,0x10a02b00d803c01800b404800c,2,0x4d580e4⟩,
⟨2472,0x10b02b00d803c01800b404800c,2,0x4d600e4⟩,
⟨228,0xdeb82b00d803c01800b404800c,2,0x4d680e4⟩,
⟨2473,0x10102b80dc03e01800bc04c00e,2,0x4d7010b⟩,
⟨2474,0x10402b80dc03e01800bc04c00e,2,0x4d7810b⟩,
⟨2475,0x10602b80dc03e01800bc04c00e,2,0x4d8010b⟩,
⟨2476,0x10702b80dc03e01800bc04c00e,2,0x4d8810b⟩,
⟨2477,0x10a02b80dc03e01800bc04c00e,2,0x4d9010b⟩,
⟨2478,0x10b02b80dc03e01800bc04c00e,2,0x4d9810b⟩,
⟨267,0xdeb82b80dc03e01800bc04c00e,2,0x4da010b⟩,
⟨2479,0x10102e80f403e01e00ec06401a,2,0x4ea81ea⟩,
⟨2480,0x10302e80f403e01e00ec06401a,2,0x4eb01ea⟩,
⟨2481,0x10602e80f403e01e00ec06401a,2,0x4eb81ea⟩,
⟨2482,0x10802e80f403e01e00ec06401a,2,0x4ec01ea⟩,
⟨2483,0x10a02e80f403e01e00ec06401a,2,0x4ec81ea⟩,
⟨2484,0x10b02e80f403e01e00ec06401a,2,0x4ed01ea⟩,
⟨490,0xdeb82e80f403e01e00ec06401a,2,0x4ed81ea⟩,
⟨2517,0x10203500e805c02c0154088014,2,0x511817b⟩,
⟨2518,0x10303500e805c02c0154088014,2,0x512017b⟩,
⟨2519,0x10503500e805c02c0154088014,2,0x512817b⟩,
⟨2520,0x10803500e805c02c0154088014,2,0x513017b⟩,
⟨2521,0x10903500e805c02c0154088014,2,0x513817b⟩,
⟨2522,0x10c03500e805c02c0154088014,2,0x514017b⟩,
⟨379,0xdeb83500e805c02c0154088014,2,0x514817b⟩,
⟨2523,0x10103580ec05e02c015c08c016,2,0x515019b⟩,
⟨2595,0x10403580ec05e02c015c08c016,2,0x515819b⟩,
⟨2596,0x10503580ec05e02c015c08c016,2,0x516019b⟩,
⟨2597,0x10803580ec05e02c015c08c016,2,0x516819b⟩,
⟨2598,0x10903580ec05e02c015c08c016,2,0x517019b⟩,
⟨2599,0x10c03580ec05e02c015c08c016,2,0x517819b⟩,
⟨411,0xdeb83580ec05e02c015c08c016,2,0x518019b⟩,
⟨2600,0x10103680f405e02e016c09401a,2,0x51b81eb⟩,
⟨2601,0x10303680f405e02e016c09401a,2,0x51c01eb⟩,
⟨2602,0x10603680f405e02e016c09401a,2,0x51c81eb⟩,
⟨2603,0x10803680f405e02e016c09401a,2,0x51d01eb⟩,
⟨2604,0x10903680f405e02e016c09401a,2,0x51d81eb⟩,
⟨2605,0x10c03680f405e02e016c09401a,2,0x51e01eb⟩,
⟨491,0xdeb83680f405e02e016c09401a,2,0x51e81eb⟩,
⟨2606,0x10203900e806c0340194088024,2,0x52b8286⟩,
⟨2607,0x10303900e806c0340194088024,2,0x52c0286⟩,
⟨2608,0x10503900e806c0340194088024,2,0x52c8286⟩,
⟨2615,0x10703900e806c0340194088024,2,0x52d0286⟩,
⟨2616,0x10a03900e806c0340194088024,2,0x52d8286⟩,
⟨2617,0x10c03900e806c0340194088024,2,0x52e0286⟩,
⟨646,0xdeb83900e806c0340194088024,2,0x52e8286⟩,
⟨2618,0x10103980ec06e034019c08c026,2,0x52f02ad⟩,
⟨2619,0x10403980ec06e034019c08c026,2,0x52f82ad⟩,
⟨2620,0x10503980ec06e034019c08c026,2,0x53002ad⟩,
⟨2621,0x10703980ec06e034019c08c026,2,0x53082ad⟩,
⟨2647,0x10a03980ec06e034019c08c026,2,0x53102ad⟩,
⟨2648,0x10c03980ec06e034019c08c026,2,0x53182ad⟩,
⟨685,0xdeb83980ec06e034019c08c026,2,0x53202ad⟩,
⟨2649,0x651811400a,2,0x63100db⟩,
⟨1694,0xca40228014004,2,0x6d869e⟩,
⟨1969,0x19480450218014006,2,0x6d87b1⟩,
⟨2650,0x32ec08a043002800c004,2,0x6d8c0b⟩,
⟨58,0xcbc0240114086008002800c004,2,0x6d803a⟩,
⟨219,0xb875ad4148024,2,0x14581ff⟩,
⟨511,0x5c381480a004a0090040014,2,0x1458307⟩,
⟨651,0xbb55ad41640a405000c8048020,2,0x1458371⟩,
⟨643,0xba85ad414c026,2,0x1598283⟩,
⟨775,0x2ed570f0590298064026,2,0x159898d⟩,
⟨381,0x5d4014c0a004a0098040014,2,0x159817d⟩,
⟨691,0xd2d67ac15802c,2,0x1988c42⟩,
⟨881,0xd09673c15802c,2,0x1988c58⟩,
⟨2445,0xd0a679c15802c,2,0x1988c64⟩,
⟨2651,0xd0b67a415802c,2,0x1988c69⟩,
⟨2652,0x1a14ce78b7c15802c,2,0x1988c5c⟩,
⟨2653,0x1a16cf38b7c15802c,2,0x1988c65⟩,
⟨817,0x1a5acf48b7c15802c,2,0x1988c4a⟩,
⟨2654,0xd09673c15c02e,2,0x1a00c6f⟩,
⟨2655,0xd0a679c15c02e,2,0x1a00c57⟩,
⟨2656,0xd0b67a415c02e,2,0x1a00c61⟩,
⟨2657,0xd2d67ac15c02e,2,0x1a00c68⟩,
⟨2652,0x34299cf05702b005c02c,2,0x1a00a5c⟩,
⟨2653,0x342d9e705702b005c02c,2,0x1a00a5d⟩,
⟨817,0x34b59e905702b005c02c,2,0x1a00331⟩,
⟨832,0xd2d685c168034,2,0x1c50c2f⟩,
⟨2658,0xd1f673c168034,2,0x1c50c6c⟩,
⟨2659,0xd20684c168034,2,0x1c50c80⟩,
⟨2660,0xd216854168034,2,0x1c50c84⟩,
⟨2971,0x1a40ce78b9c168034,2,0x1c50c72⟩,
⟨2972,0x1a42d098b9c168034,2,0x1c50c81⟩,
⟨906,0x1a5ad0a8b9c168034,2,0x1c50c77⟩,
⟨2973,0xd1f673c16c036,2,0x1da8c76⟩,
⟨2986,0xd20684c16c036,2,0x1da8c6b⟩,
⟨2987,0xd21685416c036,2,0x1da8c78⟩,
⟨2988,0xd2d685c16c036,2,0x1da8c83⟩,
⟨2971,0x34819cf05b02d006c034,2,0x1da8b9b⟩,
⟨2972,0x3485a1305b02d006c034,2,0x1da8b9c⟩,
⟨906,0x34b5a1505b02d006c034,2,0x1da838a⟩,
⟨949,0xd2d690c17403a,2,0x1fd8c97⟩,
⟨1762,0xd41673c17403a,2,0x1fd86e2⟩,
⟨2989,0xd3668fc17403a,2,0x1fd8c8a⟩,
⟨2990,0xd37690417403a,2,0x1fd8c8e⟩,
⟨1761,0x34d99cf06002e808003a,2,0x1fd86e1⟩,
⟨2991,0x34dda3f06002e808003a,2,0x1fd8c56⟩,
⟨37,0x3595a4106002e808003a,2,0x1fd8025⟩,
⟨1019,0xbcc5dac17803c,2,0x2050c55⟩,
⟨788,0x17dabbf8bdc17803c,2,0x2050314⟩,
⟨809,0x2f8977f06202f008803c,2,0x2050329⟩,
⟨787,0x2f3576b05e02e0078038,2,0x2050313⟩,
⟨993,0xbcc5d441780b805900f0070032,2,0x20503e1⟩,
⟨1034,0xc1b5fcc1a0050,2,0x2860c2c⟩,
⟨2992,0xc275fd41a0050,2,0x2860c2d⟩,
⟨1009,0xc1a5fc41a0050,2,0x28603f1⟩,
⟨1292,0x306d7f106c03400b0050,2,0x2860555⟩,
⟨1365,0x6dfc1e4072,2,0x46d0609⟩,
⟨2266,0xdd46dec1e4072,2,0x3048cc0⟩,
⟨2993,0xdd56df41e4072,2,0x3048cc3⟩,
⟨2994,0x1b90d848c6c1e4072,2,0x3048c48⟩,
⟨2029,0x1b7d07c03c80f0072,2,0x30487ed⟩,
⟨1545,0x3755b7b07c03c80f0072,2,0x3048628⟩,
⟨41,0xe0f6fa82fc1760b7017807c03600f,2,0xfa0029⟩,
⟨292,0x3955c1e0fd05f82ec16e07f03e81ec0de02f,2,0xfa0124⟩,
⟨7,0xe0e6fa02fc1760b7017807c03600f,2,0xfa8007⟩,
⟨291,0x3951c1c0fd05f82ec16e07f03e81ec0de02f,2,0xfa8123⟩,
⟨6,0xe0e70082dc16a0a9052825c10e03901a8064012005,2,0x978006⟩,
⟨186,0xe0e70083dc1ce0b705a82a414a0790348194072035,2,0x9780ba⟩,
⟨0,0xe0f70002dc16a0a9052825c10e03901a8064012005,2,0x980000⟩,
⟨185,0xe0f70003dc1ce0b705a82a414a0790348194072035,2,0x9800b9⟩,
⟨303,0x1c02df405882a412208d,2,0x22d8716⟩,
⟨304,0x1c02df405882a4142091,2,0x2d90716⟩,
⟨40,0x1c00df505882a412208d,2,0x140715⟩,
⟨500,0x1c00df505882a4142091,2,0x2d88715⟩,
⟨501,0x3955c000fd07883b41620a9,2,0x3ed8928⟩,
⟨1115,0x3955c0010107e83c41620a9,2,0x3ed8934⟩,
⟨1457,0x3951c020fd07883b41620a9,2,0x49387dc⟩,
⟨1458,0x3951c0210107e83c41620a9,2,0x49987dc⟩,
⟨691,0xd6567ac15802c,2,0x63182b3⟩,
⟨1576,0xd6567ac15c02e,2,0x6318a61⟩,
⟨832,0xd65685c168034,2,0x6318340⟩,
⟨1813,0xd65685c16c036,2,0x6318bac⟩,
⟨949,0xd65690c17403a,2,0x63183b5⟩,
⟨817,0x35959e905702b005c02c,2,0x6318331⟩,
⟨906,0x3595a1505b02d006c034,2,0x631838a⟩,
⟨810,0xbf95f1418c046,2,0x242832a⟩,
⟨915,0x2fe97c50650318094046,2,0x2428393⟩,
⟨788,0x2fb577f06302f008c03c,2,0x2428314⟩,
⟨1157,0x6d4c1e0070,2,0x65e0604⟩,
⟨1814,0xdbe6d3c1e0070,2,0x3020cb4⟩,
⟨2011,0xdbf6d441e0070,2,0x3020cb8⟩,
⟨2012,0xda88c6c1e0070,2,0x3020911⟩,
⟨2321,0x1b7ad848c6c1e0070,2,0x3020cb3⟩,
⟨2343,0x1b7cda68c6c1e0070,2,0x3020cb6⟩,
⟨1540,0x1b7eda78c6c1e0070,2,0x3020cba⟩,
⟨93,0x4580ac03600f005c024006,2,0xe0005d⟩,
⟨92,0x4580ac03600c005c024006,2,0xe0005c⟩,
⟨360,0x4580ac03600f006002e012,2,0xe00168⟩,
⟨91,0x4580ac01e00c005c024006,2,0xe0005b⟩,
⟨90,0x45806c01e00c005c024006,2,0xe0005a⟩,
⟨319,0x4c00e004001880b0050010,2,0x1b6813f⟩,
⟨320,0x4c00e004001880b8050010,2,0x1b68140⟩,
⟨321,0x4c00e004001880b8058010,2,0x1b68141⟩,
⟨318,0x4c00e003101700b0050010,2,0x1b6813e⟩,
⟨717,0x4c00e004001880b8058028,2,0x1b682cd⟩,
⟨317,0x4c008003101700b0050010,2,0x1b6813d⟩,
⟨2344,0x6dfc6340fb,5,0x5bd0aaa177c47307fb⟩,
⟨2355,0x6dfc63407b,5,0x5c50aaa177c299031e⟩,
⟨2356,0x6c946340f3,9,0x68a0b98171c2dc85b30bbe17142e105c0⟩,
⟨1674,0x6dff64a31a,11,0x1a282e605c70b8216fc2ef85bd0b7616d42aa8934⟩,
⟨2356,0x26412c07f02000fd07d03b01b807c,8,0x182630c060c88650efa1904323093b⟩,
⟨2089,0xdd587f02000fa07a83b01b807c,8,0x1268309043288240efa20a43208771⟩,
⟨2657,0xdebe90b42b9b8cba88702000f507903901b60c105d026c0f407402000f0076032,16,0xc1620c84128bab087808fc219023803d41da0112822403e614e05a50bd4⟩,
⟨2988,0xdd585f01ba0db03d01d00d803c,4,0x8081dc43c2821a⟩,
⟨2995,0x1560aa84e0264,4,0x182630c06120c19⟩,
⟨2996,0xaa807a03b,7,0x2ecc1c5843f0c8c0824106020d⟩,
⟨2997,0x9c04c810007f83e81ec0ee06d83280fc05a,14,0x6040bf616f6196c3cc87680f0a1e1c49e8c13176630c0612093b⟩,
⟨2657,0xdebe9bb483a15cdc65d42000ff07d03d81ea0f207703901bc0dc06d832817407e03d01d00b4032,17,0xa611910090811c01ea0ed007cc5a10c0518082fcc5f9065b19162ed05d7093b⟩,
⟨2998,0x1bd7d2168542000ff07d03d81dc0ba05c02c810e07e03d00ec06401f,14,0x33f03b407662cbc6030bf41756196811f843203d407b45da093b⟩,
⟨2999,0x6f5f757b24d7be9bb483a15cdc65d44ca10007f83e81ec0f507903b81c80ca05d021c10207e03d01d00b4032,25,0x43c0f2032202210b4a0ee2329060207850f0808a05f90a610cb61e6411c0bb607500ea41d3082407162e5c6458bae⟩,
⟨2657,0x37afbabd926bdf4dda41d0ae6e32ea10007f83e81ec0f507903b81c80ca05d021c10207e03d01d00b4032,19,0x11083b88ca40f0a1e105308799047007b40f5042410ca10fc5da8bb7172e2ed05d7093b⟩,
⟨2999,0xdd5edff5efa4118d04001fe0f604f82040fc073,42,0x413843c10481e405da8c88087e3308221059b0ee232903c28784045208a05a10b4a180a30105f98bf20cb61e643b409280ff41fe02ef85bd18f431c463a85470a7414a829f8538172e14b83450525⟩,
⟨2657,0xdebeeaf6ffaf7d208c682000ff07b03c810207e,82,0x71021900861dc4652083710a81dd03860228040a10f03bc8825008e2fb05a50824071630105da8bf21756322021f865a047e090821901ea03da08e05db8a6117681ec4000869e14b820d82e20c0d029a314452c8a5d01bc0c401858bae127624a049981720a600df8192832706500c882df87f90ff41fe02ef85bd0a6a32086458c7a18e231d42a3853a0a5414fc29c0b970a5c1a282928555⟩,
⟨2999,0xd0a673c1d603b,5,0xa5c06200c2c1928327⟩,
⟨3000,0x1a14cba84d015c0ac05402600e803c01a80c805c005,10,0xba81d51844013061e8c5114b8297c02385c4⟩,
⟨3001,0x34299750e004d02000f106082f81780b805702b00e804001e00d4064005,15,0x5d40ea804a184430f4628898d06102ee03a807d9087810f402385c4⟩,
⟨3002,0xcdc651c2300c1050824806e035010007c024005,11,0x22c01e81a103b220dc611070c0ea0011c0a68c0d⟩,
⟨3003,0x6f5f4819470e004001e20c105e02e016c0ac04f02480c204001a80bc024005,24,0x10c0458021803e187a20dc3ec871b06da10e45dd0201047030345d50c5106e22634184096512ee31cc2e2014d⟩,
⟨3083,0xdebe9005582aa14809943fe10007f83c41820b805702b013c09204501f40e806d0308100064012,34,0x16d8c1505cc13480ba8baa066a013052f0a5c177620c041c0bb90b88053452c8047001000ec5288b4a180a30105f98bf2138e31cc21f877910481e1c105838b⟩,
⟨3086,0x5582aa14809c04cc26512704d00fa07303680dc05a005,12,0x5b6305417304d202ea0cd4026053006fc082c023838b⟩,
⟨3087,0x37afa40ca38ab055426508003c41c00c105c02d815c0ac04f024810e07d03981b40c205e027810007c037,42,0xb20266106e158c34601cf03941cac61101a103802b780848bba180c04981008b4c047030345dd8c5114b8263460709771316271c5280c73087e0e2c3bc88240f0e08644850830007617100a68172⟩,
⟨3088,0x1bd7d200ab055426508003c41c00c105c02d815c0ac04f024811408703e81cc0da06102f013c08003e,11,0xc2052f03711754303c2e2014d14b2002001d8172⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a4 : List (Nat × Nat) := [(0,0xe0f70002dc16a0a9052825c10e03901a8064012005),(6,0xe0e70082dc16a0a9052825c10e03901a8064012005),(7,0xe0e6fa02fc1760b7017807c03600f),(37,0x3595a4106002e808003a),(40,0x1c00df505882a412208d),(41,0xe0f6fa82fc1760b7017807c03600f),(58,0xcbc0240114086008002800c004),(90,0x45806c01e00c005c024006),(91,0x4580ac01e00c005c024006),(92,0x4580ac03600c005c024006),(93,0x4580ac03600f005c024006),(104,0xdeb821808c02600b0038010007),(185,0xe0f70003dc1ce0b705a82a414a0790348194072035),(186,0xe0e70083dc1ce0b705a82a414a0790348194072035),(219,0xb875ad4148024),(226,0x6f5c0b803c010006802800c),(228,0xdeb82b00d803c01800b404800c),(267,0xdeb82b80dc03e01800bc04c00e),(291,0x3951c1c0fd05f82ec16e07f03e81ec0de02f),(292,0x3955c1e0fd05f82ec16e07f03e81ec0de02f),(303,0x1c02df405882a412208d),(304,0x1c02df405882a4142091),(317,0x4c008003101700b0050010),(318,0x4c00e003101700b0050010),(319,0x4c00e004001880b0050010),(320,0x4c00e004001880b8050010),(321,0x4c00e004001880b8058010),(360,0x4580ac03600f006002e012),(379,0xdeb83500e805c02c0154088014),(381,0x5d4014c0a004a0098040014),(411,0xdeb83580ec05e02c015c08c016),(490,0xdeb82e80f403e01e00ec06401a),(491,0xdeb83680f405e02e016c09401a),(500,0x1c00df505882a4142091),(501,0x3955c000fd07883b41620a9),(511,0x5c381480a004a0090040014),(643,0xba85ad414c026),(646,0xdeb83900e806c0340194088024),(651,0xbb55ad41640a405000c8048020),(685,0xdeb83980ec06e034019c08c026),(691,0xd6567ac15802c),(717,0x4c00e004001880b8058028),(775,0x2ed570f0590298064026),(787,0x2f3576b05e02e0078038),(788,0x2fb577f06302f008c03c),(809,0x2f8977f06202f008803c),(810,0xbf95f1418c046),(817,0x35959e905702b005c02c),(832,0xd65685c168034),(881,0xd09673c15802c),(906,0x3595a1505b02d006c034),(915,0x2fe97c50650318094046),(949,0xd65690c17403a),(993,0xbcc5d441780b805900f0070032),(1009,0xc1a5fc41a0050),(1019,0xbcc5dac17803c),(1034,0xc1b5fcc1a0050),(1115,0x3955c0010107e83c41620a9),(1157,0x6d4c1e0070),(1292,0x306d7f106c03400b0050),(1365,0x6dfc1e4072),(1457,0x3951c020fd07883b41620a9),(1458,0x3951c0210107e83c41620a9),(1540,0x1b7eda78c6c1e0070),(1545,0x3755b7b07c03c80f0072),(1576,0xd6567ac15c02e),(1674,0x6dff64a31a),(1694,0xca40228014004),(1761,0x34d99cf06002e808003a),(1762,0xd41673c17403a),(1813,0xd65685c16c036),(1814,0xdbe6d3c1e0070),(1969,0x19480450218014006),(2011,0xdbf6d441e0070),(2012,0xda88c6c1e0070),(2029,0x1b7d07c03c80f0072),(2089,0xdd587f02000fa07a83b01b807c),(2266,0xdd46dec1e4072),(2321,0x1b7ad848c6c1e0070),(2343,0x1b7cda68c6c1e0070),(2344,0x6dfc6340fb),(2355,0x6dfc63407b),(2356,0x26412c07f02000fd07d03b01b807c),(2376,0x109021808c02600b0038010007),(2377,0x10b021808c02600b0038010007),(2378,0x8100b803c010006802800c),(2379,0x8180b803c010006802800c),(2380,0x8300b803c010006802800c),(2430,0x8400b803c010006802800c),(2431,0x8480b803c010006802800c),(2432,0x8580b803c010006802800c),(2433,0x10202b00d803c01800b404800c),(2434,0x10302b00d803c01800b404800c),(2435,0x10602b00d803c01800b404800c),(2436,0x10702b00d803c01800b404800c),(2445,0xd0a679c15802c),(2471,0x10a02b00d803c01800b404800c),(2472,0x10b02b00d803c01800b404800c),(2473,0x10102b80dc03e01800bc04c00e),(2474,0x10402b80dc03e01800bc04c00e),(2475,0x10602b80dc03e01800bc04c00e),(2476,0x10702b80dc03e01800bc04c00e),(2477,0x10a02b80dc03e01800bc04c00e),(2478,0x10b02b80dc03e01800bc04c00e),(2479,0x10102e80f403e01e00ec06401a),(2480,0x10302e80f403e01e00ec06401a),(2481,0x10602e80f403e01e00ec06401a),(2482,0x10802e80f403e01e00ec06401a),(2483,0x10a02e80f403e01e00ec06401a),(2484,0x10b02e80f403e01e00ec06401a),(2517,0x10203500e805c02c0154088014),(2518,0x10303500e805c02c0154088014),(2519,0x10503500e805c02c0154088014),(2520,0x10803500e805c02c0154088014),(2521,0x10903500e805c02c0154088014),(2522,0x10c03500e805c02c0154088014),(2523,0x10103580ec05e02c015c08c016),(2595,0x10403580ec05e02c015c08c016),(2596,0x10503580ec05e02c015c08c016),(2597,0x10803580ec05e02c015c08c016),(2598,0x10903580ec05e02c015c08c016),(2599,0x10c03580ec05e02c015c08c016),(2600,0x10103680f405e02e016c09401a),(2601,0x10303680f405e02e016c09401a),(2602,0x10603680f405e02e016c09401a),(2603,0x10803680f405e02e016c09401a),(2604,0x10903680f405e02e016c09401a),(2605,0x10c03680f405e02e016c09401a),(2606,0x10203900e806c0340194088024),(2607,0x10303900e806c0340194088024),(2608,0x10503900e806c0340194088024),(2615,0x10703900e806c0340194088024),(2616,0x10a03900e806c0340194088024),(2617,0x10c03900e806c0340194088024),(2618,0x10103980ec06e034019c08c026),(2619,0x10403980ec06e034019c08c026),(2620,0x10503980ec06e034019c08c026),(2621,0x10703980ec06e034019c08c026),(2647,0x10a03980ec06e034019c08c026),(2648,0x10c03980ec06e034019c08c026),(2649,0x651811400a),(2650,0x32ec08a043002800c004),(2651,0xd0b67a415802c),(2652,0x34299cf05702b005c02c),(2653,0x342d9e705702b005c02c),(2654,0xd09673c15c02e),(2655,0xd0a679c15c02e),(2656,0xd0b67a415c02e),(2657,0xdebeeaf6ffaf7d208c682000ff07b03c810207e),(2658,0xd1f673c168034),(2659,0xd20684c168034),(2660,0xd216854168034),(2971,0x34819cf05b02d006c034),(2972,0x3485a1305b02d006c034),(2973,0xd1f673c16c036),(2986,0xd20684c16c036),(2987,0xd21685416c036),(2988,0xdd585f01ba0db03d01d00d803c),(2989,0xd3668fc17403a),(2990,0xd37690417403a),(2991,0x34dda3f06002e808003a),(2992,0xc275fd41a0050),(2993,0xdd56df41e4072),(2994,0x1b90d848c6c1e4072),(2995,0x1560aa84e0264),(2996,0xaa807a03b),(2997,0x9c04c810007f83e81ec0ee06d83280fc05a),(2998,0x1bd7d2168542000ff07d03d81dc0ba05c02c810e07e03d00ec06401f),(2999,0xd0a673c1d603b),(3000,0x1a14cba84d015c0ac05402600e803c01a80c805c005),(3001,0x34299750e004d02000f106082f81780b805702b00e804001e00d4064005),(3002,0xcdc651c2300c1050824806e035010007c024005),(3003,0x6f5f4819470e004001e20c105e02e016c0ac04f02480c204001a80bc024005),(3083,0xdebe9005582aa14809943fe10007f83c41820b805702b013c09204501f40e806d0308100064012),(3086,0x5582aa14809c04cc26512704d00fa07303680dc05a005),(3087,0x37afa40ca38ab055426508003c41c00c105c02d815c0ac04f024810e07d03981b40c205e027810007c037),(3088,0x1bd7d200ab055426508003c41c00c105c02d815c0ac04f024811408703e81cc0da06102f013c08003e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := Q7RupNew.carry 6 s3 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : Q7RupNew.checkCarry 6 s3 p4 a4 = true := by decide +kernel
def p5 : List Q7RupNew.Step := [
⟨3097,0x6f5f48010007883041780b805b02b815809e049022810c06102000d4024005,13,0xc51181a297c41b0bbb0f621a7c004000118e62d386040a54⟩,
⟨3116,0xd0a02b815809204500b8024004,10,0x41b069e181a03706288a5c14be17100a68689⟩,
⟨3116,0x685015c0ac0490228024004,8,0x181a20d8628869e131a03741840c2c⟩,
⟨3117,0x6f5f591a9bd200ab04ca10007f83e81ec0f1077036c1820b805b02b815809e04501f80fa073036818408002f,33,0xc921820231c47d058e0cb62fc8602023c16942ea85dd893b07161de441203710b8808e00a68a590f6220d86068c51131a0c200008008185831cc0b90535⟩,
⟨3119,0x342997509a04001fe0fa07b03c41dc0c105f02f01700ae05601f80e804001e00d4064005,5,0xc0416942fc85dc865a⟩,
⟨3117,0x6f5f6ffb53d4de9002000ff07e03d81b80db060827810207e03e81cc0c2040,69,0xc0817ec2dec32d81f311f403884850201181c08e05d5004418a2297852e0a5f185a20c041c0c2f104e10102428cc2043216642cd89c7153c24ec499853006fc31d42a3853a0a541a2829f85380a4a17100a68a590010011c6160c7302e414d41910327064a1de44120787127a082c1c58bb5087e1fe03fd05df0b7a14b8494068b⟩,
⟨3132,0x1bd7d646a6c5582aa14809c04cc2651270330092005,11,0xf0025004205b6013c0228c15192a22dc023838b⟩,
⟨3138,0x1c407203501900c5,2,0x230047e⟩,
⟨3140,0xd646a6c3980eb06e031011804c,4,0x99a32543fc87f8⟩,
⟨3117,0x37afbabdbfed4f5efa9bd2004001fe0fc07b037018209e04081f80e6040,70,0xa78837047030346288726131a121419a85e801c4101002282141888310844f821c03e616502c98b4217482da05a80c0518082fcc5f9065b0ee823e86520c2d04161dc454f09330a6016fc63a85470a7414a829f85380a4a053452c8008008e30b063981720a6a0c88193832507162ed421f8b970d141fe03fd05df0b7a14b8494068b⟩,
⟨3144,0x1b7fd7b8c6843814c08003fc1fa0ec06e036c1820b5040813408800c,21,0x5930a3c1dd047d00e9194813b02cd8c47198415e82f70655105e190442a0bec174824a03450779⟩,
⟨3146,0x14c07e82040fa05c028013408800c,5,0x4ec01d2311c2f70655⟩,
⟨3156,0x3f01c00da06902000fd07c83d81d60c105a82c811a040,14,0x14402ab0f5c10e43940626104e20bc31503250b7e1de410e821b⟩,
⟨3157,0xdbfed4c3f01f00f407303801b40d204001fa0f607583701a00cd06403101820b505902040c2040,15,0x17443ed05de0c02180c24285981984315036e05bf0b821fe43fd07f8⟩,
⟨3158,0xda9e6eb28e160070034419a09e04902040f206102f01700a0012,9,0x83718220544100872304cc12142ad8598⟩,
⟨3144,0x1bd7dbfed4f5efa9bd36e6e82000ff07e83d81e40dc064030413c08103f0134080005,88,0x15a81d40395854f0ac61894413882f198431582700c5518842dac5a90b2915f22f845e78bbd171a2d2c6040c07180c30145f80bef17dc2fb461e06410c8c31282528213194824281b8083011f41dbc2c708380cb619685f90b2118083120027870e141e294049d817206fc0ca02df87f90a6a31c463a85470a7414a829f85380a4a296400403220ef220905da843f172e1a283fc07fa0bbe16f4297055512501a2c3c38045⟩,
⟨3157,0x1b7f0fc04001fa0f6064830416a078,6,0x45406260c4a209c4178cc2⟩,
⟨3159,0x1b7fda9ebdf5379baca385802000ff07e83d81b80cd064830416a09e04081f80e604d,50,0x41b8c110e360544100860104cc121462b055b0b30315426982131924329046388fa0b1c196c5f08bcf17e430146020bed17d8190432a8c4709d824a00b907f90ff4177c2de853518ea151c29d052a0a7e14e05cb852e0d141a2c2928779⟩,
⟨3160,0xda989f04e026512704001fe0fd07d03d81d60dc06d83401920c104081f80f2061,26,0x60a87d2121420c03f308fa1070180c32d865a179e2fc86028c0417da2fb024286410c8c16602cd893b0ff21fe83bc8824⟩,
⟨3164,0x1b24d7b84001fe0fa07b03b81b80db06803040fc060,8,0x18082e905f905930cb61dd047d0ca4⟩,
⟨3167,0x6dfc2000fd07d03d81d80dc064830416a078,8,0x17dc301842a0be2105e31546610779⟩,
⟨3160,0x1b53d926bdc4f827013289382000ff07e83e81ec0eb06e036c1a00c906082040fc079,3,0x316062e07fa⟩,
⟨3169,0x6d4c4f827013289382000ff07e83e81ec0eb06e03441920c104081f80f2061,26,0x60a87d210601f6441c06020cb42f3c5f9090a180a301045108a117da2fb024286410c8c16602cd893b0ff21fe83bc8824⟩,
⟨3144,0xdebedff6a7af7d4de9b737410007f83f41ec0f206e030413c08103f0134080005,34,0x6020ba417e4165032d889f0ee823e86520c6118b0317c45b8c57189029403fc8a5900100c884120bb5087e2e5c34507f80ff4177c2de852e0aaa24a03458787⟩,
⟨3159,0xda984001fe0fd07d03d81d60e106e036c1a20cd05e02040fc079,11,0x2fb03208c040c0a2fc8242865b117623e83fc87fa⟩,
⟨3158,0x37afb53d926bdf37427c13804001fe0fd07d03d81b80d1066830413c08103f01e40e6005,46,0xba82e800940b6c1078c1518ac20c02c708380cb619685f90c0417d81904323059b1948242862b89c714a024ec0b9053006fc1fe429a8a5900100c88023838b0ef220905da8b970ff01fe82ef85bd0d1614b83c3851e⟩,
⟨3159,0x6dff591a9b08003fc1fa0fa07b03c81d60dc06a030416a09203f01e0098040,33,0xc5406e0311041c0c420cb42dac5a90b2915f22f845a58bf21642301c6030c0518082fbc5f70bed17d821504178c5f19840df82aa83280b7e1fe43fd0779⟩,
⟨3117,0x1bd7dd5edff6a7af7d4de9b42000ff07b03c81b80c104f02040fc040,52,0x9a031085b58b52180e30185f78bee0c82166c62c0c5c18ac315c64a84d2189030b43c385bf0ff231d42a3853a0a5414fc29c052518dc31806160c7314c205c829a8322064e0c943bc8824176a10fc5cb868a0ff01fe82ef85bd0a5c1554494068b⟩,
⟨3144,0x4001fe0fa07b03b81b80db065027c0fc05a,6,0x5f98c050cb62d083cc8768⟩,
⟨3158,0x684b39e0eb,5,0x30814bc0dc41928327⟩,
⟨3159,0x3fe0f907b03ac1800b805b82d41520a604c825811003601a80c0050018,19,0xd583f602d405ac0e8038503b003942cbc58d8b0315b830186020bf417e40c94193872b⟩,
⟨3160,0x6eaf6ffb53d7be90026810007f83d81b80c004081f80e602d,81,0xc0517c22fb43130641105e1de83f60771090a11082200ca411f4196c62b86990d1e1a846110baa198430f41ad01da07180e4017383f502ea013002388240716081c5da8baf10ca24a0298037e06501fe43fd07f818f431c463a85470a7414a829f85380a4a2edc6350c560b88053452c87b1106c30346288a5f061000040040c2c18e605c829a8b970a5c1a281910327064a177c2de868b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a5 : List (Nat × Nat) := [(3097,0x6f5f48010007883041780b805b02b815809e049022810c06102000d4024005),(3116,0x685015c0ac0490228024004),(3117,0x1bd7dd5edff6a7af7d4de9b42000ff07b03c81b80c104f02040fc040),(3119,0x342997509a04001fe0fa07b03c41dc0c105f02f01700ae05601f80e804001e00d4064005),(3132,0x1bd7d646a6c5582aa14809c04cc2651270330092005),(3138,0x1c407203501900c5),(3140,0xd646a6c3980eb06e031011804c),(3144,0x4001fe0fa07b03b81b80db065027c0fc05a),(3146,0x14c07e82040fa05c028013408800c),(3156,0x3f01c00da06902000fd07c83d81d60c105a82c811a040),(3157,0x1b7f0fc04001fa0f6064830416a078),(3158,0x684b39e0eb),(3159,0x3fe0f907b03ac1800b805b82d41520a604c825811003601a80c0050018),(3160,0x6eaf6ffb53d7be90026810007f83d81b80c004081f80e602d),(3164,0x1b24d7b84001fe0fa07b03b81b80db06803040fc060),(3167,0x6dfc2000fd07d03d81d80dc064830416a078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := Q7RupNew.carry 6 s4 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : Q7RupNew.checkCarry 6 s4 p5 a5 = true := by decide +kernel
def p6 : List Q7RupNew.Step := [
⟨3169,0x3757b7fda9ebdf539a6dcf3673c3fc12808003fc1ec0eb06e036c18208103f010405a005,33,0x940092010861e870e0fd822882ef06010c042f3c6028bed0c8233083b88485088211082200ca411f4114022a865b0cb424a0345068b0ff21fe81f40362⟩,
⟨3170,0x6a734da12807c83c41d203801800a4048005,6,0x21070e01281fb045685de⟩,
⟨3171,0x1bd7d4e69b72ed9470f804001f20f107703b018209201c00c00520240100048018005,11,0x22401f08370a3c1c6c301860218c418204b289a0⟩,
⟨2089,0x6eac3f810007d03b01b807c,3,0x20a43220771⟩,
⟨3160,0x6f5f757b7fda9ebdf537a6d08003fc1ec0f206e02040fc02d,62,0x44803f106e1c3828f07261142121462e0ca4088a11084148bec18082fc86308362040030b462c0238181a314452f8044061025944d009c70ff231c463a85470a7414a829f85380a4a17100a68a59001030b06398a61064e0c94191053502e431205cb868a0ff01fe82ef85bd0a5c1554494068b⟩,
⟨3169,0xdd5edff5efa9bd36e6e063421c08804001fe0f6078837010207e039810405e005,55,0x2180ac8116008a010441b8c9518441c3839308bb0ecc229c2c9859404482d086028bf30cb623e86610ca4088e11084148bec17481fe46388c750a8e14e8295053f0a70149460682000470053452c8008064414d40b90c48172e1a283fc07fa0bbe16f42970928⟩,
⟨3172,0x65db28e11004902400600200090038018008,2,0x430837⟩,
⟨3173,0x6f5f591a9bd36e9033cd9750f806602000f907883ac1c00d104b024410e07003081780b802000a0030010005,28,0xe56072c531868c0e140128611003c187a078802787ec0e1c325430107200e461c702b182660a3c29403fc87fa18e231582e20c51⟩,
⟨3175,0xcf3673c3e014008003fc1f40f907b03c41dc0ec06d83401940bf03f01c00b404101f00f0060020,10,0x1c582e7176a09804328c3d08a01fb03008603⟩,
⟨3173,0x6f5f591a9bd36e9033cc1f00cc04001f20f107583801a209604901c00c205e02e00c00400140090038018008,16,0x18ca31904b2814d14b21ec441b0c0d18a200040040c2c18e60c881938325⟩,
⟨3176,0x3539a6dcf3673c3e010007c83c41d60d104881c0012005,9,0xc3d00841fb038706020e401c703fc87fa⟩,
⟨3173,0x37afac8d4de9b74819e60f806602000ff07d03e41ec0f107583801b60bf04b01f80e006102f01700b404101f00f006002000a004801c00c,24,0x1c220dc6340c650a3c319c4b289ee0ff21fe83fc0c710b88053452c8008185831cc1938325064414d46068c51⟩,
⟨3169,0x6f5f757b7fda9ebdf537a6dd2067982000ff07b037010207e03981c008202f,68,0xfd830f430102de06da31945e78add180a07c80f880f3030607005f6810a021233084148126088211086490ca4118e23e82c7065b0cb42fc86020c61090a25944c587f918ea151c29d052a0a7e14e029285c4040008f411c0c51029a29640040c2c18e60c9c19283220a6a05c86240b970d141fe03fd05df0b7a14b8494068b⟩,
⟨3169,0x37afbabdbfed4f5efa9bd36e9033cc10007f83d81b808103f01cc08202f,19,0x2fc832d8c0411f42fb065208290880111463089280ff21fe82ef85bd172e14b8345068b⟩,
⟨3117,0x37afbabdbfed4f5efa9bd3684001fe0f6079037010207e,42,0x5d78c2d18c229704c68c58189024a019407fa0ff031e86388c750a8e14e8295053f0a7014945db8c6a18ac17100a68a59001030b06398a61064e0c941910535172e14b834501720bbe16f42aa868b⟩,
⟨3160,0x1bd7dd5edff6a7af7d2004001fe0f606e82040fc073,67,0x1e406058bb91758209c105882407162ed45a5048519842ebc21f8c040b32166c2210bf20ee224f4652090a0cb61e143c208e00452271c54f093b125024cc298037e06501fe83fc0c7a18e231d42a3853a0a5414fc29c0525176e31a862b05c4029a29640040c2c18e60c9c19283220a6a2e5c297068a02e4177c2de868b⟩,
⟨3117,0x1bd7dd5edff6a7af7d3684001fe0f6079037010207e,2,0x6488c2d⟩,
⟨2657,0x6f5f757b7fda9ebdc2000ff07b03c810207e,26,0x6168bad18b031a862b0bb70b88053452c8008185831cc5308535172e1a282970172064a0c9c19403220bbe16f42aa868b⟩,
⟨3117,0xd7b6b1c1b6073,7,0x32702a3853f0a7414e0292852a⟩,
⟨3160,0x1f80da06902000f907b03c41d60d506082d4164078,11,0xa2015587ec0e5018983bc882b0e5c209c19285bf⟩,
⟨3091,0x13809984c824e,2,0x6120c13⟩,
⟨3160,0x27012707e03681b20d204001f20f607903c41d60d506082d80f0032,7,0x304c4120c5806e020c01940533⟩,
⟨3169,0x15509c04c824e,2,0x6180c13⟩,
⟨3173,0xdd5edff42824e0ff84d02000ff07d03d81e40f107583701aa0c104081f80c2040,37,0xc2f041620c841c0c581984166c4148b2217d82f805938af7180a30105f98bf20a600df83fc87fa029a29640040c2c064e0c94191053302e415541c587791048318421f893b⟩,
⟨3086,0x6f5f757b7fd20685063429010e04001e20dc06a830416c09e04081cc0c2040,43,0x3038202093d14b821505dd882b104e330810582190b3620a45f60b4a138e2a7849985300ff20e2c3bc882418c21e1c21f893b125020c05d50c560b88053452c800818580c9c19283220a6605c82ef85bd⟩,
⟨3175,0x9c049c1c10d904001f20f607903c41d60d506082d80f0032,8,0x18b02f885940af8180c30145a60b4b⟩,
⟨3175,0xdebedff481a140d904001ec0f207883ac1aa0c105b02d413c08103e8184080035,39,0x1f6421c8c3d17740b981008175047001306288a5c14be2eec63388271984082c2cd8977138e14c01bf043f0f0e011c3bc8baa18ac17100a68a59001030b01938325064414cc0b90555⟩,
⟨3160,0xdbf89c049c1f80da06c834810007b03c81e20eb06a830416c078,4,0x18b033081bf0555⟩,
⟨3086,0x37afbabdbfeb234dba1418d04001ec0f207883801be0dc06d035416c09e04081c00c2040,66,0x3870c3c113c22e430185de07ac156c1c6862a18b02ca457c8be1179e30186028bee17da20a43230c670af82e785908c04181c242854805300a621fe43fd0c910a6e2ebc635038b104831843c3843f127624a02c70830175431585d70bb70b88053452c800818580c9c19283220a6605c863d0c710650177c2de8555⟩,
⟨3160,0x375617808003e81e20ee07603701a008103c81d80e8070030816006e035,10,0x5e88c070c062fbc2ef082907ac166c1c6862a⟩,
⟨3086,0x1bd7dd5edff591a6dd0a0c682000ff07b03c81e20dc06d035413c08103f01c00c2040,56,0x1052319c5f68b21180a30105f08be00c4a20ac4138cc218b0169c2d2055c181c2ea841c065b0cb431944e38a900a6014c43fc87fa175c2ebc5db832818d431582e2014d14b200206160327064a0c8829981720bbe16f42aa8c7a18e20e2c4120c610f0e10fc49d8928⟩,
⟨3160,0x1b7f08003d81e20e407083701aa0c105a81e00c0054,19,0x117c45088bb0b2211f85d30b1a16a230186028be217c21894473882b104e33083970774⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a6 : List (Nat × Nat) := [(2089,0x6eac3f810007d03b01b807c),(2657,0x6f5f757b7fda9ebdc2000ff07b03c810207e),(3086,0x1bd7dd5edff591a6dd0a0c682000ff07b03c81e20dc06d035413c08103f01c00c2040),(3091,0x13809984c824e),(3117,0xd7b6b1c1b6073),(3160,0x1b7f08003d81e20e407083701aa0c105a81e00c0054),(3169,0x15509c04c824e),(3170,0x6a734da12807c83c41d203801800a4048005),(3171,0x1bd7d4e69b72ed9470f804001f20f107703b018209201c00c00520240100048018005),(3172,0x65db28e11004902400600200090038018008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := Q7RupNew.carry 6 s5 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : Q7RupNew.checkCarry 6 s5 p6 a6 = true := by decide +kernel
def p7 : List Q7RupNew.Step := [
⟨3173,0x10f03ac1b80da06602f014009e04a024812000c,7,0x2b000f98ad115600c941940322⟩,
⟨3175,0x37afac8d368a404e010007f83e81ec0f107583841b80da068830413c09404902040fc005,29,0xc4a042824f43230c3c106020e032d0bf3180a319402780450e1c325439308a11176147850787fa192231c43bc882418c21e1c49d8774⟩,
⟨3176,0x11004001f00f107583841b80d506803040e0060,15,0x17443ec85de114618043018591179e2ef45d285bf0b821fe43fd0774⟩,
⟨3177,0x6903429a13cba899426810007f83e81ec0f1077030415c0ac03f01e40e804001e00e4064005,8,0x10702ea8617838d07ea0e2c3bc8824⟩,
⟨3179,0x337197508c03841b20d501c007c028008,5,0x8e03a230883b10563⟩,
⟨3086,0x1bd7dd5edff6a7a6dd0a0c1c2000ff07b03c81b809e04081f80e0040,78,0x5e90c080c022ea03ec8591187a0128635823818a22634002004c02ea31a4105882917da30146340c670c5431603ba05660b2e30382428977138e1a28297053006fc16fc3fc87fa185a32585d70baf176e0ca06350c560b88053452c800818f431c464d0047071630b00b9053306440c9c19285df0b7a1cb84120c610f0e10fc49d89280d1614fc64e0c6d192229842928555⟩,
⟨3175,0xd0a673c3680f406082d41640ac04a00d404a005,8,0x187a1f784c68728009801281558779⟩,
⟨3180,0x37afbabd20685342797508003fc1f40f607903b81d80dc06a83041740b5056028010207e03c81d80e807102a00d4064005,48,0x396308862880b301a8263401e020601ec05d4633847e1676158c0e003d603340e341b80baa107010c832d0b2915ba2fc85908c08180c30146020bf017dc2fb45f6082c10521dc42ed06050c54271c4e70a900a661710023872e⟩,
⟨3180,0x37afbabdbfeb23537a1418d04001fe0f607903841b80da06a830416a09e04081f80e2035,59,0x16442cc86e915a2325455f821403e4101010585e810a820a45d30b1a17da30186028c0417c42f845f0062511ce20ac4138cc218d81dd054f092812661494298053106fc1fe43fd0c56175c2edc2e2014d14b200206160327064a0c88299817218f431c419405df0b7a15543970779⟩,
⟨3086,0xdebeeaf6ffb53d36e85060e10007f83d81e40dc04f02040fc040,101,0x20504cc10e410987ae099a31503940c3c0ba00dc041805de1102158c2c708380c4c189432d865a16d62ca457c8be1177a2d2c5f90b21180e30186028c040e1c2fbc5f70bed17d8317c415882710521dc43230cc20a2c16642cc0566121431b03040c0e0ef21cb8412038b18c21e1c528093b12501a28297037e0b7e17043fc87fa0ff030b464b043f175e2edc1940c6a18ac17100a68a59001030b01938325064414cc29f8c9c18da324429281720bbe16f42aa868b18f431c464d0a61⟩,
⟨3180,0x1a14ce789943801b409a04001aa0c105f02b014007d03a0100064005,12,0x18ce05d41d203a807ea10f03bc872e0416011c412038b⟩,
⟨3086,0x6f5f757b7fda9e9b742830708003fc1ec0f206e02040fc040,59,0x11c0bd0a6307ea20b021e08540efa105449e8bb318d820a45f60b4a164e30105f9065a0f201dc86070baf087e271c49d89280a600df83fc87fa175c2edc63d0c7119340ca06350c560b88053452c800818580c9c19283220a6614fc64e0c6d1922298429281720bbe16f42aa868b⟩,
⟨3183,0x99026807301e00e006a005,5,0x17a0754011c298037e⟩,
⟨3186,0x6eaf6fe0f506a82d4102041,5,0x4470ee23308416082b⟩,
⟨3160,0x36ffb53d7a84001ec0dc06d03541820b504081f40e6041,13,0x48518b01598222844708841a28292852e0b7e177c2de868b⟩,
⟨3188,0x3757b7fda9ebd7481a1308003fc1ec0f206e03681aa0c104081f8082034,28,0x7100dc022988380cb42ca45f90b21180c30105f70bec1052316063907790e5c298c494037e06501fe43fd05df0b7a15543458533⟩,
⟨3160,0x3757b7fda9ebd7481a1409a04001fe0f607903701b40d506082040fc041,42,0x1b8083818ce19685948bf2164230186020bee17d820a462c0c720e5c05e80ba804718e80fa020689280a600df819407f90ff431582e2014d14b200206160327064a0c8829981720bbe16f42aa868b⟩,
⟨3188,0xdebe85328e1a806002dc16a0ae056027812408703a010407c03801a80c8024005,25,0x68d106e0b500ac836d04c0080035087dd0470303461e8c5114b82634026004a055605d44e389ee0b8805341050047⟩,
⟨3190,0x6f5f6ffb53d7ae8503fa10007f83d81e80da06a830016a08103f01cc082035,50,0x3f604850cea110061105660ec6239c3130625198407681c802e707ea31d020e07910864196c32d0be11608290c5f90b44180a30105f68bec12501a28297053006fc0ca03fd0c60029a29640040c2c064e0c9419105df0b7a1a2c2998172⟩,
⟨3191,0x3880f107203841a20c5,4,0x8be228445d847e⟩,
⟨3192,0x2000f907b03d01e20ee07603901c20dc06a830015c0ac04a02040f00700300150082039,20,0x6a41fb038686010c06164463b8bd0174c2c7458d0b51180c30145f10be10c4a0d681fa88e7⟩,
⟨3190,0x6f5f757b7fda9ebd742810007f83d81b80da06a830016a08103f01cc082035,53,0x60318ee2f4058d0b51180c30145f10be10c4e1fb061e898d009801280ba8c7811ce12146610566088a111c221082918ec31c839709c712501a28292852e0a600df82df87f90ff417100a68a59001008280238c2c02e414cc1910327064a177c2de868b⟩,
⟨3190,0x37afbabdbfed4f5eba1408003fc1ec0dc06d035418008103f01cc082035,47,0x1cb063c0c22090a159862888ea088a11084c68cc2127a191802601da07202ecc0bc017a104831d8023820a138e24ec494068a0a4a14b8298037e0b7e1fe43fd014d14b200206160327064a0c882ef85bd0d1614cc0b90865⟩,
⟨3086,0x37afbabdbfed4f4dba1418384001fe0f6079037010207e,57,0xbf3180a196c5f6879a10a815983bd04420f0e24f43230c7218c22ecc531838b18ec219462c0c0e175c31585db85c4029a29640040c2c138e24ec494068a0a5c05c8192832706500c883fc87fa0bbe16f43458c2d192c31e86388c9a0a6614fc64e0c6d192229842928555⟩,
⟨3160,0xdeb82e80f404101e00ec06401f,3,0x7a812101ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a7 : List (Nat × Nat) := [(3086,0x37afbabdbfed4f4dba1418384001fe0f6079037010207e),(3160,0xdeb82e80f404101e00ec06401f),(3173,0x10f03ac1b80da06602f014009e04a024812000c),(3175,0xd0a673c3680f406082d41640ac04a00d404a005),(3176,0x11004001f00f107583841b80d506803040e0060),(3177,0x6903429a13cba899426810007f83e81ec0f1077030415c0ac03f01e40e804001e00e4064005),(3179,0x337197508c03841b20d501c007c028008),(3180,0x1a14ce789943801b409a04001aa0c105f02b014007d03a0100064005),(3183,0x99026807301e00e006a005),(3186,0x6eaf6fe0f506a82d4102041),(3188,0xdebe85328e1a806002dc16a0ae056027812408703a010407c03801a80c8024005),(3191,0x3880f107203841a20c5)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := Q7RupNew.carry 6 s6 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : Q7RupNew.checkCarry 6 s6 p7 a7 = true := by decide +kernel
def p8 : List Q7RupNew.Step := [
⟨3190,0x1bd7dd5edff37031a08003fc1ec0e106e035410207e039818008203b,30,0x661044711ce20a42ca0bec174830105f9065b0ee61e6811c0c5812660df819407f90ff42ed049d8928029a296406f03220bbe16f42998172⟩,
⟨3192,0x19e6cba84d02000ff07d03d81dc0c105001f80e804001e00c803c005,22,0x250c3d02ea1f781fa843c169430105f90779008e1968412038b0f20318411c0239127631442e2043f⟩,
⟨3195,0x1a9cd36e6e32ea1e008c04001fe0e106e035414009f03000fc03e005,13,0x8c008201183870c22113e1d882b185940b2606b811d079a⟩,
⟨3190,0x1bd7dd5edff539a6dd0a8c682000ff07b03841b80d504081f80e6060,54,0x21e08250ef22090630878718f62e905a50c0417e42eac32d023f086407a80f68c780ee8322021f8c7612ee271c499853006fc1fe85da093b1250053452c869e106c30346288a5d06200c9c6410c8b06160c940b90533064403785d70c7318f40ca02ef85bd⟩,
⟨3195,0x6f5f591a9bd20e79b28e29108003fc1f40f607703b01c20dc06502e812407e03d01d00b80400190080024005,31,0x2db060404cf0e442fd864a88370cb401140218104086403880f501ed008e31e01c587741862322021f89c717682eb863d0c71127605346068c51⟩,
⟨3190,0xdebeeaf6ffac8d36e85463410007f83d81c20dc06a82040fc073,48,0x17e6301432d8bed0f3420a411c044218b031ec13f85ac0ae031d8499853006fc1fe43fd07f819222ed049d8928029a296434f0836181a314452e8310064e3208645830b064a05c8299832201bc2eb86398c7a18e20ca02ef85bd⟩,
⟨3195,0x6f5f7579b8cba84001fe0fa07b03b81d80dc05d02040fc07a0308104076032,12,0xf22196c32d0bf218082fb04148238088431605da093b⟩,
⟨3192,0xcf365d426810007f83e81ec0ee06081f80e804001e00c803c005,4,0xee431e011c0c51⟩,
⟨3198,0x1bd7d6469b452027013309383f81f80e604001f40f907b03d01e20eb06e03541780b805882300f0005,16,0x18782ecc36e093d10282150387088111481898312893b0ff21fe06488c71⟩,
⟨3086,0x1bd7dd5edff6a7a6d18384001fe0f6079037010207e,88,0x105631f83c38772043a10f421e077906de2ed84190cc2090a166c2cc882916442fb05f00b68169430146020bf317e42eac1db065a047e10c80f501ed18f0322021f8c7b0acc242863b07b100021a7841b0c0d029a314452c8a5d17680378188030b175c31cc6070c82191614cc63d053f18e2325864e0c9a138e24ec49409330d14149429701720a600df8192832706500c883fc87fa0bbe16f43458c2d18da32445308555⟩,
⟨3190,0xd3765d426810007f83e81ec0f1077030417c0bc05d02e015c0ac04c01f80e804001e00d4064005,22,0xba81d50094308861e8c510fb2297421e831006162d285d70c0418e62fc8617865a1904322c02385c4⟩,
⟨3195,0xd0b65d426810007f83e81ec0ee06082b815807e03a010007803b01900b0036005,4,0x18f029740f68310⟩,
⟨3198,0xdebe79b28e10007f83e81ec0ee060828412407e03a010007803701a80c8024005,7,0x2ee863c0c5112ee271c0a68205⟩,
⟨3200,0x6f5f481a13ca384001fe0fa07b03b81820b605702b014209203f01d008003c01a80c8024005,6,0x1840a5f131a31f85d50c73⟩,
⟨3201,0x37afb7fda9e9b84ca10007f83d81820a104902040fc07d0398184080005,39,0x31ec0f5030b175c320041c043218ec209c66104850416166c2cc89c7125024cc298037e064a0c9c19407fa1904322c1c5882418ac17100a68a5900100c880b905df0b7a1a2c1138750⟩,
⟨3200,0x37afa6ed09e51c2000ff07d03d81dc0c105d02d815c0ac05082480fc07a03a010007c03c01a80c8024005,9,0xc7b03d40c2c5d70c80138e3208645814d⟩,
⟨3201,0x6f5f757b7fda9e9b82000ff07b03701820a104f024810207e0398184080005,44,0x177408e0628898d175431cc5d702060412320041c04320cb42fc86020bec105232044bb89330a600df8192832706501fe43fd038b18c21e1c21f893b125031582e2014d14b2002019101720bbe16f43458205⟩,
⟨3203,0x1a6ece783ac180040,7,0x2edc6398baf19100ca06350c56⟩,
⟨3204,0x1ac8d4de6e32ea1fd08f04001fe0fa07b03b81ae0c105a828013c07e01b80bc04001f,20,0x39e1d603958c22034204240930c92118a1d3446e858e0cb62b745f90c0518082fb45f6023c⟩,
⟨3003,0x37afbabdbfed4f591a9bd2004001fe0f606e035c16c09e04081f80e606102000f0058005,71,0x303c202093d105e324831288c511ba23b02c7065b17c42fc86030c0416982d285dd88271984121410c859b0b3220a4642023c1754262c54f09330ff20e2c62b0779104831843c3843f1276320452e0327040231e064185c4029a296463d0c710ff40df82980928138e1ec441b0c0d18a226341928c7302e414d000083220bbe16f43458008⟩,
⟨3087,0x4001fe0fa07b03b81820b705a82800fc040,8,0x18082d285f9043c0cb4209441c0779⟩,
⟨3003,0xdebeeaf6ffb53d646a6f48010007f83d81b80d704f02040fc0730308100078005,65,0x4850fb2166421c882916982fb46030c0515bc2b740e6868f0f621cac3b288361984308861e8c0d071a076417303f518a205d452f804c06102eec4e3853006fc0c9c3fc8001008e0e2c3bc8c731754303c6408c8318f431c44120c610f0e10fc49d87fa125031582e2014d14b20020191053402e4177c2de868b⟩,
⟨3003,0x6f5f757b7fda9eb23537a4008003fc1ec0dc06b827810207e0398184080005,40,0x190808e0628898d14b820a4103020b04042eec5d50c7313160c9419387f9071631586078c81190617100a68a5900100c8829a017218f431c44120c610f0e10fc49d87fa0bbe16f4494068b⟩,
⟨3003,0x37afbabdbfed4f591a9b08003fc1ec0dc06b827810207e0398184080005,43,0x8fc63c01ea1756297463d8bb717680c401858bae1776303c6408c830b88053452c8008138e24cc0b9053006fc0c94193832806441fe82ef85bd0a6832086458c7a18e220906308787087e24ec494068b⟩,
⟨3201,0xd3702e815c0ac0490228024004,13,0xc0d106c314434f0a5d01bc0c401858bae18e630b06410c8b⟩,
⟨3204,0xdebeeaf6ffb53d4d84001fe0f607903701ae08103f018408003b,65,0xbb606de20c86078cc20ee4166c5dd8bab047e31e05db87b1106c30346288a5d062000045910c0517e620a45f60c0417e4196821901ea18f60c2c64185c4029a29640040c810a680c880b90c82191631e86388c9f0a7e14dc2928a61064e0c9429809c706fc2ed049d893306501fe83fc85df0b7a1554494068b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a8 : List (Nat × Nat) := [(3003,0x37afbabdbfed4f591a9b08003fc1ec0dc06b827810207e0398184080005),(3086,0x1bd7dd5edff6a7a6d18384001fe0f6079037010207e),(3087,0x4001fe0fa07b03b81820b705a82800fc040),(3190,0xd3765d426810007f83e81ec0f1077030417c0bc05d02e015c0ac04c01f80e804001e00d4064005),(3192,0xcf365d426810007f83e81ec0ee06081f80e804001e00c803c005),(3195,0xd0b65d426810007f83e81ec0ee06082b815807e03a010007803b01900b0036005),(3198,0xdebe79b28e10007f83e81ec0ee060828412407e03a010007803701a80c8024005),(3200,0x37afa6ed09e51c2000ff07d03d81dc0c105d02d815c0ac05082480fc07a03a010007c03c01a80c8024005),(3201,0xd3702e815c0ac0490228024004),(3203,0x1a6ece783ac180040),(3204,0xdebeeaf6ffb53d4d84001fe0f607903701ae08103f018408003b)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := Q7RupNew.carry 6 s7 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : Q7RupNew.checkCarry 6 s7 p8 a8 = true := by decide +kernel
def p9 : List Q7RupNew.Step := [
⟨3204,0x6f5f757b7fda9ea6c2000ff07b03c81b80d704081f808003b,67,0x76c6378c2219842990412076411d6303c2ca077411d815986420ba418082fc85d5865a047e10c863c0c5103d4297463d8bb717680c4018589c7127624a0499868a0a5c14c01bf07fa185a326c6368c821916320c2e2014d14b200206408328064e0c94191053402e431e86388c9f0a7e14dc2928a610bbe16f42aa868b⟩,
⟨3177,0x37afbabdbfed4f591a6dd2004001fe0f606e03681ae08103f01cc0c0040,81,0x8b008206840e88baa18f031a46110c0f0416011c6288824071626345d98335127a03a4625004f0428011464a88bb090a18143870cc20ec8227c475851e105216502c98bec174830105f9065b0ee823b02b30977138e283c49d89280d1414b8298037e0ff21fe864d853f0a6e14946368c9118ac10fc64185c4029a29640040c8106500c9c19283220a6805c863d0c710bbe16f43458c73⟩,
⟨3210,0xe004001f20c105f02d4140040,3,0x10f04138779⟩,
⟨3003,0x1bd7dd5edff6a7a6d08003fc1ec0f206e02040fc040,63,0x10f01fa877d02f424f410580471766298c4120c8a1984166c4148bec169430105f9065a0f201dc85dd8c69175c3210641843f138e24ec494053006fc1fe43fd0c2d18da324462b05c4029a29640040c8118f431c464f853f0a6e14945308328064e0c9419105340a8e303829501720bbe16f42aa868b⟩,
⟨3177,0x1a6ece784d01d60b403980f0070005,9,0xbae176e298c5320c6f10480ca06458c56⟩,
⟨3204,0xdebe8582000ff07d03d81dc0d706082e815c0ac05002280fc07a02080f807803b0190048014006,22,0x5798c09046e2fdc34e065a0f621e5c3c808360470303462881f314ba07a862c03100616053452c8534⟩,
⟨3214,0x3757b7fd7a8c6843810007f83701b40d705002040e6041,16,0xb2823ac4760cc20acc111c221082917d82e90494068a0a5c1fe42ef85bd⟩,
⟨3223,0x1babdbfebd46341fe08003fc1ec0dc06d035c1820b504081f80e6041,23,0x2f88603062517dc20bc66108290ee21104221056611ba23b0229865b0cb424a0345052e0ff21fe82ef85bd⟩,
⟨3223,0x1babdbfebd74dc31a09a04001fe0f606e03681ae0c104081f80e6041,29,0x56608841dd04148c8e17d830105f90c9718d20fa020689280d1414b83fc85c4029a29640040c8106500c9c19283220bbe16f429a0172⟩,
⟨3214,0x1bd7dd5edff6a7ac8d3684001fe0f606e03681ae08103f01cc0c0041,84,0x12e177824c80040c482cf80ba88260d3a0e3041803b6187824f4625004f042801143870c95114222ec28f00470b2a20901c588eb18c212146610787041c11142238773105229446470bec17c02e906030c0518082fd05f98bf20cb623b02b305971402283c49d89280d1414a8297053006fc1fe43fd0c810a680c881940327064a177c2de817210ca325c63d0c71193614fc29b852518da324434589c7⟩,
⟨3003,0xdebeeaf6ffb53d3684001fe0f6079037010207e,53,0x8260c4a107046e87970864196c32d0be117e42d104178c05180820905f68bec1766330841487710c8c11042210c8e10ca325c5dd8c7a18e2326c64f853f0a6e151c60709c7127624a0292852a064e0ca03fc87fa0bbe16f43458c2d18da32445308555⟩,
⟨3086,0x1f80df04001fa0f907b03ac1b00bf05a82780f0041,8,0x83820982298625105e0c9c1940432⟩,
⟨3214,0x69bb39e2ac15504d01d60b404081cc082005,6,0x63483e8081a21945d98824⟩,
⟨3223,0xdd5edff4dc13408003fc1f40f6075835c17808103f01cc0c2041,32,0x181c23743cb865b0cb42fcc5f08b45180a2fb4321882f191c33083b886460882110849d87f90ff417100a68a59001032041940327064a0c8829a0172⟩,
⟨3234,0xdf03e41d60bf05c82d413c041,6,0x20e082608a60c9c1940432⟩,
⟨3237,0x1bd7d646a6c5582aa148088837c0f606f03601ae0cc064030017e0ba057027810e07403401580a004902080f0064005,20,0x8025c0ba84990718011c59f03b607161a7461e0bb3083821944e38a01009e32543c38432⟩,
⟨3204,0x6f5f591a9b1560a402000ff07d03e41ec0f107583781b00d7066032017e0b5050027810207e03d01e00ec07402b014009204101e00c8058012,48,0x187a0ad0156098d14b82ea86398bae190820e01f40ca50fd817783120ca20864273849d8c821916000462b05c4029a29640040c8118f431c41940327064a30185fa0be018082fc85288c0517e614d01910b4918122fdc32d87fa⟩,
⟨3234,0x1f80e004001f20f607883741b00d106082f816a078,6,0x40a06240f36209c1140229⟩,
⟨3204,0x37afac8d4d8ab052010007f83e81f20f607883ac1bc0dd06c035c1a20cc06402d413c08103f01e80f007603a015809204101e00c8058012,46,0x4b85de093200103120b3e02ea209834e838c008e20c01db038b18782ecc4328ca219081e1c4e38a01127608a06030bf416942f806020bf214a230145f9865b0ff414780278c8118f431c429a032206500c9c1928c95⟩,
⟨3204,0x6f5f757b7fda9ebdb4da10007f83d81ba0d704081f80e6041,98,0x15e026005580e3052e038b175431cc5d98bae10ca3160100078d0f2010c811986ee0cfa2cf834e0c840e1c22842c90af214a22e9019a88eb181030186028c04080812146610bf617e82fcc5f9020e088a111c647065b0ee224f464a88ec0f0c1e002b30597192e31582e2014d14b200206408c7a18e2326c64f853f0a6814dc4e389ce13dc2a7849d892812661a28292852a0a5c05c8298053106fc0c94193832806441fe82ef85bd0d1630b46368c91043408981140229⟩,
⟨3204,0x37afbabdbfed4f5eda6d08003fc1ec0dd04081f80e6041,18,0x22107710acc1e0c3c1053f192c32702a38c840d141a2c292852a0a5c30b46368c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a9 : List (Nat × Nat) := [(3003,0xdebeeaf6ffb53d3684001fe0f6079037010207e),(3086,0x1f80df04001fa0f907b03ac1b00bf05a82780f0041),(3177,0x1a6ece784d01d60b403980f0070005),(3204,0x37afbabdbfed4f5eda6d08003fc1ec0dd04081f80e6041),(3210,0xe004001f20c105f02d4140040),(3214,0x69bb39e2ac15504d01d60b404081cc082005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := Q7RupNew.carry 6 s8 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : Q7RupNew.checkCarry 6 s8 p9 a9 = true := by decide +kernel
def p10 : List Q7RupNew.Step := [
⟨3223,0x36ffb53d7b6b1c60e10007f83d81e40dd04081f80fa040,66,0x14402ab0fb21ca021c837016982ca057c0b21180c30146020be217c22f803128c0f104e320c2e2014d104833082428a591766166c2cc8008127a159864087830f042370393853318f414fc6388c961938326849d89280d141494297017206fc0c941938328064416fc3fd05df0b7a1a2c61685550450088c114843f⟩,
⟨3234,0x37afa16cba84001fe0fa07b03b81820ba05702b00fc07a03a010007c03c01d80c8058005,3,0x31ec0f509c7⟩,
⟨3088,0xdebeb235362ac11204001fe0fa07c83d81e20ee070035c1820bc05d02b81580a004501f80fa07a03981b40c2040,42,0x6080c19175c328819a84d2182a32483e90787118a16383ec87900864196c21c8c8a17e82d30298037e1904322c0a68a590010320463d0c710a6805c8485020b0716209c4180c0f10482ecc21f893b⟩,
⟨3097,0xdebe9bb4279751560a402000ff07d03d81dc0c105f82e816c0ae05602a00fc07d03d01d00da0680248100064005,29,0x930084012817302b4187a263452e0baa18e62eb8651033509a430543c38790086426806410c8b0b88082c1c58bb3087e24ec41807d2⟩,
⟨3097,0x6f5f539a6dd09e5d45582900fc06602000ff07d03e41ec0f107703601ae0c105e02e815c0ac050025010e07e03e81e80f00740368100064005,20,0x39e1a680f48c7618321c3845687ec0bbc18904e38c7a04160e2c4138c0f10482ecc21f893b⟩,
⟨3083,0x37afac8d36e84c2000ff07e03e81f20f607883b81c00d706082f01740ae056028012808a03f01f40f407803981840b8040,42,0x63d81ea06162eb86058790086431d832d876511ba30645290be215bc30186080404104e082c412038b176624f44e38a9e127614c01bf0c91087e3208645814d14b200206408c7a18e214d00b9090a⟩,
⟨3088,0x22208003e41ec0f407903c41c80dd05d02e016c0b505602480f0032,12,0x5100aac3f607280c4c0dc05f10b2916462be41118229⟩,
⟨3190,0x3591a9b0a604001fe0fd07d03e41ec0f207883b81c80dd06b830417e0ba05602040fc07d0308100064005,42,0x394028806e000385940af8164231286028c0409a62f845f00c920c4a231446e87d90cb610e45fa0b4c180c3040413882418c21e1c41c0790127608681140223045210fc29a059b0c98011464a8781⟩,
⟨3190,0xdebeb2353610007f83f41f40f907b03c81e20eb06e835c10207e03e81cc0c2040,31,0xfd4634843c19142d286020bf20cb431d820a89c7141e0df82df87fa045008a464185c4029a29640040c8106500c9c19283220a6805c863d0c71⟩,
⟨651,0xdebedff6a7ac8d3684001fe0f607903741ae08103f01f40c2040,82,0x15183e10516314c1fd83a306e031306090c1016442bd86850c06180a03b06860bf417e6011460788270416011c28605ad0cb63254412038b04fe145c2ae058411d8168c2d307801766302c49e8c76198412142cd859912760df82df87fa18bc187029885c3126624a0648821a0450088c10f8229087e315864185c4029a29640040c8106500c9c19283220a6805c863d0c710bbe16f42aa868b⟩,
⟨993,0xdebea734dba13cba8ab052010007f83e81f20f607883b81c20d706082f01740ae056028012808703f01f40f40740368100064005,9,0xc1911d618a856e0be018082fc832d88ec⟩,
⟨1292,0x1bd7d6469b45582aa13809984441e00cf04001fe0f607883841b00d7066030414009a04381800ac005,15,0x19f43770b3e0f201a703c38c3c0e1c22842c90c9118e2165c4760bb3⟩,
⟨651,0x37afb7fda9ebdb4da10007f83d81e40dd04081f80fa040,87,0x17442ef07d90c06180445288cd0a180f8424285e8106010105790a51179c2ef05d20c0f041630206030c05180820901c58bf617e82fcc5f90bb30cb624f447607860f0015982cb828b190631582e2014d14b200206408c7a18e2326c64f853f0a6814dc2a38c97153c24ec49409330d141494295052e02e414c01bf0325064e0ca019105bf0b821fe43fd05df0b7a1a2c6168c6d1922155410d02260450088c114843f⟩,
⟨993,0xa404f826610e04001fe0fd07d03c41d80c105e02800f8040,17,0xc150fa41e1c3ec8790087210f01d4064317d82d281c588241766191821f893b⟩,
⟨993,0x6f5f591a6d14804001fe0fd07d03d81e20eb06603041780a003f01f0080005,31,0x301c5e88b4d0c0410e43ec87de0fcc1f483870c1518781e1c3c8065a17e430101f086080ff2324445b8c711060303c4120bb30c8c10fc49d87fa⟩,
⟨651,0x6f5f757b7fda9e9b42000ff07b03c810207e,66,0x46e86250cb62f845f90c0518082fb45f60643105e209c6610598090a0f8464185c4029a29640040c8118f414d02b30c710a8e326c64f8c9c0a7e242841207810f061e185d987710c8c0a2c21f8c84045208a05dd8c2d18da324449d89280d141494295052e02e40c94193832806441fe43fd05df0b7a15543458a61⟩,
⟨1292,0x69b339e0eb,7,0x2eb46350bb718ac0ca06398c43⟩,
⟨1453,0xcba022802400a,7,0x1ec40138001029a1a7852c87b2⟩,
⟨1453,0x65d0114012,6,0x33003b002600202d687b2⟩,
⟨1475,0x36480db05d02b815808a02b0150024004,9,0xc7118f431d464085470a7e14d429d0538⟩,
⟨1564,0x35edac718382e815c0ac0450150024004,7,0x32042998c7a0a7e31c464e0c9a⟩,
⟨1564,0x6c9358e0ba05702b011405a02b0150024004,11,0x31c463d0c9f190214fc29a05370a8e18705cb85c3⟩,
⟨2657,0x68533ce0eb,5,0x30814be26341928327⟩,
⟨3003,0xdebedff481a1315604001fe0fd07d03d81dc0dd064830415807e03a01b0080032016809002800c,21,0xc0617c42d3062a8439071a0db41fa8baa01c805d4607820610480e2c5d9843f138e24ec1140229⟩,
⟨3003,0xdebedff539a6dd20684c55810007f83f41f40f607703741820ac03f01d00e206102680c805a005,15,0x390103833217761c38006804f001c03a426b8334141e011010d0781⟩,
⟨3083,0x679b39f94708003c41dc0ec06e832412407002080c405a012,16,0x18102b385e9014a0c021c8035b8c3d106e0b700ab836d181a3144114021f⟩,
⟨3088,0x5802000ff07d03d81e20eb070035c1920b0054821c10007e03801840b8020,19,0x1478250826911ba163832d8b5e17e430186020bd0179c18083f306910ff21fe825c06a7⟩,
⟨3097,0xd20684c2800ff06082fc10004101e00c0052020,5,0x2e91754097c41c0432⟩,
⟨3088,0x6f5f4819cf08003fc1f40f607883ac1c00d7064830416008704001f80e006102e0104078030,18,0x45106010c042f386020bf20cb4306461e8c1013dc29403fc87fa18ac29846398203⟩,
⟨3083,0x37afa4008003fc1f40f607883ac1c00dd06b832418208003f01c00c204d02080b4024005,29,0x3e0112058841b8c3d0e361f646080c0b12ca1fe43fd05c40b5a29643d88836181a31445308c730a6800041910008008808681038203⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a10 : List (Nat × Nat) := [(651,0x6f5f757b7fda9e9b42000ff07b03c810207e),(993,0x6f5f591a6d14804001fe0fd07d03d81e20eb06603041780a003f01f0080005),(1292,0x69b339e0eb),(1453,0x65d0114012),(1475,0x36480db05d02b815808a02b0150024004),(1564,0x6c9358e0ba05702b011405a02b0150024004),(2657,0x68533ce0eb),(3003,0xdebedff539a6dd20684c55810007f83f41f40f607703741820ac03f01d00e206102680c805a005),(3083,0x37afa4008003fc1f40f607883ac1c00dd06b832418208003f01c00c204d02080b4024005),(3088,0x6f5f4819cf08003fc1f40f607883ac1c00d7064830416008704001f80e006102e0104078030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := Q7RupNew.carry 6 s9 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : Q7RupNew.checkCarry 6 s9 p10 a10 = true := by decide +kernel
def p11 : List Q7RupNew.Step := [
⟨993,0x37afb7fda9eb2348010007f83f41ec0dd06b830410007e03e01cc0c202d,65,0xc0415b82fc80e7875c0d34196c6110cc20b1c0788258856304d2099c252870e1816080c1f0848517762940494053006fc1fe862b0c710f6220d86068c5114c231cc29a0001001018706368328064e0c94297052a0a4a1a28323021a0450088c114890a0f0c32543c08c910a1817102d6832202e4177c2de868b⟩,
⟨993,0x1bd7dbfed4f59010007f83f41ec0dd06d035c10007e03e01cc07402d,72,0x180a2fb456e8643039e1d9434e882f18442ea866101da07180e401fa81750098011c412038b040e2ecc5d7886507c215983c30229044608a04e3893b125014c01bf07f918d4315864d853f0a6e1ec441b0c0d18a229846398bae18f431c429a0001001018706368c910a1817102d6832206500c9c19285df0b7a05c8297052a0a4a1a283458646⟩,
⟨3003,0xdbfe9bb47e2ac15507e037c14008003f41ec0eb06c030017e09e04000e805a020,12,0x198430381c80824071609901038bb3175e21941940432⟩,
⟨3083,0x34dda4009a03ac16807302080f006e005,8,0x718298c6348c560b8816b41910172⟩,
⟨3097,0x1b7f0fc06f82000fd07b03ac1b00bf05a82780f0041,2,0x6070cc2⟩,
⟨3148,0x1bd7dbfed4f4dda400fc07c037c10007e83d81b00c105f827810007302080dc05a020,38,0x30104850bbc0cc81ed025f077018a860c8c0b08a0081c4e389ee152014c029887f90ff418706368c910a1817102d6832206500c9c19285df0b7a05c8297052a0a4a1a283458432⟩,
⟨993,0xdebeeaf6ffb53d6404001fe0f606d035c10007e03e01cc07402d,80,0x39e1cac61101d907ea05d463f02060098011c412038b176610fc6260baa10702eec100856604701d3446e88ec0f22196c32d0be1179e2b745f90b44180a30105f68bec10520f843b88646138e27b849d89280a600df83fc87fa18d4315852c80080c380c9c192852e0a541a2829a0c9b0a7e14dc2928c6d192214302e205ad064405c86288a6118e62eb863d0c710650177c2de868b⟩,
⟨3003,0xdebedff481a13cf365d728e2ad08003fc1fa0fa07b03b81b00d706082fc16a08703f01d008003c01900b4024005,31,0x30205f20ae00c4a072c417869a0e561a3c6610c22187a0e340ec82e607ea05d463f004c008e0e2c60b8baa0f0e20e03c809c70b8814d0628843f⟩,
⟨3119,0x37afb53d0a65d42000ff07d03d81dc0c105f02f015c0ac03f01f40e804001a80c805a005,17,0xe406700db4242843d185e0fd40ba804c008e271c0220208169430105f9065a⟩,
⟨3003,0x37afb7fda9ea7348010007f83f41ec0d806b82d410007e03e81cc08002d,66,0x259070e07b40f643538cc207ea2cf8645043c0d381e5c3b9078718c20e2c6178b4a180c30105fa0bf20cb42eec548093b125014c0298837e0ff4315852c87b1106c30346288a6118e614d000080080c3831b4648850c06500c9c192852e0a54149434502080caa10fc3be8c830b8816b4191017218f4177c2de868b⟩,
⟨3148,0x1a40d0984d016807401e00c805a005,4,0x2f001300238a63⟩,
⟨3119,0x1bd7dbfed4f48010007f83d81b20d706082f00fc07d039810006a02d,39,0x1d946610c22071a07645d5083802ea30bc0260047138e24a0298037e0ff4315830e0c6d192214302e205ad06440ca0193832502e414b829505250d1431445308c730bbe16f43458208⟩,
⟨3003,0xdebedff6a7a9cd2004001fe0fd07b035c10007e03e81cc08002d,51,0xf6466103f5191410f03c807720f0e31841c58c2f169430105f9065b11ba158c5dd8c83087e2a4049d89280a621fe863d077a1898082030e0c6d192214301940327064a14b829505250d1431582e205ad064405c82ef85bd0d160df829809c7⟩,
⟨3119,0x2f008003c81cc0b0038,4,0x7b218a82980531⟩,
⟨3155,0x6f5f6ffb24d4e69b737197506d03641ae0800398104070005,22,0x3870041114c02380230203184415983b288eb198430bc4bb8a900a5c326c29f85370a4a31b46488563⟩,
⟨3166,0x1b24d7aeb235361fc0be04001fa0fa07c83b01b40d906b82d410007d03d01d00b402d,11,0xcd464a84030f02086442a0566105e23ac104077a⟩,
⟨3155,0x37afb7fd64690063410007f83f41ec0da06c835c10007e03e81cc08202d,77,0x8540f7008a016b03b003941a84347872b187a30885d505de05d607781dc054e198431781fa8c53165e2fb05818adc180c30105fa0bf20cb61d3046e856315202a7849409330a621fe43fd0c9b0a7e14dc63887b1106c30346288a6118e614d000080080ef43130104061c18da32442860328064e0c94297052a0a4a1a2862b05c40b5a0c880b905df0b7a0df829809c7⟩,
⟨3166,0x3591a9b0be03f41ba08003e81e80e802d,6,0x19a8c9508061e0410d0208⟩,
⟨3190,0xd20684f3cd9750cc03601ae0b504381e4082039,13,0x68f03981cac34e8c3d18442ea817581de07700fd42e20c51⟩,
⟨3195,0x36a7ac80f804001d00c903e81cc0da02d,17,0x89c0c06121464a8338066a1fe43fd0c910a1817102d6832202e4177c2de868b⟩,
⟨3198,0x6f5f6a7b24d64690043810007f83701b40d806b82000fa07a03c81cc08202d,58,0x2ca889b11d8159864a82190428100c63d870e096417781ed0c2f18ec2f385d20adc15202a782988c9b0a7e14dc63887b1106c30346288a6118e614d000080081898082030e0c6d192214301940327064a14b8295052518ac17102d6832202e4177c2de868b06fc14c04e3862a⟩,
⟨3088,0x6f5f6a7b24d6469003fc10007f83e81ec0da06b82000fc07d03d01cc08202d,58,0x60804500e1c121413184a706700c2813484030432080064905660470231447607910b1c10c832d865a13dc294054f05300ff4326c29f853718e21ec441b0c0d18a2298463985340002002030e0c6d192214302e205ad06440ca019383250bbe16f434581720a5c14a82928208⟩,
⟨3003,0xdebedff6a7ac8d2004001fe0fd07b03681ae08003f01f40e602d,41,0x82f1984215063f0bec18082fc86080c5e18a62eec3bd0a9e125024cc3fc8c711898082030e0c6d192214301940327064a14b829505250d1431582e205ad064405c82ef85bd0d160df829809c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a11 : List (Nat × Nat) := [(993,0xdebeeaf6ffb53d6404001fe0f606d035c10007e03e01cc07402d),(3003,0xdebedff6a7ac8d2004001fe0fd07b03681ae08003f01f40e602d),(3083,0x34dda4009a03ac16807302080f006e005),(3097,0x1b7f0fc06f82000fd07b03ac1b00bf05a82780f0041),(3119,0x2f008003c81cc0b0038),(3148,0x1a40d0984d016807401e00c805a005),(3166,0x3591a9b0be03f41ba08003e81e80e802d),(3190,0xd20684f3cd9750cc03601ae0b504381e4082039),(3195,0x36a7ac80f804001d00c903e81cc0da02d)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := Q7RupNew.carry 6 s10 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : Q7RupNew.checkCarry 6 s10 p11 a11 = true := by decide +kernel
def p12 : List Q7RupNew.Step := [
⟨993,0x6f5f757b7fda9eb202000ff07b03681ae08003f01cc07402d,55,0x21e4230047e0c0616542680bce17482da05a80c0417e4196c45d88ec090a159864a83380432085010d0408080e2eec10403e1153c24a0499868a0a5c14c02df87f90ff41fe064d853f0a6e14946368c910a1817102d6832202e42eb863d0c710650177c2de868b⟩,
⟨3003,0xdbfe6e32ea2ac15505e01b20d706482000ec074,11,0x2ecc1c5843f03b6077861103d919841d7c4530563⟩,
⟨3088,0xda9ec935ebac8cbb07302200dc06d031012407d039817409202f,37,0x8902b400fc24288371176147837004d00acc311064a8219042803dc10207f90ff02964004061c18da324428605c40b5a0ca0193832502e414b829505250644177c2de868b⟩,
⟨3155,0x1560aa80fa03d,5,0xbb3071610fc105820e⟩,
⟨3088,0x36a7b24d6465d843811006d035019009203e81cc0ba02f,21,0xc1018841c382df8c9b0a7e14946368c910a1817102d6832202e4177c2de868b18e208685a80b68⟩,
⟨3003,0xdebedff6a7ac8cdc0ab043810006f03681ae08003e81cc0ba02f,34,0x2ca8bbb113630405d20965152024ec49405300a6214d0606821a192a08502b302190a5c326c29f85370a4a31b4648850c0b8816b419101720bbe16f4345068b⟩,
⟨3003,0xdebedff6a7ac8cdc04001fe0fc07b03681ae08003f01f40e602f,32,0x17e4301032d8bbb11d8159810c840718a624f454f093b125024cc345052e0a601fe864d853f0a6e14946368c910a1817102d6832202e4177c2de868b⟩,
⟨3088,0xda9ec9359197608804001fe0fa07b03681ae07e03e81cc0ba02f,31,0x1654452889b18202e906020bf20cb623b02b30c950432085010d052e0ff414d064d853f0a6e14946368c910a1817102d6832202e4177c2de868b⟩,
⟨3198,0xda9e9bb47f9b8cbae51c3c011008003841bc0dc06b832417406001d00bc024005,19,0x38408b004302b6121441b8baf0470228428f070d0ee81dcc10285950b28229429a0c0d⟩,
⟨3204,0x1ac810e04402000eb07083781b80d806202480c004901d00bc024005,35,0x2240ac8041008a20dc6110baf1888147838687510ee8087410285950b2831a862b0c910a1817102d68a5900100c886068c5114c231cc5d70c7a18e20ca05b40ba4⟩,
⟨3198,0x6f5f6ffb53d6408702000ff07e83681ae080039818007402f,65,0x7d90c04320c2428c3d03bc12dc17605de18440f642a70cc20ec823ac2b18c8418841c3863f08ec0f0c15984b28a900a6014c42df87f90ff431a862b0a590010187019383250a5c14a83450534193614fc29b852518da324428605c40b5a0c880b90c5114c231cc5d70c7a18e20ca02ef85bd0d162d405d20bce⟩,
⟨3204,0x3591a9b0e603b01b80ca06201840a2049,4,0x192a1340252851e⟩,
⟨3223,0xd37679b2ea13408003fc1f40f607581f80e806101e00c8042005,6,0x63c0c83040608043fd05c4⟩,
⟨3234,0x3591a9b0b004001fe0fa07b03b81c00d7065021c10007e03081700b0020,12,0x16e213d060386a917ea324832d84f60b1c14781350267⟩,
⟨3237,0x1bd7d20684f37197506b825c10e07602f00c805e020,11,0x4ac084819804782ea811c069d0d3807004c589ce⟩,
⟨3242,0x8003fc1f40f607703781b00d706302580fc056,4,0x180c2fd059f065b⟩,
⟨3237,0x1bd7d6469b7481a13cdc65d728e1cc08003fc1fa0fa07b03b81d80d7065021c0fc07603081640ac05101900bc040012,21,0x6e0099e1e0441b8c9502c8134c64908c519543294353870e0952143828f0c910a6831c46068563⟩,
⟨3242,0x3591a9bcdc65d42000ff07d03d81dc0d806b832818c08703f01840be056,12,0x9e2324812482380cf61a706550b71180e2fd432d858e⟩,
⟨3251,0x1bd7dbfed4f59021c08003fc1ec0da06b82000fc07d03980f007402f,76,0x44008cc0e5874f0470308812481e219241c3833e867a0e961aa43538caa15e430205fb065b0b1c09a465285631944325c2d60c7e16d02b704e38a500a6014c41bf07f90ff41fe062b0a590f6220d829a0001001018706368c910a1817102d68322064e0c940b9052e0a5414946278655177630406068c5114c231cc5d70c7a18e20ca02ef85bd0d1424a03458965⟩,
⟨3251,0xdebedff6a7ac808003fc1ec0da06b82000fc07d03980f007402f,77,0x263175e1c6c1b68601179e301441b848516d2059027c0ca50a3c09a465102011924159811c08c511d816383c884320cb619685f90c04196627b8528053106fc1fe43fd07f818d4315852c8c9b0a7e14dc3d888360a680004004061c18da324428605c40b5a0c88193832502e414b82950525177630406068c5114c231cc5d70c7a18e20ca02ef85bd0d1424a03458965⟩,
⟨3003,0x6f5f6ffb53d6404001fe0f606d035c10007e03e81cc07402f,67,0x7a06110ca219841d602d60c8a087831f85a50c0417e4196c3b907900f2e1e1c60b8a630716320c21f820b041c08401010cb31820313c32a8bbb12ca294049407fa0ff031583d88836181a31445308c73175c31e863885340002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a541494345068b⟩,
⟨3088,0x1bd7dd5edff6a7ac810e04001fe0f606d035c10007e0398164074020,63,0x72c61101e20e1c19e83a586a7195409a43c30223045008684148ca518fc2fb05b40adc14a024a0298837e0ff21fe83fc0c5614b21ec441b0c0d18a2298429a0001001018706368c910a1814b829505250d141dc45dd8a5c07c20c946398bae18f431c419405c40b5a0c880b903270bbe16f43458563⟩,
⟨3088,0xdebeeaf6ffb53d6404001fe0f606d035c10007e0398164074020,72,0x10522fbc3c08c07192a2dac2698ca504d207c808501261924159811c08c511d816383c884320cb619685f90c041820262c52809280a620df83fc87fa0ff0315852c8c9b0a7e14dc3d88836181a314453085340002002030e0c6d19221430297052a0a4a1a283b88bbb14b80f841928c73175c31e863883280b8816b41910172064e177c2de868b⟩,
⟨3198,0xdebedff6a7ac808003fc1fa0f606d035c10007e039818007402f,24,0x17e4196c60208ec18fc1598494068a0a5c1fe864d853f0a6e14946368c910a1817102d6832202e4177c2de868b⟩,
⟨3223,0x69bb3cd97509a04001fe0fa07b03ac0fc07403080c8042005,2,0x64b8202⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a12 : List (Nat × Nat) := [(993,0x6f5f757b7fda9eb202000ff07b03681ae08003f01cc07402d),(3003,0x6f5f6ffb53d6404001fe0f606d035c10007e03e81cc07402f),(3088,0xdebeeaf6ffb53d6404001fe0f606d035c10007e0398164074020),(3155,0x1560aa80fa03d),(3198,0xdebedff6a7ac808003fc1fa0f606d035c10007e039818007402f),(3204,0x3591a9b0e603b01b80ca06201840a2049),(3223,0x69bb3cd97509a04001fe0fa07b03ac0fc07403080c8042005),(3234,0x3591a9b0b004001fe0fa07b03b81c00d7065021c10007e03081700b0020),(3242,0x3591a9bcdc65d42000ff07d03d81dc0d806b832818c08703f01840be056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := Q7RupNew.carry 6 s11 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : Q7RupNew.checkCarry 6 s11 p12 a12 = true := by decide +kernel
def p13 : List Q7RupNew.Step := [
⟨3237,0xdebeb235379b8cba87f82000ff07d03d81dc0d7065021c10007e030816005e020,15,0x42809301f21924328811c08c511d816383c884320cb619684c58a50⟩,
⟨993,0x37afbabdbfed4f59010007f83d81b40d704001f80e603a,53,0xca20f0c08684148bec18082fc86528c10192e31f83b88bbb14b80f843d88836181a31445308c73175c271c52809280a600df83fc87fa0ff00004004061c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a0d1614d063d0c71⟩,
⟨3003,0x6eac3f810007d03b00c205d,3,0x20a410c821a⟩,
⟨3088,0xd646a6c2c00ff070037c1ae080030817009a020,5,0x4d3192409a4462858e⟩,
⟨3198,0xd6469b439c0ee06f035c19408703081640a204d,9,0x4f40d4e324838704d3095214786488c71⟩,
⟨3237,0xd6469b73719750e706602c010007f83f41f40f607703801ba0d7065021c10007e03081700ac020,19,0x72c61101e20e1c19e83a586a7195409a463f0c10192a1e04111822818e2158c6510c91⟩,
⟨3242,0xd6469b73719750cf06602000ff07d03d81dc0de06b832810e07e030817c0b2056,19,0x88011981cb0e9e08e0611024903c43248387067d0cf41d2c35486a7195432446388563⟩,
⟨3198,0x1ac8d36e6e32eb9470e7073033c1980b004001fe0fa07b03b81d80e006f03701ae0ca04382000fc06102e0158040012,19,0x13d06490164106e1b8026786a7192a1c3863f04a90a3c09a4655053418e230346510c91⟩,
⟨3088,0x6b234db9b8cbae51c3fe1cc0cc05802000ff07e83e81ec0ee07603801ae0ca04382000fc06102e0158040012,22,0x3700837099e059028f0c95192409a460808c50b1c31f86528af216e230206038bf617ea324429a0c0d⟩,
⟨3198,0x37af9b8cba87f82000ff07d03d81dc0ba03f01e8076032,9,0x1ed047007a83c884320cb619685da093b⟩,
⟨3234,0xdd585f01f808003d01d00b803c,2,0x2038771⟩,
⟨3088,0x37afbabd6469b7371975ca387fc2000ff07d03d81dc0ec06b832810e08003f01e80e806102b00f0040012,15,0x195462788290b581e186080ca21776294054f0adc16d02fb06020bf2⟩,
⟨3237,0x37afa6ecba84001fe0fa07b03ac1c209e03f01e8076032,27,0x2eac6078824047e1dd063081ea190610fc0f68c5804701e1c19407fa176824ec5db85c418a2297418803271904322c1858325⟩,
⟨3242,0xdbfed4f5399e60f805e02000e106c835c100073,32,0xc041f646418485187a077825b82ec0bbc30881ec854e19841c383b208eb114a158c29805310ff21fe828605c40b5a0c880b905df0b7a1a2c63d0c51⟩,
⟨3251,0x6f5f757b7fda9ea702000ff07b03681ae08003f01cc0c003b,49,0xca20f0c08682ca0caa0ee63294476056615202a78345052e0a60326c29f85370a4a31b4648850c0b882ed049d8ba4179c30105f90c7e18a2297418803271904322c63d030b064a16b419101720ff40ca02ef85bd06fc24cc494068b⟩,
⟨993,0xdebeeaf6ffb53d7b04001fe0f606b82000fc073,52,0x1820325c6598c7e0f6220d86068c5114ba2ed0188030b07c232086458c7a18e2327c29f85340a6e271c49d8928126614c01bf07f90ff41fe00008a59001018701940327064a14b829505250d1430b46368c910a1817102d6832202e4177c2de868b⟩,
⟨3088,0xdbfe9bb42a13407e83d41d60d50398104078005,11,0xe406610a6418d223a841605c40b5a0c880b90c8b⟩,
⟨3088,0x6f5f6ffa6e18d07f02000fd06a81cc08203b,35,0x318441208650ef41df442a0c10047231604e3893306fc1fe430e0c6d192214301940327064a14b829505250d142ed049d8928176e17102d6832202e4177c2de8783⟩,
⟨2998,0xdebeeaf6ffa6ecf366e063410007f83d81e40d504001f80c203b,56,0x176c0fd41b78c691058215063c077d190630403c18ca217762c885f60c0518082fcc5f90c7e176e2ed04e38a9e127624a0499853006fc1fe43fd0c8b0f6220d860685330002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩,
⟨3251,0x34dc13408003fc1f40f607582f016807e0398100078005,21,0xc0416942fc821e065a0f201dc83c383f5182e2ecc634882412761fe821f8c830b8816b41910172⟩,
⟨3200,0xdebedff4dda40cf30c682000ff07e83d81e40dc06a81f808003c,71,0x1eb83130cc2187a10e4394038d05cc0fd40ba8c671900011c1c58c6106e02ea83c388380f2010c832d0b2917c22d2c5f90b21180c30146020bee17da2fb042a082c0e5c32cc3be8c83087e271c49d8928126614c01bf07f90ff4315852c80080c3831b4648850c0b8816b41940327064a05c8297052a0a4a1a2819105df0b7a15542998c73⟩,
⟨3251,0x3481a13ce786d036413407f83d01e40c105f82f01740b5056025012407402080f0064005,10,0xba8c670718011c1c40370175420e02298c73⟩,
⟨3097,0xdebedff4819b808003fc1fa0fa07b03c81d60dc06a82d410007e02080f0040005,47,0x1d8c6110c19198407681c8038b18c209904328cb30f0e1e44219065b0cb42ca45f08bf216882c846030c0518082fb85f68bec10a820b03bd072e138e27b849d853006fc0c9419407f90ff431582e205ad064405c82aa8533⟩,
⟨3097,0x37afb7fd3769033cd9b818d04001fe0fd07b03c81b80d504001f8078020,50,0x6040ae017c80730312868f0d321d8c39608ea1844330861e8baa03b40e4017383f51816298c6348c191900271c4940c560f6220d860685330002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩,
⟨3200,0xdd585f01f808003d01d00c203c,3,0x8646510771⟩,
⟨3097,0xdebeeaf6ffa6ecf366e063410007f83d81e40d504001f80c203c,30,0x60c878319002a784998c970c3831b4648850c0b880c9c192852e0a54149434505ad064405c81bf05301250271c5d70bb60650177c2de8555⟩,
⟨3252,0x1a6ed20673c2000ff07e83e81ec0eb06a81f80fa03d,21,0xbf3180a19685f6879010a81e1c4160c6114c60e2c641843f0416083849d87f90ff431581080783⟩,
⟨3254,0x34dda40ce78aa849c13607f83ac17e07602000f406400f,17,0x12b055829701c78206175420901c5883818c2320c21f8325064e31586398432⟩,
⟨3252,0x6f5f757a6ed2066e32ea10007f83f41f40f607903ac1aa07e03b00f4064020,42,0x1c4037008a620e0432882c0e5c2ecc531838b041432d808502380f0e1e442c704320cb619685948bf2164230186020bee17d820a43230cb40f06262c4e7093b06501fe43fd0c560b8814cc0f88210⟩,
⟨2998,0x6f5f757b7fd37679b37031a08003fc1ec0f206a82000fc061,32,0x18a61dc449e8cb418322eb85db0c97138e24ec49405300a620df830e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a13 : List (Nat × Nat) := [(993,0xdebeeaf6ffb53d7b04001fe0f606b82000fc073),(2998,0x6f5f757b7fd37679b37031a08003fc1ec0f206a82000fc061),(3003,0x6eac3f810007d03b00c205d),(3088,0x6f5f6ffa6e18d07f02000fd06a81cc08203b),(3198,0x37af9b8cba87f82000ff07d03d81dc0ba03f01e8076032),(3200,0xdd585f01f808003d01d00c203c),(3234,0xdd585f01f808003d01d00b803c),(3237,0x37afa6ecba84001fe0fa07b03ac1c209e03f01e8076032),(3242,0xdbfed4f5399e60f805e02000e106c835c100073),(3251,0x3481a13ce786d036413407f83d01e40c105f82f01740b5056025012407402080f0064005),(3254,0x34dda40ce78aa849c13607f83ac17e07602000f406400f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := Q7RupNew.carry 6 s12 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : Q7RupNew.checkCarry 6 s12 p13 a13 = true := by decide +kernel
def p14 : List Q7RupNew.Step := [
⟨3097,0x69bb3ce0eb,11,0x2974188030b175c31cc5308325064e0ca06410c8b⟩,
⟨3198,0x37afb7fd370c682000ff07b03841aa08003f01cc0c003b,40,0x181e320c5d58a6403bc07740ed8c2207b233083b108e70ac616505d20c040f341dcc5f90ca518fc2edc5480928126614c0298837e06501fe82e205ad064405c86458c511832177c2de8782⟩,
⟨3252,0x13809902000ff07d03d81d60e106a82f016a07e,15,0x30105f60bf210a8196c416079a127a1e1c5d98c6112761fe43fd0782⟩,
⟨3256,0x6dff3719750bc03841b20d504001d80e8037,7,0x77461103d919841d884738563⟩,
⟨3258,0x36fe1f808003d81b00d505a80e406e035,5,0x625105633081c683f5⟩,
⟨3180,0x1bd7dd5edff4299e6cba899443810007f83e81ec0ee07603701b00d506082d41580a004381f80ec07402000dc064005,28,0x3961a3c61e8c22009406840e00175033432e82190c7818d8082c4148bec17c02d285938adc138e27382e20c510e5c303c023838b⟩,
⟨3192,0xdebeeaf4299e6cbae51c2000fa07603841b80d806082d816a0ae056025012407603a018009e04001f00e006e035019007c024005,39,0x20dc0440713024c30f452e004a0008013000481750a3c0db41058591087220a45d30b4c17da30186028ade15ba073c3ac0c22034207000cd0965138e27382e20c0d18a21dd03bc8047⟩,
⟨3180,0x37afbabdbfeb2348010007f83e81ec0eb070835416a08003f01d80e806002000c8024005,56,0x15c00734604068f17c8308861e8cba03b20b981fa8c78192408e046407900864196c32d0bf2180831b065c038b19682ea860787790e5c2a4019283270ff21fe862b0c910a1829643c107b1106c30346288c190a6600040040c73087e1dd064185c40b5a0c8863d0c71⟩,
⟨3180,0x37afbabdbfeb2348010007f83e81ec0eb070835410007e0398180080005,35,0x2d2821e0c0407ea2fc8634865b0efa082c3c8079a127a19183c38bb318c2298c4120c6c0ee8320c21f89c7127614c0298837e0ff431582e205ad064405c863d0c71⟩,
⟨3192,0x36ffa40d09e79b2ea0f607903841aa0ba05a021c082039,27,0xec01b78b2d1642301056e01cf0d421d4434c872c11ce30f46110baa19840b9c0ed038c0720298c1bf05550b8814cc62883f5⟩,
⟨3256,0x36ffa40d09e6e32ea10007b03841aa0b50438104072035,17,0xc0815c02f900e786250ea21a64473882b18442ea866101da07180e401fa872e⟩,
⟨3258,0x2aa13203fc17e0b7,5,0xc6110ca1e1c41c078d⟩,
⟨3260,0xcc03601700b70500264128087,3,0x73c34c81e9⟩,
⟨3264,0x6dff3719750fc06602000f606c035416e0b5050021c082039,8,0xc4a20ac66101de184432f01fa872e⟩,
⟨3267,0xdbfe6e32ea0e106c8354082039,5,0x1de184433083b108e7⟩,
⟨3264,0x36ff9b8cba89902000ff07d03d81dc0d806a82dc16a0a004381f8082039,8,0x19802f8056e0c0417e4196865d093b⟩,
⟨3264,0x6dff481a13cf365d44c810007f83e81ec0ee06c035416a0a004381f8082039,19,0x30205700be4039a1894347882b184430f466101dc05d20ee05d50cc00b8831441fa872e⟩,
⟨3252,0x6dff4819e608003fc1f40f607903ac1c20d504381f8082039,18,0x4328cb40ee8089c6600cc3071632e063c03280ff431582e205ad064405c82aa8c51⟩,
⟨3256,0x6f5f4299b8cba8aa81c20ae056028410007402080e0064005,20,0x14b808f4026026402ea08281c5804618c2308843282380f0e1d443ba0773040a271c4f705c4⟩,
⟨3264,0xa0030010004101e00e005e020,3,0xc381308264⟩,
⟨3268,0xdd5e6e32ea17c08003fc1f40f607703b01c20d505a82000fc07a03a0104078021,13,0xc0417e42fb032d88540f3420b03bd0238194408001020782⟩,
⟨3272,0xdbf85e01c20d906a82000e6038,4,0x198430bc4738563⟩,
⟨3273,0x8003fc1f40f607703841bc0dc06c02800fc060,5,0xc0417482fc82ca065b⟩,
⟨3268,0x6f5f757b53d0a66e32eb94708003fc1f40f607703b01c20d806a82d415c0ac04001f80f4074030013c08203801a80c8024005,39,0x30145f68ba510a8164441607261944121441b81f206820564085025f024c08f43bc8cc0198829700260175008e08284c589c713dc2a782e20533181a163811c079a199232e049d8782⟩,
⟨3274,0x1bd7dd5e9034279b8cba8ab852024e10d04001fe0fa07b03c81dc0ec07203701b00d505d02d41580a004001d808203e01c00d006401f,42,0x16d82b81828097c49e820e05100aac416082907080e205f68b2815f0301456e81cf184406840e0019a05580dc05d5083008a620e032d0bf2164227384f7066c0a660800397077910ca31841c5893b⟩,
⟨3275,0x3481a13cdc65d433013607f83601820bf05002500ec04101f00e006401f,8,0x1844073c0d081c003342ea82298838⟩,
⟨3276,0xd20684f3cd97508c03041720b501c008003e005,12,0x342022c02300401754308861e88250eb01f782e20c51⟩,
⟨3277,0x3481a1309b02d80ec04101c00c803e019,4,0x34206681200baa⟩,
⟨3278,0x679b39e12805b829c10e03801800b4032005,6,0x488049008030f435082cc⟩,
⟨3279,0x1bd7dd5e9034279e6ce7e51c4c810007f83e81ec0ee07603701820bc05c02b81580a0049021c10007e03b010407003200f8064024005,38,0x3898c3d106e010001e808b03800ec86670a5c048008f412f820e06da20a43cd8b2f17d82d286030c0417e82fc832d0cba199a01180f48977134027384f7093b181a31446398200⟩,
⟨3280,0x4c810007f83e81ec0ee06c02e016e0a004c825010e07e,7,0x30105f90adc0cb432f065d093b⟩,
⟨3268,0xdebeeaf6a7a40d09e79b2eb94715704001fe0fa07b03c81dc0ec07203841b00d505d02d415c0ac04382000f407603a018009e04101c00c8024005,34,0x56e01cf18080700665019a04802ea86680c22199e33303bc886518c20e2c662072e12ee27382e205330b2e1e1c10002380f34332465c0c7312761e083360c51⟩,
⟨993,0x37afbabdbfed4f5ec2ae08003fc1ec0f2,68,0x41431a45318cc4192423206648cc8197032d06360c73175c31f83d88782106c15986068bb618a230642998c7a0a7e31c464b0c9c1934151c1f08c2d138e2a4049d8928126614c0298837e0b7e1fe43fd0c5600022964004061c18da32441940327064a14b829505250d140a2c28605c40b5a0c880b905df0b7a1554345866c⟩,
⟨1120,0x37afb24d7beb234299cf08003fc1f40f607583841b60a004602000fc07d03a01040700350190080034005,33,0x460113e31102ca0c5c1980085010c8a5c01c40038026000902ea011c4e389ee064a0c9c2df8c910a1814e03c20b5016d02e906020bf20cb623e83fd020e⟩,
⟨2998,0xdbf85e01c20d904c82000e6038,4,0x198430bc3b30563⟩,
⟨1120,0x37afbabdbfebdc63410007f83d81c208003f01cc082038,81,0x678039a073c5db0c22199e33304328bb507161180634820e040025dc4e38a900a6014c462b0a590f6220d860685350002002030e0c6d192214302e20327064a08e06288c1918e62eb86528c480b5a0c880b9037e126631e86388c750a8e14e8295053f0a7014941940adc10522fb06020bf20ff207cc1120220043808945a10c0517e6196c3fd07840ff0177c2de88fa172e14b83450928⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a14 : List (Nat × Nat) := [(993,0x37afbabdbfed4f5ec2ae08003fc1ec0f2),(1120,0x37afbabdbfebdc63410007f83d81c208003f01cc082038),(2998,0xdbf85e01c20d904c82000e6038),(3097,0x69bb3ce0eb),(3192,0x36ffa40d09e79b2ea0f607903841aa0ba05a021c082039),(3258,0x2aa13203fc17e0b7),(3260,0xcc03601700b70500264128087),(3264,0xa0030010004101e00e005e020),(3267,0xdbfe6e32ea0e106c8354082039),(3273,0x8003fc1f40f607703841bc0dc06c02800fc060),(3275,0x3481a13cdc65d433013607f83601820bf05002500ec04101f00e006401f),(3276,0xd20684f3cd97508c03041720b501c008003e005),(3277,0x3481a1309b02d80ec04101c00c803e019),(3278,0x679b39e12805b829c10e03801800b4032005),(3279,0x1bd7dd5e9034279e6ce7e51c4c810007f83e81ec0ee07603701820bc05c02b81580a0049021c10007e03b010407003200f8064024005),(3280,0x4c810007f83e81ec0ee06c02e016e0a004c825010e07e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := Q7RupNew.carry 6 s13 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : Q7RupNew.checkCarry 6 s13 p14 a14 = true := by decide +kernel
def p15 : List Q7RupNew.Step := [
⟨1120,0x1bd7dd5edff5ee31a08003fc1ec0e104001f80e6038,80,0x39e2ed861101a1038006683ef023c187a29705d5004a0098303c0ba820b008e20901c58bb5190610fc2300220044820a45a10bec15b831cc6028c04175c2fcc5f90ca50470196c62408fa0f08271c4e70a90125024cc298053106fc1fe43fd07f818ac18706368c910a1817102d6832206500c9c192817218a2306463d0c7118ea151c29d052a0a7e14e05cb852e0d1414942ef85bd⟩,
⟨3180,0x1bd7d0a679b39f94708003601820bc05c02d815c0ac04c825012408703b010007003701a80c804a02000f8060024005,23,0x10e45a60713180c319056f012b05780734156068f047830f452e004a000801300048965139c30346288750⟩,
⟨3180,0xdebeeaf4299e6cbae51c2000ff07d03d81dc0ec06e036c1b00ca06082b815808703f01d80e805a02000e006e0320100060024005,31,0x73c0e00add0334301411e0bed14b820a4103020b02ea31b011c0c48138e27382e20535008e0e2c3958c0f0ea01de43ac0824176a10fc6110c51⟩,
⟨3198,0xdd58aa82f80dd06d82000f4074,6,0x6298ca20ee224f43c2821a⟩,
⟨3180,0x6f5f757a6ed0a04001fe0fa07b03ac1b80db06c01f80ec07402d01000700320100060024005,30,0x5d50bae18d82edc192832706501fe462b0a590f6220d86068535000200206078824176a10fc3fc0750190617106110c51183216b419107fa⟩,
⟨3180,0x6f5f757a6e08003fc1f40f607583701b60d803f01e80ec07402d01000700320100060024005,27,0x7a80f68bb4047e2eb85d58c7318d8303c4120750176a320c21f893b06501710645823818901fe03fd0c2218a230642d68322⟩,
⟨3252,0xdeb8aa817407a02080ec06401f,2,0x62c0bb4⟩,
⟨3256,0xdebeeaf4299cf08003e81d80dc06c02e016c0ae056028013209404001e80ec07403080f807803801b80c8062018,15,0x100c5dd882917da30141850add14b8073c15e01c0055806684e70a9e⟩,
⟨3268,0x37afbabd0a673c4e210007f83e81ec0ee07603701b00b805702b014009904a021c10007e03d01d80e806102080f0070037019008003e018,7,0x30cc1ea8cd01970097c12009ee⟩,
⟨3268,0xdebeeaf481a13ce784001fe0fa07b03b81d80dc06c030416a0ae056026410e08003f01e80ec0740308104078038019008003e018,13,0xbf718121968570883819782ea866207580ea01160639872b⟩,
⟨3268,0x6f5f757a6e08003fc1f40f6075836c1b008003f01e80e606101e00e0030005,47,0x5d4023829a071629705da8261198021946620c6913dc0c9419387f918ac17103d88836181a14d40008008184431cc5d70cb418d8325c4e385310470312063f0530153c1fe03fd052e0b5a0c880b90c5118320df849d8328⟩,
⟨3180,0x37afbabd3704001fe0fa07b03ac1b60d804001f80f407303080e0030005,52,0x1996196856e8bf20ea0301460208650e562fb45f60bb3047a298c1c588290c8c2970105020e040e33106398bae196831b061109ce0a620c9419383280ff231582e20238189031f849d8a9e0ff01fe82970c51192e30642d6832202e40df829809c7⟩,
⟨3268,0x6eac2000ff07d03d81d60dc05b81f808203d,12,0x17e419686020cba17d80e2c414820a041c24ec3fc87fa⟩,
⟨3272,0xdebeeaf6ffa40d09e79b2eb94713204001fe0fd07d03d81dc0ec07003701b60ca05a82b815808704001f80ec06102d01040700320100064024005,31,0x7a0661026a105e163842a0bbb16842fb01120c051808333c5f98bf2199819684328cba176a25dc528093b0b8814d46668238189031444e7077a⟩,
⟨3272,0xdebeeaf6fe31a08003fc1ec0e006d82000fc0730308104070019,73,0x70e18be07880f40cc0011c2970002004c02ea0e2c6640c8018d233106668c73175c32d04bb89ce13dc14c43fc8c5614b21ec441b0c0d0a6a00040040238189031f8499893b153c1fe03fd0c51192e306463d0c7118ea151c29d053f0a700df82980928138e07a4023061c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a⟩,
⟨3274,0x37afbabdbfea7063410007b03701820b504001cc0c203c01c00d4040019,35,0x1c3862f81e203d002380020175190025dc4e38a9e125024cc298037e0ff207a4023061c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a⟩,
⟨3254,0x6f5f757b7f18d04001fe0f6070036c10007e0398184070019,65,0xbae196c0824085058e0864196c32d0bf218082fb0414820b03e23328412038b176a320c21f8cc81316273829887f90f0e08e06240c7e126624ec54f07f80ff4314464b8c1918f431c463a85470a7414fc29c061c18da324428605c406500c9c192852e0a54149434505ad064405c82ef85bd06fc14c049409c7⟩,
⟨3272,0xdd585802000ff07d03d81d60e006e02000fc06102c00f406a020,11,0x2fcc602865b17da1638414826a0416083c3fc87fa⟩,
⟨3272,0x6f5f757a6ece784001fe0fa07c83d81e40eb070036c17009904001f80f407403081680b004001c00c8040005,34,0x394037016522c846030c0417dc2fb042a02ab105e05d46400cc80ef21cac0238c0f10480e2c3a80bb5190610fc4e38a5006501fe43fd07f80a6a31f849d8a9e⟩,
⟨3274,0x6f5f757a6ed2004001fe0fa07c83d81e40eb06e026412408003f01e80e606102080f0070005,33,0x264196610c832d0b2917e42c846030c0417dc2fb042a082f0ef41cac6400c6913dc2a7819283280ff21fe862b05c4192e30642d6832202e40df829809c7⟩,
⟨1120,0xdebeeaf6ffaf718d0ab82000ff07b03c8100038,78,0x15a02db055830505d9823d175420c01c5864614b83310105020e040e33286398bae196833203ae8cc2185e158c6360c22196c325c652090a08c0271c4e70a900a620df862b061c18da324428605c406500c9c19285350f0e08e06240c7e0a6024cc49d8a9e0cd81fe03fd09280b5a0c880b90c51183231e86388c750a8e14e8295053f0a702e5c297068a0a4a177c2de8555⟩,
⟨3180,0x9c407a039,3,0xf90432843f⟩,
⟨3223,0x4001fe0fa07b03b81b60ca03f016807a039,5,0x38f10480e2c5da8c6c⟩,
⟨3254,0x8003fc1fa0fa07c83d81e40eb06e036c1820b504c81f8080032,29,0x6db0ede315032d837016522be45f08b4b17e42c846048c06180a30105f88bee17da2fb042a082f06501fe429a87790e56303c3a807fa⟩,
⟨3254,0xdbfe9b84ca10007f83f41f40f607903ac1b80db04c81f8080039,22,0x5d70bb717542eac1c68cc2196c303c3a8037e06501fe862b0c8b0716209064185c40b5a0c880b90555⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a15 : List (Nat × Nat) := [(1120,0xdebeeaf6ffaf718d0ab82000ff07b03c8100038),(3180,0x9c407a039),(3198,0xdd58aa82f80dd06d82000f4074),(3223,0x4001fe0fa07b03b81b60ca03f016807a039),(3252,0xdeb8aa817407a02080ec06401f),(3254,0xdbfe9b84ca10007f83f41f40f607903ac1b80db04c81f8080039),(3256,0xdebeeaf4299cf08003e81d80dc06c02e016c0ae056028013209404001e80ec07403080f807803801b80c8062018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := Q7RupNew.carry 6 s14 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : Q7RupNew.checkCarry 6 s14 p15 a15 = true := by decide +kernel
def p16 : List Q7RupNew.Step := [
⟨3167,0x6eaf6fe31a13285f02000ff07b03c81b608003f0184080039,56,0x11f4153c0f106250cb62f845c68bf2180a30105f68bec10a81c384178c5f1984076c6110cb619001fe42860c51183231f8298093312760fd464b87f80ff414b8494038b0ef2320c2e205ad064405c863d0c7118ea151c29d052a0d1414fc29c05250bbe16f42aa8824⟩,
⟨3087,0x37afbabdbfebdc63426508003fc1ec0f204001f8080039,50,0x3b30c22198407641c68baa1992303c5d70774194a23e86520c5f19060df81940c560b8816b4191017218a2306463d0c7118ea151c29d052a0a7e14e02928c4818fc14c0499893b153c2e5c34507f80ff4177c2de852e0aaa24a01c58824⟩,
⟨3167,0x1b24d7b84001fe0fa07c83d81dc0dc06d82640fc060,5,0xcc90ecc1d4447d0ca4⟩,
⟨3087,0x1bd7dd5edff5ee31a13284001fe0f607902000fc039,92,0x4c632cc1b682d4074010c81d803b216522c105968b21180c30146020bee17da2fb042a082f0ef4320062f868f0e561a8434c8c3d18442ea86610bae05ce07681c603901968080060788240716271c4f7037e0ff231583d88836181a14d400080080c3831b4648850c0b880ca019383250470312063f0530126624ec54f05ad064405c86288c1918f431c463a85470a7414a829f85380a4a0fd464b8b970d141fe03fd05df0b7a14b82aa8928⟩,
⟨3167,0x3481a13ce784d02000ff07e83e81f20f607903b81d80dc06082e816a0ac04c82480fc07402080f0064005,13,0xcb30cb42ca45f90b21180c30105f70bec10a820bc395877d⟩,
⟨3237,0x34dda4013204d02000ff07d03d81d60b404c821c0fc07302080f0072005,22,0x6030b2f17e80ec832d0cba0d421a6461e8baa05ce302c531893b0ff431582e205ad064405c860c83f5⟩,
⟨3167,0x1b7fd3769004c813408003fc1fa0fa07b03c81d60dc06082480fc04101e00e4030005,39,0x301056e0bf2039419683478cba0d3230f45d502eb0770330862f872b194a1d40611093b0a600df819283280ff21fe862b05c40b5a1ec441b0c0d18a230640b9055500020c8800403f5⟩,
⟨3167,0xdbfe9bb48026409a04001fe0fd07d03d81e40eb06e030412407e02080f0072005,24,0x18082fb05f908540cb420bc65d0cc21754298c0ef01dc03b4317c3be893b0ff21fe862b05c40b5a0c880b90555⟩,
⟨651,0x1bd7dd5edff6a62ae08003fc1ec0f2,77,0x88007e045c41b8c920e1c1c8845c089b0a3c325462e0ca4042803dc6400ca20ee2317c5d7035b1968219421f8bb5181e325c2300238189031f86068c51183231e86388c750a8e14fc29a853a0a702e5c1f0828b12ca271c54f093b125024cc298037e0ff41fe052c80080c3831b4648850c0b8816b41940327064a05c8297052a0a4a1a2819105df0b7a1554345866c⟩,
⟨993,0x2000eb07083781b80cd05002440c004c,9,0xc0516d22e9426785930dc01c883fc87f8⟩,
⟨1120,0x1ac8d4de5db28e11008003b81c20de06e032814009204801800920300100048018005,13,0xb71180e13cc5d38c920b2604ec0af051e18c8022401f8837⟩,
⟨2997,0x1bd7dd5ec935efac808003fc1f80fa075836c18208003d01d00b403c0180080024005,42,0x267821c16d22d046028c04174a2e902c9889b0e1c11801f0877411f43254652021401ee3200651077112ca1fe43fd07f8192214302e205ad14b200201910535181a314460c8c7a18e231f849d8a9e⟩,
⟨3087,0x1a6ed2007f426810007f83e81ee0f207583841b80db06082f00fc0730300104078005,39,0x32cc47b8c0b0c2e2ea841c8594044019605948ba516822fc85ed0b21180c30146020bee17da2fb029705300a620df819283280b821fe83fc0c560b8816b419101720a7414d447d0774⟩,
⟨3164,0xd20684f3cd97508003fc1f40f7077037814008703f01e4082039,20,0x18082b705f901ca0cb01cac34786991072298c61e8baa18440e4017583b803bc171062883f5⟩,
⟨3167,0xdbfe90063413408003fc1fa0f707903701b60c103f0180082039,51,0x302c5d5082f1082330862e0854181e1dd047d0ca412501fe43fd0c56185a1ec441b0c0d18a2306463d0c7118ea151c29d053f0a7014d400080080c3831b4648850c0b8816b41910328064e0c942ef85bd02e414b829505250aaa1a281f2077d⟩,
⟨3223,0x1babdbfe9bb48013408003fc1fa0fa07b83c81d60e106e036c18207e0308104072005,47,0x32cc1100658105e2ca45a08bf21642302c6030c0417542fb85f608411052330832a8c5c189e1dd02d608fa0a5c14c01bf032506501fe43fd07f818ac17102d687b1106c30346288c1902e4155429a8001064400201f2077d⟩,
⟨3237,0xdbfe9bb48013408003fc1fa0fa07b83c81d60de06e030414009203f0104072005,40,0xcb032cc5948bf2164230186020bee17d81cac42a0c22105e07706058baa1082330862e053006fc0c9419407f90ff431582e205ad0f6220d86068c51183205c82aa8001064400201f2077d⟩,
⟨3254,0x69bb48013408003fc1fa0fa07c83dc1e40eb06e02f012407302080f0072005,28,0x7100dc05948b21180c30105f70bec0e562150611082f03b80e306058baa10820df819407f918ac17102d6832202e4314460c83f5⟩,
⟨3237,0x37afb7fda9e90055c10007f83f41ee0f207003701b60c10500200082039,81,0x7d9090a1e6c27c0b4c04d2301810c8ade0c8c072860a0c920f0e217046387990b1c3294528045807ea09cc62f866c12140ed816d838b0e56298c1c8069917540ee062b068f187a0bac3d88836181a00040040c2203bc330865b077d07c814d430e0c6d192214302e20328064e0c942970928138e314460c8c7a18e231d42a3853a0a541a2829f85380a4a16b419105df0b7a1a2c0b90555⟩,
⟨3167,0x37afbabdbfed4f4802ae08003fc1e40db0608200082039,52,0xea0329461101de198432d864b8c5f138e19b0145853518a2306463d0c7118fc24ec54f077d176a0d6c13983e418ea151c29d053f0a7030b430e0c6d192214302e205ad06440ca019383250a5414942ef85bd0a6005c829705550d1424cc494068b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a16 : List (Nat × Nat) := [(651,0x1bd7dd5edff6a62ae08003fc1ec0f2),(993,0x2000eb07083781b80cd05002440c004c),(1120,0x1ac8d4de5db28e11008003b81c20de06e032814009204801800920300100048018005),(2997,0x1bd7dd5ec935efac808003fc1f80fa075836c18208003d01d00b403c0180080024005),(3087,0x1a6ed2007f426810007f83e81ee0f207583841b80db06082f00fc0730300104078005),(3164,0xd20684f3cd97508003fc1f40f7077037814008703f01e4082039),(3167,0x37afbabdbfed4f4802ae08003fc1e40db0608200082039),(3254,0x69bb48013408003fc1fa0fa07c83dc1e40eb06e02f012407302080f0072005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := Q7RupNew.carry 6 s15 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : Q7RupNew.checkCarry 6 s15 p16 a16 = true := by decide +kernel
def p17 : List Q7RupNew.Step := [
⟨3167,0x1bd7dd5edff6a62ae08003fc1e40db0608200082039,45,0xbf6181019605bd87900f3207cc11c01ea18b02eb862f83e607c814b81bf03280ff41fe02d6832202e419b06288c1918f431c463a85470a7414a8345053f0a7014942ef85bd18fc14c02aa8933127624a03458a9e⟩,
⟨3223,0x4001fe0fa07703701b60ca060827c0fc05a,7,0x2fd8604065816f61e403cc8768⟩,
⟨3237,0x6f5f757b7f18d04001fe0de06d830417c08003f01cc082038,86,0x2ca0ca403d0308865e0563185e33084178baa10a809005da825f06da1e6c6660c69041c0894110022410522d085f60ba416942b706028c0417e62fc832c0977138e27b854807f918ac30b43d88836181a14d400080080c3831b4648850c0b880c9c1928200175c32d011c0c9718fc14c054f07f80ff414b82d6832202e4314460c837e126624ec4940c7a18e231d42a3853a0a541a2829f85380a4a0ca02ef85bd⟩,
⟨3251,0x1bd7da9e9bb48010007f83dc1e40d606082fc12809204001cc08203c01c0080030005,64,0x1244180830b8cb317a02ca05ed0b21180c30146020ade15ba2b700e5068c090a20dc199015714b80af012f8c69138e27b82980325064e0ca02e087f90ff429643d88836181a00040040c7308aa114c22604501844314460c82ac038006684e70baa107231582e205ad064405c82ef85bd0d160df82988432⟩,
⟨3251,0x6f5f757b53d3769002000ff07d03dc1e40dc06b030417e09404902000e604101c0080030005,43,0x72856e868f180a30f45f682b410522970107020719660c9419387f90f6220d86068001001031cc229844c1844314460c82ac038006684e70baa107231582e205ad064405c82ef85bd0d160df82988432⟩,
⟨3268,0x1a6ed2004d01d60b40398104070005,8,0x41431a45318c560b8816b41910172⟩,
⟨3272,0xd646a6c23c0ff06f836c13c03e017808003e01a,5,0x12619240428463858e⟩,
⟨3272,0x6f5f757b7fda984001fe0f7079036c18208003f010407a038,64,0x196633341100839168232946640c0417d820a452e040c041c081c0f8898b139c14c43fc8c560c3831b4648850c0b880c9c1928535040031cc5d70cb40470325c63f0530153c1fe03fd052e0b5a0c880b90c5118320df8499893b125031e86388c750a8e14e8295068a0a7e14e029283280bbe16f42aa868b⟩,
⟨3251,0x1bd7dd5ed4f4dda4008003fc1f40f707903701ac0c105f824810007302080e003e005,21,0x72b196630886668839139c14c41bf0c560b8816b4191017218a230641000cc40bbe16f434589c7⟩,
⟨3274,0x1bd7dbfe9034260ff07b82000e606102080e003e019,9,0x1e8185e33084208ccd139c2a40298837e⟩,
⟨3275,0x1bd7dd5edff6a610007f83dc1c00b805b828013209404382000e606102f013c070020,29,0x603090a13e028f026917762f405f68c06180a2b7856e8cbc0bbc158c1ed0c2f198421045280a90125014c029887f90ff4177c2de868b⟩,
⟨3167,0xdebeeaf6ffb5315704001fe0f206d8304100041,88,0x17da2eec602826a1696158c3cd8cb806da097c1200baa19961cac3a80c221994324865208c711f416386528cb3199033303bc8cc418e62eb865a02000470325c62f8977138e27b8528053106fc1fe43fd07f818ac19b01458c2d0f6220d86068c51183231e86388c750a8e14e829f85380a6a0004004061c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a18fc14c02aa8933127624a03458a9e⟩,
⟨3237,0x37afa40d09e73c1800b605702b010007602080e006401f,12,0x14b8081c15e026204c80ab01200baa139c27b81000c73⟩,
⟨3251,0x15509c008203d,5,0xbb307161918105020e⟩,
⟨3237,0x1bd7dbfed4c2000ff07b836c180080039810407001f,79,0x30185828bd005b01a843ee86020d1c30f4242883705b80cc80ab836d14b80984660070e096417781ed0c2f198421046528cc4138e27b854805300a621fe43fd0c5614b21ec441b0c0d18a2306429a8001001018706368c910a1817102d68322064e0c940b9052e196621941000c73175c32d01bf0933127624a063d0c7118ea151c29d052a0d1414fc29c05250650177c2de868b⟩,
⟨3164,0xd20684f3cd97513804001fe0fa07b83b81b608703f01e4082039,11,0x31703a787990f0e31841c58c220720077849d8c51⟩,
⟨3164,0x37afb7fda984001fe0f707903701b60c004001f808201f,57,0x77a196c24f45d9838b18160e305d50841198431706528bae1968271c499837e0ff431583d88836181a314460c8c7a18e231d42a3853a0a7e14e029a8001001018706368c910a1817102d6832206500c9c19285df0b7a05c8297052a0a4a15543450cb310ca24ec494068b⟩,
⟨3237,0x1a6ece783ac16c036,7,0x2edc5d70bab17540ca062b0c8b⟩,
⟨3164,0x6f5f757b7fda98ab82000ff079036c100041,65,0x854105e1de8651020404c80e306528617107210c832c0bf317b62fb06028c0416842d04412038b0f321da0630823804723170659886518be27b829705310b821fe43fd07f80b8816b419101720cd80a2c6288c1918f431c463a85470a7414a8345053f0a7014942ef85bd18fc14c02aa8933127624a03458a9e⟩,
⟨3167,0x19e6ce783e41ee0f205e02e81700b605a829814009904b024810e0350190094030005,19,0x248816b072806e02c185940b21180e30146020adf15ba2b700e5068f187a0128155872b⟩,
⟨3256,0x3757a6ecf3673c2000fa07603701740b805702b014009904b025010e03d01b80d404e018,15,0x1a3c0e50c3d15ba0ad06028a5c17da31cc4148bae040c082c5da093b⟩,
⟨3167,0x37afbabd37679b2ea10007d03dc1e40ec07303701ac0c105d02d816a0ae056024810e07603a00f807003701a80c803e005,26,0x5708c0903942f7c3478617187a317c025017519701cac3ac075018440b300d081c0055806684e389ce0b8831440238779⟩,
⟨3256,0x4d00e803801a80c805a005,4,0x2ea01301030047⟩,
⟨3272,0xdebeeaf4dd97508003e81ee0f207583701ac0c105b02d412408703b01d007003501900bc03e005,10,0x11e0c5f194a0c9419383280b821fe42e20c19⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a17 : List (Nat × Nat) := [(3164,0x6f5f757b7fda98ab82000ff079036c100041),(3167,0x37afbabd37679b2ea10007d03dc1e40ec07303701ac0c105d02d816a0ae056024810e07603a00f807003701a80c803e005),(3223,0x4001fe0fa07703701b60ca060827c0fc05a),(3237,0x1a6ece783ac16c036),(3251,0x15509c008203d),(3256,0x4d00e803801a80c805a005),(3268,0x1a6ed2004d01d60b40398104070005),(3272,0xdebeeaf4dd97508003e81ee0f207583701ac0c105b02d412408703b01d007003501900bc03e005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := Q7RupNew.carry 6 s16 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : Q7RupNew.checkCarry 6 s16 p17 a17 = true := by decide +kernel
def p18 : List Q7RupNew.Step := [
⟨3274,0x1b7f18d05e02000ff07b836c1780b805b829010007e0398100070028,63,0x7a06110ca40ea023e821e065816982fc86030c04160a2c0c16b06910e1c12c82ef03da185e33083508841107224a029805310ff430b43d88836181a314429a8001001018706368c910a180ca019383250a5c320c61e8c1918f431c463a85470a7414a8345053f0a7014942e205ad0644177c2de8172⟩,
⟨3167,0x6f5f757a6ecba84001f40f707903ac1b80d606082d816a09204381d80e803801a80c803e005,16,0x175c31cc11f8a5c18be33206528325064e0ca02e087f90b88306465c09c7⟩,
⟨3272,0x1b7f18d05e02000ff07b836c1780b805b82000fc07302000e006a025,20,0x19940128155861c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a⟩,
⟨3272,0x1bd7dd5edfc63410007f83dc1e40db04001f8080038,80,0x3d03088652075011f410f032c0b4b17e430146020bed17d820a41058175199030bc6610825108220e462f89c7152014c41bf07f9185a1ec441b0c0d0a6a0004004023818a23064023838b0c3831b4648850c06500c9c1928779104831843c38c9718fc14c04998a9e0ff01fe8297043f127624a064185c40b5a0c880b90c7a18e231d42a3853a0a541a2829f85380a4a177c2de8555⟩,
⟨3274,0x1b7fcf365d42000ff07b830416e0b50438100072035,20,0x180c2b785a601ca08781a3c34c872b0ea030f461102e803b6330842088390b8831443bc83f5⟩,
⟨3275,0x3757b24d7b85f02000ff07d03e41ee0ee076036c1820be05e02e013209404402000fc07a03a0100078018,20,0x1900215065208f711f4073432c0ade17da2fc86030c0518082d305a58b4a087831f849d8750⟩,
⟨3279,0x3757b24d7b87042f810007d03e41ee0ec06e02f01700a004c825011008003d01d0078018,12,0x1900215065208f70ecc073456f0bed180c30145a60b4b⟩,
⟨2997,0x37afbabdbfed4c55c10007f83c81b6080,107,0x31101098c4219481d843b300e2039a08700f98b6b16a42b745a08c07180c30146020bef17dc2fb45f60854105e2ed4021814f106e1c4c1b68439199e2170665868f0e561d4061e8cc218440b981c681d9194a33281c783f519901de402388240716318411c0787192e320c21f8c5c18fc2a7849d8928126614c02df87f90ff41fe052c866c051630b43d88836181a314460c8c7a18e231d42a3853a0a7e14e029a8001001018706368c910a1817102d6832206500c9c19285df0b7a05c8297052a0a4a1554345068b⟩,
⟨3164,0x1b24d7bea734da11007c83641320900180080022005,8,0x11200fc0af870e19481d843b30043⟩,
⟨3272,0x6eac3f810007d03b01b607c,3,0x1e144148771⟩,
⟨2988,0x37afbabda9ec9038010007f83e81f20f706d83041780b8054825010207a0398100078018,66,0x2ca0bac194817a02cc8cc8174c2fb46030c0515bc2b740e68c5c029e121441b82380fb21c4c1b6879010b810e421e0965153c14c03fc8a59185a1d403478c220f6220d86068c51183231e86388c750a8e14e829f85380a6a0004004061c18da324428605c40b5a0c881940327064a177c2de868b02e414b82950525⟩,
⟨2988,0x37afbabdbfed4c2000ff07b836c1820b504081cc072035,71,0x12143ec859905b0329033f08f50ecc07280e68cc8160a2b785f68c06180a2d305a58bac0d1e1cac3a80c3d19843088173038d03b232941c78cca0ef224a049987f9185a1ec441b0c0d18a2306463d0c7118ea151c29d053f0a7014d400080080c3831b4648850c0b8816b41910328064e0c942ef85bd02e414b829505250d141a2c1fa83e8⟩,
⟨2988,0x37afbabdbfed4c2000ff07b836c18208103f01cc072035,18,0x3c28c97127a1e1c5d98c6110482eb021f83e8127624a029707fa0ff0177c2de868b⟩,
⟨2988,0x1bd7dd5edff6a610007f83dc1b608103f01cc072035,24,0x10823294661038c07ce320c5d605c40b5a0c882ef85bd02e431e86388c750a8e14e8295068a0d1614fc29c0525⟩,
⟨3164,0xdebedfc63410007f83dc1e40db0600204072034,48,0xef432d85318bae0f0a32d0661093d04720f9c5d98c611966320c43289c7127624a0499837e18ac18706368c910a1817102d6832206500c9c19285df0b7a05c8297053518f431c463a85470a7414a8345053f0a7014942aa838b⟩,
⟨2988,0xdebeeaf6ffb5308003fc1ee0f206d82040fc039,20,0xf0a325c49e87871766318421f83e818b80e2c5d6093b125014b83fd07f80bbe16f42aa868b⟩,
⟨3164,0x9c04c810007f83e81dc0db06503040fc05a,7,0x1e1464b893d0f0e2ecc630893b⟩,
⟨3275,0x6eaf649af706e836c102041,5,0x44219481dc43c20785⟩,
⟨3279,0x6eaf6ffb24d7be9bb48197515709c44c824e09b04001fe0fc07b83ac1b60c105c02d410e08103b00e006401f,33,0xc06174c2b782ca01ca0ecc1a3c39581c00fa430880cd0c14199a329441808410ee823e86610ca40b2e111c2210771127a31582e20c5118321090665843f⟩,
⟨3280,0x1babdbf87f02000fd07d03b01b80db05e02d4102041,5,0xcc2105e111c42a0cc8⟩,
⟨3281,0x6c934801fd09a04001fe0fa07b83c81d60dc06d830417807e039818008203c,24,0x181e329030e0328064e0c942970c2d18da324428605c40b5a0c880b90c7a18e231d42a3853a0a5414fc29c0525⟩,
⟨3279,0x37afbabdbf8c6855c10007f83dc1e40db0608204070034,79,0x1cac1c40c2206e033344178841198411046688b29164230186020bee17d833406678ccc175c32d011c0787192e332c3bc8c6904ec103421f8c5c071625dc4e389ce127624a0499853106fc1fe43fd07f818ac19b061687b1106c30346288c1918f431c463a85470a7414fc29c05350002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a18 : List (Nat × Nat) := [(2988,0xdebeeaf6ffb5308003fc1ee0f206d82040fc039),(2997,0x37afbabdbfed4c55c10007f83c81b6080),(3164,0x9c04c810007f83e81dc0db06503040fc05a),(3167,0x6f5f757a6ecba84001f40f707903ac1b80d606082d816a09204381d80e803801a80c803e005),(3272,0x6eac3f810007d03b01b607c),(3274,0x1b7fcf365d42000ff07b830416e0b50438100072035),(3275,0x6eaf649af706e836c102041),(3279,0x37afbabdbf8c6855c10007f83dc1e40db0608204070034),(3280,0x1babdbf87f02000fd07d03b01b80db05e02d4102041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := Q7RupNew.carry 6 s17 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : Q7RupNew.checkCarry 6 s17 p18 a18 = true := by decide +kernel
def p19 : List Q7RupNew.Step := [
⟨3087,0x6f5f757b7f18d04001fe0f7079036c18208103f0104070035,60,0x181e32904148441088e33084208bae18be32d011c0779192e31a4665840d138e24ec49409330a6014c41bf07f90ff41fe061687b1106c30346288c1918f431c463a85470a7414fc29c05350002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩,
⟨3281,0x8003fc1f40ee070836c1820be05e02e00fc040,7,0x30105a50bf2087819603ba08fa⟩,
⟨3281,0x6f5f757b7f18d04001fe0f707903701b60c104081f8070035,72,0x7a023841b8c220e181d4021e0b4b180a2fb4414855b0402166c6520cd119842094420883918be08e064b89770a6014c41bf07f914b230b43d88836181a314460c8c7a18e231d42a3853a0a7e14e029a80010010011c30e0c6d192214302e205ad06440ca0193832502e414a8292868a0ef2209062e043f181e1fe03fd05df0b7a14b82aa8928⟩,
⟨3087,0x37afbabdbfed4c55c10007f83c81b60c1,70,0x6038bd1169a180821c87ec0fb230f4413804a198412140ba859b0b32314c6520771127a1e103c2822819a21de44120c5c087e303c0238ccf138e24ec494053006fc1fe43fd07f80c380ca019383250a5c30b46368c910a1817102d6832202e4306463d0c7118ea151c29d052a0d1414fc29c05250bbe16f42aa868b17582ed4145866c⟩,
⟨3164,0x1bd7dd5edff6a79e613804001fe0f7079037016a0920408184082038,66,0x611008e0e56158c39406230fd81f7c61e8370009400101558b2917c22c840ba8047180c3014602038b105e21045f70bed17d81de85d98cc2090a20a43b8864608821100101844212ee271c298037e0ff218706368c910a1817102d6832206500c9c19285df0b7a05c8297052a0a4a15543450c51196624ec494068b⟩,
⟨3279,0x6eac2000fa07c83c81d80de06e036c1940bc05d02e016c0b505201f00b4032,14,0x394022006e02ca45a08b21180c30105f70bec105e20a43b88535⟩,
⟨3281,0x8682000ff07d03b81bc0dc06d83281800ba05b02b80fc05a,7,0x107021907680cb02d045f90b44⟩,
⟨3279,0x1babda9e5db28e11008003fc1f40f907b83c81dc0ec06f03701b60ca06002f01740b805a82b81520a404081f80b40410190048018008,17,0x8902a020dc28f071c06da180c3010bce180833443f60485088a333c4208535⟩,
⟨3282,0x8682000ff07d03dc1dc0de06e036c1940c005d02b80fc05a,4,0x107219606688bf2⟩,
⟨3279,0x1bd7dd5ed4f3cd9cfca384001fe0fa07c83dc1e40ee07603781b80db06503001780ba05a82b810207e03a016808203801a80c8024005,16,0x199e1f7c61e804a000800241558175008e25944e38c0d18a232cc432893b⟩,
⟨3279,0x1bd7dd5edff6a610007f83dc1e40db06002f010207e,59,0xe2c5d98ccf127a3340298037e14b20020661044719902fb06020cd211f4329062e0c69196624ec30e0325138e21945d60c190a6a332c6168c6d192214303fc07fa06500c9c29707f91250320c2e205ad064405c863d0c7118ea151c29d052a0d1414fc29c05250bbe16f42aa868b⟩,
⟨2988,0x1bd7dd5edff6a62ae08003fc1e40db,77,0x8e008c05400208c22106e1c383b305630e4c22842ca0593044e333c2428cc2088a111c6640bec1748301066908fa194831706348ccb1966320c4328c0f17582ed46068c51183231e86388c750a8e14fc61685350a7414e04bb89c7127624a03fc87fa0ff02964004061c18da324428605c40b5a0ca0193832502e414b829505250d140c882ef85bd0aaa1a2c336028b⟩,
⟨2997,0x1babda9ec935eb9e615509c026810007c83d01bc0dc06d035417a0b504081cc082037,44,0xc462f883f60c06187a2e98025059402ea239c1c603a7008e12142b3038b088a11085d98771127a1de8113853006fc18706368c910a1817102d6832206500c9c19285df0b7a1a2c0b9052e0a541494659862a⟩,
⟨3087,0x9c03c213408003e81f20f707a03c81e20ee07603901c20dc06a82f01740b605a81d00e005401e00e0064014,27,0xaac0ba87280716212c5d98603127a31dc42a037017a22c685f68b5116502c846038c0518082e9c5d28ba4127614cc39708e7⟩,
⟨3275,0x6f5f4dda13cdc65d45540e105d02d814207a03b0104070032,8,0x175c333465a0c2204701d443b989ce⟩,
⟨3087,0x1bd7dd5edff6a627008003fc1f20f707903781b80da05a8204082038,64,0x716011c5d98c0f090a24f4222885410522fb46028ba50b28332c473856618b824cc298053106fc16fc3fc87fa18ac18701940327064a32cc2998c51176a31c86528841183231e86388c9a0a7e32705cb852e0a4a32582a388ef0a5431b4648850c0b8816b419101720bbe16f42aa868a127624a034589c7⟩,
⟨2997,0xdebeeaf6ffb5313804001fe0f907b83c81bc0dc06d02d4102041,50,0x5d70cb6196824f411c8bb318c20e2c1c60c0f176a31c84e3893306fc18701940327064a32cc49d8928192c14cc29f8c9c18da324428605251832329463d0c711934151c477852a172e14b834508410b8816b419101720bbe16f42aa868b⟩,
⟨2997,0x6f5f757b7fda989c02000ff07c83dc1e40de06e0368102041,39,0x2edc5320bae0718302c6348bb5194a322c63d0c711934151c42088ef138e18706368c910a1817102d6832206500c9c19285df0b7a05c82950525172e14b82aa868a196624ec494068b⟩,
⟨2997,0x6f5f757b7fda984001fe0f707903781b80da06002040fc041,47,0x16503b98566193614fc46f05370c2e107041c84320cb02e945f90bda168830146020bed17d820a4220844719842ed443289280d1414942970531064e0ca02e087f90ff431b4648850c0b8816b419101720bbe16f42aa868b⟩,
⟨3087,0x6eaf6fe31a08003fc1f00f707903781b80da06082040fc041,39,0x159864d85940a7e237829b8617089820e432c0ba517e42f686028c0417da2fb04148441088e3308494068a0a4a14b829885c10ff21fe86368c910a1817102d6832202e4177c2de8555⟩,
⟨3279,0xfe84d01e80f205e02e81700b605a825012407401e00e0064005,12,0x2ea011c15583880e500dc05948b21180c30105f70bec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a19 : List (Nat × Nat) := [(2988,0x1bd7dd5edff6a62ae08003fc1e40db),(2997,0x6f5f757b7fda984001fe0f707903781b80da06002040fc041),(3087,0x6eaf6fe31a08003fc1f00f707903781b80da06082040fc041),(3164,0x1bd7dd5edff6a79e613804001fe0f7079037016a0920408184082038),(3275,0x6f5f4dda13cdc65d45540e105d02d814207a03b0104070032),(3279,0xfe84d01e80f205e02e81700b605a825012407401e00e0064005),(3281,0x8682000ff07d03b81bc0dc06d83281800ba05b02b80fc05a),(3282,0x8682000ff07d03dc1dc0de06e036c1940c005d02b80fc05a)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := Q7RupNew.carry 6 s18 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : Q7RupNew.checkCarry 6 s18 p19 a19 = true := by decide +kernel
def p20 : List Q7RupNew.Step := [
⟨2997,0x37afbabdbfed4c2000ff07b83c81bc0dc06d02040fc041,69,0x60108a031dc32c0bd116342d445f90c07180a30105d38ba5174816504738774090a159822284421052333c639072e104e1de4634853318f414fc6388c96193832682a3884111de303c20683e8176a271c494053006fc16fc3fc87fa0c3831b4648850c0b8816b41910328064e0c942ef85bd02e414a82928b970a5c1554345068b⟩,
⟨3087,0x1bd7dd5edff6a62ae08003fc1f20f206e0304102041,89,0xbd00c0430183f607d915bc1f480e78c1418440e2c0d08c5f04701e1c3cd08e70ee812142b30597127a111422108541052333c0e00c720e5c209c3bc819a18d2103422c042407d0271c4e709280a6014c41bf07f90ff432583d88836181a314460c85330a7e327000080080c3831b4648850c06500c9c1928525106032944208c7a18e232682a388df176a19b0145852a172e2eb0297068a0b8816b419101720bbe16f42aa868b⟩,
⟨3280,0x37afa6ecdc65d45540c005d02d815c0ac04f01e80ec07402080dc064005,21,0x2bc14b80ab01300c7319700e305d7038b048032d01000c6104701e1c4e389ce13dc17106598865⟩,
⟨3087,0xdebeeaf6ffb5315704001fe0f90790370102041,56,0x71831701c58c8e1766191822105660f3433404328c0f194a21044e3893b125024cc298053106fc18701940327064a3258299853f193831b4648850c0b8816b419101720a4a314460c8c7a18e232682a388df176a19b0145852a172e2eb0297068a0bbe16f42aa868b⟩,
⟨3164,0x37afa14ce7e51c5582aa0d4030016e0b505702b013c09204381d0082038019007c024005,8,0x47a297063a0cb807162ecc43289c7⟩,
⟨2997,0x6f5f757b7fda98ab82000ff0790370102041,84,0x167231dc4670c6818b831cc5d7061719682d485820bda047030186028c0418e41cb83cd0bee17da2fb06470566090a20a432303e7088211102238cc2181e1ec441b0c0d18a230642998c7a0a7e31c464b0c9c1934151c46f8bb5138e24ec49409330a6014c41bf05bf0b821fe40008a59001018706368c910a1817102d68328064e0c940b9052a0a4a0c882ef85bd0cd80a2c5cb8bac0a5c1554345068b⟩,
⟨3087,0x3757b24d6383741b408103c81680a8041,8,0x1936159829f87860f061dc42208447⟩,
⟨2997,0x37afbabdbfed4c55c10007f83c8102041,31,0x11082b307710f041e0c29f8c961938151c4778cc2181e2ed4292852a18da324428605c40b5a0c880b905df0b7a0a2c5cb8bac0a5c1554345068b⟩,
⟨3087,0x69b84c81b409a03e41e80eb06a83041780b203980f0070005,9,0x388104e1cb86378c690b8816b41910172⟩,
⟨3087,0xd370ab426810007e83e81f20f207583541820b60398104078005,43,0x1a3c0e687630ea01cb061e8c2205d207701fa8c0f06e02ca456e8b21180c30146020bee17da2fb042a0c360efa11601bf03280ff232942e205ad0f6220d86068c51183205c82998001064400203c188ea⟩,
⟨3186,0x6f5f4dc27008003fc1fa0fa07c83dc1e40eb06e02480f407302080f0072005,20,0xef432d85318bae196808e4630838b0718271c49d837e0650315865288410b8816b41910172⟩,
⟨3188,0x37afbabd3704001fe0fa07c83dc1e40eb06a82000fa07a0398184082005,32,0x18e62eb852e03bb061409901308cc018e4219460786550f06100c6400219041c271c4f70a9e0a600c9419383280a66329442085c40b5a0c880b90203⟩,
⟨3191,0xdebe9b855810007f83f41f40f907b83c81d60dc060024810007a0398104040005,26,0x6398bae14b80eec65c026419800e2c6390bb3196621944e389ee127614c01bf0325064e0ca065288410b8816b41910172⟩,
⟨3283,0x69b83fa13407c83d01e40eb06a83041780b603980f0070005,12,0x199e209c3970c690a600df819405c40b5a0c880b90533⟩,
⟨3284,0x1a6ed098aa83680f907a03541820bc05d02c808203d,7,0xe20413872e14c62eb81050bb4⟩,
⟨3188,0x1bd7dd5e9b82000ff07d03e41ee0f2075835410007a0398184082005,51,0x1a3c0e687630ea01cb061e8c2205d207701fa8cd319a81df463b837016522b745908c06180a30105f70bed17d820a447507830ee2191863a0203138e24ec1bf03280ff2315865288410b8816b43d88836181a314460c81720a6600041910008⟩,
⟨3191,0x37afa6e08003fc1fa0fa07c83dc1e40eb070835418207a0398180082005,38,0x5d70cb4196c08e0669879a19a816501b80b29174a2c846030c0518082fb85f68bec10a81dd03be89c712760df819407f918ac17102d6832202e421042998c5118321e0847388ea⟩,
⟨3186,0x1bd7d3704001fe0fd07d03e41ee0f207583841aa07a0398180082005,35,0x2fc0604085417501de82ca0c690ee61e686390cb319a0219463b88ea138e24ec298053106fc0c9419383280ff214cc65288410b8816b4191017218a230643c108e7⟩,
⟨3191,0x1bd7d3766e32ea2ac08003fc1f40ee07083701b00c005d02d815c0ac04001f80f407603a018008203c01b80c8040005,16,0xcb02fc82190c0404c82e901c6059407161dcc3cd0bb319a021944f7093b⟩,
⟨3254,0xf084d01e80f205e02e81700b605a825012407401e00e0064014,11,0x5d415583880e500dc05940b21180a30105d28ba4⟩,
⟨3280,0x1ac8d4de6e32eb9470f004782000ff07083701b00cd05002480c004101b8080034012,13,0x1170214090041b8c9204701c88464079a0b1c16442ca0c0d⟩,
⟨3254,0x34dc1e109a03e41e40eb06a830416c07301e00e0028005,14,0x65b082710561cb83bc8c690a600df819405c40b5a0c880b90533⟩,
⟨3186,0xdebeeaf64810007f83e81f20f707903ac1b408003f01e80e6041,70,0x34781cd0e5830f461102e903b80fd465b0ade180c2e98668077418ee325410a0187040807c8651020e0ee224f463908e70f04159863a07b1106c30346288ca5183214cc63d053f18e2325864e0c9a0a8e2104477898b138e2a78298053106fc1fe80008a59001018706368c910a1817102d68328064e0c940b9052a0a4a0c885cb852e⟩,
⟨3188,0x1b7fd926bd7591a9bcdc65d43c011008003fc1be0dc06d03541400900300168082039018008002200c,10,0x7081170a3c324811c059111901e686618566⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a20 : List (Nat × Nat) := [(2997,0x37afbabdbfed4c55c10007f83c8102041),(3087,0xd370ab426810007e83e81f20f207583541820b60398104078005),(3164,0x37afa14ce7e51c5582aa0d4030016e0b505702b013c09204381d0082038019007c024005),(3186,0xdebeeaf64810007f83e81f20f707903ac1b408003f01e80e6041),(3188,0x1b7fd926bd7591a9bcdc65d43c011008003fc1be0dc06d03541400900300168082039018008002200c),(3280,0x1ac8d4de6e32eb9470f004782000ff07083701b00cd05002480c004101b8080034012),(3283,0x69b83fa13407c83d01e40eb06a83041780b603980f0070005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := Q7RupNew.carry 6 s19 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : Q7RupNew.checkCarry 6 s19 p20 a20 = true := by decide +kernel
def p21 : List Q7RupNew.Step := [
⟨3188,0x6f5f757b7f18d07f03c010007f837c1b80da06a82f016a0a004802000e604101e00e4060020,42,0x4160854190031d04b28a9e125024cc29807f9192c010c41b853314b200206068c51183231e86388c9a0a8e14dc5cb861c18da324428605c40b5a0c881940327064a177c2de81720a5c14a8292868a⟩,
⟨3188,0x6f5f757b7f18d04001fe0f707903681aa0c104001f8082039,79,0x32883c1821a18e81c4c3cd877906de19601d78ba616982fb45f90b2d164230186028c0415bc2b7456e01ca0d421a3c41c86990ea01cb061e8ca518440bac1dc01de06b609cc1f203f5153c14c01bf07fa198431c849989280f6220d86068c51183231e86388c9a0a8e14dc5cb85330002002030e0c6d192214302e205ad06440ca019383250bbe16f40b9052e0a5414942aa868a⟩,
⟨3191,0xdd585f01ba0d504001e80e8041,5,0x20e19441dc43c1821a⟩,
⟨3254,0x37afbabd37684f371975ca384001f40f807b83c81d80e607203701b00d506483041740ac04381d80d205402080f4024005,47,0xf4611083719781c4c22502d801921a4401e02880f940aac1c40387104a11f830b8b3916522be45820add17b430186028c040e5c2fb85f68bec1058298c4148771175c08281070bb4042003d80c3093b0a6e14cc60685de⟩,
⟨3284,0x3649af5cdc65d41b40c105081e40b4059,5,0x1e8184415983a80774⟩,
⟨3285,0x1bd7dd5ed4f5901e108003fc1f40e807083541920c105f02e016a0a004001f80f407302080f0070020,51,0x2150416040818f629706398bae047a32d012f823806da1e683cd88290cb02d385e88bed17e430206038c0518082ea05d38ba5174827b849d837e064a0c9c19407f90ff417102d6832202e4314460c8c7a18e2177c2de868b18ee14c054f0779⟩,
⟨3286,0x36a7ac8d4de5db28e11007083441920920208064024005,12,0x11200f40ad8045106e121464a871f1142226c28f01d2⟩,
⟨3285,0xdebeeaf6a7b2408003fc1f40f707903681aa0c104001f80f40790398104070019,66,0x66a88251072185c5ed0c041748164466b056603d007484b285de18d232d838704b20ac60f6863b8530153c1ec441b0c0d0a6600046390a59001031583fc85c10b7e14c430e0328064e0c9429289c719a830bc5480c51183231e86388c9a172e32582a385370a5431b4648850c0b8816b419105df0b7a1a2c0b9052e⟩,
⟨3287,0x1b24d7aeb2353621e0f004001fe0eb06f83701b40d806482f014009404901800b4005,8,0x8a319464a871f11361e682c88566⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a21 : List (Nat × Nat) := [(3188,0x6f5f757b7f18d04001fe0f707903681aa0c104001f8082039),(3191,0xdd585f01ba0d504001e80e8041),(3254,0x37afbabd37684f371975ca384001f40f807b83c81d80e607203701b00d506483041740ac04381d80d205402080f4024005),(3284,0x3649af5cdc65d41b40c105081e40b4059),(3285,0xdebeeaf6a7b2408003fc1f40f707903681aa0c104001f80f40790398104070019),(3286,0x36a7ac8d4de5db28e11007083441920920208064024005),(3287,0x1b24d7aeb2353621e0f004001fe0eb06f83701b40d806482f014009404901800b4005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := Q7RupNew.carry 6 s20 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : Q7RupNew.checkCarry 6 s20 p21 a21 = true := by decide +kernel
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x2eea66b404580150112004c04388c1318e004400580840012020800680010100001c03f007c00f4001403c9287250a4a0c940927f17ee000c689807600e601c4037806d00d601a4033985932062e1c61c806525a64b4496792cd1a7a018c95792ad25564aa4953806000bc033402e14b500b601d402c0056 else (if page<2 then 0x2aba556caac94ad295634fc06580c9018e031406180c1017e02f405d80b9016e02d47b180b2016002b805600aa335e61e405400a601480288050009e323a607ccc499a731a6605cc6f999f2ee65dc4c4c9971003a633c04e009a0130025804a0092318a62fcccc999d0122006c0478019011a005ccb698b9 else 0x2480488090011e31ae047008d0118022c045008918c902200438086010a021004180820102006a040007f00fc01f403e007b003301e800c407900f001dc03b0075002f005a03a001580e601c800a407100e001bc009c01280dc0046036806c002101ac0350069001f01a24a4c948928f251a4a2c94480cf)) else (if page<4 then 0x35206980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013f027a04ec09c8137026804c8098012e025804a80940126 else (if page<5 then 0x3ca07840f101df03b80768c6581d903ae559cab295632ac2557c0ea189503a407400e701cc039407249a8934f26124c1c9829303038a4c0497f92fd25324a5c94a81c6038407040df803f037a06ec0dc803d007600e401b94b3036a06cc0d881ad268e4d149a192fb25f206bc0d592f725ea4bcc97892b1 else 0x4b2095c12a025204a00938126024a048809081200053001e08f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085c9ae935b26b24d5c9aa935304280848108020e0418082810481ef040c0810101020003fc07f00fd01f803ec07b40fa81eb03e607c40f481e7))) else (if page<9 then (if page<7 then 0x5aa0b4ccd082d1059e0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a8c15082a4053e0a7483f8298052c0a501490290051c0a301450288050c0a10141828104fe09f413d827926320b74837827704e809c8138026e04d809a8134026604c8098812e825b else (if page<8 then 0x61e0c941918321061a0c78185831c06340c6018b031406240c40184830706060c1018082fe05f857b417c957d2ade55b4ab5956905ee4ed49d993b1275e4eb49d582f405e40bc017702ec05d40bec1ff82e805ce0b9417182e105be011c0228043008241b414d8b5b05b250ec9e193c1277e4ef416d82d7 else 0x7240e401c7038c07140e201c30384070462bc02484d907020dfc1be837b06f20dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cdca27944d28965124a2393b706680cc8198032e06580ca81940327)) else (if page<11 then (if page<10 then 0x7ea0fcc1ef83f007ba0fb81f603db07b2561cac295832b0255fc1eb945b28b2515ca2a945328a20f549b4936726ca4d8c9b0935f07a60f401e703cc07940f201e303c407840f001df03bc33560ee81dc03b607680ec81d803ae07580ea81d383a50750666c1d183a1312e61141cf039c07340e601cb0394 else 0x96c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc65a4c58847c08f411e02018476080211d02391883304611c4237046c08d411a0233046408c4118022f045c08b4116022b045407ce0f941fe83fb07f20f8c1fb83e1) else (if page<12 then 0xa48148829005010a3c147028d05180a2a144c288850f036e1434a39947128de5184a2f945d0a14142020584fe09f8102427d04f809ec13d027904f009dc13b020384ea09d0101427304e409c4138026f04dc09b4135caf595e909a8134826804ce0998132826404c60988130826004be330212f025d04b8 else 0xb2e16542c985910b1c16302c505880b0c16102c105800afa15ec2bf05790aec15d02b905700adc15b02b505680aca141c2b185610abe15742ad94b1295e51eca3c947728ea183c2ac05570aaa154c2a8854f0a9815282a405460a8815082a0053e0a7814e429b853a0a6a14c8298052e0a5814a82940526)))) else (if page<19 then (if page<16 then (if page<14 then 0xcc652eca5c860c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db187b0b6a33ac2d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd8599 else (if page<15 then 0xd181a2831186880c421a18342061f0d04187462894c1297e52f433f96152c26576caec95d70cf819e833c06760ce819ccc5e98f70ce0186c337066c0cd419a033304110c32103c30b840d0c2a199030986110ace52dc98d86e30cc25754ae995d12b9e573432f065c0cb4196032b93bb27724d349a59349 else 0x2e6e1bfc37e862d0c561be837c06f60de81bc837806ee0dd81ba837406e60dc84b5437086df0dba665c36d86d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2e092412386940c4a1a48348068e)) else (if page<17 then 0x2e76652c3b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e58105c395041508261c90391017502e61c80cca871e0e381c6838c07160d025324a6394c50e241c40387070c0e141c2038307040e041c0038a9739 else (if page<18 then 0xfa81f48cc398f10fa063a4c7687ce0f981f28c6c87c80f8c1f1084087c00f7c1ef03dd07b80f6c5db43da07b230be1ec03d707ac0c4e1ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed838acbab9755 else 0x83e659c40d041d103020583fb88132c4e5894b11962110206404ca2880e1018202840408060c52194cbb786351008200840006330ffc1ff03fd18210c621fe0bb4841b0c5e10643b5975d2eb637143fa961f2c3a586cb0c96170fe41fc03f707ec00965d7c6e187eb0fd01f983f207de0fb81f683ec07d6))) else (if page<22 then (if page<20 then 0x11182228444088611082208440087e32326444c86990710f421e0c8a887610e821c843818a910dc21b0435086810cc2194431086010bc217042d085810ac21504290850109c21304250848108c21144210840107c20f041d0838106c20d04190830105c20b021098a7105420a041308241044208040f081c else (if page<21 then 0xcaa241c482890312021c9c47f08fd11f623e447b88f511e623c447708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1166232846408c6118622fc45e88c5117422e045808ae115822a845408a611482288450089e1138226844c089611285dac4490890111c6074c7798e5 else 0x130025f84be097a2e5a25dc4ba897312e225b84b6096a12d025984b2096212c025784ae095a12b064244ab095412a425404a7094c1294252043e89471c3a25104a10940127c24f049d0938126c24d04998931125e24b44958929124e24904910920123c247048d0918122c24504890910121c243045a8909)) else (if page<24 then (if page<23 then 0x13c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d821489b4084e109421189b2136026b84d609aa135026984d209a33256649c4d0099e311226704cd0998132c26503e18993288a510ca20943f287a387cc7089910c6e263c4c6898b131026184c20982 else 0x856291c5228a801486290453f0a7d2cee59d4b3996352c6629e851e8a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a2ec220543f18a16142828485080a0e141828285040a071408280850009fe13f827e84fc09f613e827c84f809ee13d864a4c9289eb13d027984f209e2) else (if page<25 then 0x2e6225e456596f72dea5a1cb429683334a668cc48992f15902b34b9a8ac715882b085600abe15782ae855c0ab615682ac85580aae155866a4c238aa8154c2a905510aa0153c2a7054d8a9814aa2a5854a0a53152429445278a90149a2a3854696812cfe59f4b3d967915142a245430a4b15082a082168a49 else 0x16482c88590199331a22c7858e8b1a16302c5858a0b1216202c385860b0a16102c185828b0216002bf857e0afa15f02bd821a8af415e42bc05770aec15d42ba05730ae415c45ddc570043315bc2b705968adb15b25c04b7f96fd2df65be456b0a5f15a82b485680a5d14b62b382188a59085e295cb979733))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0x17382dcc5b88b9a16de2e605cb972b2e525c9cb92971716da2e505b58b6917242d9c5b08b9016be2d745c70b8d2e2a5c4cb88970f2e1a140ca429483290251fca3e850516b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb8c5d994932862ca85940b26 else (if page<28 then 0x1c5a3ee4604924f244630186020c0218002ff85fe0bfb17e82fc85f80bee17d82fac5f40be617c82f885f00bdf17b82f685ec0bd617a82f485e80bce30322f345e50bc8178c2f105e10bc10c7a2dec31d8639177c2ef45dd0bb8176c2ed05d90bb0175c2eb45d50ba8174c2e905d10ba016f22e785bb8b75 else 0x18d031986320c6218c0317062d0c5818ac317c62a8c5231f66614cbf8c4e189831286240c46188862ac6218c40187c30f061d0c36186830c86180c2e185a30a86140c26184830886108c6b183c307060d0c18182c63f460a985b32aa29945318a6115565d8c8da97651fb6304c6088c0e181830284858fb7)) else (if page<30 then 0x19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e8cc69913196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c3230771998f20a649a46441991190c32106410c8018fc48bc645926718f831e863c0c7618e831c86380c6e else (if page<31 then 0x1acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306808d4a1a9035186a20d421a8033fc69d0cfd1a7034d869a0d321a6065e40278cfb1a5c33e46960d2a19ee34a06930d24009a33d46910cf31a4034786788d1c1a3434606778ced2952529ca5294a3290e33a465c8ce719c833886700cde else 0xa2097c6de0dba1b7036dcad495a72b4a568cad086451a12190c320863f1a0e01546828d031b6a572cae495c72b8a56ac6d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d68))) else (if page<35 then (if page<33 then 0x1c7438e071b0e341c6438c07170e281c4c38907110e1b1c3238801f482611c2e38547090e101c1c38307050e081c0c38107010e011bfe37f46fd8df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc377021f8dda1bb037586ea0dd21ba010f46e78dc91b9a372c21d8439086e37046e30dbf else (if page<34 then 0x1d323a5c74a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce0111c7378e6d1cd6111472e8e681ccc39907310e601cbc110c2208e591cb4395c72a0e521ca028fc5358a6914ce34446878d0d1a1629b4b18962f2c5a58acb148e4c1c9439207230e441c84390071f0e3c else 0x1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407738ee51e1c11347708edf1dba112c76d8ed31db23b5c2248ed11da83b3c7660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987518ea11d483a7c74e8e9b)) else (if page<37 then (if page<36 then 0x116e2d8c1f58fb41f643ec07d70fac1f543ea07d30fa41f463e847cf8f9d1f343e607cb0f941f243e3c7c68f901f163e207c30f841f043e007bf0f7c1ef63de47bb8f751ee43dc07b68f6b1edc3da47b30f601ebc3d707ad0f581eac3d507a90f501e9811447a50f481e8c3d107748f42089e3d0079f0f3c else 0x207040d881a1032206040b8816102a2050409881210222040407880e101a2030193c80b1014202440408070fe72018193480510081fca40187f190040c9640088000ffe1ff83fe87778fe11dda19247758fdf1ff03f743238fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0b65) else (if page<38 then 0x1df642a885410a60ca242908510fef21403be47f68ef7213c427084d1098212c42508491090211c42308451088210c4210841107c20f441e083b107432ea41c8838106a20d04198832106220c0417882e105a20b0415882a0ef51de63bc4828104e2098412882410471fd63fa48221042208040f881e103a else 0x224c44908911120223c447088d1118222c44508891110221c44348859109220e4414881910021fc43f087d10f821ec43d087910f021dc43b087510e821cc621487210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b88560453)))) else (if page<45 then (if page<42 then (if page<40 then 0x233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e87818f011dfe3bf48bc117622e845c88b8116e1fe245b48b5916922cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08999131225e44b48959129 else (if page<41 then 0x2418482890412062408480890011fe23f847e878691f823ec29e4bac91c523e83c2c8e18f09238247c88f811ee23d847a88f411e623c847888f011de14ee47708ed11bf23b029d48de91d62376475053991d223a03c1c8dc8f0514e246dc8e70e4f14de46c88d811ae235846a88d411a6234846888d0119e else 0x239a472c8e4851724c84988930125e24b8496892c125624a84948926124a3066530c50c98ad1fee2e2c7fa8ff3249049189221242248048f891e123a170a48b491c0b83245648d891492341702489c9190b7f244a48c08e38b7d1e9e5c2cb8497072e0a5c0c910121e2438486890c121624284848908120e)) else (if page<43 then 0x266c4cd09991330265c4cb09951328264c4c909911320263c4c7098b131426244c40987130c26144bb897612ea25d04b9897212e225c04b7896e12da25b04b5896512c8258c4b1096112c0257c4af095d12b8256c4ad095912a425444a8094f129c253449f093d125124f049d893a127224e049b8936126a else (if page<44 then 0x27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b51340267c4cf099d1338 else 0x29c45380a6f14dc29b45360a6b14d429a45340a6714cc29945280a4f149c29345260a4b149429245240a47148c29145220a36146a28d05198a321462287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa))) else (if page<48 then (if page<46 then 0x2af455e0abb15742ae455c0aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e4 else (if page<47 then 0x2ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af315e42bc45780aef15dc2b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b3c5670acd15982b2c5650ac915902b1c5630ac51588 else 0x2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c1656)) else (if page<50 then (if page<49 then 0x2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9117202e3c5c70b8d17182de45bc0b7716ec else 0x30cc6190bb3986230c06158c2a185230a06138c26184a30906108c20183e307860e8c1c1836306860c0c1718c33058609cc15182830246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc) else (if page<51 then 0x31466174c0d8b891eca31b4d2c0bf934986918c4d98b30fc268603949a143418609468b997b32e665ac68a995f32ae653cc90996532c26564ca8996332b6646cc9e9935325a643cc79993f326e64c4c75993931fe62d8c5a18a0313c6270c47188c31146200c3f187c30ec61d0c39187030dc61b0c351868 else 0x3316660ccbe9b2c32ee65bcc49995d32a66534ca3994135f064ecc9998f931c6636cc7a991f3246645cc43990b320a639cc6a98cd31826294c6e9815)))))) else 0; (w >>> (15*(i%64))) &&& 32767
theorem outRefEq : outRef = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank).symm
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738) i
def newAt (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<55 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0xce0ce0ce0029ce000201f01e01d01c01b01a01901400ece0ce0ce0003ce0ce07ee1747ff7a179748b2351ce1cd1cc1cb1181141131121110ab0a40a209c09b09909609209108f08c08805304604404203c03a03617303103503302e02a022030 else (if page<2 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce008708000607907807707607507407307207107006f06ece0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce004704504303d03b039ce0ce0ce0 else 0xce0ce0ce0ce0ce0418417ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce00cc0cb0ca0c90c8ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)) else (if page<4 then 0xce0ce0ce0ce0ce014514314215014614414114013fce013e13cce0ce0138137ce0ce0ce0ce0ce0ce012ace0123ce011a1191171161152f310f10e10d10610c1050ffce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else (if page<5 then 0x19319219119018cce0ce0ce0ce0ce0ce0ce0ce0ce0ce08307fe18118017f17ece0ce0ce0ce0ce0ce03c63c5ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce015ece0ce0ce0ce0ce0ce0151ce0ce0ce0ce0 else 0xce0ce01d61e91e3ce0ce0ce0ce0ce0ce0ce01d31d21d11d01cf18e1c11c71c01bf1be1bc1bbce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce01a61a51a31a21c9ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0195194))) else (if page<9 then (if page<7 then 0x23223123022fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce020ece0ce0ce0ce0ce0ce0ce02001fe1fd1fcce0ce0ce0ce0ce0ce0ce0ce01ff1fb1f91f11f0ce01ef1ed else (if page<8 then 0x1d528528428328127f27ece0ce0ce08fd83128728628228027d27b27827727126a263ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce024d24c249248ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0233 else 0xce0ce0ce0ce0ce0ce0ce0296ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce09808ca8c38a68a289d86a86685e85d81180a8058048036656586456436015ff5a95a75a65a54c94bf4bc49c49a41e41c41b39c39a3982e92e62dd2da29d29b)) else (if page<11 then (if page<10 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce02342d2ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0333332330ce0ce0ce0ce0ce0ce0ce0ce0393327325324323322321ce0318317316315314ce0ce0ce0ce0ce0ce0ce0ce0ce0ce030a309307ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0a7c2f72f62f52f42f2ce0ce032669c6a22fc) else (if page<12 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce034fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce034134033f33e33d33cce0ce0ce0ce0ce0ce0ce0ce0 else 0x3b1ce0ce0ce0ce0ce03a6ce0ce0ce0ce0ce0ce0ce037f38fce0ce0ce0ce038553f4aa97b92e92691f9169117f47f27f17f06d76d56d45874a84a449f49b3fc3fb4ab4633c33bd3bb3b83b63a239b39939739539431ace0ce0ce0ce0ce0ce0ce0)))) else (if page<20 then (if page<16 then (if page<14 then 0x3fe3fdce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce03903ed3ec3eb3e9ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce03c7ce0ce0ce0ce0ce0ce0ce0ce0ce0ce040f else (if page<15 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0499ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0cb153ace0ce0ce0ce0ce0ce0ce0ce0401ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0ce0ce0ce04b9495ce0ce0ce0ce0488ce0ce0ce05ddcb3ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0591ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)) else (if page<18 then (if page<17 then 0xce0561ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce04e6ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce04d6ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce05de4b8ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0538537536535534533532ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce051851b03851a519ce0ce08ff54151fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0) else (if page<19 then 0xce0ce0ce063e57a579578577ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0560ce0ce0ce0ce0ce0ce0ce0ce0ce055555455355255155054fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce070154053e53d53c53b else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce05c4ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce059cce0ce0ce0ce0ce0ce0ce0590588586585584ce0ce0ce0ce0ce0))) else (if page<23 then (if page<21 then 0xce05f8ce0a32a1fa1aa15a0fa0b84e85585485370e70d70c64c64864764464261761461261160f6046005fe5fd5fb5fa8565f1ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0a6dce0ce0ce0ce0ce0ce0ce0ce05d4ce0ce0ce0 else (if page<22 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0654653ce0ce0ce0ce0ce063263dce0630ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce070bce0ce0ce0ce0ce0ce0ce0619ce0ce0ce0ce0ce0ce060dce0606ce0ce0ce0ce0 else 0xa54a506d66c36c16c06be6bd6bb6b36b16b06ae9008fe6ad6ab6aa1c8ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0655ce0ce0ce0ce0ce0ce0ce0679ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce066dce0ce0)) else (if page<25 then (if page<24 then 0xce0ce06f4cb8023ce0ce0ce0ce0ce06eece0ce0ce0ce0ce06e8ce0ce0ce0ce0ce0ce0ce0ce06dece0ce0ce0ce0ce06d8ce06d2ce0ce0ce0ce0ce0ce0ce06cace0ce0ce0ce0ce0ce0ce0ce0ce0ce06b9ce0ce0ce0ce06a8a6acbc016a5fa5ca57 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0cba718ce0ce0ce0ce0ce0736ce0ce0ce0ce0735ce03b5ce0ce0ce0ce0ce0ce0729ce0ce0ce0ce0015ce0ce0ce0ce0ce071fce0ce0ce0ce0ce0719ce0ce0ce0ce0ce0711706705ce0ce0ce06fdce0ce0ce0ce0) else (if page<26 then 0x7aa7a87a079e79b79679479178d78c34e786784ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0785ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0749ce0ce0ce0ce0ce0 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce007a00fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0cadca902185285185084f7f37ef7ed7ec7b1))))) else (if page<41 then (if page<34 then (if page<30 then (if page<28 then 0x823822821ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0809807806808ce0496489802800ce0ce0ce07fa7ebce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else (if page<29 then 0xce0ce0ce0ce0ce0ce0ce0ce0869868867ce0ce0ce0ce0ce0ce0865ce085c85ace0ce0ce0a0cce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce06ff442ce0ce0ce0ce0ce058a55f83483382f82ece0ce0ce0ce0ce0ce0ce0ce0ce0824 else 0x9eb9ea97f97697495094f94e9199179158c58a98a87558a58a48a38a189f89ece08a089c89ace0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce088588488288188087f87ece0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)) else (if page<32 then (if page<31 then 0xce0ce08df8de8dd8dcce0ce0ce08d98d88d6ce0cbb06dce0ce0ce0ce0ce0ce0ce0ce0ce0a4fce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0a35a2ea2ca12a109ed9ec else 0xce0ce0ce0ce0a6ba69a689e3978975947946928923921918914912707ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce06fe700ce0ce0ce0ce0ce0ce0ce0ce0ce08f38f28f18f0ce0ce0ce0ce0ce0ce08ea8e98e7ce0ce0ce0ce0ce0) else (if page<33 then 0x1a1ce0ce0ce0ce0ce0ce0ce018d1cace0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0753ce0ce0ce0ce0ce0948ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0471))) else (if page<37 then (if page<35 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce09e29e19e0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce09c59c49c39c29c19c0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce09b29b19b09af9ae9adce0 else (if page<36 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0a7fa7ea7da51a30a2da2ba1ca19a17a11a0e709ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0x24ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0752748ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0a886fcce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce074aa5ea5ba59a56a536fbce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)) else (if page<39 then (if page<38 then 0x121120108107104103102101ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce03ee013012011010ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce010000d00c00b00a009ce0ce0ce0ce0ce0ce011f11e11d086085084083082081028027026025 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce026926826726626526415d15c15b15a15915812912838238138010b10a109ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce039118fce0ce0ce0ce0ce0ce0ce0127126125124122) else (if page<40 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce01c51c41c31c23843832081e21e11e01df1de1ddce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0x69e69d31e31d31c31b2f12f02efce0ce0ce0ce0ce0ce02ee2ed2ec27026f26e26d26c26b20d20c20b20a20958f58e58d58c58b1c6ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)))) else (if page<48 then (if page<44 then (if page<42 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce040e40d40ca6e3b43b33b237e37d39200411032031f07c07b78b78a789788ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce07876a16a069f else (if page<43 then 0x2721e8ce0ce0ce0ce0ce0ce01e71e61e51e413613513413313207f07e07dce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce01ea2d12d0ce0ce0ce0ce0ce0ce03ae3ad3ac38e38d38c38b38a7ea7e97e87e7ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce07e67f97f87f77f67f5ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0276275274273)) else (if page<46 then (if page<45 then 0x60b60a6096085f75f65f5ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce05f45f384d84c84b84a8494b74b64b54b44944934924914903b03afce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0x65165064f64e63c63bce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce063a63963860c) else (if page<47 then 0xce0ce0ce0ce065a03f0570564a946a50649dc7d70870a5df48a498497a31441440ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce043f4003ff63164063f64157b6b86b76b66b5ce0ce0ce0ce0ce0ce06b46a76a66a56a46a3a4ea4da4ca4ba4a652 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0))) else (if page<51 then (if page<49 then 0xce0ce0350066ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0467cbe710018ce0ce0ce0ce0ce0ce0ce0ce0621246ce0ce0ce0ce0ce0ce0ce0ce0a6fce0ce0ce0ce0ce0c66cae2974a005e502cbd6df05acc0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else (if page<50 then 0xc93712733cd03a4ccdc9947c501479c9547acc6500ccf589059cc1cce4750bbcc505b67b052cc41390b403704bc68cc304a3a5685040ce0ce0cb42a1236a6c72a4ec4c8cc2cbfce0ce0ce0cb5055247130cd9635ce0ce0ce0597cc999e298ce0 else 0x731cddcac7a2cdb95fcab054cda041caa2a24beca4ca0ca3ca8cd8c9fca2ca770fcd7ca1ca6cd643e684cd54b1683cd4c98c9dcd2c94c97c9ccd1c96634c9b59b5c659a5c5ccbca5ccc05fc9e4f7cca4f176c4f6c9a4f5cc856a4f4cc70174b2)) else (if page<53 then (if page<52 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce006703e25762205c6376361bd05804824a0493ea41567c75075476dcdf05d47d732cde2c3 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0) else (if page<54 then 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0 else 0xce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0)))))) else 0; if i<3492 then (w >>> (12*(i%64))) &&& 4095 else 3296
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg0 : ∀ k : Fin 64, outRef (0+k.val)%2≠0 → outRef (0+k.val)/2<3492 ∧ newAt (outRef (0+k.val)/2)=(0+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg64 : ∀ k : Fin 64, outRef (64+k.val)%2≠0 → outRef (64+k.val)/2<3492 ∧ newAt (outRef (64+k.val)/2)=(64+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg128 : ∀ k : Fin 64, outRef (128+k.val)%2≠0 → outRef (128+k.val)/2<3492 ∧ newAt (outRef (128+k.val)/2)=(128+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg192 : ∀ k : Fin 64, outRef (192+k.val)%2≠0 → outRef (192+k.val)/2<3492 ∧ newAt (outRef (192+k.val)/2)=(192+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg256 : ∀ k : Fin 64, outRef (256+k.val)%2≠0 → outRef (256+k.val)/2<3492 ∧ newAt (outRef (256+k.val)/2)=(256+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg320 : ∀ k : Fin 64, outRef (320+k.val)%2≠0 → outRef (320+k.val)/2<3492 ∧ newAt (outRef (320+k.val)/2)=(320+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg384 : ∀ k : Fin 64, outRef (384+k.val)%2≠0 → outRef (384+k.val)/2<3492 ∧ newAt (outRef (384+k.val)/2)=(384+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg448 : ∀ k : Fin 64, outRef (448+k.val)%2≠0 → outRef (448+k.val)/2<3492 ∧ newAt (outRef (448+k.val)/2)=(448+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg512 : ∀ k : Fin 64, outRef (512+k.val)%2≠0 → outRef (512+k.val)/2<3492 ∧ newAt (outRef (512+k.val)/2)=(512+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg576 : ∀ k : Fin 64, outRef (576+k.val)%2≠0 → outRef (576+k.val)/2<3492 ∧ newAt (outRef (576+k.val)/2)=(576+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg640 : ∀ k : Fin 64, outRef (640+k.val)%2≠0 → outRef (640+k.val)/2<3492 ∧ newAt (outRef (640+k.val)/2)=(640+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg704 : ∀ k : Fin 64, outRef (704+k.val)%2≠0 → outRef (704+k.val)/2<3492 ∧ newAt (outRef (704+k.val)/2)=(704+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg768 : ∀ k : Fin 64, outRef (768+k.val)%2≠0 → outRef (768+k.val)/2<3492 ∧ newAt (outRef (768+k.val)/2)=(768+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg832 : ∀ k : Fin 64, outRef (832+k.val)%2≠0 → outRef (832+k.val)/2<3492 ∧ newAt (outRef (832+k.val)/2)=(832+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg896 : ∀ k : Fin 64, outRef (896+k.val)%2≠0 → outRef (896+k.val)/2<3492 ∧ newAt (outRef (896+k.val)/2)=(896+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg960 : ∀ k : Fin 64, outRef (960+k.val)%2≠0 → outRef (960+k.val)/2<3492 ∧ newAt (outRef (960+k.val)/2)=(960+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1024 : ∀ k : Fin 64, outRef (1024+k.val)%2≠0 → outRef (1024+k.val)/2<3492 ∧ newAt (outRef (1024+k.val)/2)=(1024+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1088 : ∀ k : Fin 64, outRef (1088+k.val)%2≠0 → outRef (1088+k.val)/2<3492 ∧ newAt (outRef (1088+k.val)/2)=(1088+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1152 : ∀ k : Fin 64, outRef (1152+k.val)%2≠0 → outRef (1152+k.val)/2<3492 ∧ newAt (outRef (1152+k.val)/2)=(1152+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1216 : ∀ k : Fin 64, outRef (1216+k.val)%2≠0 → outRef (1216+k.val)/2<3492 ∧ newAt (outRef (1216+k.val)/2)=(1216+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1280 : ∀ k : Fin 64, outRef (1280+k.val)%2≠0 → outRef (1280+k.val)/2<3492 ∧ newAt (outRef (1280+k.val)/2)=(1280+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1344 : ∀ k : Fin 64, outRef (1344+k.val)%2≠0 → outRef (1344+k.val)/2<3492 ∧ newAt (outRef (1344+k.val)/2)=(1344+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1408 : ∀ k : Fin 64, outRef (1408+k.val)%2≠0 → outRef (1408+k.val)/2<3492 ∧ newAt (outRef (1408+k.val)/2)=(1408+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1472 : ∀ k : Fin 64, outRef (1472+k.val)%2≠0 → outRef (1472+k.val)/2<3492 ∧ newAt (outRef (1472+k.val)/2)=(1472+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1536 : ∀ k : Fin 64, outRef (1536+k.val)%2≠0 → outRef (1536+k.val)/2<3492 ∧ newAt (outRef (1536+k.val)/2)=(1536+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1600 : ∀ k : Fin 64, outRef (1600+k.val)%2≠0 → outRef (1600+k.val)/2<3492 ∧ newAt (outRef (1600+k.val)/2)=(1600+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1664 : ∀ k : Fin 64, outRef (1664+k.val)%2≠0 → outRef (1664+k.val)/2<3492 ∧ newAt (outRef (1664+k.val)/2)=(1664+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1728 : ∀ k : Fin 64, outRef (1728+k.val)%2≠0 → outRef (1728+k.val)/2<3492 ∧ newAt (outRef (1728+k.val)/2)=(1728+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1792 : ∀ k : Fin 64, outRef (1792+k.val)%2≠0 → outRef (1792+k.val)/2<3492 ∧ newAt (outRef (1792+k.val)/2)=(1792+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1856 : ∀ k : Fin 64, outRef (1856+k.val)%2≠0 → outRef (1856+k.val)/2<3492 ∧ newAt (outRef (1856+k.val)/2)=(1856+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1920 : ∀ k : Fin 64, outRef (1920+k.val)%2≠0 → outRef (1920+k.val)/2<3492 ∧ newAt (outRef (1920+k.val)/2)=(1920+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1984 : ∀ k : Fin 64, outRef (1984+k.val)%2≠0 → outRef (1984+k.val)/2<3492 ∧ newAt (outRef (1984+k.val)/2)=(1984+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2048 : ∀ k : Fin 64, outRef (2048+k.val)%2≠0 → outRef (2048+k.val)/2<3492 ∧ newAt (outRef (2048+k.val)/2)=(2048+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2112 : ∀ k : Fin 64, outRef (2112+k.val)%2≠0 → outRef (2112+k.val)/2<3492 ∧ newAt (outRef (2112+k.val)/2)=(2112+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2176 : ∀ k : Fin 64, outRef (2176+k.val)%2≠0 → outRef (2176+k.val)/2<3492 ∧ newAt (outRef (2176+k.val)/2)=(2176+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2240 : ∀ k : Fin 64, outRef (2240+k.val)%2≠0 → outRef (2240+k.val)/2<3492 ∧ newAt (outRef (2240+k.val)/2)=(2240+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2304 : ∀ k : Fin 64, outRef (2304+k.val)%2≠0 → outRef (2304+k.val)/2<3492 ∧ newAt (outRef (2304+k.val)/2)=(2304+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2368 : ∀ k : Fin 64, outRef (2368+k.val)%2≠0 → outRef (2368+k.val)/2<3492 ∧ newAt (outRef (2368+k.val)/2)=(2368+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2432 : ∀ k : Fin 64, outRef (2432+k.val)%2≠0 → outRef (2432+k.val)/2<3492 ∧ newAt (outRef (2432+k.val)/2)=(2432+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2496 : ∀ k : Fin 64, outRef (2496+k.val)%2≠0 → outRef (2496+k.val)/2<3492 ∧ newAt (outRef (2496+k.val)/2)=(2496+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2560 : ∀ k : Fin 64, outRef (2560+k.val)%2≠0 → outRef (2560+k.val)/2<3492 ∧ newAt (outRef (2560+k.val)/2)=(2560+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2624 : ∀ k : Fin 64, outRef (2624+k.val)%2≠0 → outRef (2624+k.val)/2<3492 ∧ newAt (outRef (2624+k.val)/2)=(2624+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2688 : ∀ k : Fin 64, outRef (2688+k.val)%2≠0 → outRef (2688+k.val)/2<3492 ∧ newAt (outRef (2688+k.val)/2)=(2688+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2752 : ∀ k : Fin 64, outRef (2752+k.val)%2≠0 → outRef (2752+k.val)/2<3492 ∧ newAt (outRef (2752+k.val)/2)=(2752+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2816 : ∀ k : Fin 64, outRef (2816+k.val)%2≠0 → outRef (2816+k.val)/2<3492 ∧ newAt (outRef (2816+k.val)/2)=(2816+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2880 : ∀ k : Fin 64, outRef (2880+k.val)%2≠0 → outRef (2880+k.val)/2<3492 ∧ newAt (outRef (2880+k.val)/2)=(2880+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2944 : ∀ k : Fin 64, outRef (2944+k.val)%2≠0 → outRef (2944+k.val)/2<3492 ∧ newAt (outRef (2944+k.val)/2)=(2944+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3008 : ∀ k : Fin 64, outRef (3008+k.val)%2≠0 → outRef (3008+k.val)/2<3492 ∧ newAt (outRef (3008+k.val)/2)=(3008+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3072 : ∀ k : Fin 64, outRef (3072+k.val)%2≠0 → outRef (3072+k.val)/2<3492 ∧ newAt (outRef (3072+k.val)/2)=(3072+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3136 : ∀ k : Fin 64, outRef (3136+k.val)%2≠0 → outRef (3136+k.val)/2<3492 ∧ newAt (outRef (3136+k.val)/2)=(3136+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3200 : ∀ k : Fin 64, outRef (3200+k.val)%2≠0 → outRef (3200+k.val)/2<3492 ∧ newAt (outRef (3200+k.val)/2)=(3200+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3264 : ∀ k : Fin 32, outRef (3264+k.val)%2≠0 → outRef (3264+k.val)/2<3492 ∧ newAt (outRef (3264+k.val)/2)=(3264+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoute (i : Nat) (hi : i<3296) : outRef (i)%2≠0 → outRef (i)/2<3492 ∧ newAt (outRef (i)/2)=(i) := by
  by_cases hh26 : i<1664
  · by_cases hh13 : i<832
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := newRoutePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := newRoutePg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newRoutePg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := newRoutePg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := newRoutePg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newRoutePg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := newRoutePg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := newRoutePg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newRoutePg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh11 : i<704
          · by_cases hh10 : i<640
            · have h := newRoutePg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newRoutePg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hh12 : i<768
            · have h := newRoutePg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := newRoutePg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hh19 : i<1216
      · by_cases hh16 : i<1024
        · by_cases hh14 : i<896
          · have h := newRoutePg832 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hh15 : i<960
            · have h := newRoutePg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newRoutePg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hh17 : i<1088
          · have h := newRoutePg1024 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hh18 : i<1152
            · have h := newRoutePg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newRoutePg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · have h := newRoutePg1216 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hh21 : i<1344
            · have h := newRoutePg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newRoutePg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases hh24 : i<1536
          · by_cases hh23 : i<1472
            · have h := newRoutePg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newRoutePg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hh25 : i<1600
            · have h := newRoutePg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newRoutePg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hh39 : i<2496
    · by_cases hh32 : i<2048
      · by_cases hh29 : i<1856
        · by_cases hh27 : i<1728
          · have h := newRoutePg1664 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hh28 : i<1792
            · have h := newRoutePg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newRoutePg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases hh30 : i<1920
          · have h := newRoutePg1856 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hh31 : i<1984
            · have h := newRoutePg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newRoutePg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hh35 : i<2240
        · by_cases hh33 : i<2112
          · have h := newRoutePg2048 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hh34 : i<2176
            · have h := newRoutePg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newRoutePg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases hh37 : i<2368
          · by_cases hh36 : i<2304
            · have h := newRoutePg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newRoutePg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases hh38 : i<2432
            · have h := newRoutePg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newRoutePg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases hh45 : i<2880
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
          · have h := newRoutePg2496 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hh41 : i<2624
            · have h := newRoutePg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newRoutePg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh43 : i<2752
          · have h := newRoutePg2688 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hh44 : i<2816
            · have h := newRoutePg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newRoutePg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
      · by_cases hh48 : i<3072
        · by_cases hh46 : i<2944
          · have h := newRoutePg2880 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases hh47 : i<3008
            · have h := newRoutePg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := newRoutePg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
        · by_cases hh50 : i<3200
          · by_cases hh49 : i<3136
            · have h := newRoutePg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := newRoutePg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
          · by_cases hh51 : i<3264
            · have h := newRoutePg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := newRoutePg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg0 : ∀ k : Fin 64, newAt (0+k.val)<3296 → wantedMask (newAt (0+k.val))=get4 s21 (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg64 : ∀ k : Fin 64, newAt (64+k.val)<3296 → wantedMask (newAt (64+k.val))=get4 s21 (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg128 : ∀ k : Fin 64, newAt (128+k.val)<3296 → wantedMask (newAt (128+k.val))=get4 s21 (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg192 : ∀ k : Fin 64, newAt (192+k.val)<3296 → wantedMask (newAt (192+k.val))=get4 s21 (192+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg256 : ∀ k : Fin 64, newAt (256+k.val)<3296 → wantedMask (newAt (256+k.val))=get4 s21 (256+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg320 : ∀ k : Fin 64, newAt (320+k.val)<3296 → wantedMask (newAt (320+k.val))=get4 s21 (320+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg384 : ∀ k : Fin 64, newAt (384+k.val)<3296 → wantedMask (newAt (384+k.val))=get4 s21 (384+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg448 : ∀ k : Fin 64, newAt (448+k.val)<3296 → wantedMask (newAt (448+k.val))=get4 s21 (448+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg512 : ∀ k : Fin 64, newAt (512+k.val)<3296 → wantedMask (newAt (512+k.val))=get4 s21 (512+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg576 : ∀ k : Fin 64, newAt (576+k.val)<3296 → wantedMask (newAt (576+k.val))=get4 s21 (576+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg640 : ∀ k : Fin 64, newAt (640+k.val)<3296 → wantedMask (newAt (640+k.val))=get4 s21 (640+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg704 : ∀ k : Fin 64, newAt (704+k.val)<3296 → wantedMask (newAt (704+k.val))=get4 s21 (704+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg768 : ∀ k : Fin 64, newAt (768+k.val)<3296 → wantedMask (newAt (768+k.val))=get4 s21 (768+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg832 : ∀ k : Fin 64, newAt (832+k.val)<3296 → wantedMask (newAt (832+k.val))=get4 s21 (832+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg896 : ∀ k : Fin 64, newAt (896+k.val)<3296 → wantedMask (newAt (896+k.val))=get4 s21 (896+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg960 : ∀ k : Fin 64, newAt (960+k.val)<3296 → wantedMask (newAt (960+k.val))=get4 s21 (960+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1024 : ∀ k : Fin 64, newAt (1024+k.val)<3296 → wantedMask (newAt (1024+k.val))=get4 s21 (1024+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1088 : ∀ k : Fin 64, newAt (1088+k.val)<3296 → wantedMask (newAt (1088+k.val))=get4 s21 (1088+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1152 : ∀ k : Fin 64, newAt (1152+k.val)<3296 → wantedMask (newAt (1152+k.val))=get4 s21 (1152+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1216 : ∀ k : Fin 64, newAt (1216+k.val)<3296 → wantedMask (newAt (1216+k.val))=get4 s21 (1216+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1280 : ∀ k : Fin 64, newAt (1280+k.val)<3296 → wantedMask (newAt (1280+k.val))=get4 s21 (1280+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1344 : ∀ k : Fin 64, newAt (1344+k.val)<3296 → wantedMask (newAt (1344+k.val))=get4 s21 (1344+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1408 : ∀ k : Fin 64, newAt (1408+k.val)<3296 → wantedMask (newAt (1408+k.val))=get4 s21 (1408+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1472 : ∀ k : Fin 64, newAt (1472+k.val)<3296 → wantedMask (newAt (1472+k.val))=get4 s21 (1472+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1536 : ∀ k : Fin 64, newAt (1536+k.val)<3296 → wantedMask (newAt (1536+k.val))=get4 s21 (1536+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1600 : ∀ k : Fin 64, newAt (1600+k.val)<3296 → wantedMask (newAt (1600+k.val))=get4 s21 (1600+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1664 : ∀ k : Fin 64, newAt (1664+k.val)<3296 → wantedMask (newAt (1664+k.val))=get4 s21 (1664+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1728 : ∀ k : Fin 64, newAt (1728+k.val)<3296 → wantedMask (newAt (1728+k.val))=get4 s21 (1728+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1792 : ∀ k : Fin 64, newAt (1792+k.val)<3296 → wantedMask (newAt (1792+k.val))=get4 s21 (1792+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1856 : ∀ k : Fin 64, newAt (1856+k.val)<3296 → wantedMask (newAt (1856+k.val))=get4 s21 (1856+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1920 : ∀ k : Fin 64, newAt (1920+k.val)<3296 → wantedMask (newAt (1920+k.val))=get4 s21 (1920+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1984 : ∀ k : Fin 64, newAt (1984+k.val)<3296 → wantedMask (newAt (1984+k.val))=get4 s21 (1984+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2048 : ∀ k : Fin 64, newAt (2048+k.val)<3296 → wantedMask (newAt (2048+k.val))=get4 s21 (2048+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2112 : ∀ k : Fin 64, newAt (2112+k.val)<3296 → wantedMask (newAt (2112+k.val))=get4 s21 (2112+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2176 : ∀ k : Fin 64, newAt (2176+k.val)<3296 → wantedMask (newAt (2176+k.val))=get4 s21 (2176+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2240 : ∀ k : Fin 64, newAt (2240+k.val)<3296 → wantedMask (newAt (2240+k.val))=get4 s21 (2240+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2304 : ∀ k : Fin 64, newAt (2304+k.val)<3296 → wantedMask (newAt (2304+k.val))=get4 s21 (2304+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2368 : ∀ k : Fin 64, newAt (2368+k.val)<3296 → wantedMask (newAt (2368+k.val))=get4 s21 (2368+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2432 : ∀ k : Fin 64, newAt (2432+k.val)<3296 → wantedMask (newAt (2432+k.val))=get4 s21 (2432+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2496 : ∀ k : Fin 64, newAt (2496+k.val)<3296 → wantedMask (newAt (2496+k.val))=get4 s21 (2496+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2560 : ∀ k : Fin 64, newAt (2560+k.val)<3296 → wantedMask (newAt (2560+k.val))=get4 s21 (2560+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2624 : ∀ k : Fin 64, newAt (2624+k.val)<3296 → wantedMask (newAt (2624+k.val))=get4 s21 (2624+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2688 : ∀ k : Fin 64, newAt (2688+k.val)<3296 → wantedMask (newAt (2688+k.val))=get4 s21 (2688+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2752 : ∀ k : Fin 64, newAt (2752+k.val)<3296 → wantedMask (newAt (2752+k.val))=get4 s21 (2752+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2816 : ∀ k : Fin 64, newAt (2816+k.val)<3296 → wantedMask (newAt (2816+k.val))=get4 s21 (2816+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2880 : ∀ k : Fin 64, newAt (2880+k.val)<3296 → wantedMask (newAt (2880+k.val))=get4 s21 (2880+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2944 : ∀ k : Fin 64, newAt (2944+k.val)<3296 → wantedMask (newAt (2944+k.val))=get4 s21 (2944+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3008 : ∀ k : Fin 64, newAt (3008+k.val)<3296 → wantedMask (newAt (3008+k.val))=get4 s21 (3008+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3072 : ∀ k : Fin 64, newAt (3072+k.val)<3296 → wantedMask (newAt (3072+k.val))=get4 s21 (3072+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3136 : ∀ k : Fin 64, newAt (3136+k.val)<3296 → wantedMask (newAt (3136+k.val))=get4 s21 (3136+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3200 : ∀ k : Fin 64, newAt (3200+k.val)<3296 → wantedMask (newAt (3200+k.val))=get4 s21 (3200+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3264 : ∀ k : Fin 64, newAt (3264+k.val)<3296 → wantedMask (newAt (3264+k.val))=get4 s21 (3264+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3328 : ∀ k : Fin 64, newAt (3328+k.val)<3296 → wantedMask (newAt (3328+k.val))=get4 s21 (3328+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3392 : ∀ k : Fin 64, newAt (3392+k.val)<3296 → wantedMask (newAt (3392+k.val))=get4 s21 (3392+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3456 : ∀ k : Fin 36, newAt (3456+k.val)<3296 → wantedMask (newAt (3456+k.val))=get4 s21 (3456+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newEq (i : Nat) (hi : i<3492) : newAt (i)<3296 → wantedMask (newAt (i))=get4 s21 (i) := by
  by_cases hh27 : i<1728
  · by_cases hh13 : i<832
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := newPg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := newPg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := newPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := newPg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := newPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh11 : i<704
          · by_cases hh10 : i<640
            · have h := newPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hh12 : i<768
            · have h := newPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := newPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hh20 : i<1280
      · by_cases hh16 : i<1024
        · by_cases hh14 : i<896
          · have h := newPg832 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hh15 : i<960
            · have h := newPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hh18 : i<1152
          · by_cases hh17 : i<1088
            · have h := newPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases hh19 : i<1216
            · have h := newPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
      · by_cases hh23 : i<1472
        · by_cases hh21 : i<1344
          · have h := newPg1280 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases hh22 : i<1408
            · have h := newPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := newPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases hh25 : i<1600
          · by_cases hh24 : i<1536
            · have h := newPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases hh26 : i<1664
            · have h := newPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
  · by_cases hh41 : i<2624
    · by_cases hh34 : i<2176
      · by_cases hh30 : i<1920
        · by_cases hh28 : i<1792
          · have h := newPg1728 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hh29 : i<1856
            · have h := newPg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases hh32 : i<2048
          · by_cases hh31 : i<1984
            · have h := newPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
          · by_cases hh33 : i<2112
            · have h := newPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hh37 : i<2368
        · by_cases hh35 : i<2240
          · have h := newPg2176 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hh36 : i<2304
            · have h := newPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases hh39 : i<2496
          · by_cases hh38 : i<2432
            · have h := newPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases hh40 : i<2560
            · have h := newPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
    · by_cases hh48 : i<3072
      · by_cases hh44 : i<2816
        · by_cases hh42 : i<2688
          · have h := newPg2624 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hh43 : i<2752
            · have h := newPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := newPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases hh47 : i<3008
            · have h := newPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := newPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
      · by_cases hh51 : i<3264
        · by_cases hh49 : i<3136
          · have h := newPg3072 ⟨i-3072,by omega⟩
            rw [show 3072+(i-3072)=i by omega] at h
            exact h
          · by_cases hh50 : i<3200
            · have h := newPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newPg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
        · by_cases hh53 : i<3392
          · by_cases hh52 : i<3328
            · have h := newPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := newPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases hh54 : i<3456
            · have h := newPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := newPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
end U13CarryPilot
open U13CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have g0 := seedInit f h
  have g1 := Q7RupNew.checkedCarry 6 s0 g0 p1 a1 ok1
  have g2 := Q7RupNew.checkedCarry 6 s1 g1 p2 a2 ok2
  have g3 := Q7RupNew.checkedCarry 6 s2 g2 p3 a3 ok3
  have g4 := Q7RupNew.checkedCarry 6 s3 g3 p4 a4 ok4
  have g5 := Q7RupNew.checkedCarry 6 s4 g4 p5 a5 ok5
  have g6 := Q7RupNew.checkedCarry 6 s5 g5 p6 a6 ok6
  have g7 := Q7RupNew.checkedCarry 6 s6 g6 p7 a7 ok7
  have g8 := Q7RupNew.checkedCarry 6 s7 g7 p8 a8 ok8
  have g9 := Q7RupNew.checkedCarry 6 s8 g8 p9 a9 ok9
  have g10 := Q7RupNew.checkedCarry 6 s9 g9 p10 a10 ok10
  have g11 := Q7RupNew.checkedCarry 6 s10 g10 p11 a11 ok11
  have g12 := Q7RupNew.checkedCarry 6 s11 g11 p12 a12 ok12
  have g13 := Q7RupNew.checkedCarry 6 s12 g12 p13 a13 ok13
  have g14 := Q7RupNew.checkedCarry 6 s13 g13 p14 a14 ok14
  have g15 := Q7RupNew.checkedCarry 6 s14 g14 p15 a15 ok15
  have g16 := Q7RupNew.checkedCarry 6 s15 g15 p16 a16 ok16
  have g17 := Q7RupNew.checkedCarry 6 s16 g16 p17 a17 ok17
  have g18 := Q7RupNew.checkedCarry 6 s17 g17 p18 a18 ok18
  have g19 := Q7RupNew.checkedCarry 6 s18 g18 p19 a19 ok19
  have g20 := Q7RupNew.checkedCarry 6 s19 g19 p20 a20 ok20
  have g21 := Q7RupNew.checkedCarry 6 s20 g20 p21 a21 ok21
  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := newRoute i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
