import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
end Q7RupNew

namespace U25CarryPilot
open Replay ReplayFast
def bankIn : Nat → Nat := (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1c01030c010331b801e11e080408060103db32d410542018060234a6010601b433fb01b629120e150807090133d42018018704023c0102328c08670303202002021c0102101002020c0102180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a070401a70a0e0208050435bb10010707050301d60a0e02080106070301e007090b040401d709110a04410602048732b8231d143c0602049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a0180411f1805032d02a530e62f10083960080430e601802f141d10180702378a0425071505025b32ff01b03008060a0106300a0301c0201807040301c0201906040336e31c031127041107022f32ff55018b100807320f090203c00824030435910803041805033782082913040301c30419100f050336f21c25070c050336fb182403090309070201b5030903211808080804080b0203ad04030c3d050337930b2d030337820c2518040301d50a0c1a04042d33cf01a20d2505053793010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b05080403050e0001dd0101018301015c01010e0223030101c02018070510060101892d01b3019d32d2171f0f0306082104040e00,502) else (0x1c0201807120501318a01800858180a060201c30c111f040301c02f100311050132880401830302400102080102041002015b31be03951309020108390f0a012d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060201d709100f0533060231b80180402027050233852918182038060432f65018200830081f080236e605300f1c050233fa482a1d310837070334e8071120040301892d01b3019d3397030e070302e8019e3291060476060a080401c03008030401892d01b534b50707060336f22d0b041805022d338b1c0309032d0f590704250c0331c001c1061910050301af141d07090f0602318a0180610304318a7b085e18050301c0011f10010e0602019f1c44030334e8251f030303c51b0c030301c020020501bb0c191c030c060232d658280838201f0703378a09200b040301c0201807040301e1180608040201b4712d31fd2b041e730803063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019d020849040301c020100f040201e0100e010a050101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c0408050400,494)) else (if page<3 then (0x332b0c0227050131b801800838040331b80180020531a25d2337092f060231b8018037030401b532c91018040331a70191430c040334e8070a0304018732ff01ee020807200702029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f19040330fc019008292f08060333d97345010707060231a93001873a04042d33f901df12080624070101b7390f030201c030080704022c040802052206012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f008072406020801020420020136da281904060e1f07012eea02d6166a4719101b0801038c0c350c0310060236da250335040303ad0403082d050301c708111c03180601028e019d31a90180181f58070233db01d71c0507050332ff55018b0e0a010630080201e0130c032d05022e2d33af01be061427070201f932ef0921040301c10e121e0402019d31a93f20019917060201b532f4087e4905035b33f93801c004042d35ae45030433fb01b60141040401c038020401b72819030435b235040807050301c039020401f107010610050201b55b01f731f0018821060401b70a200304048731b801b70c1e050401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f02045b33af01b707220f060404a80f0709040301e32d01f733991205070702048732ef0c38040337820c2c0414050600,527) else (if page<4 then (0x2df010702d720100804040a160a060a0503060101820a012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af018003031b3d41030202b35a02043d380952040136da180409035006015b33af018003045b33d7583e040335ba58281604032e2d34af030534c2010633e7483806064f060136da15020436e303090318050236e6090310040336e31309030848060134aa0401830128050236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f0602018934a664370705060336da1c09030436e31804030c44060101e0100807040201e0100e0142050101e01008070341060110100202080802021c01030c0103040440030136e3080403213f06012d32900a1e37213b070132d41818271107114020330a0131b87a060859050201f932b8372a32050102b2150901070a06060311060f09015131100136f2101904062d0601018733cd64180f2101021d09022fc402fc02053192740c2f180503030c0c1507192b070101805b150c030917070236da301d0328050133d7330b1a060e060232b8332b0c0227050700,514) else (0x1e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f932b83729040231b80180370c1d30060101e1170106051b060201b5019d31e17e38030e0702019d31a9724e2e0a06032d33f9020632c701c03008040301c031020434b37e3a01070721070101c03807031e0501019d1730be5401981003150d320a0301c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b937090605050201c0300f030401f0080703021c060133a767073108190601028f32a240041d17060232dc018040201018060131c01f0938071009601003150b0132d301a70a0e0a0730070201895b33c9041a60031c090f290b0301f730df01c02018050301c02117030332f004aa0d0709070602080f200948183906110901318a01804020190b0602339e49018622040501c0201803045a03dd07050407060301b90739030401b70a38030401c020190605050201b2101707110e0203080201c038020501e0180703020c060102d61860270840180702019d5a30e701c0160505019d31c101af12150a100f0909010a290609061b060201c020100f0306060101ac29040803041d070230e601804020101406025a01896e329710113828180c080b0202eb33ef0c21160a090313090301c020100f040301c02011030435ad1c7f0908012f010e050a0201c0201f030401c0300f03020408070031c204052801c305012d33af423e0193050102eb010702e7010702e320100806010182050800,561)))) else (if page<8 then (if page<6 then (0x201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070136e60a290f061b060103a6010603a30106039e300e010918060135ad4737120d23071701110e0b000180010110104003010180010320023e030131b8018040202b05012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010220010204100201202002023010040301240c0f0312050301c020100c0305012002020d0400018060100c04045b32fb01804f0c1b0603090902018060100f04040180601c0305018070020601e0100c03030638070136da0c41030436eb300c030918060130e6018040071910140701019f2c3184301f0409081f20100b120c0f11020a2403111501048931e1045c410c0602019f1c41030401c0201c0309080c070001ca31fc1008018705010180010120200201019e31c068182020021e020e170b0110010330010220200202100102380810030140020e0301380809030001f81731fa181012250950090132dc78081f28050232ff018f020433fe100711040202bd32a558286707020f08025b33b601a017040533bf01f902062c5b32ff01e00e02080741090101e30d0807033e06015a33cf06020198050501e0100807053c080700,470) else (if page<7 then (0x33fb010432914f370904022e338a4537040520070132c502e802020189050531bd02e8047a0e010908301f0a01049d31c2200121018d0602049d31e201211d70060233c620205048050202e9019d32ec2b03050301b70930010e050231b7018f0203019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c329a460f310718080136d830020636f018110e010915070132ef4010030101b5328d0180184b1c03043a09022d01f730f001e01f09092f08026e31c06858201006020102d031d908018f2711090f090130df03d10408070c0c070131c0019f241d17050233af08020230e36e01986a040a1068500903019d5a30e7019f21161a0708110a0031d7180a0e1901a0060131d92020019104015b01f731d7292017060232af010331f92008030231d3250b151b040189070131e601025b31b90180030131ad4079030130c001af141d280502318a1c03110c03090418780a012eea01d6019619312806032f9f02c010311f0901770801329908137604012020306104012f8902c04056040231d940464b0401180a5e18040131c320200185040231f920018303033299087b020c050131d940020331f9200189030231db40026f040201c0201f0504031a061903020408070102bb01cb5a2eed02a83107222f03113004100e0001800101602040030101f00f043804011001020220020108180201201002020210020108080f0300,529) else (0x32a27a0204180500018001010840020104a828020104c00102018010100301400102020802013808020201c03e01050c0187060338010318010302060217040036e1180601113006014331c70180403806061c0801018078020601c0380601050c1016080031d21603071007080a720901084002012801012401013c0415030036da1c020534e04d01881309050436e30106039c0106039518040311050235af01a4020536e3130903080930070136e4010534d4010503a1010503963704030336e33903140402039c3804060e100601028e34cc1c07162b060231a769772010050201c12e0907040201c0200117040401e0010e090106051408000180010109100f2019092650080102eb2fda02e80202523709084f0a0101862e012e6f31d760070301b5019d31d71138071048080202ec0189020303ec0920030202ec0199020333ab226d030303e7021c1040050120010310023e030120010310043c03012c5b32ff01d7090e020f080203ec2902032001031001032d3281019a1f142d10300f080a02020638030134b1612f081137060133ae4f40030233ae06126e040301f8329118214d0920110800,428))) else (if page<9 then (0x32c401803728040225381117040225381105120502348101042f33d4019a030308100202018832ec2a021c100838100f0a0234c2018007030d0502040c020233fe17020433e620183811060a0730090103851920172117111001072f0b0101e0130507052b0601329118020333ae0612030333b80e6f2004013488181030602a0602021e020110010231b801b70c1d0f050232ff01c00203348738020335bc03072a0710060132ef4002020838080301338f18019117040202be2e32cb437a16060232f004b7020434a80709200199050436ef380709040201c03305070401081801c00206050140040419040002d22eff0297091f1101900701202001890301328a01022d31df020231ff010331bc23020231ae01c03f090810080702329c02040180040131cb407f030131f92010030233ad10190779050130b801c01739700501308a01c02018031606022f9602c31120180709016f090133d601030233e609181810126e080101b231b908514805025a34a0232648050132a23d4303015b5932d6423e3e42070101f80703023c050133812858030233cd10020332a008110751050202d331de1a2f091947070232a7383128040132a25d23030131cf102740040233c511081f310f1907011731fa28085f081107013288047c04180500,479) else (if page<10 then (0x2103003012020020101fe01090522111f0701400818030108081003013e01021e0202010180601f09090629011f090032b201021732850180030130c001cf111f05040169080134b1100f1e04000180010133cd7c010b084f06011c044003013e0101200103040838030101e01f030608330601200103041030030140200201101002013c01021c04020101b502d231d7094711085818030a01021d0200328601022d31db018003012ef102d92018077d0601038d3c031110050133b201024332d9020231ff019d020233c21b02710402019d172ffa01c03f0908106022021c0c000180010133c6380202329118221558050133a757020333c6380203329029020432a910271048050132ed0851480402592f32df592747060132f62068100741060134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b34af3e01053b06012538110f3805010180601f060b37060101b01107131e07211722090201af2b0e172117111136190a00,417) else (0x36e1050a1806230601038f08060121200601018040380601050c260800018001015001011801011401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d0804032105022d3298029c0401811311200801039931ae01c0300f09010a0c41020a0c0101b70a30070705060101c030080703022407000180010132b801037131b1086f040132b801034331df020333ae2837030232c02f0202102802024003151803072607022540020102b13f0908701f2107005a2d32bb01800f0838112809025f30700504030180601f03020406020180601f0603380601018701cb30c030018f21100f0901071f0902360f0133ac110f0849011e0c35090133e960220e04020180601f03020c06025b32e7018060010225070303d931b71b027c1f0907030180601f03050180631c030605030180601f05040401807f03020408060235ad021c7f09010707020180601f03090530070135901b021c7f0908012f09010180601f03060b060230f001e01f0909022d070101e01f03021305025b02d0309701e01f090906290901318a018708022f2018070131c027400305019e31c01721220607190804019e31c067110820400702019e31c06719201030070232dc01802f18040330e601804304190502019e31c00180203808102008000180010135d81e384704031e024003013c010102083803012010301f0400,514))))) else (if page<16 then (if page<13 then (if page<12 then (0x19d32c1352a0402019d32e00204039b010432914f3709080501029033cd07021048111628190a0233a70191020301b6338d18682905032d33f901df0304339f3801a7030435b129020401c01f120707050133d9018a2e0b040240040429040035b1102001a1040133ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010233c0010433b40c02040180050132cf4002030709200302338407090f290f69070131c401c3350a1e050231c401f1070c1c0502338418161a0f096007013488010434aa073119215f060133c6225e0301020703023c05010903021c20050131d84079030232fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c51080201f832a9214718050102b310271a0f09014706120a0130c702b30130070184060233b80e720e040133977902026f32aa2003036f2fb402d7300509015906090132d2047c030233987a020333c66e0c020428060001800101080102024002010207051c210501202002014001021001023008020202080201300e0202380103020836044404360703080602270400,421) else (0x4083803010420200301401002013c01020c040201022d020032d001022d32a50180030101f00c0321200501019d32900401830e05013490010234b20103019d3397020303d2010303cb010332910180060c040271329b018003032e338a7c0408022c07000201032001023801f80708190101ae070102b708081120018f06010180010102203f6f040102bf060111062a056808012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040334a90186010840050108023e030133a767070a2705012d35b8020301e334de02033486010333d70187020335b10104039309020308200202021e0202041c020234a9018609051b20060101c11e020f0f0501020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f400302083808290400,377)) else (if page<14 then (0x180010133c4185f03012ee902e73f180907120702021618380a56060133c4010333ae010431b718370302202030030233c6010418181f030233c6221540040110043c030133de1f162a040102d231da35050517482708011020200301731702013291183737040235b208484e200931070031f3120e780401339c201008490f410701339f1d1040110f09070201f00f03020438060101f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d091803080235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d0701308902ea7c010e28060231ff01f30c03061807070201f0010e09190619070101f730e1019f0838110f092e0902019501f0010d0109181608022d01b3019d30e101f00f091801150a300c00018001010e024003010208380301100103022020030101fe01260208180602400808030101fe01051c2d050236e10e01211505020e010201fe011e0a2006022f0800339001024332d102024332cf01800301338a0878082e0500018001010c044003011008382d0400,487) else (if page<15 then (0x20010101b532a22721070e06016a0214050401040101023b02002d33870180030101807e01212005013381067a0302019d309101c049071060070231e040203b0214063a0800018001013c01010439020031b8018008391f38060038080180030140010308047c0301401070030108103003012020501624050108200202101020030101fe01110d0a19060201fe0118090f1107070133c61708500237060004b1010133b60102338801024332c70202019d329b0180030102cb01090801d502081706030908700a0102a73f060b016f0601338b120e180a69060131a501b137081063060101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301c03807110403019d309b01c03e06050401c03e020601f80601050c0503111001200406028011270a070703106009013f0a0707030603070e520a0101c00f101f040501c0380601052b060243308402801206090117060c270b024201b60711111f01111f090201c03f11050218060202b803152a170712070201b718260a21050331f202bf0a30010707130f090201c038072e0251060102f33b010701090601090f2714160d01010d1e130505070a10090305040105020a060109560a020a01c035030601071019470a0b017130c701f5030c0c105c04360a004201010a01010833020001804f2009060105320800,505) else (0x1c03f05030501ff030204040402a43f070208050302b1010631ac01c03f0a040426019a3f0703071007023001c00f09180f11010f090201fd3f0502110960070132f1401f5e040102a43f070a17050233cb01032f6f32af0303019d5a31d608040202a53e05020a100759080107111017072906022f9f02b13f09270502022028030333bd01042e338f0818040207029d0738071a060330f301f94602180f51070133ae181008500501221d030e100109084e090131df1020090813114c0801019d30a901c02e1109060301c03f07030707030618090201b40101f62ecf02df290711480901019d31d1182e0a07091801470a011f2009082a050240200b460401019d2fd502023801c00304211e020711263a0f0132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001803f020001fe010c0530050101fe01050418050201fe01050c040301ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff09051012113e0700018001015a32910410400501383d020001fc030a17040201fc0309081020060101fc0309191f050101fc03111304193c0700339501014332bc020101800101202066030131d9401056040140010101fe010908330501329210271026050101fc030918213b0600,518)))) else (if page<19 then (if page<17 then (0x32f91b216f040135c1010332f4104003023384211f61040131c601b31b270960060132f91b3203021b10225e0401339401030917400302338e410751040131dc01e107031e400601338704102b040301b530bd02d8082722060201b5338518181f03020d080201b530bd02b71809011d1121013f0b0101b530bd0387180a27180701100f09080711112706120a0101f80703020c05015b31a501d7091050013906090132b601e0031c0405018a308d02d031100f03063c04480b000180010110010208200201080102021002016020080301100e02022d328402a708064257070318010308060247040001800101080102042002010801020410020110100202100c020208040445040044019c100f03061c100f090a0132d101805b0c0a120544080041010033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03016426019a1f2009060301c03f020601df20030204050301c03f060308700601038b272303023c0e020232fd400803022f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f0205019d309101c0013e05055d01c0112e0905042f30ff01c04404081060400900,451) else (if page<18 then (0x1802e70201b104011802ec01ae030133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060102b5100f0918100c44080102c1100c020141060201e0100c03033e060202c408080807053c070201f00c03030638060201f1030c15080403050c30400b013201ae0b140310092002080a0201b501c8081107092f21013b0a0132ad1803e8023005011803ec02021803866603022d30b502e61f09170a18180d2e0b011802ec019a1404012d33ba100183040233fa027e03022c33a327384b024c07000180010110010101f00c03030101f00e014b04000180010132f5010431d90801870302019d31d9503f040233fe010332f50187020335b1010820040132ef31022411271117080133d413483f040233d4130186030334e801045b34e60204348e010434da3037070110060101e301f6329019500f060133e9630c19030c06012f03d731b5313f050202ec0189020303e7020c030303ec0920030202ec0199020303e7021c03031010020220181f160a05020808080301019f32b827210705012001031002060301200103100404030101805d0a090f0501490800018934a8080801a1050132f620019103015b3587020233d2010233a701022f33a50180480400,461) else (0x2550200349e01022d33f502022d33f30180030134ef01025b33e64903035b349f103e060501359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e040235c601035b34ed020333d710473f040331c202c419212d050303a30104039b01040397010403931802030c020a030333e701800604025406000180010102800948030201f010093f093f060102bc01019d31e83f1009201f090133a30467030202ec0189020331d501e0100f411706030386660910100501046810010e160a51080001f00f0302041806010180601f03020406020180601f0603085007000e0220030110010302081803011e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030131f801072d31cd01e0100e0a060301f00e01050438060202a6100e0a0705042810090202af100f093503404e08001c01030c04018003010c0420030110010304081803011c041003015b34e604070905012001030408080301101004030101e0031c03060906022001031002024d0400,391))) else (if page<20 then (0x2d01cb30c001bf041d100f090126025f0d000180010134cc0103041c0403012002025d040035af7c060e10050132ee080877110b025c080032f5010143329c020131d92020460401329c0241030131d940020331f920083e04012f8902e120100f09012c080120010131cf102716040101fe010908130501040101025b0200359d01012d359b0201349501032f349301800302319802e008180811171011065a0b000180010138185003015b01f732b8030302d030ff60030333a7010401862f01b331f2303708070134ec04020101b533a5670701590600028e01cb31e828195058070034f20101018001015a010101892e34831047050233d7100c3b4205015b33ee103104025b349f020318073103032d104103011c0101180741370a05011e020803010457020001e333cf01a20301349c01022d33f101800301028f33d2792604015a2d33cf6b040706015b34ea040356050001800101082002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c0408030101b501b5019d32885413050708010601011c01020404550300,410) else (if page<21 then (0x338f010233cf18020234af010333d41302025b34dd120180040179010101e01f03020408700701381849030132ed083803035832f611101719060232ed0830091848060101e01f03020438060201e01f0306040401e01f05030501ff03020408050301f101081801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d06020196019a0e1104050b07040196019a0e11090803070446019a1f090902131a0802030c090711031d1040090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090101e01f0306083306020603040a07090404181b0a0231e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d0801019d31d008510f050201e0031c0c053006030c10090b2d0739070102a80e1109040430093709012708092f040201e007180c040501e01f0903082d0f31080103110b033e03112c08011f0302043807030e28090133e71f020307020f19073a06020711070c05071118080302b00f0907090f19101909025b33ca27120c18071208025b319702c81f3805035b33d6020602d131e0280f29050301a001901f090f19100f0a090201b430bf02bf2107410127080134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0134f0010334c2010333e76d13030132eb0e325104025a01f731d8103f10290702181920030233de096e0210600600018001010404185f0400,539) else (0x1e3329f01f00f180a17070133cf087e030234b10977030233d70a0272040234ce0f314f027006000180010102040c0301020e026f040001800101040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030234a90828071040086908002d32ab018f104011030c0306680b00018001010c01010e020803010e010206026703002d34bd02022d34bb020233e3018066030001800101081002010c0102040402010265020034e801022d34bf02022d34bd0180030135e601022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd027e030235b101030397010303930c02640400018001013019180302082f020102021c030128010202bd3292102704021f0102020e0202040c1061040034c0010233e901025b33e70180600400,363)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x32c5018601e0031c090830227e0a0018039a4d027d050035af01022d35ad0180030133af01fc0d261140060132ad18039a4e027c06002d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20467b060018039a52030101fc03020301fe014140040103852d133f040102f52040177a05000180770200018075020035ad010134ff010134d6010101e301025b34d4020133fc0101018001012f34bb027104012f33f1026104010801010473020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010131bc4a020135ad027b10040102020c030102bf338b110f18180a1402710a00358a010234e101022f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a908018003015b34ba79030134af020a027405015a33d7072059050135c1010333ce1002035d31f102be0904035a33d7074039050159019e31d711080820010e10290b0131bb02e50927103021070135ba60020201e333ce1059040235bb3120030102be339c27090f0918700800,420) else (0x3020c101e1a060401cf0107019f1a20030502d91e021804045b32af01b72a1707060301c038010611050202ce062307090e060231d501a00702080808010e1106090b0a0e0301e11707050c05022eea6c6a018f10303007032f9f02e10f11040401c81116030501c812150a1f0503018d01c003130a07021608032f9f02e1200305019f22020601af121f030530c001c0031d0405018d0401cb040d050502d40107029101070289010701f116020602e10f0207019d30c101c0030c070a070501e13f0908100f06031f110f11110e0603019d30c10401d20a040c040b090301b709013e080503029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f070713080609020b0c2f0703041d070301af122f0f0504010187080031c2010103ab010103a7010103a30101039f0101039b0101039701010612203b040133c70106028d31ba07111020320701328c0226030107212f030231c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b050101c020100f09050101c020100f040201c02018030301c030020401e0100807030501019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab01807e0400,473)) else (if page<25 then (0x1c02007170111060201af1819100f0503200b050703050307080110030617210504019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102a71806014e05023e0102202002021e0102300103101002020e0102380103180103080802020602020101a0040d100f050301b40d10030502b7070a040c010e070301b70a040c040b06030401dc040c010608070302b70722030431de0198111804041302ab0a07110504328101072d2f2d31ff040731a701e0020602be0a100807050331a701e007090b050431ff01d010100803060401e0100902044106020291040c010e050431a701e0020702be0a100b04033e070201990711100f1130070201b0070a0709010e0f11090301c0032e0e04030f01a00742040407050c101e0a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a30030502910107028901077901c0020701b1010701b60a2e0208072107020199070729111f06032d31cf60019f111020011e09035b32af019f59040402ac071a38040401b70a020501c0013703040703021c1e1a07110101870a00,439) else (if page<26 then (0x1d0091e021f050307070a1f121e06030185019f0752040401c02018030401e10e09070505020809100807111f03020d0a0102be011903042d2f2d31ff01d709100f080331a701e01008040401e010010707050301e010090604030401ec0405030338070201e01906053305021e120e072905020705030a0f020d191f09025b32f901b7390404019d30a901c02e020f060301b709310e040331de11181904045b32f901c030040501b60a2e020807060301f10a0418040201f00807030213060201c106020530c001c30419040401c3040f0a1005036001900f09073106056001900f091820030d0803190f200304300f07030501e7040311040404060e030407090f19040502d41602060a072003040a07090f090201c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d10030c060202b7071118300503329001042801030819010e0f21060331cf030e1008021e011e090301af121f17040331e810200f10050302d90820030501bd050308130a100704520f0181020199030106031c0201091202020e080713030b1d100106080a070112080f092202030909090138010220200202180102301002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e020803011f031d0a0711110701870900,502) else (0x2a7080601211d060231d8070109100f0f020f09024f01b0220e1205030809070918090e070201a80705020a020e2808032108071904035b01b3019d31d10f102011080301c0032d03042d32fb02062d32f901df0305019f29020534b11c020b1108060301c107073b04040a10080712070707027c01b709012f0a0507022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202080802023e01030e022003012d32f901df1907031f070102ba1509011127180701040d110e040302be0121030402be0a18070403110c07080430060202b83008072105022d32af01c00f020f1f0702029e1e0a0e121e06025b02d12f9f02c048050331de01090738050333b511020301a701092e020f06032d32fb01c038071006026001980711103806030185019f071c360503019f2435030330b8019f19172905030722070f1a0503019708043d040402a507113004040a1008071118060301b007490304019801a61a2f040402b30141030502c9010602bd38020501a61a2803050a1f110807090712080120200202100102380103180802023e01031e01030602100301029e091e0108390602029e27010818210602060204111f030f01870800,459)))) else (if page<30 then (if page<28 then (0x1e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c060101b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403018801b60a310404019f2912070721060101c0300807040301d908010605050201c0300f030401f0080703021c060131ad01d00a0e0918060130b801b709200403432ecf02b611091e021f080230a701b00752040330b80106028f432fdf01c00405432ecf02b61a2018060332b101c021170711060101c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f03350602018d01c00f070a1f060202801116111805022fd84202a303050837070401a821161a0403308d02e1200304018d01c0160305018d019f280f0a100f070201c3041910030c090701019f1031030501c020020501c31d1003040401af2d040c0f060301c1021d13040401c1022d030530f92d031d030d030c03060a0101c020100f040319071007050305070201c0201f030401c030020501e0100f03042c0b05030c0302040188090001e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e123001870700,498) else (if page<29 then (0x369801013590010101e0100f03023c0601303102012b010101c0300f09040201f00f03020418060101f1181817090709070101c03f030204080190070010043c03011001020220020120010202100201201e0202319601f0080718050230100202300e02030101c020100e01018f06004e02b20e0a080f050418200a0102be010602b6300e010918060101c0201e0304019f1e2a17010908070101c0031d030d0f03018e080010104003010420020140010220010202b13c06051005020410020101c020100f0401043c0202201c0202300103100c04030101c0300c030401200103100202018d040001e0100c03030638070102c0010602b8010602b5300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030101c020100807018906000198071a080741060101cf14100c033e01880700,398) else (0x2bd010602b8010602b4010602ad3804060e10060101bb14200d0309060102d9170721040202d0091e021f050207052b29040302cd1721030301ab1129030402d9010502d5010501e9010501c520180705050101c020180703020194070002ec0920030202ec190203101040030120010310023e03012001031004020202023c030102e7022c030302ec290203200103100802020206020204043803015b31e746019a031c09040b0f0a025b33c707111f080729080132cd40020233ab010301f731b610030202ac370203019d3290070920050101f0030c091b1d1f070140021e030140041c030101ff090310251b060131c401c02e1104027901e702080e05024001031008020202a430200418050131ef0103433196400302328f01034331b602032020020201d90719100401029107090f19050301e0180f0a10050232fb11170f11090f070120020e030102c03c03090705022004020201c708111c030c060133cf270434040202b8211e2104021018020201e019080302019f30300408050101bb14111f090301910700,397))) else (if page<31 then (0x820020101f807051d200502021e020110010232ef07090f300806026e31d71110021e020607100a0131ef010301b9400202328f20020201d9071908040102cd1b1d030207031e031d18060201c028171110050202d91e11030302b4100f19040430d60119030630d60a101e0a070907080134a6041844040202d9010501e9201803040199060001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c3006015b01f731fa2e10050101c0201f0302040198070020010202400201201e020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a060407030106070a070901030e300a0102a41b0601110f2107014201b607031e1a07070302aa3506011110060102b7031807112d060201b70c020501c0031d18070502281703210403019607006001012801012401011e0101100101400102380802013c01020404020102c841020302d4010402d1010402cd380403019505000402a90205070a040242090102bc0409030839060102ad130c080435060102bc010602b9010602ad1804031130060102b814290406091501940800,424) else (if page<32 then (0x202002011c010102081803010808100301019d329002130d05013e02019f030001e01e0111040201e01f090830050101c03e01050c050201c03f05040810019e07001c0440030101fc030c0c093f0601040838030101fc030c0c180502200103041002020808300301400102042002011e01011010020102a4301d030907060101fc0309084b05023c01021c04020102019d020001e01c0311040201e01f020401fc0309083005014331d90202019f5d020201e01c02019c040002b00711030231d101f807050c050202b007070a040202a50708094f050101f80703021348060101895a33d7030332ff010333cf08020333d4031047040133f001025b33ce20030202b7010402ac0719030233ce0917030202b007110f040233e608020233d7100740040101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d030834060131f302b00707290502338e1802022010020202cb09070c040202af1d07080430060102ad180403112b0601083002022028020131d708100c1b210601402001990300,395) else (0x40020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a0901a80600024002011001020208020102e30e0302040101c03008060101a7060002b6010602a708060121050202a7040406041e06020a0505040118020720090102b30a022e0807060201b709300b040301a6070034fb01015001010440020101fc03111037050102bc09040330050120010201f804032004011401010e010102b82b0c090401380102040802013c01025b32a901ff180a0e2007020404020140020201a50400030902070804030d08030425080102bc010602b8010602ad080403212006011302a4020308041f1213090102b811380705050101c0300807030201a4070035b752020131ef0103433196020301b9010320202001a1040002ab0830071a050101c31c200306050201c03f060318050101c1023c030401c31c2009040301c33c0306040301c03f0504040301ff0603030302b1211e070208100701211718030201fd3f0513040201c31c2011070901a00700020838030102100202080830019f0400,427))))) else (if page<38 then (if page<35 then (if page<34 then (0x1f00f0c1507190307010201ad020001f00f0918200501019d3290020402e002080b040102de0e050301339001026f32a302022f9f0383020233b20103019d3297020302f7010302ea010302e30c0201ac040002b0070302024906015b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c030131d101f82803020f04029d0721050231d101f80711040301ff03020c040301ff060b102f050131d101f80721012e06015a32ef07082805022d34b8020333de010331e8010310010302ba010402ab0920030232ef28080720050102bc080403211b06010830020218200202211718030133b301024001020810020102b007070a0709200f080101ac040701090f22070202c9031c120402020e020132cd01036f31e002032f9f02c040030202bb010402ac37020311030d080304030c0803019d3290020402e307090804012e308d02c91f040332fa1c020b19050201cf29110303150318090c080701a90800,387) else (0x1f503070e33050101f806011130050101ff081029040101f80711102001b606004201014001012501f80703152e06010a010102f7010302f2010302e3040301b3040010023e030102023c0301100838030101f00e01211d05013010020140020e030102020c030101c03e0105040501b1070001f00f03021c050230ce01f1020c040432b301f1020b0109060301f00f0306040301f00f050418050201f906050517050201f00f03091505020703050504100820080101f00f0504191f060101f00f03061b050202b00e010919021d070101f00f0a18061906012801c80f090304090f03160a0111072011040101c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b0060002083803011001030220020208182003013010020102080803013e01020e0201af030001f00e010938050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040806010191030c0918160a0201ae09000c044003011001030408380301100103042002020818200301400102041002013c010201ff0418052b05020c0401ad0300,434)) else (if page<36 then (0x380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101a907020501ac04070a0729060101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c0319050201e1010501c9010501c1010501a90711030301f80705030401ff03020c040302b0010631fe02a507070a050331d101f8070a0710060202a50713020c050201e80810030330bf010702b007110304019907070a070920070101f807050c040301fb040809111f0601319702b028030402b0072102021c060102b00730030201f807062a040202b00707030302b703020229050201f807140418050201e331cf01f807180a0e070202a50723020b1101b8070006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070102b0010532ab010631d101f8071110050201f906051309210601080103022002021010020201f80705130a050201ff050c10012006010213101d0401329601b107210f12060102a60e0901210f0601083802023e020803014001020802020102b707111808090101b7080003b101b60200,442) else (if page<37 then (0x8010202100201100e0202080602030101e01008060101c70600080102042002011802ec290c0401100808030101e00711030201e01008070401100c0202180404030101db1d020301e018020301f0080403040108020201c5040002023c0301020602020404380301020e0202040c0202080830030101fb04030e27050133c8200202021e0202041c020208180202101020030101ff040d101b050101fb04031e0402081902025b31cf01f906040401fb0411101705010c10140c040131cd0401fb04111f0801c1080001ff0302040830060101ff03020c102001c0070002043c030102f0380201041c0202101020030101e01e01110f0501023e0201bf0400090718080301be06003801013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03090810050201fc030c0c040301fc0314040920060101fc0318090f1101bc07003295010101f701024331bc02014001010401bb020001fc020141040101f903031e23050101f9060a300701ba06003c010110102001b90400,388) else (0x1004020202021c030103a0010220020e03012004020202020c01d1040001e01f0302040801d0070010010302081803011e021003012001030208080301020e0201cf040003b1010101f00e010918050101e01e01090801ce06000c0420030104081803011c041003012001030408080301041c020210100202100c04030101f0030c090118060210020201cd04001802ec2e030101f00c03041d050101e01c03090801cc0600101004030101fc03020101fe0101cb030033e0010201895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110021e030110041c030101ff03051018050133d001035b33ce20030202b7010402a407190302101010030120020e030120040c0301101008030120010310020603012001031004020202020401c9040001f0080703021c060101e0100f03020401c8070002200201201001c70300,355)))) else (if page<41 then (if page<39 then (0x6021003010c0101080802010e010208080201e70400080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b05015b01032d34bb020201e333e102023389010233cf12020234b1010302be010302ba010302b3010302ab0c0201e40400020602020404020201f90602180401020e020208081001e1040031db010101ff030204081001e00700021e0201df040008021e030108101001d9040001f807030e1001d8060006022003011c010102101003011801021e020803011e0102060201d703002d33f3020102b7041f030101f80601111005015b33ea040301d60500080102042002011e01011c040803010201d5020002b118020202a20d11020b050134ca0102349c010233f301025b01032d33f1020202be010302b3010302af010302ab1c0201d4040010021e01d10400,321) else (if page<40 then (0x1db02a9020001ea010101e1010101de02a7020001ef02a1020035ba010101ec029d020035be01010280010101fc010101f7010101f4010101ef010101eb0299020001f90297020035c6010102880101028401010280010101fb010101f7010101f30291020001fd010101f9028f0200028c010101fc028d020001fc020101fb040002020401f9040035b00101358701012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f504003589010134db01015b34b0020134ad010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c01ef040004020e01ed040008020e030108040c03015b34aa020301e333ce08030234aa010402b7010402ac07010801e90500,324) else (0x187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a2010101910101018e038f020001a401010194038d020001a8010101a40101019303890200018f010101870381020034d80101018d0101018602ff020034da02fd0200019102fb020034e6010101a3010101a00101019b0101019702f10200019c02ed020034f6010101af010101ab010101a7010101a302e1020001bc010101b7010101b4010101af02d902003588010101c202cf0200358a010101bf010101bc02cd020001cd010101c6010101c1010101be02cb0200358e010101cf010101cc010101c8010101c4010101bf02c9020001ca010101c6010101c1010101be02c7020035a002b7020035ae010101f0010101eb010101e8010101e4010101df02a90200,296))) else (if page<42 then (0x4e03cf02006301015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006903c702006b01016001015c03c502007001016b01016701016301015f01015b03c102007201016d01016501015e03bf02007a01017501016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c03a1020001920101018501017e039f02000194010101870101018401017f039d020001960101018d010101890101018601010182039b02000198010101940101018f0101018c03990200,247) else (if page<43 then (0x4133ff02004133fd0200019b01012b33d1020002a701012d7133d0030001b301011533bb02001533a502002d33a302002b32f702002d32c902002f010127048102003301012f01012701012403fd02003501013101012901012203fb02003701013301012f01012c01012701012303f902003901012e01012603f702003f01013b01013801013303f102004101012e03ef02004301013701012f03ed02004701014301013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014701014401013f03dd02005701015401014c03d902005f01015c03d102006103cf0200,244) else (0x2b37ab02002b36ff02002d36d102002d36cf02002d36cd0200018701012b36a30200018701012b36a102002d35f302005935c902002d01b60201590101018b2d02012b35c702002b359d02002b359b0200029001012d34ef02002d34ed02002d34bf0200,100))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645).symm
def seedValue (i : Nat) : Nat := bankIn (if i<2773 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<2773, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨198,0x6b1f4dd9d008803e41b00a904801c0060020,60,0x1ac282409f813a01a003180e300620296138022005f8116a28f8373005f050a099013000590d0a133c5628a1013f427e02758aca15a812c03eb85920b220b6c26e028b07481614209841510a6242427c00040e7c06741d983b5050c0ca4146062f0514176c55a0ab5156c152c1448416⟩,
⟨198,0x358fa6ece804401f20a904801c0060020,27,0xcd40be803f04c0012c0848123038c052c21c0413082a102039e07cf018c00102ed8ab4033a2ad455b028c0514152c1448416⟩,
⟨198,0x1a6ece804401f20a904801c0060020,12,0x86e214c39e0288081e2b0456200c612120a281448416⟩,
⟨291,0x1a3ece804401e20e805802a41320900308124060020,15,0xcd40be803f04c0012c0848123038c052c00205db1568067455a8ab6⟩,
⟨198,0xd3767402200a904801c0060020,23,0x75822004380246104c20a8ac508101cf0565058d13c00318144828a0518176c55a073e033a2ad455b0416⟩,
⟨291,0x33a00f8078834017009904b02400c204e0260120078020,31,0x9903c58059086412f04ac0680088027e823d8492158a2b502758aca13bc277c4f004f80008176c55a073e033a2ad455b0ac41582105439e0416⟩,
⟨649,0x1b22d3683e41e20e806802e016e0990438138098048,19,0x232430d0630130c206c36384400f181e3c3c9847b09242b142190aca15882b0421c0684⟩,
⟨650,0x34da1c807883a01a00c904c821c09c048,4,0x85a18843180438⟩,
⟨92,0xd36e7401f60f907883a01a00b704c81ec0c204e0260120072011,34,0x3f4896f13b2279413102640d0201704ca049308f82b14220028a15482abc55588d011dc1f7c47905b8159e0a2455d800407660ed421c06840bb62ad055a8ab6⟩,
⟨92,0x34dd9d008803c41320900380184060020,36,0x158a2b28220057d12aa017009185a3139e1a10237847e07480e9824a8307039407300e304a805da06a855f0413082a1cf02ed8ab4033a2ad455b03b3076a0a180630416⟩,
⟨291,0x3645a6ed36e7401f20f007403241500990308144072011,30,0x30283a415500c1c53b82ed0c36290c55f047b0d4407500e781ca09500ed427584f8158a2b283e907d715882b042a586300bb62ad055a8ab6⟩,
⟨31,0x69bb4db9d008803241320900380184060020,44,0x8f6007c4a20152092405f402f026004e603e049606170d28084c1fa04130354012c091858a0c60242400205db1568067455a8ab6076a0a18063025b0b222b282c907d20b1a1cf83eb8ac41582152c02e0416⟩,
⟨31,0x34dda6dce804401320900380184060020,31,0x5f41668260007e09cc0ad004b062403140e300740880138000f858e15882b0427c03c80008176c55a073e033a2ad455b00c6158a2b282c9005c⟩,
⟨197,0x19a208003ec1f20d806683041780b805b828013201c,22,0x48687f113b222084f2887b11880ffc51f8ab1155a1e503d6021204c4099012d86840bb62ad055a8416⟩,
⟨31,0x1a6ece804401320900380184060020,54,0x3b984060f181ff425e027700b20994062847b1588110823d047e092a1a5021f83a6039812a021b81b000c20c1c07c81aa05100fd4177040f1580007c4fd04eb15942b502c685920b22017048484f80008176c55a073e033a2ad455b03b3076a0a180630416⟩,
⟨89,0x37afb4ed7967401f20d8060826412004901c808003a008,24,0xef41e0c3c609b9084012f827f05570020003c02d0014007c242400205db15681cf80ce8ab5156c0ecc15c89fa⟩,
⟨89,0xd3667402200f0054026412007003000e4060020,47,0x1fb4062826400b211f405100150b2811082cf869407480e9856204e90a1014f42540032060e14543e101aa041c0fd4177040f15802ae048484f80008176c55a019d156a2ad81da825b0a7416482ca858d15a8164439f0416⟩,
⟨89,0x1a6ece804401e009904801c0060020,50,0x4c1897412d629182998532038a16dc249047b01440720031001508800e9834a0032060e129c25402ed03542af820987c20f7227442a00ac4158201645628aca0b1a16482c889090008176c55a073e033a2ad455b0286018c14e800f8416⟩,
⟨92,0x6c8b3a00f907882e01320900300144098049,17,0xa4611e407144d107b908f61500565019d156a2ad829d0ac41582105439e0416⟩,
⟨90,0x19d01188780238100070834017009903000f0040011,11,0x16827f02620a641ee400205db15682ad455b053a⟩,
⟨92,0x68fb3a00fb07c83c417009904801c00c0051027013009203c01b00c0052020,55,0x22443fb839910001e6834086ca065a133c26e089b092411ec275054100b40b30552013014d029904680a0513f423bc3ee07df0b702b50187057d159e017048484f80a742b1056084150e7812a001900040d080e902ed8ab40b4607201d3019d156a2ad84e78416⟩,
⟨21,0xd1f67402200f105c0264120070030014409203c01b00c0052020,35,0x26184b589740a64124823d8533094c1ee42db0aca0a7c277c4f0005c0144072003100150e7c14e85620ac1082a1cf025400320008176c55a019d156a2ad81d30416⟩,
⟨92,0x3643a6dce803e01e20d005c02640c0048,17,0x69112b0110056287b913a22b284ef053e13c0176c55a0ab5156c14e85620ac1⟩,
⟨98,0xd9169b73a00f90680280132048,12,0x8801a5056289d1159424242ed8ab4156a2ad85620ac1⟩,
⟨90,0xce803c41c20b804c82400c005102400f0052020,20,0xfbe0ca802d09fa15a82b3c03109a2094c1ee40ce8ab5156c14e802e04a8082a1cf039f0416⟩,
⟨21,0xd37674022009904801c0060020,41,0x8ee0c4014d43180ad208802b1c56285020a801418275054100b4017000a830709500bb456201aa157c2b0420984150e78016429d001f09f0176c55a073e033a2ad455b03b3076a0a180630416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨21,0x69bb3a011004801c0060020,59,0x1f8040107f00a5c23bc3ce047b149000802c506c811981a2400b04cb11821ab040907a613a003a81298ac404a813ac56a0abe158216342c9059105da0bb829d06af0e7808b411801550a920fa810e0015018c0ed415c8286121213e055b8ab80008176c55a073e033a2ad455b0416⟩,
⟨31,0x37afac8d4de7f33a019c070812408803901b8084028011,19,0x1dec02f826404c00ce423d8168007e014800802b90008176c55a0ab5156c0ab44fc014b⟩,
⟨89,0xd1f674045221d0f006701c20d706803341620a90500274132060,18,0x800734127e20cc43c85310ef61fc03c58909000814e831786850bb62ad055a8ab6⟩,
⟨90,0x369db21d1f06a026c0e805c02a411008703f80e006e025,13,0x2bd075a0d2c35382cc0aaa0cd437900a7014a0ae015e0004⟩,
⟨89,0x1a3ece803c01c20d005482400e0021,59,0x99002c816808f6003c029005a003e034003d04b1099e1704525839d09b8290451f09a60c06181c347884f0b1018bc34807b20e70242400205db156814e80d68aca09d613e03e00a0615a8164455f058e13a22b10560814b00c4163439f0592055a10543e102ac033a2ad455b0416⟩,
⟨162,0x22507c83c81d00d805b8280132087,8,0x1192260c34986960d242a9852007c0⟩,
⟨197,0x37afaf4cfe66883380f907403841b00d706682dc13204901b00a4042011,25,0x77b0f26099019c88c902d000fc554800f071812f0196898c055a2b1056084150f84052c05200040bb62ad055a8416⟩,
⟨162,0x6f5f6459fcce803e41d00e106682dc13204901b00a4042011,32,0x11a623a83c28aa9147e28f83bc87960f18263c4c300c51496028848482ad0a7406b427584f80f8027445620ac1082a1f0834205db15682ad455b0416⟩,
⟨171,0x3643a3ece808901e00e907083541a00cd05002640e8070034018006c027,52,0x1560d441a000ce0acc1fdc3ff85bd0aae15f01cc8420134a27184cf878514c61e0c2990531147e1dd03bc896b0f2c1e304c789090790001029d0ad40b221f002c6858e0b502b1056084150f84164834203a40bb62ad055a8ab6059829985480416⟩,
⟨162,0x1a3ece808901e00e1068033412007403800d804e021,40,0xef61e2c132033902d000fc00784bc0156292c0d684eb09f0052c05200040bb62ad01878ac4158202881d202ed00b2018815684150f842af856a05910b1a1cf82c902ac033a2ad455b0416⟩,
⟨89,0x1a3ece803c01c20d004801c0060021,50,0x196839613061e4034b067c14c42900051047b00a40b301da01eb0d0804c003303a4061e0bdc05202ed00b2052c03100040bb62ad0156853a035a067455a8ab615941f002c68a0515a8164439f0abe13a22b1056084150f840ab02c90416⟩,
⟨98,0x1bd7d7a6a734db9fccd108941f20f206c0264042018,22,0x780a402d0110017684bc04c818c031781540d2c08483018a400008176c55a0ab5055a1f005620ac1⟩,
⟨162,0xdebeb233f99a20ce03841a209902a80a4042011,23,0x1dec3c58264067205a001f800f0880251423d80160064029000205db15682ad41568ac5158210543e10416⟩,
⟨31,0x1a3ece803c01c20d406882400e0021,64,0xef6017c1320260067205a001f847b001e005802d001f0b820e744d300d002961a3c42786070b1010c431786900f640bb4051007a0978261448480040bb62ad015687c013f028182c70a4b00c427445620ac1157c10543e10ac5159413ac2c904f815a816442c6873e0a7406b40d3019d156a0ab055b0416⟩,
⟨90,0x1ac7ce806a01f20f205802a4132070,9,0x6070b1018bc48485db15682ad455b07c0⟩,
⟨95,0x369da9cd37674046014808083e41e00e106a83441800a804a01800ae008,25,0x4260276108005b830f0f0611004bd853509f000102ed8ab4156a2ad829d0ac415821054254098f05da2af82098416⟩,
⟨31,0xd3767401e00e104801c0060021,60,0x8f61e14029083803d611004de006d0ef023d83ef805f00640290176805a14b22aa454b84dc147e1dd03bc84b10d2c1e304c784cb003e01644e8858e15882af85608413082a1f0848484f80008176c55a02ad0a7406b40ce8ab5156c1f002c682ac14202b502c8873e158a2b282c90416⟩,
⟨89,0x33a010007c83c81b00c105b82c0140099,17,0x7be0f261a5c520077314d22aa41fe87b307f824242ed8ab4156a2ad83e00416⟩,
⟨95,0x1bd7da76c875359a208003e41d20d806b82640aa03601800a4042008,29,0x3961176298c3df077415521e2c131026402d0003c1660442026025742ba02ad0f80281405200040d080e905600ac10bb62ad055a832d⟩,
⟨31,0x69bb3a00f004801c0060021,50,0x781680884098835008e900be12e026804dc00b20e90032803201480bb429b8538157c103c5600ac10b282b102cf84e90a80142029e801f0f802b502c685950b24164448484f80008176c55a073e055a0ab029d01ad033a2ad455b0416⟩,
⟨98,0x358fa3e0db04001f20f106c03501700b2053025806c029,10,0x4680aa4136a26044c308c8065a27381cb03a4⟩,
⟨171,0x6b1c43a0d806b03501900a603900dc060029,4,0x8720bd84c08986⟩,
⟨98,0xd3706d833010007c83c41640a8050027c132090044821c0e006001e00c0028011,28,0x5f215004010634065a02ac552069803c201b418380620a742b1056084150f8002901768abe08261cf000206960c5c18c43180416⟩,
⟨98,0x1a6ece808c41f20a804801c0060021,49,0xf15a8110056784bc158a15002750541134401883c8016804ce01e43f006300d2c1dd413107ad0bf829205320a43121213e0156853a035a2b1056084150f800ab0052003205da2af8209873c003e00102ed8ab4033a2ad455b0416⟩,
⟨109,0x6c8f5e9ac70db03e41700b7059025810007f02c80d8052027,15,0xb2c1e88561099e235019683d9072c0e545690ac7145a2b5056782cc⟩,
⟨171,0x1af4d6388c01f20f1074036019a0b70598280132087,14,0x40c893712dc234c4c28a3e119223a833e08bb0f20208c3e00aa9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨98,0xd3767401f20a804801c0060021,68,0x1192261034986961484298c03680ab0050071024a846c08f601480f5806602601a105080a05061c0e901d305c115a8110017c8acf158a2794283053c0a8013a82a089c9139414d44d105c40fbe0ca85568aa900c400c805202ed09f000102ed8ab4055a14e80d6819d156a2ad855f041315882b0420a873c003e1f001560416⟩,
⟨98,0x69bb3a00f904801c0060021,21,0x6080dd8212c434862f00c41f0048485db15680ab4156053a035a067455a8ab608261cf000f8416⟩,
⟨109,0x1b21d63e7401f00f105482640e0060,5,0x50410d42b444ef09e0⟩,
⟨162,0x33f99d00cc83e01e20d705c02dc16409001b00c0052021,43,0xc24098005c0abc0b3005109aa072c12f01c8832c131814f80d68aca09d613e04e885a813c02b1056084150e78281456a09df0e7c00c8002019d1486298051f0a4a147e1a1015605db15682ad455b0416⟩,
⟨92,0x1b21d36e7401f00f105c02640c0048,9,0x9490880017029f0ac415822b1456509e0⟩,
⟨162,0x68fb3a019907c03c419a0b805902c012007401b00c0052021,50,0x2bb80ce01a2229c2ab89920f0a23141ca83960f1826180510684074814e855f02cc02600c4802e02ac15a227784f00a0515a8277c39f00320008176c55a09690a7c2b1056084150e7806b40ce8ab5156c28fc5300aa1147c2a785208416⟩,
⟨171,0xd916bd358e2300a403d01c20d806b0334128068028013c092008,7,0x108009d8783084225ac2678986⟩,
⟨197,0x347d9d00cc83e01e20e805c02c012007402600c0052021,57,0x79d0d9425d019600ab038825c824a846c11761e404f280a21346227448484eb09f02744508003200080c484b4851c08f62b2829f02ad0a740e9834203a405f001700d6819d140a2b504ef8ad113bc27805620ac1082a1cf039f02ac0bb62ad055a8ab614862aa851f0416⟩,
⟨197,0x1a3ece806641f00f107402e012007401800a4042014,61,0x423092a04ec236016601a00cb04f2800d096e133c4d188b409b814a80628aaa1488290c51f090909d613e04e88a10059804c0189003212d2147023d8052014800102ed8ab4159414f8156853a074c0be002e01ad033a2ad455b02ac140a2b504ef8ad113bc27805620ac1082a1cf039f0416⟩,
⟨198,0x37afaf4d63e6883300d805c026412c0490120084030008,11,0x3c0b404bc04c81e5410900040bb62ad055a82ad⟩,
⟨92,0x69bb3a00b804801c0060021,73,0x79d0d9425d019600ab038825c824a846c11761e404f280a2134622c82950aaa148803145218a3e018c1a101d203a605f014704b4847b00a40ed00f5806c0624017048482ad034c14e829f0aca09d613e04e88ad113bc27805028a1015a8277c052003205da01b40310ac4158210540d682ac0e7c2af8209873c003e00102ed8ab4033a2ad455b0416⟩,
⟨31,0x34dd9d004801c0060021,40,0xc80cd416482c006240e9009380660f7a0ed402e003201480bb40368a0515a22b502d409de13be27800310ac4157c2b0420984150e78007c0d682ac0008176c55a073e033a2ad455b0416⟩,
⟨92,0x1a6e07c8300172090,4,0x7d41f004288416⟩,
⟨98,0x6d3b645a6ece804601f20f10740260120020,33,0x440046e1ad808f88ec0748268835e05400a74212c01880ed0a920fa810e04f80008176c55a073e033a2ad455b0ac51594104c5620ac1082a017039e0416⟩,
⟨100,0x34dd9d005482400e0030,43,0xa6827005bc0b8007584e489ca0b8815003ef84a50d381a7427c05db15681cfc0ce8ab5156c28844f689d10faa01885688ac90b0427d04f60ac41582105439e058313be1cf85678ad413e0005400f8416⟩,
⟨93,0x6f5b3a016008e04041e20e804c82400c2020,38,0x25e06a108f6131027f02910540070c23201ac0506098002e85bc0b8027244e505c40008176c55a073f033a2ad455b09df0e7c2b282758acf15a813e05620ac1082a1cf02a58416⟩,
⟨93,0x19fcce804441e20e806482e013209003080c0052020,63,0xce4086888a025824344ec81ec03d61f9c3f4010700120990130004000b611ec210094603981bf437f842d03861a5434f863008c81cfc56504eb09f016a405200320008176c55a019d156a2ad82a588ee155e23c83ea8ac41582105439e0acf14861f7c02e8a2113da27e44f589df15a827c039f0416⟩,
⟨93,0xcfe67402220f107402e013209003080c0052020,28,0x62400ac0e3044000ba13e039f0a0c13d82b145650acf15a22b245620ac1082a1cf056a09f0006400102ed8ab4033a2ad455b0416⟩,
⟨21,0x1a6ece802400e0030,53,0x8020f3a2a9031987e0065a1a1434c05fc0f5a29184c288e20fbe23c83e089a20f72150002e82ed00c81f54031005c15a227442c10ac915882af85608413082a1cf0275858313be2b3c4fa0ad413d827c000a801f121213e02ed8ab4156a2ad839f0416⟩,
⟨31,0xdd569bb3a00f90788264120070,57,0xa0b027e00442b0026e007c266413208610f161e4c068014b0dcc12f022004e00d0a26300eb07ba0a80181434e0ac515a21f544e884eb159412945648acf09f0001039f041315882b0420a86080c1618bc43481c107900674484837f002a017039e05db15682ad455b0416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨93,0x1babd9168fb3a00f907882e01600a904c82400e0061,37,0x4c4097816f414b098c1392171027007ba11d80758302805a03a61f544e884eb09f006745620ac1082a1cf0304060b0c5e242443485db15682ad455b0a2215a8152c1538416⟩,
⟨100,0x1a6ece803e41e20d804c82400e0061,31,0x1e2c07c06e611c01a143dd05850008104c5620ac1082a1820305862f10d207041e4019d12120dfc00a805c0e78176c55a0ab5156c007c2a58416⟩,
⟨108,0x3757ac7ce803f01ac0d404801840b0049,20,0x50212cc130029701b009cc2de80f8157600102ed8ab414442b502a582a7038c067455a8ab6⟩,
⟨93,0xd3767401f20f104c82400e0061,33,0x60e14b423e83e889c900d810e03e587cc09ce019002e841315882b0420a860b0c5e21a40e083c8033a24241bf801500b81cf02ed8ab4156a2ad800f8416⟩,
⟨31,0x69bb3a00f90788264120070,47,0x558137826a007c09903c5807a0b7a1b9825e08e00d0a26303dd02ad09d4161437606ef0a7401744fd0ad4003e182c304062f09f000102ed8ab406fe104c02e086903820f200ce8ab5156c00544848ac41582105439e0416⟩,
⟨93,0x8e01f40aa02000e8050022005,4,0x2ac09bc135003e⟩,
⟨100,0x1a3e07c83a01b00d705802a410e036,4,0x7281a2435383a4⟩,
⟨108,0x6a6f3a011c07c83c41ae0b804f82600fa060010007402200c,25,0x9690a7211ec40108e5134409b027f00e8097a055802e826a09f02aec5620078043800102ed8ab4156a2ad829d098c⟩,
⟨108,0x6eaf47d9d007c83c41ae0b805802a4130090,40,0x11301ac435f89990d7618cc55208ec11e4184c47009c913b216f40360260007a015406580641334242400205db1568067455a8ac1082a1cf0434821c156c0ab029d054913f027e856a0416⟩,
⟨79,0x3757a3ece803e41e20b80548260120031,51,0x1e0802784b3067610702100aa80672003047583b2103a0af03c7882a023e00f411708150748238c35e09a209d4040c03609fa13f02b5027c0abb06fe2af84348ac41582105439e02ac00f000c410e00040bb62ad00ce8ab5156c14e82a48416⟩,
⟨31,0x34dd9d007c83c4120070,51,0x380b6035101a00ce443b84400d601ad8476006211c626880750ac515a215002758aca15922b3c027853a006201e015605490438007c5620869157c2b0402e01c10826105439e090909f00f2000205db15681cf80ce8ab5156c0dfc00a8416⟩,
⟨79,0x69bb3a00f90600260120070,35,0x9801330055045c01902c4010315882b040e08413082a24241e400040bb62ad00ce8ab506fe0054275859209f027e056a0591003e1cf810e0ab6055814e82a48416⟩,
⟨79,0x34dd9d007c8260120070,20,0xb14227c35609d10a2a2b10560837e0a70013c2a485db15682ad455b073e06fe00542c9001f⟩,
⟨92,0x19d007803a41c00c105402400e0031,25,0x2b038c110001c858a0a2a16385620ac106fc13e000205db1568067455a8ab614202b502c8873e158a2b282c90574⟩,
⟨92,0x19d007c83c01d20c104c82400e0031,33,0x47e092a273c01401c602960df42d2858b00e610dc4ce886610ca1398281880500b815d027c00040bb62ad00ce8ab5156c16545080ad40b221cf83e107b7⟩,
⟨98,0x33a00f907803a01820b00548264120070,41,0x4b4098e16f446002940b8224b02e20409038c0fc83ef87d401f20a9c3e587cc086e1a3034684e60a06201448480040bb62ad00ce8ab5156c13ac2c904f813f4288856a05910e7c1f083db8416⟩,
⟨108,0x3757b22d6384041f20e006081600a0020,8,0x53416f42e0892c125a17105110ad4⟩,
⟨115,0x8003e41d00d806082c0140099,3,0x23b43d987c0⟩,
⟨92,0xce803e41e00c104c82400e0031,47,0x11ec350848709fc12f014d829309501a500d6028304c009cc2de80f80b8224b049685c400e60a9c4e885150fa42b10560837e00c401703db87c2121200102ed8ab4033a2ad455b037f159413ac2c904f814442b502c8873e⟩,
⟨31,0x1a6ece803e4120070,70,0xac841c09c0126414b05c10e6409b801f099b01ee1f8007c026410c21e2c3c982930dcc12f0342898c0f7415002e20a440c0a1ee415688ec14aa182c30401d30f5e01682c409d10fa42b103178abe15820704209841500b81f000278a22142e27e82758ad40b24164400f890909f00f2000205db15681cf80ce8ab5156c0dfc00a8416⟩,
⟨79,0x6c8b58f9d003f81840be05d,6,0x13704b104c0134c14184f8⟩,
⟨79,0x3757b22ce804041e20e004801840b0050,27,0xa042588260098809cc2de80f8139617040278296053013e000205db15682ad455b0a2215a82b1056084150e780a9c2e20416⟩,
⟨90,0x6c881e209003081680b2011,7,0x11640e18ac41582105439e0416⟩,
⟨92,0x3645a9bce808c02c014808003c41d00e005802000c20580280124040011,21,0x13a084e033c266847b1144124814b0298035600102ed8ab4156a2ad856504eb09f02744562014b⟩,
⟨98,0x1a9bce808c03e014c0a504001f00f107403441600990280138092011,19,0x15dc0af8040019e2290451046608d2124827c00040bb62ad055a8ab61594274456209e0⟩,
⟨99,0xda76c875e9ac8d4d85202200fd07883a01700a902c015c0a004f0248080022005,10,0x2ab8063028404e82108990097812fc562014b⟩,
⟨98,0xd1f67401fe0f8054826412007002e8140092031,64,0xaf405ec0b188a31136119400784cd090c12c40318062142628bc45583df0b7a13ec27e0aca09d627c050b8a190c14295c303862f0f7824240a580a600082b4402e004f00b413e0153869d13bc1a702ed8ab400da219c4e88ac41582105439e0a2214202b504ef858d0e7c27801bf819d156a2ad82e10416⟩,
⟨115,0x37afb22d63e7400c205f0278124048011,13,0x3e001e0980258827f093013e000205db15682ad455b014b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨115,0x6f5f645a9bce808c03e010007883a01c00b003081700b00500248090040011,20,0x2c40100067857708f62290451049200e60a5400205db15682ad455b0aca142e28884e88ac4⟩,
⟨162,0x1a9bd1f67404602240f804001fc0fd07c03c41d00e005801840ba04e,27,0x123814286cb112c192413009ac10f2137413589b7111413344b0047b1148228824905db15682ad455b0aca13a22b104f00a7b⟩,
⟨79,0x347d9d007c02a41320900380140092031,65,0x7f408ea09900ba096a113a09b8007898c099a121825884cf00c602882de806209f813f8039805c014c052c2320004159413ac4f80a1014442b50568860a054e2ac434e89de14aa295c303862f06fe1ef0484804f00b4067427c069c10ce176c55a0ab5156c27440368ac41582105439e058d13be1cf84f00416⟩,
⟨92,0x35380f107402a41320900438184090011,6,0xeb04400870105439e0416⟩,
⟨79,0xd1f67401f00a904c82400e0031,21,0x4f038c017003685db1568067455a8ab6158a2b2843389d115882b0420a873c13c0163439f0416⟩,
⟨88,0xd7a69bb3440f807882c015209804801540a0049,43,0x295c38b08860d601fac40e8339076a00fc0ba047b04c801600068052014c020011b8aca14202af82098ad113bc03c84f009f815a8277c39f0ac41582105439e00780062087000205db1568067455a8416⟩,
⟨61,0x369da3ece804601e40f107403841ae0c905802a4130090,28,0x21600f411706b607481be835906c80c64252439f0ac41582105439e02ac00f000c410e00040bb62ad00ce8ab5156c14e82a48416⟩,
⟨21,0xd376740120070,49,0x1670018088402c00d0046e110001e8540006201e008180ed0558152410e004f15a2219c4ef09d115882b040e08413082a27e0562873c15a813ac565058d13be278000f837f002a242427c03c80008176c55a073e033a2ad455b0416⟩,
⟨31,0x1b21d6383e00e20550248064022005,8,0x1a0050411b81c70b3600c44e889e0⟩,
⟨61,0x6f5f3a0055028011407802000b8050022008,13,0x26003000558082841d009200102ed8ab4156a2ad84f809fa⟩,
⟨61,0x1ac7d3767401f00a904c02400b0050,50,0x4a286b210b811ec2200ac1037e06f41bf804b0300098000d003d002c0ed01d98114023e088402b03c8157414e8156007800622b1456509f013f02b504ef89d10a80007c075054509d6278027c021c002a067439f00040bb62ad055a8ab6⟩,
⟨79,0xd646b1f4dd9d00790384152090026012006c031,20,0x128a1ac842e047b08802b040df81bd06fe0f202ed8ab41574067455a8ab60a74151400a8ac5⟩,
⟨86,0x1ac7d3767401f00a904c02400a0039,57,0x1020d121a9c30f032e0d9018c842e046b02fa06202200ac100bc0438092004f007e005800802b907902ae829d0ac5159427c04e885400206007c03002600026107003c02ac00620870260003d01d4151400a84eb13c013e00ce89f815a8277c39f00040bb62ad055a8ab6⟩,
⟨61,0xd63e9bb3a00f80548260120050,38,0x20004f020a012c0c0007e00ac018013000130980107001e82ac00f000c456509f013f02b504ef89d10a80007c075054509d6278027c021c002a067439f00040bb62ad055a8ab6⟩,
⟨79,0x6eaf58fa6ecd107801f00d705482600e2060028812003e011,47,0x232c1cf8a7313581bc830e06b210981a9c42686fa0c64217023d83a4086611005608413082a16d00e901d10a460e98132006004ca001029d0ac5159427e056a09d10950072c36505db15682ad44ba0243043815004f00416⟩,
⟨86,0x1fc0f807903a01bc0d806b83401920c6054825811c087,11,0x22f83ce8aa10d501a9c53981020dfe18783190004⟩,
⟨88,0x69b01c20cf05d02a413e036,3,0xe782078416⟩,
⟨86,0x6b1f3a027e07e83e01c20d806b834019e0a904f8130090036,19,0x15842e044000b011fc1d30909158a2b284e889e00d9425d034386470bb62ad055a8ab6⟩,
⟨61,0x6b1f4dd9d007c02a4130090,43,0x3020e0082023e01582de805d007c09dc130004f092a090c25381cb039a12a001e853a055801e001889fa0a80040c4fc0ad413be007c075054509d6278027c021c002a067439f00040bb62ad055a8ab6⟩,
⟨79,0x6a6f3440f8070835c1a00cd060828012007102a8144040014,24,0xba09902de87f0124a14c429989740924129c0e680040bb62ad00ce8ab50a74151456509e013f42b504ef873e⟩,
⟨61,0x358fa6ece803e0130090,50,0xbe8260059a00f801f8109021c013c010047b08802b041770094034e20481bb83ea007a007c08180ea0a8027781e4059b0a8a005415600780062087000205db1568067455a8ab609d613e05628aca13c027c04fc0a0515a8277c39f0416⟩,
⟨79,0x37ae0f804c01c40600290100064022008,4,0x224089011109f0⟩,
⟨86,0x1b2113303e01b00c906302e01600a904381c40a2011,10,0x35b0ad10df416744e785a303a407442540632⟩,
⟨61,0x1a6ece803e0130090,48,0x10b2040432386b20d0c1a9c20480cb11800e9802b063210a40bc4177004f0d8e12500e684a8088404900df8149081e2b04562003d13f027c056a09df12120f2039f053a0a8a00541560031043800102ed8ab4033a2ad455b0416⟩,
⟨79,0xf907403601a00cf06482dc152087,17,0x86110542aa046986f214ee29cc42686fa0dfe1890363863210a210243538416⟩,
⟨86,0x33a026707c82a40e20600288080032011,35,0x98002a805d13f427e02de8ad4134a1b045678541132812ec5650ac50880013c21e8243038e12a027c0abb00f000102ed8ab4156a2ad820a88530a740e984600416⟩,
⟨88,0xd1f67402200500180080022008,12,0x2fa098019a803e007e042408700040bb62ad055a8ab6⟩,
⟨92,0x6bdb53a0fb07c833c13a09003d81800a204c,13,0x5b70a72129c4ba0acf0fe015044ca0aca08f82b1429d04a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨79,0x68fb3a027e07d83e419e0a904c02400f6060028813009001c,32,0x159e2b502a009f808e2018047703a40dfe013c3638632088001701320260157600102ed8ab4033a2ad455b085115882b04254043d082a214c29d0416⟩,
⟨92,0xce809f81f20f2074034019e0c9054827c0c004c,31,0x26a42ef8687108c133c23d84ea0a8211c44770a7714e61bfc26e06c70c641ae848484f810a22b10560841510a614e832385db15682ad455b0416⟩,
⟨79,0x1a3ece804401f20a904c02400e2030,50,0x2de896d00ba25e44fd05b715a8129c4ba0acf0a82265025d8aca08f82b14220005c04ee099402789cf03a4074424a843d00ac090c0e681c7095001600d384f815760ab003c0031043800102ed8ab4033a2ad455b041510a614e82a28416⟩,
⟨86,0x37adba9d90e8fb3a011c08c03e41c20d806b83401920a902a8080032011,34,0x2a83a404c01a9c02e86f20b7820784d28aa811dc29dc37f86160d9018c848480780008176c55a0ab5156c2144564886f13a22b3c5620ac1082a214c56a0416⟩,
⟨88,0x1baad36852019007102d0154032011,12,0x39208dc2b984400b362b445648ac415822b145650acf⟩,
⟨79,0x1a6ece802a4130090,47,0x1248120094700ac1858319005810de133c07900ea0a8027442758aca159e28304fa09f915a827b04f589f0009e2b1056081c208261054429890909f000102ed8ab40e7e1cf80ce8ab50a74151400a821c156c0ab001e8416⟩,
⟨86,0x347d9d007802a01300900300140090030,30,0x264859e085c0c8804a0ad3076401b80970a1b13e8280456a022d014827b04f802ed03542af839f02ac0062087000205db1568067455a8ab6⟩,
⟨32,0xcff67402000f906883241820a804c02400e2030,59,0x1fd41320881059e027855705bc014a0ae8552816100142360069089f01281e9807900ea09d625705648acf13e8280450a89f915a801004f609eb13e011ec01009450a2a2b105608ac000ac119027c073f0e7c166c2a282ac00f000c410e0004033a1abc2ed8ab4156a2ad847f84a8⟩,
⟨88,0x3539a6dce803e41900c10388180032011,17,0x76047627444cd098e0a281454562044015822aec00205db15682ad455b059b⟩,
⟨32,0x67fb3a010007c83441820a804c02400e2030,23,0x280404809ec00ac0bb80920ac000b00080254059b0a8a0ab0018821c0008067456286af0bb62ad055a8ab6⟩,
⟨92,0xd3602a01300900388124032008,4,0x140227b011f8149⟩,
⟨88,0x19d007c83201820a804c02400e2030,25,0x2220ad82b5028a06c30a2a2b10221005c05dc016039f059b0a8a0ab0018821c0008067456286af0bb62ad055a8ab6⟩,
⟨92,0xd63e9b33a023108003401920c105c02a0130090030014409c04c,23,0x147c3f0046a100425d03d306c40876201829984a710241454484853a0d5e176c55a0ab5156c11905240a54⟩,
⟨94,0x33a019a080038419e0cd06082400c0051,5,0x529094e2048484853a⟩,
⟨98,0x1b21d3667402000f907903801a00cf06683241820a004c01c40c005101800a4040011,64,0x2ec0b0008c83a603a427943f8847607b205f44410725080c0d1843b07ed12c422482bd07e004ee29f04178aaa100025d44030aa515481e704ce06310c5c0ca037f84d0097e132c36108ee09d203a411186c4121213e029d0078006208705240a6e11ba23fc56000a40008072c36385db15682ad455b0416⟩,
⟨99,0xd3603e41e60e004c01c40c0005,3,0x3d029e85a6⟩,
⟨86,0x69b33a010007c83401820a804c02400e2030,82,0xbb02c002320e980e903d913ca1034443888202fa11d81a308760e421fa03f6889512c415e839b827714f820bc4d38aaa12ea1fe85528aa40f382670318862e06501bfc26804bf09961b0847704e901d2018811186c400c60178363847d092801700e581cd014801581770ac0121213e039f059b0a74151415600780062087000205db1568067455a8ab608c829205288a6e11ba016047f8416⟩,
⟨92,0x6b2353619a08003841740a004801c40a2011,8,0xa5211ec24904a70396073429d0545⟩,
⟨94,0x6b1c3c210007c83601920b8,6,0x4798959154c23bc5488a90⟩,
⟨98,0xd63e7403c019a08003841a00cd06482800c00500180080022008,18,0x56a09f0159e0424293003e0fc009904b5851f121200102ed8ab4156a2ad8299053a⟩,
⟨32,0xd376740130090,58,0x3fa85bc0fc0058429300d209962b3c50a84af15a827ac4f509f0034e010023d806209b82018299053300bc0170409051515882b0402b0a4811ba016001008ff0d5e0ddc12a03ea009e00f401882ac0438242427c00040bb62ad055f8aba0e7e067455a8ab60a74151400a8416⟩,
⟨61,0x33a010007c8324182099,8,0x11ba1a8048485db15682ad455b07c0⟩,
⟨79,0x8881a009a04901800a4022005,8,0x25c07ac500805013d827ac0520032⟩,
⟨80,0xd6367401980a80388124060011,32,0x30c01c009d8a12142c282c028805b04d001e41300106021006a802780cf0080072c23e84f81580029001900040bb62ad055a8ab606180bb85608ac4⟩,
⟨81,0x19d008801a00a004d02480c0052011,21,0xac03060b2005482f50276280050589fd00b609800830108019e010001900040bb62ad055a8ab6⟩,
⟨77,0x33a020808804001f20c104c81a00c005001800a402200c,45,0x38800b2137010500d0005004dc2b280ac009a0d180c18277020c042027c053a04b61f003db8ac0006401444fe8a0b13d028681d302cc0152001034203a505ea2800221003d15822b1028a87c20bb62ad055a8ab6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨77,0x3753b21ce8082022010007c830413207103000c0042011,56,0xa76017c47a85990b78237810507df15521fc43f7842604c4099009d8041009405a0024804d0b840f702bb036206c802b405482f5145c28685000a0b144827f429d025b0f801edc019000406180bb8560805007c0071c221003d158814543e105db15682ad455b0416⟩,
⟨86,0x1ba9ce808242000f906082640e2060018008402200d,50,0x1c882f5037228142de00e10a9a15984d509b91176141c47b06c4065a298c41c88de0ee81f7c5548a970fe21fbc3c5826204c801040b40ab80008166c29d07c00f6e0c301770ac100a0110801e8ac40a2a1f082ed8ab4156a2ad81f00416⟩,
⟨88,0x19d008003e41e40c105b82640c0054,13,0x4b809b813a402c86c409f0176c55a0ab5156c14e83e107b7⟩,
⟨89,0x19d008003e418209f04c81800a8036,19,0x299046f039c1334263802c07fd074a14e83e00ac1158814543e106830bb62ad055a8ab6⟩,
⟨77,0x1ba9d90e74022010007c830413207103000c0042011,44,0x57c013816184240754153425609e913fe077c0d401b6060e016406880d000b6099c03c827704c004180840056009a13e0052003200080c301770ac107c0071c221003d158814543e105db15682ad455b0416⟩,
⟨77,0xdd4ec873a010007c830413207103000c0042011,32,0x1a0002402c01eb0a7a01a80970acf1402015856a09ec13d627c002680a4006400101860442007a0bb85608ac40a2a1f082ed8ab4156a2ad81f00416⟩,
⟨61,0x1a6ece803e4182090,59,0x1fc413200410b78016c005057601a00d881b20058015a07ac29e806a01520bd40970acf144e28044fe0ad413dc27b04f589ea13e0049002681c700a00c30221003d006402901770ac11588145429b87b70f8400102ed8ab40e7e1cf80ce8ab5156c14e82a2837707c0008000a8416⟩,
⟨77,0x6c875379fcce804441e00b804c81a009204401800a4028011,26,0x3bd877608f60ce43c587b913a22b2801f82640fb42b3c004805b15a8013c4f589f01588029001900040bb62ad055a8ab6⟩,
⟨78,0x67f33a020908003e41a80c005002641200720388124088014,53,0x52b12c813a438b80e313b220a839d070e11ec291052f07eb065a23cc51f07740ee40ce446f07df15522a68109078b007e05d013102640012016c48484f80b3614e82a2825b0f802b185620ac1082a029001902ed07c000102ed8ab4033a2ad455b0416⟩,
⟨77,0xd1f67402000f9060026412007102a8124088030,53,0x3961176298c19687be0ee82378554878b04c409900b4010603061a1005602cc07480b2005482f70276280050589fd009c0ab40d5004d00f41324265873e0b3614e82a287c015882b0420a80320008176c55a01c7033a2ad455b030c05da2af81f00416⟩,
⟨78,0x8200e2068030015009204400c0044010005,7,0x1098105013b00de286850581c7⟩,
⟨79,0xd4de8fb3a020908003c01700a804e82640d006002c81500a004902380c003e011,44,0x2f614a4232847b04f402b4522017e00a206a805482f7147c03584f68a1813fc28285010a930424159450e07790f7212b010504b0084c242400205db15682ad455b053a04b62b101768abe097613e0508878b⟩,
⟨80,0x1ba9d90eb1f3a014905c02640e204901800a4038011,31,0x1c3c2de01740eec1ee44e8857602101f68567836206c8289c4f78ad4016428385078a100b3600c800205db15682ad40e3830c04c01e2c1320ab6⟩,
⟨77,0x68fb3a010007c83001320900388124088030,31,0x13c09d806f00a00990130005b009c013439f873e0b36151412d87c015882b0420a80320008176c55a01c7033a2ad455b030c05da2af81f00416⟩,
⟨78,0x1b21d63e7401f20f0066831013206002c81500a003000e0044018008,24,0x13261e0c25e04dd0fe01de4275820a0fb42b3c50d8ad413d827c03c5810804c8098055b090909f014e812d87c0⟩,
⟨79,0x1baad90eb1f3a00f006c033417009904b02500c8054,12,0xf0a28fc2ab877109782b443dc84eb15921f6856784f8⟩,
⟨79,0x358fa3ece804001f20cd062026412809003881900a804c02480c003a00c,60,0x130825b04cc04780c7e1e642bb85bd0f3029343fe006b02b80d085540a63147e28f81a303350eea1dd03b882cc0748060c0c40267055a02a417b8106035428144f80ad4009e1cf82cd853a0a8a1f0005200320008071c0ce830c05da2af81f002730d0609dc13285db15682ad455b0416⟩,
⟨79,0x1ac7d1f67402000f9066831013209003881900a804c02480c003a00c,52,0x8f029844b683950aee16f43fe006b02b80d081a3033505980e900c1826701520bdc08301aa140a27c056a0acf09d413ac25e078c0f20013c341827704ca09cc27c059b0a8a1f0005200320008176c55a01c7033a2ad455b030c05da2af81f00416⟩,
⟨77,0x347d9d008003e418009904801c4092030,35,0x2b3c56a014513e004200270260009e11ec25d80cf01a203400248420009a13e039f059b0a8a2b10560841500640bb455f03e00008176c55a01c7033a2ad455b0416⟩,
⟨78,0x6eab643ac7ce803e41e00d806682640c8054,17,0xa3f0f0a1a583c6055709782b443dc84eb15921f6856784f80bb62ad055a8ab6⟩,
⟨78,0x6a6f3a00f904c82401000710248114060029,32,0x30e25c824a8364020c009051409f015a8013823d84bb019e03440680049157013e039f059b0a74151456200320008176c55a01c7033a2ad455b030c⟩,
⟨36,0x1bd7ce802401000710248110060029,18,0x2128972092a0d9009d80241450284055c00320008176c55a01c7033a2ad455b030c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨77,0x1a3ece803e418009904801c4092030,40,0x27628301640a250aaa02a41b300c406d016f02e00ad1134a269856487da15a8009002705c4009a0c300e3873f0e7c166c5620ac1082a00c81768abe07c000102ed8ab4033a2ad455b0416⟩,
⟨78,0x1baad3767401f2090,30,0x30206060a6a18c02200ac50f72274456507da159e176c55a0ab5156c1cf82cd85450f802b105608415009a104c01e837707c0008000a8416⟩,
⟨79,0x67402000f906c0324140099,9,0x5fc11ba18c048485db15682ad455b07c0⟩,
⟨80,0x37afa3ece804001f20e106002640e20600240110060011,46,0x3ba03a10f160d442960264066a2a4c01f003f08f80b301c6001003720cb400b0130026404b84ca04bb06322b14220004f0f722ae048484f8157614e83e00415014800c81768abe07c000102ed8ab4156a2ad85028416⟩,
⟨80,0x1bd7d1f67402000f906002640e20600240110060011,33,0x78b04c819f801f03a40020256c099012e08800c7056285400a0c14f02a080500b362b105608415014800c81768abe07c000102ed8ab4156a2ad85028416⟩,
⟨86,0x1a6ece804041f2090,44,0x13482ab40dd838c074c26983dc81b9065a04c82a08994063216a85650ac5088014d42e20ab8157614e82a2841500640bb455f00040bb62ad00ce8ab5156c0134209803d06ee0f800100015140a2b500270416⟩,
⟨88,0x37afa6dce804001f20e106c02640e204802280c0052011,32,0x11ec2aa44dc838c0ab02b480dc832d01a604c82cf899409760c642d509d315942b14220004f0f722ae027c0abb0f8000c800205db15682ad455b0a05⟩,
⟨61,0xd3767401f2090,40,0xdfa1a7c477060612b618c02200ac50a8014f0275054100b01080028005615a8013802682ed15882af85608413082a00f43e004f80bb62ad00ce8ab5156c14e82a2837707c0008000a8416⟩,
⟨77,0x19d008003e01c009904801c4090030,79,0x16f415a80d30fe2155423b094402f21f803928882068c1cd839681880ffa21e844883d90f3a03f81cc847d0d900cb000b04d0097013705220a3514c01a1016607b314fc28f803501300bfc17f0109803201481efc032831a0c600bb81fa840f15802b442210ac10b3a2b1029e850709d214f848484f80008176c55a019d156a2ad829d054504b60f804f00a0515a8277c39f0416⟩,
⟨78,0x6b235379a20f004001c20c9050018002200d,10,0x28f847b04c8010001f00040bb62ad055a853a⟩,
⟨77,0x1a6ece80400120048,70,0x4b8872b0ff817e41a307280bc009dc0c1818802100418027073a00b829745220a4d1484290451f0a9c15261a1037605fc05980e901da8130026404b801900a406480bb43180ac4157c11005608413082a1f083dc804d121200102ed8ab4033a2ad455b059b0a7415141bb83e0004000545628aca13c027c05028ad413be00f439f0416⟩,
⟨78,0x3757b220e403841920c405c02801320870388180078030016809002200c,19,0x1bec4a286c808f6144419f05bd00d60570002053a15942b505620ac1082a1f083180416⟩,
⟨78,0x6eaf69db22d90e8f83900e1064828013208704001c40d006001800a402200c,19,0x107c1b50555058e0b0819a804e08400040514013007660ed40970a0515a800c80520004⟩,
⟨78,0x1a6ece80384120048,56,0xef61e2c23d82640672010001f003f009c292851f8a780dd817f01da812e15a200c8052032413bc0bb43180ac4157c11005608413082a1f083dc89090008176c55a019d156a2ad82cd853a0a8a0ddc1f00020002a2b1456509e0140a2b504ef803d0e7c17100268416⟩,
⟨80,0x6d3b643ac6cd1080036c10107c03c01c00d806082dc132036014809c02200d,22,0x1c5856013400b083f8847d04c80cd40208040007c00fc0020ac007ea2b0456206840bb62ad055a8416⟩,
⟨86,0x369db210b802000e204501800bc052027,6,0x20f836a0aaa0b1c161031a⟩,
⟨77,0xd376740120048,72,0x65826482b3092e073215542de8893067e01ac0ae0346066a0158008005014c02acc551868405980ecc51f05fc00d404c00970213006402903df8065063418c017703f5081e2b00568844215821674562053d0a0e14f802705c4009a242400205db1568067455a8ab60b3614e82a2825b06ee0f80010001513c028145140ad413be00f439f0416⟩,
⟨78,0x1babda76c875e5a6cce8036019a09904b01c4092039018009c02200c,27,0x28fc3e507950aae16f425f00d10214003c00803c815a8052c0e383f50f7e103c48480a405dc0f8000205db15682ad455b0416⟩,
⟨36,0xd3667401f009904801c4092030,56,0x13ca06f04620aad0fe21e502e2026204c80090020803e009201385688684074c167423e806a01520bd4097053d0a0e13a429f0051062c02903e107bf05dc0fd4207890909f000102ed8ab40a7415141f009e013e0281456a09df0e7c11900a581c7033a2ad455b0416⟩,
⟨65,0x19fccd106701c20cd050026402200d,10,0x3bd878b04c80ce401f003f0008176c55a0ab5⟩,
⟨21,0x69bb3a0090,60,0xf0a1e302ab84bc01a2003c0080041149428fc063068407480ed423d82f5025c014405202ed03542af820987c20f722b443ec09de1588117c5608024038e052c0268a0513e02b502758aca13be278001e837707c0096c010053a0a8a166c00a819d0e7c13e000205db15682ad455b0416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨32,0x34db9d007c03841a00cd04c82200d00300148040018008,36,0xdf61b2022004cf001a13700cd0a78084017f42fe0010076a07ac0970909034013ac27c09d1158a2b284f00a0515a8277c56407d015882b0405200040bb62ad055a8ab6⟩,
⟨36,0x347d9d00cd03e01e00e106803341920c004c8220072010,42,0xcf07e012361a9434f06c80658133c26e019a147c14a855983a40bfa1bb02fe0307076a24242ed8ab4156a2ad80d004eb09f027442a587d005da0f802c989de13c02b305640ac41582105455f0416⟩,
⟨61,0x19d011083e01e00e106683241700a604c8250122029,43,0x1c3c48d871a0fc0267c07f06a50f3a1b201960685099e13700cd0a3e0a542acc2fe86ec0bf82424002062b0340075c27584f813a227802a587d00e8a2b1056084150ca8176c55a0ab5156c29145250416⟩,
⟨61,0xce808841f00f007083341920a604c8250122029,27,0x1b202f08641130c1f803c20740120223f801e89090c5606800eb89e00fa02b1056084150ca8176c55a0ab5156c29145250416⟩,
⟨32,0x1a6ece808841f00f0070833413200c,50,0x2f086410d901f804c3078b0f1800f416602ae0048110001b0020062a0290176837a07c0164c48480040c5606800eb8abe08262b304ef05a8158a2b284f00a0515a8277c56407d00e8a2b1056084150ca800542ed8ab4156a2ad85228416⟩,
⟨32,0xd3767404420f8070833413200c,29,0x7400f221f803da86ef0c9817b036f87600040292852289090c5606800eb84130fa01d145620ac1082a195000a85db15682ad455b0416⟩,
⟨32,0x69bb3a00f8070833413200c,23,0x133c26e0602033428fc51c80200c5606800eb8ac41582105432a00150bb62ad055a8ab609d6278027c0416⟩,
⟨36,0xcfe67404400f8070826412204d,43,0x9801b04400b2618f819306da09b80bb432304cf0f781ba030106ef147e28e4002062b0340075c56604eb09f02b444ef0ac5159427805080ad413be2b203e80ac41582105432a05db15682ad455b0416⟩,
⟨61,0x34dc0f8078030015004d01b80b4018005,25,0x3cd01cc056c2aa833e055e0de8193059315982b444ef09e0140a2b504ef8ac815882b0420a80a405da2af82098416⟩,
⟨36,0xd3767403300f807082c013200c,58,0x2aa855e016824c4220050f007a0ce438e07c40e261fcc17687e013040e9048088fe0d1617e830105fb0dde2424002062b0340075c4e88ad113bc2b145028ad413be2b202a587d0158829145250a6f004811ec0100aca13c02b0420a8abe082619502ed8ab4156a2ad800a8416⟩,
⟨36,0x69bb3a00f807082c013200c,47,0x40097003601480bb41bd03e0019e15ac2c984400edc14682f60a58148029040120909000818ac0d001d7157c104c56609de158a281456a09df15902b102a5847b00402b284f00ac1082a195000a85db15682ad455b0416⟩,
⟨32,0x34dd9d007c038413200c,54,0x37d89390d9014403b2844014ec00d85218a410aae00302f180e501a401e82c983260148133c25b876005b01370012047b00401f402a58004157418ac2098acc09d613e056a09df15902b444ef0ac41582105432a00150bb62ad055a8ab6158a2b284f00416⟩,
⟨36,0x369db22d36e7402900f106882440c2029,15,0x2dc22004e00ecc12a027c00040bb62ad055a8ab615882b045628aca⟩,
⟨61,0x6f5f69db22d1f67401e2099048818405200c,43,0x880688555066a02d005702f8074817dc3c604bc001e00d818904400d461b7c36f002401482424002062b0340075c56404eb09f027445620ac1082a19502ed8ab4156a2ad85628aca140a28403b00416⟩,
⟨65,0x6f5f69db22d36e7401900610278134092047,12,0x990130c2aa84b7090c10882108ac815882b0427584f8⟩,
⟨77,0x3757b22d63e8fb3a027e0cc03301520a004c82200d206503081600a004f026811808800c,27,0xeac0f905ba03fc0e9046006e50cf61e3024c0487097812c40b100e40ab6157000205db15682ad455b04eb09f0285c56a07bc⟩,
⟨78,0x6f5f645ac70cc02e014009904401d80c205a02c015009e046,8,0x3fc1b940f9078c093012f025884eb⟩,
⟨32,0x1a6ece803e013200c,73,0x817136e16b449801e401c8132c027081f0ac6155c16f004d0066035009d0041019e11ec24909720e8a12a052b05f00bd829c421c04e70c1a1830345069a0d1c1a743d807bc10ce0bb401e87600a8e1f6029f002014202b4456a05a813a22b284ef09df13c0242427c00040c5606800eb8abe08262b205620ac1082a195000a85db15682ad455b0416⟩,
⟨51,0x6f5f69dac7ce803e413205802480a402000c,16,0x9b8068425884a8001e02dc01b00a409f000102ed8ab4156a2ad85080ace⟩,
⟨51,0xdebed3b4dd9d004c818409200c,29,0x7af10d80b641768033147c116430207d513ac2b3848484f80c5606800eb8abe08262b1056084150ca800542ed8ab4156a2ad80100416⟩,
⟨61,0xdebec8b3f99d007c83c4160099048818409200c,26,0x258802d001e00d805202ed0f60068422c87d513a2242427c00040340075c5620ac1082a19502ed8ab4156a2ad85080416⟩,
⟨30,0x1bd7dd5eb233a00f907883601320910308160092029,39,0x1208141818a003c16f42e0829008f612484e489ca0b881dac3b687df0dbe0ca83760744121213e01e4025b0c5606800eb8ac1082a19503e00a22014800d800205db15682ad455b0416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨65,0x37afbabd91e7401f20f1058026412206102c012405200c,38,0xf7003a11800e9822809cf0fa600a42f6030e005a169025987cb0f9800784848abb0c5606800eb8ac41582105432a0a05142012ec0078036014800102ed8ab4156a2ad827c0416⟩,
⟨65,0x37afbabd91e7401f20f107002c0132091030812405200c,49,0x54e079812240f60162026e003024380cf0b7a11ec24909c90b881dac2f807df0dbe17f44e106ec0e88116c22604e7008212ec00780360148242427c00040c5606800eb8ac41582105432a05db15682ad455b07c01420285c5150416⟩,
⟨51,0xdebe9bb3a00e004c818409200c,34,0x1f787d40bd81940346868c0b100bb4020803d0ec02b242c70ad10066242431581a003ae2af82098ac41582105432a00150bb62ad055a8ab60f8000802a38416⟩,
⟨51,0x69bb3a00e004c818409200c,57,0x49e1442121c24c8a0d0b78170023d8024139227282e204920ed612a017687df0be01b7c3d807440bfa2b443b004590c081f544e88aca1592270c2c88acf15a800cc2a3890909f018ac0d001d7157c104c5668ac815882b0420a8654002a176c55a0ab5156c1f000100416⟩,
⟨44,0x34dd9d0070026409200c,55,0x193823d87c4019e108009d8426005812a02f6098f09b812f0254800f14200c3801b00a4148c2b501768a3f0c062b3c10306ec0a0c14f027505410a8014e8019890909f0001012d862b0340075c55f041315882b0420a8654002a176c55a0ab5156c1f000100416⟩,
⟨51,0x1a6e11803e41c00c005c02a00c0048,10,0x46d853508802b1429e054115882b0420a8416⟩,
⟨61,0x67401f20f207003601920a804c82440e0029,38,0x32689860ca4246819689db12e417fc31487640ec616484ad069411b619e45620ac1082a19505598744121229085220a3e149428fc37607c00c56176c55a0ab5156c06800eb8416⟩,
⟨65,0x347d9d007c83c81c00a804c82440e0048,41,0x6cc10621aa846009aa0dc026003e688f10dbe0cac196857d0b2426502d50aca158a110001e8abb15521d104848a4214801bb021c04150ca81f0031585db15682ad455b01a003ae0bb455f0416⟩,
⟨51,0x69bb3a00f907002a0132048,28,0x65417fc3eb89ce139a01042a3803305da18ac0d001d7157c104c5620ac10f801d1021c04150ca8176c55a0ab5156c00544848416⟩,
⟨44,0x1a6ece8038013200c,15,0x194021e8033087000b020a8654002a176c55a0ab5156c1f000100416⟩,
⟨77,0x67401f20d80548264122048,10,0x328043d082a19502ed8ab4156a2ad83e00416⟩,
⟨78,0x69bb3a00f90740384132048,47,0xad406985580f9a2b482de8ad4065a167c18e0592159e265025d85aa13a62b285628440134a14d44d108e309f02aec3e0054b15521d1048480a405da01343e80ac41582105455f04130ca8005400205db15682ad455b0416⟩,
⟨80,0x6a7747d9d0112073039419a0c804041f20e1050024411007103400c004800c,30,0x23909610da0177023e072511040d7819c835002b80ac02f605bd06d617044d289a60b8824242ed8ab4156a2ad855f0a2815a82b3c5650ac5⟩,
⟨80,0x34dd9d0079026409000c,61,0x2b501a615602de89b913b223d80280ad206f42b50196859f0b242b3c4ca04bb0b542b2856284400cac13e055d81a003ae290053d8a7e1552291051f0a3b14821bbc31580a4000815d0195004e05da013455f04130f801d103e8002c15882b0420a86540bb62ad055a8ab6002a24240100416⟩,
⟨80,0x1a6ece8026409000c,29,0x535107223cc028032a009c0bb40268abe08261f002a58a9715521d103e8002c15882b0420a86540bb62ad055a8ab6002a24240100416⟩,
⟨81,0x67403d00f907983c01b00c80540280132088,9,0x5ff107227384e689090bb62ad055a8ab6⟩,
⟨86,0x33a010107c83d81e40f00740384132091,49,0x6aa118020c44b28740116225c82f607e012e825f035287970d981a144d509930f2624483e685ff0340075c5210a4015382aa45220a3e149428fc37787c00c56269055687440fa02b1056084150ca8176c55a0ab5156c24244d30416⟩,
⟨88,0x1ac7d1f67403200fa07082d811006802a00a4020008,18,0x56a0acf140a12c409704dc06fe0c1c0cc03a4118013e005200040bb62ad055a8ab6⟩,
⟨89,0x358e0fc07802c410006802d015009a049,7,0x11201ae8592159e12c426e037f⟩,
⟨88,0xd1f67402020f907b83c81e00e104c8244092029,67,0x21e432107eb0fc003f83bf065c075c0ec04138918074c24ec4bd897c033019442f6005908f61e1446988d40d0801603c604cb130826504ec032d09f02aec0d001d7147e29085200a72149a291051f0a3b14821bbc3e0062b08c800d8002030f0b88269055687440fa02b1056084150ca8176c55a0ab5156c24244d28416⟩,
⟨91,0xd3704041f20f007083381980c005401680ac054,12,0x6f40d6c2c90acf08f6124825884bb15882b0420a8416⟩,
⟨7,0xd3767402020f005802a013200c,65,0x13b000e034003d04c900b610a819384dd13081a103e208c0074c24c84bd897c095006600cd06510bd813e051f0a3f148029c451d8a410dde1f00052003600080c3c4d20aad138a015802c02ed157c104c028846400a02a5c3a209090fa02b1056084150ca806800eb862b0bb62ad055a8ab6005800540100416⟩,
⟨86,0x6b1f3a00fe07e03c010005502480c005200c,27,0x11481d3035305ee16445000a240b78170056a00080012003c068007a09920f205668ac8014800d800205db15682ad455b030f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨7,0x69bb3a010107802a013200c,44,0x8d80e9824a82f706aa28a050285c115a8164856780590962015826e037f000e26944d309a40b8813e02a58aad0e881f40016090900400c3c5620ac1082a01401768abe0826195000a85db15682ad455b0416⟩,
⟨86,0x46019a08003c81c20d806682e8140091,3,0x14a83b5054b⟩,
⟨88,0x1ac9ce8012405200c,13,0xad4001e2b3c25d8aca09f0029001b00040bb62ad055a8ab6⟩,
⟨89,0xd6388c02000f907903c01b00cc05c01580aa04d02480a4018005,19,0x584267044811ec16445678a16065a2b500050984001e01e82658ac81552029001b00cf⟩,
⟨91,0x6b1f3a023008003e41e40f006c03301700b1026812405200c,19,0x4b80080a0515a82b3c258805909b80dfc27c00a4006c0c3c06780040bb62ad055a8ab6⟩,
⟨95,0xdebe9bb3a00f005402640a800c,56,0xb2412c41bd0421025c04ec0080a10140a13e00520036061e033c00204a80bd82900249065100b611ec02b0a44147c001c0288464152e06800eb8744121228ec52086ef0f8000803e80ac40c5600b0560841500b00bb455f04130ca800542ed8ab4156a2ad80280416⟩,
⟨38,0x69bb3a00f005402640a800c,60,0x1207ac505812a004c10841bd04b10b222b3c56a005f09f02b200520036061e033c00204a80bd82900249065100b611ec02b0a44147c001c0288464152e06800eb8744121228ec52086ef0f8000803e80ac40c5600b0560841500b00bb455f04130ca800542ed8ab4156a2ad80280416⟩,
⟨7,0x34dd9d007802a013200c,37,0x59097e009823d8056000e014400201a003ae2a5c3a20909148828f837787c000401f400160ac415821054315846400b00bb455f04130ca800542ed8ab4156a2ad80280416⟩,
⟨38,0x6641e20e105d0280122088,2,0x36f876e⟩,
⟨7,0xd37674013200c,25,0x6500b0c0f8000380260dde1f4001607c000402b205620ac1082a068031586541212176c55a0ab5156c075c00a8416⟩,
⟨32,0x35359d007803841700b00548260122070,29,0xf1097c12c80400260023a054012684420cda2b5056589d413c216342cb04f80008176c55a0ab504382ad829c040f158224242a58416⟩,
⟨44,0x3641a9ace803841700b00548260122071,45,0x79f0ffe178826808bf0d561a201ff00f0154428ec51c02e30cd21be033102e20bd217b033905ef0be61db011f04420cda2b2c41589d400080870194862c0bb62ad055a8ab60ea414e82a58ac0081e2b044848416⟩,
⟨80,0x6f5f69db21d6307b839c1a80c883f81e00d005c02c015208e044021c0fe07d038812407c037,21,0x4910a020afc44803d50d560b303798564075a0b9040f89b30aaa155c1948ac1158828b40710004⟩,
⟨80,0xd90eb1b3a00f007082e01600a904881c4092019,46,0x4a189be13701674568805007b216f41d283fe10062a705400a950b821bc037c02e20b2e17a436f05ec0ce417bc2f986450ed808f823203290c58176c55a0ab5156c1d485600ad413be14e02078ac1158824242a58416⟩,
⟨32,0x1ac6ce803c01c20b805802a4130091,45,0x7e60bc41e2451d8a380dce18f81ff081c0d561a2049307300df010e820489cd131c19882fa05ec0e9619b43b282e5088401400160020081e2b005608ac412120870194862c0bb62ad055a8ab60ea414e82a58416⟩,
⟨44,0x1ac7d4d67401c20b0054826012200c,30,0x8e026000200200068023702a011084fc066d15a812e84e889df13c014e02078ac1121213e003c021c0008176c55a0ab5156c152c5640416⟩,
⟨80,0x37af9d004c015409200c,15,0x47013000100100034011b815000f0087000205db15682ad455b09f8⟩,
⟨89,0xdebea6f4d99d007083041700b005482440b005500e0064018008,19,0x196023d86a701a40e94008022e0fda0458132026000f0001036285db15682ad455b09f8⟩,
⟨91,0xda76c875379d007903841ae0c105c02c015209f0488154090045,36,0xd561a9433488be124c1bc02fa081f1366149055185ee0ed4155c215847b01a6034848480040c581d4829d05380a962b002200ac50d8a19b432085db15682ad455b0802⟩,
⟨26,0x1b4ed90ea6f3a00f2070835c1820b805802a413009102c0154018008,21,0x250034016c13b826500b2001010e044000a02b504ef85380a962b14362866d0bb62ad055a8ab6⟩,
⟨89,0xdd5e9b01c20de06082d81600a004f825811c06701c00c805e016,11,0x24982e083e906960f640f802c5074a281856a0416⟩,
⟨91,0xdd5e9b33a00e106b83041600a905202440ce05c02c80f0070032017807803200c,23,0x196c17186400ffa01640fb88020d0e19040ab027704c001e000203290c58176c55a0ab5156c1d484fd0ad4⟩,
⟨95,0xd63ea6f47c0e607083041700b705802b41520a004e824410e07102b011003200c,21,0x161048611ec2de85ef0cb0177437806a70c581b144e889e0142e2b504ef85380a962b20441871c⟩,
⟨26,0xd63e7401c20c105c02c015209804881c4018008,55,0x7c013d82c503e80e9402f826404ca016c4d985550aae0ce419a80a7014a0ae015e02ba00180040260041c003401e010e00040ea400b056889de097e28184c304cb157c2b00220005015a8277c56404ba09f02b14362866d13a2278029c054b0bb62ad055a8ab6⟩,
⟨91,0xd3767401fe0f207803841ae0c105c02b415209d,30,0x16b89640fea183c5350a9a0ed414d01ff85e607e019884cb892612120ca431605db15682ad455b03ed15741d4800a853a0a96220c40e8416⟩,
⟨95,0x1b22d6389982980cc03f81f40e206002b013408800c,4,0x92a12042850161⟩,
⟨95,0x6b1f4dd9d013303841980c105682a413a07f038817008800c,36,0xaee058816b84a814d4198840189250b7a017c23d890906521d4801603ed1574005436285db15682ad455b04bf0974278027c0007142e2b504ef85380a962b2040e8416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨91,0xd3767404cc0f007083041700ad05482740b800c,47,0x26b041b09b405c419600cc876a00be170402d890903ae0ca43160752130c132c220005015a8277c25d04f8158a1b1433689d113c000e000d058d0a70152c564002007da2ae800380150008176c55a0ab5156c220c40e8416⟩,
⟨89,0x69bb3a00f007083041700b6054816405800c,61,0x5df14d2158040180590b7a2008343864104d40e0813b815604ca099002d8339066a01e0002062c0ea42b444ef09fa130c132c55f0ac00880014056a09df158a1b1433689d10bb62ad055a814d0298130025d09e009f0053c00d058d0a70152c564002007da2ae800a821c000e2ad84600416⟩,
⟨91,0x4700b802d010007402800c,2,0x1348156⟩,
⟨95,0x6a6f47d9d00a604701c20d706082e01600a904881c40b8044016808003200c,32,0x91e2a0023406ca12e817c40b00481048612a019f00c308f619603f6826400b619081690346067401e000203290c58152c3a906c50bb62ad055a8ab6⟩,
⟨89,0x1a6ece803c01c20c105c02a40b200c,58,0x2de880302c229b0121847b14b017bc0cd02e30de0207402c833900be13000a681d704380ca43160752005812fc4fd0a17130c132c55f0ac00880014056a09df097413e056286c50cda27444f000380034163429c054b159000801f68aba000e005400205db15682ad455b0416⟩,
⟨95,0x6eaf537a6cce803841820b805b82c015209102c0154088014,35,0x20a03ac06d705c80b8c33507301466295c54d0a6a07f0100c1f80662100624940f2047b03341bc035386601212075c194862c0ea41b142ed8ab4156a2ad85600416⟩,
⟨98,0x369db21d3667401c20c105c02c01520a004c02200e205802a8134088038,30,0x3c507f50dce242c4dd081f0aae03942ba00cc07f0100c488892503c8242403c021c0008176c55a0ab5156c27e056a09df0a70152c5600416⟩,
⟨26,0xd3767401e00e106082e015200c,62,0x419819905c826d040f8557056a16f42b58661100628e017105f40bd217b83b5047b00c408b81d2805f00b200e001a801a088001403368ad415a212e84e88ac50b1a277c4ef09e00d8a14e048484f803ae01e010e0004065218b02ed8ab4156a2ad82a58752159000b001003ed1574001c00a8416⟩,
⟨44,0x1ac7d3683a4152048,2,0x21e085c⟩,
⟨89,0x6b1f4db9d007803841700b00548244090019,20,0x92609042f9859213c018405650ac50880197c01609090c58176c55a0ab5156c1d4829d054b⟩,
⟨95,0x6eab58f9d007803841700b00548244092019,15,0x17cc335886f047c27442c88acf121218b02ed8ab4156a2ad82a58ac8⟩,
⟨26,0x69bb3a00f007082e015200c,40,0x12e0e9025a840910d8182451c8a380bde17cc11f059213c003b002809f815a8017c02c8413082a0068010090909f02aec002021c000e18b02ed8ab4156a2ad81f68aba0a961d4800a8416⟩,
⟨26,0x34dd9d0078038415200c,31,0x14056a044013be19b456400ea158a274856204eb15942b4856089e013c42148428801a0a9613e000205db15682ad455b000707da005455d0416⟩,
⟨98,0x34dd9d007002e4152098,23,0x23056a02a809ca277c29f0ac815880e90560841313c02130429085010a200102ed8ab4156a087055b0416⟩,
⟨99,0x6eaf645a9b133038019c07102c015404001f,16,0x8e01510243029705260a5413f8497092425c85650540158812fc5110ad4⟩,
⟨101,0xc8033c1920b004e8244110087,5,0x7210da219a03228764⟩,
⟨106,0xdd5ec8b4db9d007803801700b0054826012200c,39,0x171015108db0c481634031806514b4183033583a604c80980220002c011802040280a2215a8242410e062c1590274407600040bb62ad055a8ab609f02b1456504e5055415005620ac1⟩,
⟨107,0x6c8b537a6ece806a41f20e807003241700a902c0154040019,41,0x1d904c027d004f822e1440287c1d202a20826133423d85c410a6186031206bd11b6253c364007800082b284e88540097e26182658ac40c1624241f68aba0c5800542ed8ab4156a2ad852d0416⟩,
⟨106,0x6c8b4dda6dce803c015200c,43,0x241108a0b0054051822700d002a015cc220006b0cd821bc564859113be01a815504e5158a15002d400ec13a22b2827c0078043800102ed8ab4156a2ad81f680151574018800d000715902b105608416⟩,
⟨109,0xdeb83800c205802a814004001f00c8030010005,8,0x52a107408c000c00f0288811089f8⟩,
⟨110,0x6c8c3f00e8070035c17006102c01540a002000f8064018005,16,0x506170414989e40b8823844ec85bd03d200e0036807813c0288856a0acf⟩,
⟨111,0x6c8f53b9d007403801700b005482440e205802a808003200c,26,0x36b064508f8124c241849700dc099013000810c1815044ca09d3158a2aec0020ad4159e182c484862c0bb62ad055a8ab6⟩,
⟨115,0x6c8c4cc0d406482e01600a904381c40c2051,7,0x1ad04a589cf0d74128c25409e0⟩,
⟨109,0x1b23d3767401d00e006482a40e206102c015404000c,37,0x413074824a02de8409139c07a435a003800dc01b403983a604c002280408078043800104f009f815a82b3c265860b12120fb455d062c002a018800385db15682ad455b0416⟩,
⟨109,0x6c8f4dda6dce8038015207102c015404000c,31,0x8d024909720ec812a035d05150a8214e8036844000de00b0028021c0c58176c55a0ab5156c0fb400a8aba00c4001c5620ac113c02b505678416⟩,
⟨110,0x6b235379d00b003e41d00d106482e01600a904881840b0020,17,0x8dd14b417103358290081412484b9047b0ec81d8c48485db15682ad455b0416⟩,
⟨111,0x3647a6ed36e7401c00b805481840b00540280120040019,39,0xa50496892c08260e9047d040901161ad0259894a12961ae8037060b088000b04848abb000818b02ed8ab4156a2ad81f6801515742b1056089e013f0288856a0acf158a12ec27c0416⟩,
⟨118,0x34db9d00a403cc0e2058028012402e008,11,0x642b48abb0008176c55a0ab5156c2b105608464⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨121,0xd483801a00cd0620300142098048823c10e04c,13,0x4740fd025843d287190c8a190453c8a5514f829585280a59⟩,
⟨121,0x1b23d37674035219007403801a00cd06202a40c204c01e00d804000c,39,0x210046985bd071a09c40ab07a504c81c8436880790748104c37105f20bdc242403c021c000818b02ed8ab4156a2ad81f680151574018800389e013f42b505678a6014aa294052c8416⟩,
⟨130,0x1b23d646a6f3a026607003380e20580280130092008,15,0xa022f05a308dc12484b904f80008176c55a0ab5156c284056a0acf⟩,
⟨111,0x6c8f4dda6dce8038015207102c014004000c,45,0x790ed21830335886e010401d823d83b3019e10801d3011402340030043815000de242403c062c07da005455d006213c02840110821c13f02b5056780e8000e2b1056080040bb62ad055a8ab6097601b427c0416⟩,
⟨109,0x3647a6ed36e7401c00a9038816004000c,30,0x460040900e61ad04a5094b0d74110022704a800de2b1425d80e800da13e000205db15682ad455b03ed002a2ae8031000715882b044f00416⟩,
⟨111,0xd91e9b73a00e005c02c015209804881c404200c,33,0x234092425c825406680dba110052a80500c1819ac4370ac501d0145429e054104500ab448484f80008087031605db15682ad455b0ac41582278056a0acf⟩,
⟨115,0xdd5e7403f01a907c83a01c00d806b832415208804001c40c2050027813406e020,18,0x1358260053609f024c83d00b82266c2d708610c50176c55a0ab5156c28885168ad4⟩,
⟨76,0x6eaf47d9d00fc06a428c10e08083ec1f20e8070036019c0c905b02a411007103081580a004f0268120040010,29,0x4c02f40d2c13e00d5093812641e805660b8222f04ee05ae10c2264c03983a40008176c55a0ab5156c28645168ad414b42a8452a85c4⟩,
⟨76,0x1babd1f67404cc1f80d484041f20f007403801b00d1064830015209103881840ac0540278134090020,33,0x816138e207c48d08d311ac21844c986bd009828204f404ac0b4616cc3b384f803ae18b052a8a5a15642960254076312e419d42ed8ab4156a2ad853b8a59⟩,
⟨76,0xdd5eb234dba3ece807e035210107c83c01c00d105802a412207102c8120040019,52,0x68c1ca81a5864a07a01c004b885c11230234c46b08d40b5c21844c982500d4e01cc46003a600980918122823408f612484b907630cea11005628abb0c58176c55a0ab5156c28b456a04e709cc00b05620ac114ae296854d8a5514ee29642e204a8⟩,
⟨115,0x1ac907001680b2019,2,0x1250541⟩,
⟨76,0xdd5e9b747d9d007c83c01c00b805802a412207102c8120040019,20,0xd74110002608ec0cd62180305802c121218b02ed8ab4156a2ad85620ac109ce2b1403984f8⟩,
⟨106,0x34dda6dce803c015200c,28,0x1d008e811b804c08261398036806f0b242780567806a15882b0427c00040bb62ad055a821c156c0fb400a8aba00c400680038416⟩,
⟨109,0x1b23d3667401e00e005c02c01520a004c022009200c,35,0x46013b82980ffa17101ff03e60c1e21b83538409074a0560044844e055428884fc04e60a702b502c909e0159e01e000205db15682ad4207890902a0087055b0416⟩,
⟨111,0x6eaf645a6cce803e41e00b805802a413009102c012404000c,35,0xfb023d0a5714aa25c839807690db017b823e80cf0de000401d283a601d80070043805013f02b5027c00040c58176c55a0ab515801d40207890902a0087055b0416⟩,
⟨111,0x34d99d007c83c01c00b805802a413009102c012404000c,23,0x21b43ab87a914ae2a1420183f001be01bc4298538000811900368750081e242431605db15682ad455b0416⟩,
⟨118,0x6eab4d99d007c03c01c00b805802a412207102c0124040019,37,0x11804ee0a603fe85c407fc100c5360a5714b00b8c33003a5010e04880a2044e0a8420ac2d6057213be13e003c0004065218b02ed8ab4156a2ad83a8040f121211900a80416⟩,
⟨130,0x37afa6cce803c01c00b805802a413009102c012404000c,38,0x2e2040304f0295c13a84940e601c7c3b486d80bdc11f406786f000200e9407480ec0038021c0280a2213f013e00020ac002a008700368750081e242431605db15682ad455b0416⟩,
⟨111,0x1a6cce803c01c00b805802a413009102c012404000c,8,0xb2c01d84f08ad4010401bc10e0ab6⟩,
⟨118,0x1b22ce803801820a904c018009200c,12,0x15a801404ef853801d2150827c00040bb62ad055a8ab6⟩,
⟨109,0x69b33a00f007002e01600a904c024409200c,15,0x1bc11d02aa00ec01b410e062c0bb62ad055a8ab60ea0103c4848416⟩,
⟨111,0x37561a90c803801820bc05d02e016e0b00500244110080030816004001f,13,0x5c10506231014c03fe095029b03710a5814aa288856a0416⟩,
⟨130,0x1babda76c8b643a3ece803801820bc05c02dc1600a904882000c205802b012004001f,17,0x29e08841b64353073000de24245110ad40d4e1bc031605db15682ad455b0750⟩,
⟨158,0x67402000d406082e016e0b00548274122036,13,0x68913080e481f8062c0ea0102435385db15682ad455b0416⟩,
⟨130,0x1babd9169b33a00f807002f01700b005482440c205802a8120040019,32,0x10560b8c041006f0b880278568859d0de010241d2826404c0022804084bf0992132c00203290c58176c55a0ab5156c2b003a8040f121227e056a0416⟩,
⟨162,0xd63674032016006482c014009104001840b0020,9,0x290092811f433406670bb62ad055a8ab6⟩,
⟨171,0xd7a69b032211806483041700b005482801100870308150040019,7,0x22c25b03a50d6a1bc00020ac0⟩,
⟨171,0x1b22d3667402c011807802f01700b0054826012206102c0150090020,25,0x84107fe10282e20972014419a033380ab08842b100760004043818b02ed8ab4156a2ad83a8040f121213ac27c0416⟩,
⟨178,0x6eaf645a6cce803c01c00b805802a4130091030816004000c,33,0x6f0dee17104ce809e0de0214c1d2826404c002080450081099602ac51109f802b02b5003c021c000818b02ed8ab4156a2ad85600750081e24240368416⟩,
⟨196,0x1bd7d91674032010107003441600a004882200c205802a8120040019,22,0x23506680db6110813f848404c8098014f02980542020451100040bb62ad055a8ab6159412a02e204bf⟩,
⟨197,0xd91674032016008083801a20b0050024411006102c0154090020,20,0x8d409fc33406db04c80980221026e09080a7814c02a10bb62ad055a8ab6159412a02e204bf⟩,
⟨198,0x6eab645ac70648304152056,3,0x214c4a784d1⟩,
⟨198,0xdd56c8b4dda6cce8088432014c06482a413a07103081540a000c,28,0x5ae20742bb833902c4030c069048408fa031836d8004065218b02ed8ab4156a2ad81f68aba157c2b003a8040f1212005425f8416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨198,0x6f5b755b22d37674042220908c03c015206102c015403800c,79,0x5dc16502dd06a0034c0c40366068c07942ef03721126132826205e20b7824f83d1899e0b8024b042985a109a2040c5640ac408861108063028504c8098003c021c158013ac27c04a805c40ca407d800407b224501ff0a6c14b017b45198a5614aa28f052c840314ae1bdc21f006d0c58176c55a0ab5156c0fb455d00620034001c3a8040f00d4242400a84c9097e28545130416⟩,
⟨91,0x3645a6ece803c015206102c015404000c,64,0xefa133845a842c103a1ff432083390f0e1f800ab809f00b609b813980c613e827e45108a20143e031406204bf099601e010e0004157c2b0017103291488100c52b83fe14d829602f68a3314ac295451e0a590dee10f8059006d0c58176c55a0ab5156c018800d00070ea0103c035090907da005455d0416⟩,
⟨159,0x4600f907903241820a9,2,0x4a70853⟩,
⟨91,0x1b22d3767401e00a9030816004000c,39,0x3c425f04b21596277c04f840a12e419a03338442158803b002d8a3c14b4296437b843e016413e0002062c0bb62ad055a8ab60ea0103c484806d00d4018800d03ed1574001c00a8416⟩,
⟨178,0xd3608b443a19c07b03d01e40e806e03601aa0d106482fc1780ba054828013a091,10,0x44a082f106621d849a092f0e381e08389078d⟩,
⟨91,0xd9169bb3a00f0054818404000c,92,0x75a0e9425506890abc1e743640626096802c848a8a4a151a296452b0a5510860b884ed06b610ba0ee45688a2904c816f42ce84ad04d6121c27f03d60b5c168814d849c07a0126424005c1092811f42e2091407b219a0333880807fc28b451106b51082056056a044213be16345620246048a0944273024b09ca139c02d84eb09f00f2003c021c00080ca431605db15682ad455b0ac00ea0103c484806d00d4018800d03ed1574001c00a8416⟩,
⟨178,0xd91e9b33a00c905c02c0152091,21,0x97208141d903b186b405c425284a5885a065218b02ed8ab4156a2ad83a8085313c0103c4848416⟩,
⟨198,0x1bd7d63e9b33a00f30548184040019,13,0x4b5011602281d28409157600102ed8ab4156a2ad84fc0416⟩,
⟨91,0x69bb3a00f0054818404000c,48,0x4c0055c14185bd0530170449605c4122812a040403fe05c4183c43700c6158811080590a2213f413980ac0ad413c02b3c02d807804380010194862c0bb62ad055a8ab60ea0103c484806d00d4018800d03ed1574001c00a8416⟩,
⟨198,0x34dda6cce808842fc0ec05f829010007f033813c05001c,13,0x3a510f60ea016b828004c8098055b0015081e24241ec8416⟩,
⟨198,0xd3769b33a00e005482600c0048,70,0x45a877d0ffa1e1c3f00273018c170448a03fe127415542e205ed0dfa207c2af04031466291053c062614ae296052b0a550c50210c35b085d0d902b444210494145a1ad4420859d09961d9056a053d0a0e03a422109df13c02b1021785380a2a150829d04f800080ca431605db15682ad455b03ed157401885600750081e242400a8416⟩,
⟨26,0x1a6ece803c015200c,12,0xb60aa8063006d00d4018800d000707da005455d0416⟩,
⟨91,0xd3667401f00c805802a4130091030812004000c,25,0x99010427e00ac0ad413be13945640ac4088401e010e00040bb62ad055a8ab6081e242442904eb13c013e02a58416⟩,
⟨106,0x6f5f4d99d007882c0152098048818404000c,34,0x3b585ec08fa0b50067840900180e940768221010e01404fc007800080ca431605db15682ad40a8021c156c115c02d84f813c021543a5054b0ea0103c4848416⟩,
⟨91,0x34d99d007882c0152098048818404000c,41,0x87074c0a642fb092b125417102018aaa14ae295430906f7095027502c4858013be2b50035045700b61d282a584f80008087031605db15682ad455b059b10a41d404f189e010aa103c4848416⟩,
⟨106,0x33a00f10708304152091,9,0x66212461db848485db15682ad455b0750⟩,
⟨109,0x34dda6cce802a40c000c,11,0x31803b000713c02154035040f1212006800a8416⟩,
⟨91,0x1a6ed36674015200c,9,0x5b055401b400383ed002a2ae800d0416⟩,
⟨109,0x1a6dce803c41820b805802a4122048,21,0x6dc088029543090ac50ce0274456509de13c01d4042a89090c58176c55a0ab5156c2b205620ac1⟩,
⟨118,0xd9169b747d9d007882e01600a904c02440c2048,67,0x1fdc44688bb0b7a19081cb01e90bbc0e6035384200fd01f9c14283a40df80990130008c0f462658364008115a82b4426784b113be277853b8aae14ca298026c8766129e1b7033c8a5a14b2295852a84400cd61848562824913a213ac565090909f001e010e00040c58176c55a0ab5156c2b202a582aa00582b10560806d⟩,
⟨130,0x364623007903c41920b805802a4122087,5,0x6b41294252c33c89e0⟩,
⟨152,0x1b23d36e8fb3a00f207882e01600a90488184090019,45,0x7f70c8427280808285127c0e601c708cc0d121a9c13000640748020404c099409762b141238440010429945300a5a14b2295433584f815760010305802c15882b04484862c0bb62ad055a8ab600da278056a0acf⟩,
⟨109,0xd3769b73a00f105482600c2048,28,0x96a022c04503a4081202604fc0ad4159e01d8209806d157600102ed8ab4156a087055b03ed002a2ae85620ac1055401882a58416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨118,0x3647a6ece802a40c200c,44,0xf21dac23d8612019e1080337040900200ecc1d204bb0038021c209805013f021a442a8ad413c02b3c27c00040c58176c55a0ab507da005455d0ac1055401882a58150047401b402d801a0438001c55b0416⟩,
⟨121,0x6f5f645ac7ce8026009200c,12,0x13201404fc00040bb62ad055a821c156c13ac27c0416⟩,
⟨203,0x6d3b591a9b11803d01e20e8054812408a005,9,0x85612dc155c23d80d1019e10805640ac4⟩,
⟨166,0xd916a6f3f99d011803c4152098030815009200c,42,0x49b881908f6222022385570672029805382bc0674002400700cb141a263c4fa89f3097803b41e400780008176c55a0ab502a008e810e0ab6159413ac27c09df10de27445640ad115922b5003c8ac4⟩,
⟨17,0x37adb22d6387e01e20e805c01840aa0490100064018005,19,0x88400589f303cc004426504c40b7823804c300d0099601e056681500474277c56a0ac8⟩,
⟨118,0x1a6ece802a40c200c,37,0xabe0826029842a801114b4182c2bf886f13be2b5003c89d100ec01b403102aa0a962424002021c000e18b02ed8ab4156a2ad81f680151574166c00d0ac815882b0402d8416⟩,
⟨166,0x6c8b58f9d007882c0152098048818009200c,21,0x9a20df221bc4ef82d50ea42b502a0007913a224241e403290c58176c55a0ab5156c2b2029d0416⟩,
⟨166,0x358f9d007882c0152098048818009200c,20,0x1344238c0cb80e800a021a44288ad413c02b3c05304f80008075c31605db15682ad455b053a⟩,
⟨130,0x1b23d36e7401e20b005482440c0048,22,0x56285410880268804108ec14b419ac430060b10a22780484862c0bb62ad055a8ab60a7400b05620ac1⟩,
⟨26,0xd37674015200c,21,0x1970860150004100a600ec2b10560805b00340fb431605db15682ad455b0aba03ae00540038416⟩,
⟨91,0x3645ac7ce803c4150098048818009000c,45,0x634151c200829305e504ee047020e003c13f02b504ef8034045a02904918920157c20ec177075f081e2b00220076e0ea42630287854009721e98564090909f001e010e00040bb62ad055a8ab6158a2b2829d0416⟩,
⟨91,0x1b22ce803c4150098048818009000c,30,0x41a883207ba10e8282853d087e26f852986790bd81b783a807660c5a1d7c2078ac008842b04562005b0a7424242ed8ab4156a2ad82cd8416⟩,
⟨118,0xd9108c01e20e006c032418209104380a4040019,9,0x9f815a802144ef825113a819e44900004⟩,
⟨166,0x34d82250ec04641e60f106c83241820b004c0184040019,12,0x11ae23fc11787ab044a27504cd098e0a962b0056a09f8⟩,
⟨203,0x1b22d4d67401e20a804c024409000c,44,0x9a02b2c36409df09ae1bf03120954014c10800048ad413e627e004284e700ec29e02f505ec0dbc00d005207500ecc18b4177075f081e2b002210ac1121201e010e00040bb62ad055a8ab60a960aa802d8416⟩,
⟨204,0x1b22d3667401e20a804c024409000c,42,0x4dc88fb07d6155c47f8ad101a611144ef8ac900122b5011789f313f00c1801a00a40ea020ec07982ee081e242403c00040bb62ad055a854b159012e4124805b09f0087055b098c0f4c2b100658416⟩,
⟨206,0x6c8b58fa6ece803c41920b005002200c200c,47,0x2020461092a08262af83f702ed05a6099005e85bd011802044fc01e915a810804ef86fc0c4829d42f485f10bd8242403c00040a960aa825c89d1049213e010e095715901d9800a86c80bb62ad055a8ab60f4c001c00d0416⟩,
⟨206,0x3645a9bd3767401e20c905802200c200c,53,0x82411d42060554096e137229dc2ab847b0df8252c56880d301a410804ef8ac900122b504f989f80658021001a00a405da2af811884130ea0033848480780438001056502aa097213e04ab8ac80ecc005436405db15682ad455b07a61588001c00d0416⟩,
⟨213,0xd3703c4162091,4,0x8261d804580416⟩,
⟨91,0x3645a6ece803c409000c,16,0x19c18b42200ac50198032c02d8aca0bb62ad055a8ab6000e006806a8015⟩,
⟨203,0x1b23d1f67403f01f60f803c81e20e806802d816009803080e005200c,27,0x26f445e03281152267045509c90b7a055c13001d8074801e04f009fa09ce021400205db15682ad44fc0ad4159e0aa810e0ab6⟩,
⟨203,0x3647ac7d3767401e20c906002200c200c,70,0x443071810f216f8321096112e41b441d300650e421fa00fa026404c0055c2de85c11392272846800cb153e2aa053e0aa114f229dc53a0a730be21bf83808679084012d42738113007807681160085006802901768abe0462104c4848abb00f0087000205db15682ad455b001a01aa27e04fd0ad4159e0aa80038766002a25544f00416⟩,
⟨204,0x1b23ce803c41920c105802a0122088,13,0x8fa155223fc49485f50d5a176c55a0ab5156c1d984aa89e0⟩,
⟨203,0xd91e9bb3a00f106482200c200c,9,0xac41582032c20a80cc0034035400a8416⟩,
⟨206,0x69bb3a011806403000c200c,16,0x5da02f455f02470826105427c00040bb62ad055a821c000e2ad800d0416⟩,
⟨206,0x6c8f4dd9d007883200c200c,20,0x15061ea440709200d5a1d4006709090bb62ad055a8ab6002a001c00d09e013f02b50567854b⟩,
⟨203,0x3647a6ece803c40c200c,8,0x19618b406705db15682ad455b0015⟩,
⟨206,0x67402300f90788324160098048818008a029,26,0x20e008501d00ab40cb85f114f01bf84aa87660c5a13e000205db15682ad40eb821c156c2b105608415124014e82100416⟩,
⟨91,0x1a6ece803c409000c,47,0x25b8452855808f82b483b7032c01a603482cf89c20a82265025d85aa13a62b1422000ce007802901768abe0826105449002540a74032c4fc0ad413c02b3c02d84f8157600102ed8ab4156a08700038ab60034035400a8416⟩,
⟨206,0x6c8f3f80f207883b419a07d03200e0048014,10,0x2a701e20acc0cf44d5833912dc221856a0acf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨206,0x36479fc08003c81e20e807083341600a004c02440c806001c00a4048014,15,0x14605490983153e2a7419408a8114a03384f0053a0b7a14a03b70acf⟩,
⟨206,0xd91e8fb3a010007883a019a0b004c02440c806002480e005200c,43,0xe5853208c3059807f855483a4025001f04ce003a061c08ec45d09ce0b4c033855d807802a008704fc0a05157c02903a900e815882b0420a89200a7427800280ad4159e00102ed8ab4156a2ad827c0416⟩,
⟨203,0x1b23d3767401e200c,59,0xe20461827703fc0e901d3001b00f80b0c16603460aa008ec094008e138415d0067047b01a2033c01e0752014803a01768ac4157c2b041188413082a12ec4900050140a27e012a053a15a8032c4f00acf121213e055d80040bb62ad055a801a01aa00540a8005b0438001c55b0416⟩,
⟨206,0x1af4d3603cc1e20c105402800c806002480a4032005,20,0x74a02d04610a050aa208e456a0ad20612277c4f109200a0a14e82cd898e0b4c26684ea023c⟩,
⟨206,0xd7a69b33a00f307882c01500a004c0190092029,23,0x2d01128a020a982b504fa89f213f002f415500ce0478169800205db15682ad410e0ab61580103c4848416⟩,
⟨241,0x67402320f2078834019a0c105802800c806102480dc052019,25,0x808113c23fc1e7822f13be077c2d6054c0168242403c00a40008176c55a0ab5156c08b44f909f315a827e050109f5⟩,
⟨244,0x1baace8082440a0f2078834019a0c105c02c014006603200e0048014,17,0x808113c03f01e789df15a0077c2d605560a98242400205db15682ad455b059b⟩,
⟨241,0x36459d0078834019a0b005402801300640308150092029,37,0x80e13be260c4c484d609ba12ac2b280f411840e940788ad413e627c84fc00bd08ae01e023200a40008176c55a0ab5045a087055b040f121203385608ac4097213ac27c0416⟩,
⟨239,0x1b20ce802600c0054,10,0x7784be09642b2c27c00040bb62ad055a8ab6⟩,
⟨244,0x19d008003841aa0cd0620304122060,11,0x1e04480879107e02a3c549896b0a301d4029d0416⟩,
⟨151,0x37afaf4d3667f33a00f107083601a80b604881f40c80540260124052019,28,0x12e818f04b903ce08de07882d184b40954025c05a03a5118013e003c00a40008176c55a0ab5156c08b43a8040f121227e05028416⟩,
⟨151,0x6c8b3f99d007882c0150098048812408a029,39,0x2914535052a07f60ff004b80f40b7a2b504ef80ef123a248c49000e90a7403c40670750081e1dac560847d158812e406880d0019e108048480040bb62ad055a821c156c13ac27c0416⟩,
⟨206,0xdd56c8b3a00f105402600c0054,11,0x103c4900ac113be2b1007784b9121213e029d0416⟩,
⟨6,0x6c8b3f99d007882c0150098048812405200c,27,0x1fc003001b061a01f411b84bf0992033805d8ad413e227d401e00080016025c03c0150014800102ed8ab4156a08b410e0ab6⟩,
⟨6,0x1a6ece803c405200c,34,0x9c09f50a74002c49000d0001a12e426c0ac41582104c5600abe000c08b405200780008176c55a0ab50034035400a815000b608700038ab609d6032c27c0416⟩,
⟨6,0xd3767401e200c,35,0x441550aa60a74203847f89201386134456a075000f212e426c041315882af856082ed05dc0018065805b121213e000205db15682ad400a821c000e2ad800d0416⟩,
⟨8,0xd9169b73a00f004c018409200c,24,0x44227dc0048a0f1416051856a00d000f203b027c00780008176c55a0ab515882b042320150055408e810e0ab6⟩,
⟨8,0x1a6dce803c01820a804c018409200c,25,0x29096601402b6099a131c113856a06ad0b242780567800804742aec00205db15682ad45620ac108c8054010e0ab6⟩,
⟨8,0x1a6ece8012405000c,32,0x11be0fc04cd098e04a823fc35689e000f22b5036182530a74002023205db15682ad400a821c000e2ad80030413157c0bb45640ac415820bb800d0416⟩,
⟨17,0x1b23d3707e01920c1054021c0c0019,5,0x8dc04a823fc35689e0⟩,
⟨27,0x1a6ece8018005000c,61,0x762124a29102de8a38056a029c333055715a224d449c842015a8277837d895e0b1415d00d186c8131814403d30011154c29d453805f10bd617b03b282530a74242400201d70438001c00302d915902b1056087500c5a11000040ac50d5e104c55f02ed05dc006800a85db15682ad455b0416⟩,
⟨60,0x3645a6ece803e005000c,71,0xb5c44489a0104421ec48a09a70d541aa41ff0808156628e451c00ff0bd217c42f606680c8a1d9034488c200c60b4c1d3026404c00230040815815a813442c6890900f00b6456407500c5a00542a582aa09b003b0002000613a2092400d84f804381b203d3000715882b042200008158a1abc2098abe05da176c55a0ab5156c0bb800d0416⟩,
⟨91,0xce803e41e40d006482c0140091,7,0x18902f8862d0bb62ad055a8ab6⟩,
⟨151,0xd916b2353610107c83c01c00d1064830412205802b011004000c,16,0x2c228542de0591143e288803602a2125817105668ac8158812a023d8763⟩,
⟨60,0x1b22d37674005000c,40,0x11ba0fc004b80d208f61d8c02d88ff007809244e880ec09b013e0002021c000c0b645620ac10ea000542200008158a1abc2098abe05da176c55a0ab5156c0bb800d054b0554006c0038416⟩,
⟨138,0xdebeb1f3a00f303080dc040019,10,0x25a808b01142aec00205db15682ad455b09f8⟩,
⟨8,0xd37674005000c,59,0xa0c13b85c105301ff449685c407fc235c2f485ec09461d9c16983a60114094051109cf1334263847f815815a81ab42c909e0159e00f0155054b003618b42200008158a1d40357841315882af856082d905da0bb84848abb002a01e010e00070008176c55a0ab5156c00680030416⟩,
⟨27,0xd63e7402300d606a02600c2029,9,0x250017a2aec00205db15682ad410e0ab6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨60,0x1b23d37674018200c,35,0x237c1f802540a74006c5620ac1060804b84cd098e11fe0c743568015003402901168034001000102ed8ab4156a08700038ab613c0164800309f8140a2b505678416⟩,
⟨138,0x1b23d3767400c000c,62,0x15805bd011a26344c583a40a6414cc4ce08c315222aa04770a7614ee1b1838087650ea40950254853a09f02780210000c00f0029001a041315882b042ba04c909aa1698049062d08802b1418c809101200de800d00080b2400185028ad4159e08700038004082a00f000a85db15682ad455b0416⟩,
⟨139,0x69bb47c12808c00f406e0300148080032005,6,0x13a033503b0023403c022d⟩,
⟨151,0x2660e403a01b00c9062024410e07a,6,0x2d989720ec619cc37f062d⟩,
⟨203,0x6eaf591a9bce809983f41ce07f032412208003981c40c203e,21,0x4900d8e191428084920af41d9c1eb83d007b016c82e089090bb62ad055a8ab6145a2b502d105a3⟩,
⟨60,0xd91e9bb3a000c,68,0x11760e5847509db019617105540aaa14fe29904770a7714e629e004b88c30748022c08a81fe09ce089008980bd055402282200ac50b46135416603190ae8023c0490127025a02440480ac106f4104c20a803c0840003050289f815a816484f00acf002a01e000d0006014808b401a00080008176c55a0ab50438001c55b0416⟩,
⟨138,0x37afb22ce802a013009102280c0052020,43,0x25c82d987640ec617a053c0750012e18b43af840f08842b0456205a3097212a820d841c09ce08900ed0085121213e003c09f8025a02901168034084015d020f0091140a00102ed8ab4156a087055b0416⟩,
⟨151,0x33a026607403601920c4058028012207a,11,0x25c82d986680cce28f453c00970bb62ad055a8ab6⟩,
⟨206,0x1b22ce807201d00c90620260122060,16,0x97e134007484e90d901d9437e86fe09f0001029d062d0bb62ad055a8ab6⟩,
⟨241,0x3645a6cce808c41920a004c02440c0045,19,0x34823e80e90a801d9433385f50ebe103c48484f8000818b42ed8ab4156a2ad851e8416⟩,
⟨206,0x1a6ece804601920a0034818008a00c,29,0x99c04a80cb0192010315882b040788aa814ee29e006700040bb62ad055a80150438001c55b001a000c0020275803c09f010802ba053a⟩,
⟨138,0x1bd7d37674006000c,38,0x3c8ac408802b0420a83f104a80c7c2b600ce0a7408a0156808a0ae802440060a0513f0242400a8078003400180520034001000102ed8ab4156a08700038ab6158a2b2801e0416⟩,
⟨206,0x1baad9169b73a00f00640260060029,19,0x2e4076012e158815cc2200ac109f0029011680340008176c55a0ab504382ad85628aca⟩,
⟨244,0xdd56c8b58e0f0064030410e060,3,0x1b0c2a00ac8⟩,
⟨247,0x1baad3769b33a00f9070832004200c,20,0x7d623d447f86ac04a8176c55a0ab5002a006800302ad0a7408a010e0007156c103c4848416⟩,
⟨249,0x37559d007c03c01500980300124060029,14,0x5c80ef025c277c2b800a4045a00d000205db15682ad410e0ab6⟩,
⟨206,0x34dd9d006400c004200c,26,0x2c882fb0a7a150807b80f908842b1007a040f019c24242ed8ab4156a0068003000800782b5004502280438001c55b0416⟩,
⟨255,0x6eab645a6e07003241820ba05402440c0019,9,0x3f104a825744ef853b0a7a150829d0416⟩,
⟨263,0x34dd9d007c83401920c105802800c000c,15,0x237002d88ff04a80870003801a155217d431680150bb62ad055a8ab6⟩,
⟨263,0x34dda6cce800c004200c,45,0x6fb0d901080268000901e0280056589d4025c277c2b8010714f017b02fa876501fe1d7c207890900f0006800300a4045a00d0004000400782b5004502ad0a7408a010e00070c5a033800a85db15682ad455b0416⟩,
⟨206,0x1a6ece800c004200c,30,0x5540a771338095033b07650658277c4af05400f4c2b205620ac1020e033829d02280bb62ad055a80150438001c55b001a001000f056a008a⟩,
⟨263,0x3755b22d63e7401e009801800a404000c,20,0x10a10704fb00091406280004a0ac901d82b2027c0078014800d000205db15682ad410e0ab6⟩,
⟨151,0x37adb21d7a6b1b3a012906482440e2030014808003200c,47,0xf402e00083092824b404b876407e2168c2d1005b044610b825704b60838139c0ed0085084028744fb00091456280c50009ff09f001e005200340008176c55a0ab5156c1d7c3a8040f15822b104848464159a277c56a0416⟩,
⟨131,0x1bd6d916c8758d9d00780324122030014808003200c,48,0x7e0236c49685c007a028b004181190b6612504b907640ec613a42d585a30b44016c44f859e064415d004a0091012e23fc4ef8591159a01e005200340008176c55a0ab5156c13ac27c0ad315a81d7c3a8040f15822b104848416⟩,
⟨11,0xdd56c833a00f006082c015009803480c005200c,20,0x13ea002c05e841e049608a42a1089f0ae015d027c0078014800d000205db15682ad410e0ab6⟩,
⟨11,0xdd56c833a00f006082c015009801800a404000c,21,0x4b20838076804289f60012280c500012e001613e003c00a4045a00d000205db15682ad410e0ab6⟩,
⟨11,0xd37674006000c,39,0x1ab011c023c0176076804289f614060240221008313be1644005875f081e2b045620107019c2b500450909002a01e010e00070008176c55a0ab5156c0068003000809d600f027c0416⟩,
⟨131,0x3755a6ece801c404000c,31,0x68c28a80f40108040c56209f415820bf41bd03040008176c55a0ab503ae005411680080438001c55b04eb00780dfc1b704f8000c002c00d03c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨14,0x1baad37674004000c,44,0x1c023804280b901a015b8126844211ba0fc007d88ff081e167856089d40b582b1007585910b1e020c484801500f000d000400040bb62ad055a821c000e2ad85628aca00780db827c0006001600681e40416⟩,
⟨131,0x1baad9069bb3a000c,24,0x34603dc4c40ac109962b10077854215962b200eb801506fe0db827c0006001600681e40228001c08700038ab6⟩,
⟨14,0xdd569bb3a000c,30,0x4af00f415880fc4560837a0608164404182540a7408a0007036e121213e01e405db15682ad400a821c000e2ad800d0006001000f00058416⟩,
⟨131,0x67401ec0e106f03601ae0c9058028012c091,10,0x2f6079e0eca1b2031689090bb62ad055a8ab6⟩,
⟨121,0x1bd7d916c8758f9d007802c015009804880a404200c,39,0x1ab004a840f0880020c401027703fc045803e041c065801e42a005a801d81e984e80909045a13ac27c0ac5159427e00060078014800d000205db15682ad4156853a0450087055b0416⟩,
⟨121,0x1b21d37674004200c,40,0x1d2003c35604421072237454b83f007e223fc12a058d06f6103c5608ac400f2242427c0015003400180520034001000102ed8ab4156a00f01bf800b15a8003829d02280438001c55b0416⟩,
⟨121,0xd37674004200c,39,0x1a9413b80f10d900cb008b044213102b0420e00d009962b10077854215962b2003c853a04500ab400a822d007827e00060ad4001c01e00520034001000102ed8ab4156a08700038ab6⟩,
⟨131,0x375610107c8380182061028013c09a020,10,0x14d8499090e17042de892d125817105110ad4⟩,
⟨138,0x6eaf645af3d6367401f20f206482c0122020,19,0xfc046d8083092811f427487640ec61d94254005b09f01d4047f840f15822b104848416⟩,
⟨6,0x69bb3a000c,43,0x8e005d86ac088402282c6837b081e2b0456204b2097212d825c041c03b4021403c800c13f02b50007037f001613ac01e003401480020003001a00f00870003890909f000102ed8ab4156a2ad800a8416⟩,
⟨7,0x34dda6cce803e40c0058,20,0xae8010c1f882ee04a814e000200061580087032a040f121200542ed8ab4156a2ad829d0416⟩,
⟨8,0xd9169bb4d99d00700180092020,43,0x8f832285840d9e1b4c04f06f00c580e941d303b505dc099008f801c010a02004fc0ad413be001c11b84cb01d2150827c0174006000180020ac00ebe1d4010e0654081e242400a85db15682ad455b0416⟩,
⟨11,0x1ac6ce80384152091,14,0x10006a10a41d7c32a040f15822b1048485db15682ad455b0416⟩,
⟨14,0xd1f67400aa049014808003200d,11,0xc344f90043010a08dc26480040bb62ad055a8ab6⟩,
⟨26,0x6c875e9a6ed3667401f00e10640124052020,47,0xe940fa03fa04c029b45220169147828e00f109230c7612a818f830a061608f0022011303b4021450289f815a8277c27c01740084011c01800040ebe1d40116800e043819502078909002a176c55a0ab5156c2b000030416⟩,
⟨8,0x6c8b58da6ece803200c0020,28,0x478001c3560920003403bc00702ee0016002027584f8000c2b0010e0654081e2b0448480150bb62ad055a8ab608842b1029d0416⟩,
⟨8,0x358da6ece803200c0020,22,0x1f588f404a823fc29c06c413c0002029d0750043819502078ac11588242400a85db15682ad455b0416⟩,
⟨26,0x69bb4d99d00540184092020,47,0x9fc06b02970274111c0b2026104c005b40b484d51440078050689e6061a281c18589f413ec27d44f989f2008608b407982ee03ae01080238049006000180020ac00a9608e810e0654081e242400a85db15682ad455b0416⟩,
⟨32,0x6b1b4dd9d00d48580190020,33,0x49404f019142e206cf04ea100c51e0a5714b205d0003075f0ea0152c11d021c0ca8103c484862c002a176c55a0ab5156c214800d000808842b045620416⟩,
⟨52,0x358da6ece80464190020,30,0x227004a0b1215d03ab80201440283456a09f413ea27e000200060474087032a040f121200542ed8ab4156a2ad800d000808842b045620416⟩,
⟨8,0x1ac6d376740190020,59,0x59024609e6128425fc50f8a810e2c20741a103920040295c52c887604c81cc0322864204ca1b3c13a863a0de01a9c33003a503fc047c08a003410a418b000d023a0a96002022101d702e80108018000600082b003af8750043819502078ac11588242400a85db15682ad455b0416⟩,
⟨32,0x6b1b4dd9d00b082a40b0020,53,0x1e5090812ac08b85ac04ea11f44ef86f50ec6027c11283a507680b88421811f003810f84fa0ad41440287c50f0a2209f005d00210049006000180020ac00ebe1d4010e062d065203180058464001019502078ac11588242400a85db15682ad455b0416⟩,
⟨52,0x6b1b4dd9d008c02a40b0020,37,0xc507fe18e805588410dea198020483a5023e05d001800060008087031680b210a41d7c06304640ca8176c55a0ab5156c1d2800580080ea0103c484801515822b100100416⟩,
⟨32,0x358da6ece802a40b0020,31,0x171005104031478295c52c86f7087c2b504fc003400401d7c3a8062d10a403180058464001019502078ac11588242400a85db15682ad455b0416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨32,0x1ac6d376740152020,72,0x138e24e01d309a00dfa05d43fb091407b217105590a7710b029941a683fe07fe1c5840e8a5714b0296452a8346111e21d839806420c940620142849412e41b3c13a863a0cd01ad4420858d13be094412584e609ce00803a500c60164002c42904f802e80018560075f0ea0087032a040f15822b1048484640c5a002000a85db15682ad455b0416⟩,
⟨52,0x3757b21d3604041e00c103081780a004f02680e005e029012008001a008,13,0x36902e60c1014d81290b1a28a05110a0501062b502a585c4⟩,
⟨60,0x6ea41f808003881b80c205d028013406000d,5,0xa2806d216f00b98487⟩,
⟨52,0x69b33a010107802600c205e02c814009e04d01780a404000d,31,0xd6851305bc1442288814d803c069a0c1049600eb13be00d02e20047006000102ed8ab4156a103c484822d0a960914566824b04382ad827c0416⟩,
⟨60,0x33a010007c8324182091,4,0x7e0237447f8416⟩,
⟨52,0x6b1b4dd9d00c801840b2020,47,0x16cc11205a306082b5004a858d13be00f001a034604fe19083b304a8092825c823e86cf04ea18e83340667000805d00030ac00ebe1d40316800805dc0080125821c0ca8103c5608ac4121200542ed8ab4156a2ad827c0416⟩,
⟨121,0x6b1b4dd9d008001840b2020,48,0x11607884fc0300012a163456a004400ec0e944ef808613c00fe801e0042008e00180020ac00ebe1d40004022d05dc00802a584e70496087032a040f15822b1048480150bb62ad055a8ab609f028f45220a3814da28f001a0416⟩,
⟨131,0x6f5f643a6c13f08c01f00f006c032412208703480a4040019,13,0x5b30ec6089030f05a306080c8804a858d13c400103168574⟩,
⟨131,0x6eaf643af3d6367404fc23007803801920a804881a40b2020,19,0x228128831d01061d7c10e0654081e24242ed8ab4156a2ad81770ac11588139c56a0416⟩,
⟨134,0xce808c01e20e006c03241820b00540244052020,9,0xcc00ec087032a062d0bb62ad055a8ab6⟩,
⟨131,0x6eaf643af3d6369bb3a02300e403800b2020,28,0x12e419d404185740088281456a0004000c2b0010e06540bb62ad055a8ab6010c139c177002000101d7c2078ac11588242400a8416⟩,
⟨52,0x358da6ece801840b2020,62,0x24e035a144a17002de0119044811f424a07670ec619d44f2861e12b40c10496892c04a203ac4ef8acf010602182e2007914ea2aa851e8a3a147000d056684b80496091412304e709f001080238030000c00103af821c0ca8103c484862d001000542ed8ab4156a2ad8177002015822b102a58416⟩,
⟨121,0x358da6ece803c00c2020,41,0x260050805a814c04a8125a0a842e2005b00780c882b8075f0ea000202a5804305dc001810e0ac0144027d05698ad413f003cc01a0020000819502078ac11588242400a85db15682ad455b0416⟩,
⟨131,0x8240fa06102c0154088014,3,0x79426504c4⟩,
⟨52,0x1ac6d3767400c2020,55,0xfe444580f50b78020c25904d413be278c4a680a61470021855005ea0bd218e836f05ec0ecc166c03c8ad40ae827cc4fc004301e600d02a584f802e80108024800600082b003af87500438195020789090c5a002000a85db15682ad455b02ee00402b045620416⟩,
⟨121,0x1ac6d3767400b0020,37,0x61e032e27503b2857013be03fc56a057413f027800218085000e00100eb800615801d7c10e0654081e24243168008002a176c55a0ab5156c0bb80100ac1158814e801a0416⟩,
⟨18,0x1baad9069bb47d9d007083241600a004c01800b2029,48,0x2dc0acc00902650ab209dc49c8a040d4a1bec2cb0ad000880cb036409e1064a130426800f00c3c016c33c859e01de2b2c4ea05ac03ae0108023804900600018002021c0a741b7853a85ec0eca18b400a89090bb62ad055a8ab6⟩,
⟨138,0x69bb3a00f90648304150060,9,0x3c04a8087032a00150bb62ad055a8ab6⟩,
⟨151,0x1b21d3603e01e00c905802801220870348180052019,13,0x61e0dbc1d94283809506440010560062d0a7427884f00574⟩,
⟨134,0x1b21d6369bb3a0020,35,0x248c28900860dbc1d9804b85740088281456a09df00080018560075f0ea0087032a062d002a176c55a0ab5156c0bb829d008a00680080004040f15822b104848416⟩,
⟨8,0xd6369bb3a0020,35,0x1102ba0a050c3c2b5036f00120eca15084ea008600f214e801a02ee004018b4004021c0ca81d403af840f15802b0456209090008176c55a0ab5156c00540030416⟩,
⟨32,0xd90e9b01f00f005401c8032005,2,0x4a82ee⟩,
⟨52,0xd63e9bb3a00c906082a00c0029,40,0x12721bec2ab851014ea03002f885ec02d80dfc047009406480f2000200060a741d4010e062d0eca1454287890915a2277836407a613c0195000a85db15682ad455b0a0515a8277c0450ac8⟩,
⟨52,0x6b1f4dd9d00648304150060,50,0x49285bd0a540ad449a8557127215d037d8a440a2029d45380a380be217b031c02d900681b204c60ad40b202b444e887a60a1e277c4ef09e0011424240ba0047009200180020ac80a741d4032a062d0eca005428a85db15682ad455b0416⟩,
⟨52,0x358fa6ece80324182060,14,0x32f885c07da00d055d053a0ea0005428a85db15682ad455b0416⟩,
⟨121,0x6df3643a6ece803c81d00e106b8304152060,40,0xa1424602e087a0124c16f4325064612e425f020188030d9e06682f985f414ae296432e860f0c1819b048481d702e8001829d07500c58176c55a0ab5156c0fb400a8aba10a0277c29c0416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨134,0x6b1f4dd9d00688304152060,59,0x1b3c3980a3c14ae1d2038b09b4103e1fb419c855704c82af80728048008c2b0023d8440088408d43b504a802e800183a8021c158a1b1401a062c07da2ae8428058d15a22b504ef857400f2261826580ec0ca8001027c006a002a27444ef09e00a7014542ed8ab4156a2ad85640416⟩,
⟨106,0x358fa6ece80304152060,51,0x21c838b86f31368207c2ab82b50b7a28f051c0661124a18e82fa0662010c15d003c898609962b5056889d101d816344ef89de13c001a829c085007da18b048484f8157405d00238049000c001056407500ca8005428a85db15682ad455b0416⟩,
⟨121,0x3d00f207803a41c20c806082a010e060,2,0x41d0514⟩,
⟨134,0x10e87c03d01c007483941c20d006403041700b0054028010e060,6,0x20088a6124601e44dc0416⟩,
⟨149,0x36fbac70c883c81d20c806082a010e060,7,0x27044e600790a2a28f454a8a3a⟩,
⟨151,0x36fbac70c883a41900c105c02a010e060,9,0x9240b4023cc2d300950a7414545530a3a⟩,
⟨134,0x358f9d00c883a41a00c806082e01600a80500260118060,30,0x3f006a507d01e984de094100f22b384d809d715a2025c0430909159014e828a85db15682ad455b0a3d148828e054a8a3a14da2a7c51e0416⟩,
⟨134,0xd63e9bb3a00e90680304160060,46,0x2de870f0b7c1f804b905c10a4a25d04cb8056131818f049189d10f4c230041d09df13c0230847f8791010c2a545250a44147a28e851c8a380c7424240ba0006159014e83a80654002a14542ed8ab4156a2ad801a006a⟩,
⟨151,0xd63e7401e40f0064030415009803401800a0044,22,0x2200020046616a025c85140d8813e0002053a04382b143628a1015a81b0c56405150bb62ad055a8ab6⟩,
⟨134,0x6b1f4dd9d00748304160060,29,0x3ec04a82a5454a09ac107226f84dc00970edc12a004305741212012400300040ea0145410e0654002a176c55a0ab5156c00d00350416⟩,
⟨151,0x6b1f4dd9d007c0344182060,20,0xada025c3b704a8009200180020654002a14542ed8ab4156a2ad801a006a13a22b444ef09e0⟩,
⟨162,0x3591ac7ce807801f00f007083401900a805002600c000d,33,0x53112e813f824900d7004a04f811b8440158215b40100049006000102ed8ab4156a14e810e0ab6158a1e9825c84f80b502b444ef09e014202b504ef8ac8⟩,
⟨106,0x358fa6ece80304160060,42,0x3fb099707f40fe429284040c78248c0510a91153e29b45328a44147a28ec51e0a380c74025c4c609d10f4c278044f8086121205d0003053a0ea0195000a86c50a2a176c55a0ab5156c00d00350416⟩,
⟨134,0x1a6ece803040c0020,24,0x4440c3c56a04400d861d7c17308b006fe01a801a0ac50d8a087028a86541212176c55a0ab5156c00545640008⟩,
⟨151,0x1ac7ce803c018004901800a4032014,8,0x122076c18780040bb62ad055a8ab6⟩,
⟨151,0xd3767401e00c806002c4040019,23,0x88856a031c159e16a85650ac50880025c16c037f1574005402100060008176c55a0ab5156c002020a8416⟩,
⟨162,0x6b1f4dd9d007803841900c005801a0090019,22,0x2c885105da01105028ad413c02b3c5650ac5088000102ed8ab4156a2ad800a8006082a2af82098416⟩,
⟨136,0x1ac9d1f67401b00b0024808003200d,22,0x3200880b3827e01768ad4001c27805678994097616a84e98aca09f02aec00205db15682ad455b0abe⟩,
⟨166,0x35edac7d1f04601e60a90248080032008,5,0x11f074808ec2048416⟩,
⟨171,0x1ac7ce803e41e40f007483841600a90488180092019,12,0xed817c411f086d0b0c2b203a9062c0bb62ad055a8ab6⟩,
⟨178,0x6b2358fa9bd37674035214807803841600a904c01a00c0049,19,0x164800e823e092412a02f985f4121213e001800060008087031600150bb62ad055a8ab6⟩,
⟨185,0x1ac7ce804601720a904c0124040008,13,0x244046e278000e0851076a13e000205db15682ad410e0ab6⟩,
⟨178,0xdebe9bb3a00f007082c01520980340180092020,49,0x4fe01ae14c40128974046e040c54884ba09d61db051d89e0047c1b3c05585860e60181c05c80b2014c28404fc090909f02aec0ba0049006000105640008158210543a900880438104c043053a000c18b000a85db15682ad455b0416⟩,
⟨95,0x69bb3a00f007082c01520980340180092020,10,0x42889df00be2b5005900151590002010e0ab6⟩,
⟨95,0x1a6ece803c01c20c804c01a00c0020,19,0x76c02202ed00be028802100060008176c55a0ab500102af8209809704382ad80430416⟩,
⟨136,0x6eaf4dd9d007803841600980348180092020,44,0x3c808dc25d059208f608f80cd08f70be6183030380a60c582144176846301100c3c48484f81576075c00a8042009200c000300040bb62ad055a80080a742b0420a8abe0826021810e0ab60ae827e056a0416⟩,
⟨89,0xd3767401e00e106402600c0020,22,0x428805905da0c702ba85aa15942b1422000880ae6017c04b821c156c00540040415157c104c0430416⟩,
⟨78,0x1a6ed36e7401e00e106402640d2048,5,0x575158a01382200574⟩,
⟨78,0x6b1f4dda6dcfe67401e00e106c0320132069,12,0xca01f001768463061e01382ba05db15682ad455b0015⟩,
⟨95,0x34dd9d007c83c01c20d80640300160099,43,0xc9c4bd09810e1c1c4c3c587eb00a20bb43f008790e601904321064a0c8c1b3c2f60a58147629285220a40148228fc51f0a970dde1d103e0090902e8001855f04130ea418ac00a85db15682ad455b0416⟩,
⟨136,0x358fa6ece803c01c20d80640300160099,48,0x27a11002aa80e6092411ec31c819a0bfa0ed41da012e05da28405028ad1158a0de81f00ad413bc2744565058d13be278002f81d702e8011c0248030000c00105640ac10ea418ac00a85db15682ad455b004e157c104c20a8416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨162,0x358fa6ece803e01e00e106c0320180099,60,0x85404ec193844a0742124844885dc073228ec53002cc074829085208a3e01520be019605e30d0a11005080a0515a2133c5628ad413bc13ac565058d13be278048484f802e80124018000600082b2056087520c56176c55a0ab5156c013855f0413082a0dfc26e02d80110005455d0416⟩,
⟨166,0x34dd9d011808b043a19007c83841ae0c00588298132036,32,0xda019283b7879713480e8445c8891072c0e60196090902e800183a9062b05b0005455d07c015522ab453003a60d080e9020985db15682ad455b0416⟩,
⟨178,0x6eaf58fa6ece803e41e40f00708300162099034018009e049,60,0xb6601582d185c409580d5450d05c10414164846704cb09d6264c4c204cf014c0b301d203a6027c02a417b8a281420281456a04f8009200c0002041304b60dfc26e02d815742aa43a209091484291051f09720bb828ec52086ef0f8014e80ba00060c56176c55a0ab5156c1d4800a8416⟩,
⟨185,0x1ac7d37674046022c10e86402500f907803841ae0c005882640d0049,14,0x16600a601520bdc00205db15682ad455b037f05b0005455d0416⟩,
⟨178,0x358fa6ece803e41e40f00708300162099034018009e049,55,0x1c3c3c585bc0fc003843528555085404dc09d8a0e1406280050280b90658133c568844a09d62b242c78acf016413e00ba0049006000180020acd15901d4826e02d815741d104848a42148828f85250a3f1476290437787c00a7418ac00a85db15682ad455b0416⟩,
⟨178,0x1ac7d3767401f20f207803841800b104c81a00c0049,31,0x281456a00b9159e2650565049201642aec56084150e88242451f0a420bb828ec52086ef0f8014e80ba00060c56176c55a0ab5156c1d4800a8416⟩,
⟨89,0x69bb3a00f007083200c0020,48,0x59802980980132140a2b50567899415942b1422000b2147601445210a41147c2a5c37787440f80028816c03ee06fe0220027062b00b2242455d8aba0060001800205db15682ad455b00080a74105455f0413010c1d4800a8416⟩,
⟨79,0xd3767401f20c90600280132060,6,0x278535009a005429d0464⟩,
⟨136,0x1ac7d3767401e00e10648300132060,51,0xe8419384cf0c84192826e06d00c70290851f06840bfa1bbc16603a4076a04c0099012e06480bb4502837a07c02b504e884eb0b1a277c4f0004f121213e00ba0047006000180020ac80a742af820987520c5a176c55a0ab5156c1d9400a8416⟩,
⟨185,0x358fa6e07c03c01800ba0540090032008,14,0x192012e06f40bb41188abe082627802c68a0515a8277c5640416⟩,
⟨197,0x358fa6ed2003841b00c90548280122087,4,0xcbe21701f68416⟩,
⟨206,0x1ac7d3767402000f907803401920c005802a0140038,25,0x13106f40e902be08c313a226f84dc05a611ba016c36f0030000c001031680150bb62ad055a8ab605da2af82098416⟩,
⟨139,0x6c8f4dd9d007803840c0020,61,0x52211ac144c2e088c307a80e902d185a20b4c07e416382c60ae8022c093809202260cd41320260044428b450289f802da05a456a008f0b242b3c02102ed157c104c1bf80ce0a6a02e40180047000c0010118890904380220062853a1574176c55a0ab5156c1d9402c8752002a02180040416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<34 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0xc2018000f805700aa0150029805200ba012c02500490090011c02300450088010c0210040007e00f801d803a007200e001b8036006a00c80188030005e00b8016802b005400a40140027004a008c0110021003a007000c8018002e005800a00130020003c006800c001400240028004000600080008000 else 0x17a02f005d80ba017002dc05b00b5016802cc05880b0015e02b805680ac015402a405400a7014a029005180a10140008004e809c0136026804c80960128024c04900910120023c047008d01180224043808501080204040007f00fc01f403e007b00f401e003b807500e801c8038807000d201a00338066) else (if page<3 then 0x228044c0888110021e0438086010902100418082810402060408080810001fc03f407e00fa01f003d807900f001dc03b407600ea01d203a007380e601ca039007180e201c0037c06f00dd01b8036c06d00d901b0035c06b00d401a6034806880d0019e033406500c90190031c06180c20182030005f80be else 0x2d205a0007016502c80018028016202c205780ae805802b8055c0ab015502a8054c0a88150029c052c0a50148028e05180a18140027e04f809e813c027604e809c8138026e04d809a8134026604c8098012f025c04b4096012b025204a00938126024a02e40908120023e047808d811a0230045c08b0115)) else (if page<6 then (if page<5 then 0x38c07000df01ba037206e00db81b5036806cc0d901b1035e06b80d481a50348068c0d101a10340067c0ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606240c401850308060c0c10181030005fc0be017b02f405e00ba017202e205c00b7816e02da05b00b5816a else 0x434086410c0217042c085410a02110420083c106820c041608241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f603ea07d00f981f103de07b40f581ea03d2020c0f401e703ca078c0f081de03ba07700ed01d803ae075402d01d200b807440e801ce039407240e401c7) else (if page<7 then 0x4c4098012f825e04ba097012d825a04b2096012b825604aa0950129801104a4093c1270073049809281248248048e09181228242015608f811e823c047408dc11b0235013008d01198232046208c0117022d045808ac1150228044e025c035804c0188089803b022404460884110021f043c087410e021b else 0x56a0ad015902b1055e0ab815682ac05560aa815482a7054c0a9415202a30010022c02c808600dc0a8014f829e053a0a7014d806c052e0a5814a829305240a4000d028f051c0a34143828505060a08140027f04fc09f413e027a04f201bc031827804ee09d813a827304e409c4138026e04da09941320263))) else (if page<12 then (if page<10 then (if page<9 then 0x61e0c3800f0308060e0c18182830306040c0417f82fe05fa0bf007c82fa05f20be017b82f605ea0bd017982f205e00bbc17702ed05d80bac17502e905d00b9c17302e205c20b8016f82dc05b40b6416c02d605a80b4c16882d0059e0b3816602c8058e0b1016182c205820b0015e82bb05740ae015b82b6 else 0x6a80d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf419e033a06720ce019b8336066a0cd0199833206620cc0197832d06580cac195032906500c9c01e832606460c881908320063e0c7818e831c06360c6418c03170628006c012001206260c481888310) else (if page<11 then 0x7460e881d000a607360e681cc0397072c0e541c9809e07220e401c78064071c0e341c5838a07120e1c1c3038507080e0c1c0838006fe0df01bd837a06f20de01bb837606ea0dd01b9837106e00dbc1b7036d06d80da81b4036706cc0d941b2036306c40d841b0035f06bc0d701ad035906b00d5c1ab0355 else 0x7e60fc41f803ef07dc0fb41f483e807ce0f941f203e307c40f841f003de07ba0f6c1ed03d907b0032c1eb83d407a60f481e803cf079a0f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b8076e0ed81da83b4076603381d883af075c0eb41d603a907500e9c1d303a4)) else (if page<14 then (if page<13 then 0x89e1138226844b089411242240447088c11142220442088211000160438006610d802684350868010403680c6010410c021504290850108821084200838106820c8418082e105820a8414082610482088410081e1038206040b0812101c20304050808100c201040007fe0ff81fe03fa07f20fe01fb83f6 else 0x94e129025184a20942128024f849e093a127024d849a0932125c24b049509261248246848c091612282448488090e12182428484090411f823e847c08f611e823c847708ec11d4239847008de11b8236846708ca1190231046108c0117822e80b208b8116c22d045908b0115822a845408a611482288450) else (if page<15 then 0xa06140428004ff09fc13f427d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e809ce139827284e409c6138827084e009be001c26f04dc09b6136826c04d309a4133c26704cd0998132c26504c8098c131426204c20982130025f84bc097612e825c84b5096212c025784a8 else (if page<16 then 0xa9215202a385460a8a15102a185420a82150029f853e0a7a14f029d0539006801a829c05370a6c022829a85340a6614c829885300a5e14b4296052a0a52149c29305250a441484290051f0110147828e804f0a36146428b85160a2a03d028a009500f2144c289050f0a1c1434286050b0a1414242840506 else 0xb4e16982d205a30b40167c2ce059b0b3416642cc05920b20163c2c7058d0b1816282c405870b0c16102c185810afe15f82be057b0af215e02bb85760ae815cc2b885700ade15b82b6004e0ad615a82b405670acc15902b105610ac0157c2af055d0ab615682ac05570aaa15502a985520a9e15382a5854a))))) else (if page<25 then (if page<21 then (if page<19 then (if page<18 then 0xbe017bc2f685ec0bd617a82f485e80bce17982f280650bc8178c2f105e10bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b6e16d42d985b20b6216c02d785ae0b5a16a82d485a8 else 0xc861908320863f0c7a18f031d863a0c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486270c4a189031186220c42187c30f061d0c34186430c06160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c08180c30106010c0017fc2ff05fd0bf817e82fb85f1) else (if page<20 then 0xd521aa035386a50d481a8c350069b0d321a6034b86960d281a44348068e0d121a2034386860d0a1a1034186820cfe19f433e067a0cf219e033b86760cea19d033906710cde19b4336066b0cd219a033386660cca199033180c50cc4197832d06590cae195432a06530ca0193c325864a0c9019183228644 else 0xdec1bd037986f20de21bc037706ed0dd81bac37506e900a21ba037306e50dc81b8c37106e101981b8001306df0dbc1b7436e06da0db21b6036b06d50da81b4c36906d10da01b3c36706cd0d941b2436406c70d8c1b1436206c20d821b0035f86be0d7a1ae435c06b70d6c1acc35786ae0d5a1ab035586aa)) else (if page<23 then (if page<22 then 0xe921d203a387460e881d0c3a107410e80005439e873c0e761ce839c87350e681ccc39887300e5e1cb8396872c0e541ca439387260e4a1c9039187220e421c8038f071d0e381c6c38b87160e2a1c5038987110e201c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf437e06fb else 0xf221e403c7878e0f181e2c3c407870f0c1e143c207810f001dfc3be877c0ef61de43bb87740ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b2076300781d8406a87600ebe1d783ae875c0eb61d683ac800b0eae1d583aa87540ea61d483a887500e9e1d383a680560e98016c3a5874a) else (if page<24 then 0xfc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f403e787ce0f9a1f303e587c90f901f1c3e307c50f861f0805107c00f7e1ef802f87bc0f761ee43dc07b60f6a1ed03d987b10f601eb83d687ac0f541ea43d407a700c41e983d287a40f461e883d087a00f3e1e743ce079b0f341e5c3c98792 else 0x106420c4418082f105c20b4416082a105220984128824104620884108820103e207440d0819102e205440a081310222040407880e101a2030405880a1012201c40308041006200840088000ffe1ff83fe87fb0ff41fe43fc07f70fec1fd43f987f20fe01fb83f687ec0fd61fa83f487e80fca1f903f187e2))) else (if page<29 then (if page<27 then (if page<26 then 0x11062208440888010fe21f843e887c10f621e843c887810ec21d443a087310e421c4438086f10dc21b4436086b10d221a0433886610ca2190431886210c2217c42f085c10b6215c42a885410a6027c4288850109e213842508491090211c42308451088210441f883e107a20f041d0839106e20d441a0833 else 0x11a8234c46908d111a0233c46708cd1198232c46508c9118e231846208c31184230045f08bd117822ec45d08b8116e22d845a88b3116222c045788ae115a22b045488a8114a228c45108a11140227c44f089c1136226844c8898112e2250449889211222240447088c111622284448888110e22184428884) else (if page<28 then 0x123e247848e091a1232245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47e88fc11f623e847c88f811ee23d847a08f311e423c447808ee11d823ac47508e911d0239c47308e411c4238447008df11ba236c46d08d900bc236046b08d5 else 0x12ee25d84ba097312e425c44b8096f12dc25b44b4896812ce25984b2896412c625844b0095f12bc256c4ad095912ac254c4a9095112a0253c4a6894c129625244a40947128c25144a10940127e24f849e893c127224d849a8934126624c0496892c125624a84948928124e24984928924124624884908920)) else (if page<31 then (if page<30 then 0x139e27384e689ca139227204e209c3138427044e009bf137c26ec4dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d409a7134c26944d209a2134226744ce099b133426644cc0997132c26544ca09931322263c4c7098d131826284c389861308260c4c0097e12fa25f04bd0978 else 0x147828ec51d0a39147028dc51b0a34146628c85188a30145a28a85140a24144628885108a20143e286450b8a151428284c5080a0f141a282c5040a06140a280c5010a01140027fc4ff09fb13f427e04fb89f513e827cc4f909f113e027b84f609e713cc27944f209e213c0277c4ef09dd13b227544e989d1) else (if page<32 then 0x150c2a145420a8315042a0453f8a7d14f429e453c0a7714ec29d453a0a7314e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5c14b6296852c8a5814ae295852a8a5214a229405278a4e1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d else (if page<33 then 0x159a2b305650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab9156e2ad855a8ab415642ac45580aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9915302a5c54b0a9515262a485488a90151c2a345460a8b15142a245440a87 else 0x56a0ad215a22b405678ace)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 6, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<2118) : wantedMask i=outRhs i := by
  by_cases hh17 : i<1088
  · by_cases hh8 : i<512
    · by_cases hh4 : i<256
      · by_cases hh2 : i<128
        · by_cases hh1 : i<64
          · have h := outPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := outPg64 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hh3 : i<192
          · have h := outPg128 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := outPg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hh6 : i<384
        · by_cases hh5 : i<320
          · have h := outPg256 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := outPg320 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hh7 : i<448
          · have h := outPg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := outPg448 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hh12 : i<768
      · by_cases hh10 : i<640
        · by_cases hh9 : i<576
          · have h := outPg512 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := outPg576 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hh11 : i<704
          · have h := outPg640 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := outPg704 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hh14 : i<896
        · by_cases hh13 : i<832
          · have h := outPg768 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := outPg832 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hh15 : i<960
          · have h := outPg896 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hh25 : i<1600
    · by_cases hh21 : i<1344
      · by_cases hh19 : i<1216
        · by_cases hh18 : i<1152
          · have h := outPg1088 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := outPg1152 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hh20 : i<1280
          · have h := outPg1216 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := outPg1280 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hh23 : i<1472
        · by_cases hh22 : i<1408
          · have h := outPg1344 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := outPg1408 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hh24 : i<1536
          · have h := outPg1472 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := outPg1536 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases hh29 : i<1856
      · by_cases hh27 : i<1728
        · by_cases hh26 : i<1664
          · have h := outPg1600 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := outPg1664 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hh28 : i<1792
          · have h := outPg1728 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := outPg1792 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases hh31 : i<1984
        · by_cases hh30 : i<1920
          · have h := outPg1856 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := outPg1920 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hh32 : i<2048
          · have h := outPg1984 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hh33 : i<2112
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<2773, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645) j)) : ∀ i<2118, Replay.Sat f (wantedMask i) := by
  have g0 := seedInit f h
  have g1 := Q7RupNew.run_good 6 s0 g0 p1 ok1
  have g2 := Q7RupNew.run_good 6 s1 g1 p2 ok2
  have g3 := Q7RupNew.run_good 6 s2 g2 p3 ok3
  have g4 := Q7RupNew.run_good 6 s3 g3 p4 ok4
  have g5 := Q7RupNew.run_good 6 s4 g4 p5 ok5
  have g6 := Q7RupNew.run_good 6 s5 g5 p6 ok6
  have g7 := Q7RupNew.run_good 6 s6 g6 p7 ok7
  have g8 := Q7RupNew.run_good 6 s7 g7 p8 ok8
  have g9 := Q7RupNew.run_good 6 s8 g8 p9 ok9
  have g10 := Q7RupNew.run_good 6 s9 g9 p10 ok10
  have g11 := Q7RupNew.run_good 6 s10 g10 p11 ok11
  have g12 := Q7RupNew.run_good 6 s11 g11 p12 ok12
  have g13 := Q7RupNew.run_good 6 s12 g12 p13 ok13
  have g14 := Q7RupNew.run_good 6 s13 g13 p14 ok14
  have g15 := Q7RupNew.run_good 6 s14 g14 p15 ok15
  have g16 := Q7RupNew.run_good 6 s15 g15 p16 ok16
  have g17 := Q7RupNew.run_good 6 s16 g16 p17 ok17
  have g18 := Q7RupNew.run_good 6 s17 g17 p18 ok18
  have g19 := Q7RupNew.run_good 6 s18 g18 p19 ok19
  have g20 := Q7RupNew.run_good 6 s19 g19 p20 ok20
  have g21 := Q7RupNew.run_good 6 s20 g20 p21 ok21
  intro i hi
  rw [outEq i hi]
  exact g21 (outRef i)
end U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
