import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070908025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,528) else (if page<2 then (0x1f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102e9019d329b45090324070a071f0b02318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007022d33d901cf020f10010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041706032f8602f033101f0f131639090236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c02018071103050700,564) else (0x1c0270a0e040332c701af0f030535aa07083a040401af1138030402a301af1237040401c02711030401c03002052c5b34c7071107072208090401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b06032f8502b308019f100a271007090301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408050400,525))) else (if page<4 then (0x33b1018e30110405018e320f1217050336de24190a120503048731f0602801161110080302ff30f9310197380504018e322f030432f401870712012e060432f004b70205018707120127050504a80f0709040301e32d01f72f850494120507080201c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080202e9019d3291280817030e100f080a170d03029030e11b02d9025808170f0210010e0811100813120101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f0703018732ff01d70910010e070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818180c050b00,629) else (if page<5 then (0x31917926181105042d33c118686f1009010e08210b022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e060303d92f8602d31838100e2009090116180d03318a018040200f0503328a0e1808060c170705328a0e19071201161108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b0918031809017d032719011f07080905160b01039538040612030315080104872eea1c03a90188050231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f04033384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06032d33fb01b73018050302eb30bb02d719070a102711100117170d0331d02020480f12011d080433ac0976030202110703019c2f8502b3570267011f0f090301c0011f010e0503309101a8019729011f0708080301c137020433cf781602100127070436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060301b501cb318a3e126e190704338c02eb26090829280116090402d001072d02a5318a01cf080504019c2f8501fb10220e0180171908010f07210e0301b55b01f72f8502eb0188210704019f22020501b70a020501c00120170714050700,668) else (0x4872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b7280818040202d330902601d9291f0f120117170b02348512080711050331b80180400116090603019d5b2eab02a3019008282e020f0a022e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050432b81f0f0a080116070433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f050800,558)))) else (if page<9 then (if page<7 then (0x10260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f07022d03ab30ae5710106910010e0a0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080101895b30e11b01d3304b0b0270070f0210010e11110232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060202b3372020091f2220080201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a32050f00,656) else (if page<8 then (0x3e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d050402060a00,454) else (0x1b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020808070300,467))) else (if page<10 then (0x1b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c017240411050101b332a31c142c1f0c1507251008070a0b03030e0808010e111808101a01338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f09080a00,645) else (if page<11 then (0x300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a261804035b01b532f608305632070401b1102f030435ad7e12070920060f080301af12020501c00130030401892d35a803082d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a06051c080700,512) else (0x33a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e847300f01090600,434))))) else (if page<18 then (if page<15 then (if page<13 then (0x31b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108071f0a0900,451) else (if page<14 then (0x4001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202e9019d31d97b05072d0a0a070203180d0133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d0c080c0900,444) else (0x40438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b0d0700,439))) else (if page<16 then (0x1e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032001031001030208380f0400,474) else (if page<17 then (0x40418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b1838100600,527) else (0x180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e0304329101800609080502020618110400,419)))) else (if page<21 then (if page<19 then (0x6001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f110200,453) else (if page<20 then (0x4c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c1007012d33a901ff030e101a0707090436f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c0272150500,488) else (0x1f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232fd1507080c11130c0a470a0232a73831030202ea40092d2b28060102f0435d23040132ae243b202009183f0a1f0a01019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a08030a760a1e180a1f1603060107180d0130a303a317086110060130a3028b01a81f083021070230a3028b01a8180f30060430a3028b01a827102009180802019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c170400,517))) else (if page<22 then (0x1ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105022d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a64838060301b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8503cb1f0a160a07100709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53180400,510) else (if page<23 then (0x3920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f0402411f0f13162806013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e111f080134ab087016092a1e190800,433) else (0x1e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c020111301a0700,410)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x34d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501047c60041b03060137040a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e0201801b0400,478) else (if page<26 then (0x200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e1d0400,504) else (0x1b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a0180080633050331aa60080612211f070232ac0180470835050330a3320381180f07290508030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040333ae180f020f21470f120116110c020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f07020960121c12012e070230851c02d85b5718060201c10e3005050e060231d81f4111170613171007090b0130a1039a191829160910080901308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c1f0400,592))) else (if page<28 then (0x32b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132bb6f110f08491f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12031b200a00,454) else (if page<29 then (0x2cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef0390230303019d2f8602da4019050332b2060203328601042d31db0204329c01052eac03ad02045720210700,432) else (0x41ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d070809271805240b00,384)))) else (if page<33 then (if page<31 then (0x3288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c0459070230a3018b01c03f0a0f175118090131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c270400,431) else (if page<32 then (0x33cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f0b035b2e01e0019d5b2eab02cb01020504031513050a22110f3e02081602349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c015f280800,480) else (0x2d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d701050377020401b633a54f0f040333cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f070132cf01800870070906090a090235a3070f12012e06012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c170702348901811f0f090a161808014001020810020133cb04086a061018200802019c2f9f029957111008112f0117080f0d012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb4008290400,461))) else (if page<34 then (0x4532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1040290600,421) else (if page<35 then (0x2e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c90878082e0500,494) else (0x4001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f70806220811300700,524))))) else (if page<42 then (if page<39 then (if page<37 then (0x36d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f06010180020e310400,454) else (if page<38 then (0x1c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490902338c018a4202019b0829370e140a0329181f0f13160b0701338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722090331c601c02e0a072101470a090132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb0403330400,538) else (0x4b32f9a0402842008181107090f0a07070807130e080a140131b918180e2a07090810010e2217090e017132f24c0302400103083802022d03d931d30b01091820100f0901460d033e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e52360b00,545))) else (if page<40 then (0x35aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a370700,548) else (if page<41 then (0x1fb04080911050234a240480f12050333d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d040333ae0199070f10020f070233d401f8071110010e11080101ff03020c0720060201fb041111040334b377020631ef181808180a0e0f120116090c0134a2592f0f1201170808015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030482121370900,518) else (0x5b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e200301329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c111f380700,487)))) else (if page<45 then (if page<43 then (0x1fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d030701023b0200,497) else (if page<44 then (0x30f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a070918090302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14193e0700,583) else (0x3880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f090405570901019d3091180e01b20e110807110a032e338f081851400600,537))) else (if page<47 then (if page<46 then (0x31a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36100802020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e2b090135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a07060335a4060f021005020199070f02020e060234a77c07070e0c17070119280205019f0107182918030531101f0f13050201ff05030911050201a00f02070a050235ad0184010b1007060202ea0d04381f0e13070301e332cf018602770f120116090132f301910a0b15410600,509) else (0x6020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060410400,316)) else (if page<48 then (0x33cf019707030333e76719060110060101b332d35f080829100f09011609070d0301f80712060a05022001030802020201b330d1028260073107090f0a160910010e0f013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a01802012001020801020210470300,445) else (0x181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070102d02d2fc86101f10707180a0e08091f0d0110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e070110490500,390))))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x10010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02304c0700,496) else (if page<51 then (0x101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012040404d0400,400) else (0x180802020404020102550200349e01022d33f502022d33f30180030104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af01804f0300,369))) else (if page<53 then (0x8180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f2010101800101180731104105010741020310311f03022eef02b33d43081722070106022003011c010135aa2020480e140601080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f90204111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d1204550600,378) else (if page<54 then (0x2041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f1808590700,375) else (0x1e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e0804020460070001805f0200,603)))) else (if page<58 then (if page<56 then (0x2f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159600300,349) else (if page<57 then (0x8020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f0302018934af02770708060201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd027e02640500,370) else (0x180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210690600,383))) else (if page<59 then (0x31cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e12204908060101b732eb40490602700700,435) else (if page<60 then (0x39f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab01f80d1b2040780700,463) else (0x1d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e0109100807030b0110270a07090f03060a027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30401860300,531))))) else (if page<67 then (if page<64 then (if page<62 then (0x101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106110101870900,488) else (if page<63 then (0x28809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c110505150708110c100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030e0a07050a0a07090804011007200a070306050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070f09027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e0116050230100201870400,513) else (0x20200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a0306040602060f09180f0505070709090307121f0703060f070201c31a020501bd0a160a1805032008180a0e050401af1120070a0e0a01870800,489))) else (if page<65 then (0x1ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f02120901301001870300,459) else (if page<66 then (0x5b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f050501c31c1108040331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c071801870800,489) else (0x1d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b03350702019c2f8502d9011031060433c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f060301880600,576)))) else (if page<70 then (if page<68 then (0x380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c0705041801880a00,441) else (if page<69 then (0x31a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c030120202001890400,502) else (0x400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b0200,433))) else (if page<72 then (if page<71 then (0x300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c03018d0500,388) else (0x2c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e0202300103101002018f0400,420)) else (if page<73 then (0x402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e01910400,382) else (0x1c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152904061e01940900,427)))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then (0x1ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d18060101970600,409) else (if page<76 then (0x1e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb071113142801990800,376) else (0x20010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e0204019b0400,420))) else (if page<78 then (0x40100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f03e019d0300,466) else (if page<79 then (0x34fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c01a10400,354) else (0x32ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a0505040118020720090102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a60700,419)))) else (if page<83 then (if page<81 then (0x1f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e301032d34b8020333e0010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b007071a210e01a90700,434) else (if page<82 then (0x1ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f08200701030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f0702030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad0200,418) else (0x1fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e0504182001b00700,427))) else (if page<84 then (0x4e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11110801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e020801b70400,502) else (if page<85 then (0x31cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb0800,455) else (0x100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e021701c10900,341))))) else (if page<92 then (if page<89 then (if page<87 then (0x1f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100801c70400,324) else (if page<88 then (0x2d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d01cc0600,327) else (0x41c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c0201d40300,355))) else (if page<90 then (0x8020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e1001dd0400,324) else (if page<91 then (0x1f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed0400,305) else (0x1cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f702990200,278)))) else (if page<95 then (if page<93 then (0x1a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf02c10200,280) else (if page<94 then (0x18b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab02e10200,278) else (0x7e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f03810200,273))) else (if page<97 then (if page<96 then (0x5e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018203a70200,223) else (0x2203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006103cf0200,218)) else (if page<98 then (0x2b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012603fb0200,273) else (0x2b37ab02002b36ff02002b36fd02002d36fb0200,20)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6276 then i else 0)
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
def s0 : Store4 := build4 7 seedValue
theorem seedInit (f : Nat → Bool) (h : ∀ j<6276, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1326,0x36416009803c81a80ae041,55,0x69c5d98bee19443cd07e394b11b9c2ff45fc89bf1ef4102c068052e16f83a085a38c231cb661c8b8117112d96620cbb417662ec85d8cbb48b4812b435347660d29171c2d242a7185e30c2005c2a0986c17ca34a0c378d2c30e261b8c35186430ba15402c50b46⟩,
⟨2394,0x1ac70bc03c010007903501a00b00570248104022005,15,0x11b80d397141ca42f08c418a441a602d0468e0e972d2428bc5308d25⟩,
⟨2495,0x358e17907801a80d005802b8124022005,8,0x1a0396c74118722e22620cbb31769⟩,
⟨1326,0x1b209803c81a80ae041,66,0xc2318172a8836f870415e0146830e0651150b00b802d43568ef01c9c5840b8a16b60dee2ddc5b80b651dd6620c4ad0a30168226fc15e9692081628bc6110b8817001f8490693f5126c14b84228b4630e261b85f2986a30c8005c7c7185d0a8215382a8058a16922984695832630bc6184c36186f1a5835346948d28⟩,
⟨1418,0xf106c830015009804001e40d4057,95,0x366caf00eef26a20e8056516510388223032481d918523ba8200806d0096067824880592e585c44b73802012805c54b7c16aa2e445ddcb6f0e5b2ecc5d90bb18f9930e4141c4ce850b0a121430287865e0c14620c6ab13120226039401f83800232207c5198d1c1a5635349780ded154058e4597001b01c0160c15f83260aa0617474c186e30d4349423f9208165420745f28b262a1c34a00a287de30ca005c78d8b2b1d2048b857d986c30de34b02970d29⟩,
⟨2886,0x1babd4de8fb3a024b0bc04001e20e105802a013009103c81600ae049,55,0x591ca3f098d306860b8be80c5926bc4d986cd95d42ba03bac7570c5e26a229407cc819e176022303c6899d0a18143c32f007e00da012c08980e5007e0e00b7516c331063b306f696390b060afc193186c30de34b02a8185d241020740a287de30ca005c78d922e⟩,
⟨2887,0x6f5f69da9bd1f674049617808003c41c20dc06202a013009103c81600ae049,54,0xb23898d30685f4062c935e26cc57487168d9b18bc382070193511f32067851a088c0f1a143c32f007e133a0170036804b01ca00fc1c0028f2e285ba8b618ecc1bda58e42c182bf064c61b0c378d2c0aa06174c38986e241020740a287de30ca005c78d922e⟩,
⟨2888,0xdeb6ea44cc24b07883941b80da068033819a0c404081e40ea04c,13,0xead2a2e3bbcc240c6118c430fc62d95d71dec59a47750eae⟩,
⟨2889,0x24b08003f41e20e507083701b40d506783341780ba0580280122087,12,0x26bc36f8978981a2f546124c250fb92a2e4bc06f6922e⟩,
⟨3065,0x1bd6da76a6f47c1780a403c41c20dc06d03541880b0050024410207903401600ae04902000e006c008,37,0xd9b26a24d787fe1435161651345a48f9d169031780cf02af1dd42edc7570e081c06294051a005c30d861bc6960ded165c543800b8f1b30e23a60c370d25245c3bd84cf899d⟩,
⟨3065,0x37adb4ed4de8fb3a017807883841b80d506202c013009104081e40b0057024810006c029,53,0xb4826bc31787040d9b033c1dd87058f9b26a2143c32f002003ac2230072803f070001b402596c22dd25b78b89970f2e1c2fe44ce899f1bda58e4597001b01c0160c15f832630d861bc696055030ba61c474c186e1a4a482040e8145002e3c6c9170ef6⟩,
⟨2886,0x2f00f106c83001600a804c01e40d4057,46,0xb7396c0051c044c5fc8b472ad6396cafd931230e461f05a30d2b1a9a34a49781639165c160c15f83260aa06174595187130dc61a857d881d17ca2c98a870d28028a1f78c3280171e362cac297186c30de34b077b058a⟩,
⟨1418,0xf106c83001600a804c01e40d4057,84,0x26bc2d207040d9b18bc12747058f9b26a255ac4ce850f0cbc00f032401d6111813fc72d95fb2624044c072803f07e801b4025806e30e461f0b6096ee2dce5b78c4197672ecc5d90bb19769168c3bd82c5122e1d2034ac6a692f01bda2a80b1c8b2e003603802c182bf064c1540c2e98711d3061b8c350d2508fe482057d8b2a1a5220745f28b262a1c34a00a287de30ca005c78d8b2b0a5c61b0c378d2c⟩,
⟨2886,0x1af6d6383c018008003c81a80d005802b80a4032005,11,0x393c3ff18830b5c044008c986c30de34b07661871⟩,
⟨2887,0x1bab07803641800a804c01e40d4057,87,0x5464c240ead18b6318461f95d32bae3bc0704135e26cc39387758d9b26245a4c66f0eae1d6431789a88e841ca6069c5280f99033c06805d8088c0ffc26744cf85090a18143c32f007e00da01b808980e5007e0e00bb497142dd45b0cc418d2b25e037b42c182bf064c61c49040afb1a52051477b0b46103a2f9469407de30ca61b8c350b262a1c355cb1c8b2e1a381540c2e8b2a002e3c6c595852e30d861bc6960d4d⟩,
⟨1418,0x6c83001600a804c01e40d4057,53,0xca518c42fb85f6099f00b2044cb8916c11dde3ba8b7416ea05103a2474407ff1cb63a08c390b47168c16280a2881d0fbc3534c3280171e36355cb1c8b2e1a38160c15f8be51a500c982a8185d16543a60c37186a164c5438595986c30de34b02970d25⟩,
⟨2886,0x1a3ece804601e20e105802a413005802b8124080038,18,0x7d9904e163c2674279040b081e039406492f02a1c58e459700171e36616c2a8185d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2886,0x7883641800b004c01e40d4057,57,0xeea28e83ab87040a50146801700d48c232ad65820a140e5b2bf64c48c39187c1dec5d9cb88988314665b04b6016c3168c34706958d4d1a524bc0b1c8b2e002e3c6cc2d8583057e2f9469403260aa0617459518711d3061b8c350b262a1c2cacc36186f1a5814b8692858a⟩,
⟨3065,0xd6383c81e007903901a80d2049,5,0xe4e184630547661871⟩,
⟨3069,0x6b1f47d9d012583c01c20b0054826010007903501600ae049,52,0x2f8a431079493ae19bc597c72d81a71c5a61c8b888df131065d98bb197691a602fe482713fb133a3de8284850c09e4102c207802801ca03241c005ae14663494978150e30b6355cb1c8d1c01c0005c78d8583057e0c98c36186f1a581540c2e9871⟩,
⟨4025,0xd3683c019007903901a80d2049,4,0x17f23904c37186a⟩,
⟨6276,0x369fac7d1f03c015208103c81a80d005802b8124080019,32,0x194a31005f70e891c9c06787570b1e055e069c528099d133e142428604f201ca5da4b8a16c3310661c872d8b2e002e3c6c2c182bf064c61b0c378d2c⟩,
⟨6277,0x37afb4ed63e8fb3a024b08003841b80c805802a413007903401600ae049,46,0x9ad81e21b7c5fa4716904e1e523cb87978e03133a3e647bd0cde146813c8287865e0816103c02c805c01ca00fc06497692e285b0c68e12f01bda5438b1c985b0036005c78d8583057e0c98c36186f1a581540c2e9871⟩,
⟨6278,0x9984960ff07e81c40a2049,4,0x194a31885f70bec⟩,
⟨6279,0x67401fe0e105b82c015209f04b024410e036,9,0x17b3130446ac7cc92081ef44fec8271356⟩,
⟨6279,0x1a3ece8092c1fe0fd07082c015209803881a80d005802b8124070036,23,0x1cc8c43850f0cbc0948072803f00ae62184ce899f1a4a347007000171e360afc193186c30de34b02a8185d⟩,
⟨1418,0x3641800b004c01e40d4057,59,0x36f8af00f2e1ef43288205840f17dc11b866f005701ca13c8c438eef1dd43a247440e8231066214989187a31083ee477b0bfd168c162874c02bf30dc160c5f2986a0aa0616c59300172c726174a870f1b16542cac6928d1c1a560c98c36186f1a58353469412f01bda2cb82970d29⟩,
⟨2886,0x1e20d905802600f206a034815c090029,62,0xb09967312dc5f3c9b314821e585f686cd8f99245c60e0c190b17133c143c32f040b101604500898247007e0324b5e93121be220cc415082c1c8634946958d4d1d984bc06f68f1c30dc2f9cb1c950d270a2cb8297185b0b06038000d15470b1434a415f032630d81540c2e986417ca34a0c378d2c⟩,
⟨3069,0xdebe9b01e20d906082c0130079034015c080029,56,0x2c8e25b88d88fdf2f9e36f8b030f2c2fba5f687cc922e253822303c68b17133c1978205983830366028036804b0228044c01f80c9022e5ba8b618d2b1a9a3b3069412f01bda006878e18562c7254349c28b2e30b6160caa38d29057c0c98c36186f1a581540c2e9864⟩,
⟨2059,0xd3604601f00f107083701820b004c02440b005702000e006c029,43,0x5208b3996712c2625b89b30f2c1b363e64c19050f0e7019784058114048e04d001f8d2b25e037b478e00e000340af8193186c30de34b02a8185d2fa260d458894b3133c54349c295472c726190597122e⟩,
⟨6276,0x1bd6dd4ed3b64211908003c41b80c105d02e014007903401600800360148064014005,18,0x7750b191d5c38203bb0e0b03ac01b402597672dce5b78b6096c02d7a006c2c182be⟩,
⟨6276,0x37adba9da76c874d80f107083701820b004c01e40d005802b810006c029,21,0x40b10160324c4214b3133c0c98c36186f1a583b3000d150d270a2cb8c2d85830aa06174c321547⟩,
⟨2886,0xf106c82c0130079035015c090029,38,0x14717672dce5b04b60011331084c485f4187c31062ff45a30145057c34ac193186c1a9a34a49780b2e0a5c162800d18711d3061b85f38d250b061540c2e986417ca34a0c378d2c⟩,
⟨3069,0x34d824b0d404001e40c105802a414009803501a40ae038,36,0x175637c401396bd0102228c35d8865286a38b420587322758596c7bd02e5208a417c88f0f551c8634948a812f01e382a7ca86986530ac616c070055030ba619000d1405⟩,
⟨6276,0x1a6c11283c81e20c105d02c006c028,15,0x26187bf10451eaa4f00a1116580f8641384cf0f1c280a1f7cbe897c5⟩,
⟨4257,0xd36092c2300f207883841600a904c0160070016,11,0x4284172840b048e0324c2d80e00aa06174c32001a⟩,
⟨2886,0x78836416009803c81a80ae048,45,0xe0820be291ca128be82ece620cb6096c3214213c84f8988417fa583494e18072f8a2c44a0287df168c551c6958d4d1d983c70b1c950d270a2cb8297058a1a5261c4c370be70b061540c2e986417ca34a0c378d2c⟩,
⟨276,0x6eaf58fa6c07803841820b004c01e40d405802b810006c029,58,0xb0991ab1c5a5ec47018e4e1f325f68523898f0f1a200032f0b1709fc1430287840b2fa260e013e806e007e045012380c91622045cbb496ea2d862904c418d2b1e3858e4a869385165c61c4c2d858301c00af8193186c30de34b02a8185d30c8051400d08341d983494a59899e⟩,
⟨249,0x358fa6c07803841820b004c01e40d405802b810006c029,45,0x17b123563e64bed065e0a1e4dc801f82471dde3ba8b608e891d105ba0b75011005101cc83ff80f91d040450a59899e1e3861589c28b2e1d30160c07002be064c61b0c378d2c0aa06174c320145003420d07660d25⟩,
⟨276,0xf007083201820b004c01e40d405802b8120080029,28,0x51c2fa0bb396e731065b04b6016c3022603e441a0145057c3494193186c1d980068c38986e17ce160c2a8185d30c82f94c378d2c⟩,
⟨279,0x6c874d80f007083641820b705802a413007903901a80d2040,31,0x579c5888f2b2f8a5f0c57a8f551ef4102c06496c3310638cc7218d4d25e00068c2b16392a1a4e14597185b0b061540c2e9864280a2c788270f1c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3069,0xdd5e8fb3a00e106082dc1600a904c021c0f206802c015c080005,30,0x8d917da15e4518cb2c0af3286a4eb87bd0f9a1fac3f4c20597c501922c44b618a41310658e4a869385165c616c2c1855030ba501458f104e⟩,
⟨3635,0xdebed3b645ac7d3603841820b705802600f206802d0160080028,42,0x57911b2245a50d47c407c61eaa3e687eb0fd31e585f6cbed181e2f8a2bcc5888f7a1dec102c52200c92ed25b0c766115025e00068c2b16392a1a4e14597185b0b061540c2e9864280a41383ef8f1c⟩,
⟨4257,0x6f5b75210107d838418207b,3,0x3b74aa51549⟩,
⟨4257,0xdeb6ea74d826607c03841820b70580100050010,40,0x15e446c891694351f101f187aa8f9a1fac3f4c79617db2fb46078be28af31622428476995d71e6810142038af51ef4102c8a812f030ac58e4a869385165c616cc2e9864280a41383ef8f1c⟩,
⟨279,0x6c82c0130079035015c090036,55,0x29dc744847b147e291002317672d665da8b6096c02d7a119406482bb083411fc8508e331d042fa0c3e0bfd022e26784cf8d1c064c61b0766001a1e38615854f8b2e30e23a60c370be71a4a160c2a8185d30c81f7c08a0b460b1414b86948d4d17ca34a0c378d2c⟩,
⟨4257,0x1babd3603a01c20c105802a40f205802000dc032016,18,0x7aa82e52f8a091c58896c313fe620c78e16392a1a4e14c320b2e0b06038000d1405⟩,
⟨4257,0x6b1f4d80f007083041600a903c81a80d205802000dc032016,5,0xe321d0442847218ecc⟩,
⟨3069,0x1babd3603c01b20c105802a4130079034015c080037,53,0x182328744eb09d717db245054649cc8b0c1626581857d0eeb1eb64a707cd0eae1d640b94205949f300e5f14528024701922c44bb496c317fa27fcc418d2b1a9a3b306940f1c30ac58e4a869385165c34a4c2d858301c00068a0289f109e41540c2e9864⟩,
⟨3635,0xdebed3b645ac7d3603841820b004c01e40d005802b810006e028,34,0x862078d2f8a4eb826a8b111c10254477b02e5148e29404f682471c665da4b7b96c31a3858e4a869385165c61c42c180e0003450143ef89f109e41540c2e9864⟩,
⟨6277,0x6f5b753b4ed90e8f82020f407083681b20c105d02c01520a004a024411008703c81c40d0057022010006e024,28,0xe8c384870413ae247652847c417982f2a2c4884b8f5b1f343ab8be297641dd43ca479609ed2a92579c77b0d4d22a04bc05971405⟩,
⟨6279,0x347d9d0125889443a1fc0f606402000f207803841b20d5066030416c0b0054822010e010,21,0xfde28d250d4b2c13ac275c53f49fc9399080a527ca5896392a1a5014205985b30ba3d6cbe2983f⟩,
⟨6277,0xdeb6ea769db21d3604601e40f006c83541820b004c01e40e206802b810006e028,53,0xaf22cb046d4a1a87c61f101f007eb104e310e5e60c1192282fba5f78bed97da15f42c305898f5b1f345f14588988500d20194172840b048e03246a6915025e03c70c2b16392a1a4e145970d2930b6160c070001a280a1f7c279055030ba6190b041261⟩,
⟨276,0x36416009803c81a80ae048,58,0xa8c966616184114be29520275c2c447750e081dec28fc52389ed2ece5b04c428e332c1057ec98916921d042fa0c3e0bfd214213c84f88117280a1f7c08a0b460b06154074c1871270a5434b1c985d30dc3c70c320be717ca3494695986f1a5835346948d2825e02cb8297058a⟩,
⟨279,0x6b1c1e20d905802a013007903501a40ae036,59,0x59cca41161326cc60c04b70d9b2fba3cb07cc93550f5448b832f050f081660d4be8803f01ca032458882bf0b065af498914b3002e1540c2d8df11bee1e7c3df13852a1a58e4c2e8c11182620746130e431a4a34ac193186c30de34b06a68ecc25e037b4597052e0228551c2c50d29⟩,
⟨2886,0x1babd4de7404960f1070830413007903401600ae049,47,0x36f89af181a18b66124c2415452ba8574062f0eeb17602e607570eb2055e069c528122e0cbc1424286040b007e039406497692e285b0cc418ded2a8e58e49c28583057e1540193186c30de34b000c185a30b661748a812f0⟩,
⟨3069,0x69b82000ec07083701b40d006683101820a8050027c122087026010006c028,8,0x18b25f6c6c807aa0f3e37b45970f99⟩,
⟨3635,0x10007603841b80da06803341880c105f02c014009f04b0238098040,7,0x31649af17db1b362c5c6f68b2e⟩,
⟨3069,0xdebed3b537a4007883841b80da06203041600a8050027c12c09104381e40ec06802c015c09204602000d8032005,28,0x11024d549a90e3300da2ff4ae90c5e1c102e6051a02af00b25da4b8a16ea1a38551cc38986e0b060afc193186c30de34b09170f99⟩,
⟨4257,0x1f00f107083701b40c105d02c01500a004f825812208702b810006c028,26,0xa4116732ce2584c9b3096e306060ccbe78d9b1e585f74bed13550f541e7c695986c30de34b09780ded165c551c9170f99⟩,
⟨6277,0x2000e106e03681a00c105d02c014009f048822010e040,8,0x260436f858b8f2e1e584bc06f68b2e⟩,
⟨6279,0x6f5b753a4007883941c20dc06d03541880c105f02d81600a004f827012c09104381e40d005802b812408003a01b0050010005,37,0x17661a2e00f07750e332a7a57488c988472880228ca2e947d1f263bbcc181798308c5e24c14135e26cc5f74bef17db2fb4366c58b986c30de34b06f68b2e2a8e48b87cc9665⟩,
⟨6279,0x1bd6da76b1f4800f107283841b80da06a83101820b6058028013e09c04b024410e07903b01a00b0057024811808003a01b00a4032005,21,0x76a2dd222803b9006d11023bbc9a91358310e380c70c98711d30349415f832630d861bc69600e0⟩,
⟨6280,0x3c81d80d006502c012407002400a0030010005,4,0x2ed0009052381a0⟩,
⟨3069,0x6d3b5379d008c03c41c20dc06203041600a804c01e40d005802b8124080036,62,0xb09898d26cc60d4be88d9b16224d54a5998871c5a382070198881f0462140a290a117fa3e64323122e0cbc1828284850c0a1e102c01f80e501920e007660ded2a8e61c49c28a7d2a1a2a7c2c182bf064c61b0c378d2c1e04038000c185a30b64540978055030ba57ecc3e0b461a5658e4597186e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2888,0x6a6f3a00f106c82c015009803c81a80ae036,73,0x847087e102c036806e16921e7c5a40c5e2966067858c9520055e3ba85db8eae1c10380c5280a3400b83378bb397112dce015c51996c12d805b0c5fe956b1cb657ec989187230f82d1800c0f02057e160cc2d0a7d0aa0616c9c2950d2c722a7cc2e8d1c1a560c98c36186f1a5835348a812f0165c14b808a15470b1434a4c388e981a4a267c08b986e⟩,
⟨274,0x6eaf5379d108c03c41c20c103c81a00b005702480a4032005,29,0x15452ba05750c230eeb18bc5f6c7570eb2033c044852802af00dc0464bb497142dd4620caa382c1064c61b0c378d2c0a181424072880e⟩,
⟨2889,0x6b235379d111487301e20ef07283701b40d006202e812204c,8,0x28d8316ca1715d218aa3178c36186f⟩,
⟨3069,0xd0058024811808802400a0030010005,3,0x5c4c01202af⟩,
⟨2889,0x369db22d646a6f3a20f107083701820b7058024410e07903b01a00b004902301000700240108050010005,33,0xb49033c2ec098b0bfd28fa3820c4403881b7c3e4cc18181a2f305fd8bee97de2fb61ba01f2922e08fe61b0c3792f01bda2cb8748154730e261b8a598737⟩,
⟨4257,0x1bd7da76b235362290f004001e20e106e036818809003c81d80d006002c012408c0290108078032005,28,0x26bc316c32e15d230b631782058dbe1c1006782198cde14680abc0d3806e2ed25c50b75186130e261b840702c1064c61b0c378737⟩,
⟨6279,0x369dac8d4de5dc4962290f004001e20e106e036818807903b01a00b004902300e004802100f0050010005,23,0x4d7862d8dbe2ba4572062f019e1c102ff4c4403750cb8172cc2d986130d861bc2e292f01bda61c4c370737⟩,
⟨6281,0xd36899849617906401a00b005700f0070022005,9,0x5f201a8171cb8896c42ecc5d8c68e05c5⟩,
⟨4257,0xda769b73a226608c03c41b20c105b82c013009003c81a00ae04902000a4032005,51,0x3ba858c8eae1c10294051a1889082a102cc4390a130345f74bef156b0dd057ec0b78d2730c234a06f6954730e23a6069294b30e6e08980700145007e0b04193186c30de34b0286050901ca2038989187c022434a46a692f0165c61b8c350d2b⟩,
⟨274,0xd36e7444cc118078836416e0b004c01e40d406802b80a4032005,40,0x16223bf878d03e5169211fc8508e5b262461c8c3e01120a121430072814501c034acc30915025e02cb82970e902a8e34a4c37186a2966162839b82261a9a0b0408a080e064c61b0c378d2c⟩,
⟨274,0x69b73a226608c03c41b20b705802600f206a034015c052019,24,0x321cc478d0018002e044811318611a9a45409780b2e0a5c551c694880e05820450193186c30de34b0a59858a⟩,
⟨2889,0xdeb6ea769db210bc03c41c20dc06c83201820b805802600f20760340124080038,21,0x1303253a4dbc58518072fbe5ea8c23984a2a2e54807750eae1c10294051a0d4d1d984bc05971547⟩,
⟨4257,0xcdd04001c20c105c02c0080004,12,0x162a4e10bed185a1dfc3bf078d0018002e45409780b2e⟩,
⟨6279,0x66e84960e10608284130018,3,0x152c995134f⟩,
⟨6281,0x4521f60db03e01e20d606082dc1600af048822410e036,7,0x584c4b70fdf2362518c7bc0f82⟩,
⟨6282,0xce8892c3ec1c10db03e01e20e106e0304160098048815c06c018,34,0xa2e936626bc5214a3f054b23344618a1718891b7c3cb07c9922e1a564bc06f69547133215042a6854c310e6184c36186f1a5860a0bed179830345f78c1817dd⟩,
⟨6282,0x1ac7ce883c41b20b004c01e40d406802b80d8052018,50,0x2e0b491cb661c8bb3171231065b9cb7416ea02c66228b03129c306a601cbe88b1114e0621c28a054c0a9a1538695985e1a9a3b3069405c525e02cb8c388e981a4a20381608114064c4284a5989992a8e16282970d2930c261b0c378d2c⟩,
⟨274,0x34da0f106c82c015009803c81a80ae036,43,0x1705a48e5b262461c8c3e17672e22620cb6096c02d860448c4510a129660b0440709990fba2d2008b899f1a566184193186c30de34b06a68d2825e02cb829701142a8e162869498711d3061b8c350d25⟩,
⟨279,0x358f9a2078836416009803c81a80ae037,63,0x2b7061f8ae0199e067826f14b11d5c254427382af296615fc5db80591692308c7018e5b262428d0c39187c2ece5c44b78988314665b08b6096c02d7a5b0c072801809e40afcc2d055030b6347067e8d2b064c61b0c378d2c1a9a34a06f68d2922a04bc0597052e0b14045074818711d3034944d489f1⟩,
⟨6282,0x11803c81a00b005701b80a4032008,17,0x16e92ed009f45280216097e12e0000024702260c98c36186f1a5826a44f884f2⟩,
⟨6283,0x358e11903c81a80d005802b80dc052008,14,0x147075e1cb62940c3917672dce620cb6096c02d8661c44d489f1⟩,
⟨76,0xdebe9b73a20f106e03201820b605802600f206a03401800b0057024810006e029,55,0x147419c0532187231780cf03d5003e5b68b9b15fb06fa3ab825f8df1009837cc6fb876f0888294051a029102c6012c11397692dd45b406928d1c19fa34ac4d489f10a9c61782a6851425e017145971861028a005c2a0988a311661b8c3502c1064c61b0c378d2c⟩,
⟨611,0xdeb6d3b53617807883701600a004c02440f206803001600ae04902000dc052018,34,0x1ea82632db85c48b6597351dd45ba0b728eae051c2940c388e981a4a26a44f882c1064c051400b85412bf661f0c418d2b0a9a2cb8c30986c30de34b0c37047f⟩,
⟨1330,0x1b4ed90e9bb3a217905b01e40d004901d00dc052005,16,0xe8c068070b086a1c061dbc1488153044e5b9cbb3176413520b041930145⟩,
⟨76,0xd36e7441e20dc064030416c0b005002600f206a03401800b0057024810006e029,49,0xadc0ec40350b8916f115c01dd020596e92dd05b9075709511c06098c1470a50146827b42990e5b30e4620c0260cfd1d2061c44d489f10a9c617828a12f00b8a2cb8c308145002e1504c45188b30dc61a8160832630d861bc69614b1⟩,
⟨611,0x6b1c1ba0da06c835819009b04c01e40ec04901b80a4048008,17,0xe0014680a44b3a166b2ed25ba8afa9883300a61f094e13122c0c353476609a9⟩,
⟨1330,0x3757a6ece8e5d84962290fe07e82000f407883701b40c105d02dc13008703c81d80d005801d00dc052008,19,0x53f8a8d15201fbe3bac4448eae0ee229400b1804b2ed25ba8c4189a930c6005c53e8a28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨76,0x1a6d07883641600a804c01e40d4057,74,0x7ea946328dc222470f07710f1a0a440b181532dce5d985a4828f1cb661c8299160825386118c1f98072fba5f6cbed0b1114e052cc0260263028a29f400b98870a2815302a685410a9c6228c4582c11c841f74c31985d022e27c44d481121d3061c4c37186a1a4a34ac193185e30c261b0c378d2c1a9a3b3069405c525e037b4597052e0228551c2c50d29⟩,
⟨274,0x69b02300f807883841b80c105802600b005702000e006c029,8,0x816202c0648b2e0034616cc2e9864⟩,
⟨274,0xf106c82c015009803c81a80ae036,56,0x31123cb0bee8b1728c6102c446044700da057c66f16e704d65b000891606253860d4c0397d1162252cc5a4099e1a4a34706958d4d1d9834a0978154700343c70c2b16392a1a4e14597052e0b1434a4407081d05821f7c08a032630d861bc696185b0aa06174c32004c⟩,
⟨76,0x7883641600a804c01e40d4057,28,0x1be228d014897672dce5b04b6016bd311427c4089055005822074407014530ba1f7c00d186400983494193186c30de34b06a68114⟩,
⟨274,0x19d00d402c015209804381e40d406902b8124080036,20,0xd761cc8b5e8f7a1be225546088c131c863494c36186f1a584540978150d165c160c2a8185d⟩,
⟨81,0x19d0078836416009803c81a80ae036,71,0x385030880510e8c00e024b89402d825af8b5e86bb0340385820587320ebe3820b2f8f7a3064411482f8955223c50a072d8e96168c0448c38986e30d46210b06929c1dfc601cbe280e0057e160c588855030b64e14a869639153e61746928d2b064c35347660d2822a04bc05970114108a4284a02804c2a8e16282970d2930c261b0c378d2c⟩,
⟨279,0xd91674423010007403041600a902c015c09204001c00d8032005,24,0x1306411482717c51df85f3cbed97dc2fb41ba028786e701ca089815f832622a04bc05971405133261b0c378d2c⟩,
⟨655,0xd3767442000e807083041600a904c010006c018,22,0x4c190452fb65f14be88f7e14e02c44577104e310e14502a6054d0a8261842e2915025e02cb8a028999⟩,
⟨279,0x67442000e106082c015209803c81a80d205802b8124080036,20,0x22e160c14796bd1c0837c46088c131c864284a0298611cb83a5c58f099930d861bc6960d25⟩,
⟨1330,0x1e20e106082dc1600a9050024410e040,9,0x14242fbe3f145898fc6245c551ca028b1e⟩,
⟨1330,0x67442300f107083041600a904c025810e07902b810006c021,25,0x13932848260cbef97db2f8a5f443740b110e60349c299104e30c245409780b2e2a8e501458f099930d861bc6960737⟩,
⟨1330,0xce884601e20e106082c015209803c81600ae04902000e006c019,22,0x58a97da1dfc3bf078d05320a1e1cdc072822622a04bc059710a1280a551cc3082bf064c61b0c378d2c⟩,
⟨279,0x1e20d905802600f206a02b80e006c019,42,0x2e0b491cb64c4874b187c2ece5c44c4196c12d805b0c29902bf1a560c9869412f0165c4284a029861163c2664c36186f1a5861c474c186e30d46190692811700a20130aa381140b1414b86948d4d⟩,
⟨1330,0x69bb3a20f107083041600a904c010006c018,14,0xbef942414e00a3cc43851430c217149780b2e2a8e501458f0999⟩,
⟨81,0x78836416009803c81a80ae036,11,0x45c2c1853200a261b0c378d2c1a5214b82c5004c⟩,
⟨279,0xce803c41b20b004c01e40d4057,45,0x105f284059607168df114685d9cb0696c12d7a4a700728efe300e5f142790b110aa04e14a86963930ba34946958d4d1d9834a08a812f0165c045085094050098551c2c5052e1a526184c36186f1a5826a44f88051⟩,
⟨1330,0x3753ac708c83c41c20d906b03201820b805802600f20760350124080038,13,0xb491846396c989187230f85d9cc4196c12d864bc05971871⟩,
⟨2059,0x8c01600ae04901c00dc032005,2,0x7284f2⟩,
⟨2494,0x674423010007903c41d00da06082e81600a9050026010e07902b8100074037,30,0xa57146914f641b48d897dd285c2c4c9d613b62cb63e087c20f78208a417c88f09be1a5661b0c378d2c1d9845409780b2e2f8a60d45889405⟩,
⟨76,0x3c41b20b004c01e40d4057,43,0x5960a111420137c583494e1807162214502a6054d0a82202c0c205321d3061b8c351864022e27c44d480512142501402615471a4a34acc30986c30de34b06a68ecc1a5234a02e292f0165c14b82c50114⟩,
⟨81,0x78032015007903901a80d2049,3,0x1f7c7dc881d⟩,
⟨279,0x19d008083c01c20c105401e40ec06a03401780b0057024811808003801b007803200c,44,0xda1f7c324986a158261b872a0e9831003b90775012c02900abcb8896e71be22500b7c17662ec85d8cbb48d3000505528aa48ef61a4a0afc193186c30de34b054f80e000306168c2d985d22a04bc03050b2e⟩,
⟨388,0xce807d836c10007c03d01c20dc06c83041600a804f825812205702000d8050021,45,0x14fd2b8254648c4919a0fae46c8b39961312dc3e08aeb8f93310a4d78af311ab1f2e5e60c23183f2f621ce4bef17db2fb44d543d5079f1a5661b0c378d2c133e58e4a8693851f323c08c2d185b30ba45409780b2e⟩,
⟨1330,0x690038010006082e016c0b0050027c080036,6,0x4ca935228962c5c9b78b2e⟩,
⟨1330,0x1a4008003841b40d906a834019a0c105d02e016c0b0054028013e0960470130080036,25,0x152229fa4e6463093ab2bae38cc9b3135e260436f8c0d183f2fbc5f6cbed0532293e4bc06f68b2e133e2c44b03156b⟩,
⟨1330,0x348010007c03841b40d906b035419a0c105d02e01600a8050027c12c0910438130080036,33,0x1450226253f48d90c612ce6584c9b318442fb4575c4b70d9b1c66256058b8d9026aa14c87c11885245037b48a812f0165c267c7cc97d1306a2c44b03156b⟩,
⟨249,0x67402000d905c02c015009f04c0258122079035015c08c0360108050018008,43,0x61a807c8c5e18c014c80cf0bfd028a0610b031608253860d4c0397d1162234ac6a68ecc00a2013008a0d281a4a58e49c2858a1a5229f454f950d30d861bc6960f0200306168c2d985d22a04bc0597052e⟩,
⟨388,0x34dd9d012584001c20dc066830417e0b6058027c122036,18,0xbcc8f93303646246df099426044d486f6950d270a3c08c2d185b30ba45409781228⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨388,0x69bb3a010007803841b20d506683101820b6058027c12c09103501a00c804c02000d8052019,49,0x7e600dc39387030e082cb6574c43294fd231231847c995d72f3060fc9b3135e2fbe5f78bed0d9b1c662c5c0c216062c1a0c986f6899f2c724e1400c0f991e046168c2d985d22a04bc04cd0a7d153e5434597187130dc61a84cf1228⟩,
⟨249,0xce804601b20b005402600f206a02b80e006c019,56,0x2cc5f7cbd5180a2bf64a700c20c5e033c2ec0c37188817fa61a80a2899e0f3e52cc07c81170a161424286050f0cbc102c072825b04ba03241c00d2b1a9a3b30694858a00a201306940d25057e0c98c36186f1a580450b1c80e000306168c2d985d22a04bc0597052e⟩,
⟨279,0x119080838418207903401600ae038,10,0x7720eae1a302944aa515491dec5b0cbb396c1⟩,
⟨358,0x6f5b58e26612583c010207c03c81c80a2049,7,0x3bbcc430e891dd43a0874c1883⟩,
⟨388,0x1bd6133092c44a2050bc05202500f407903c01d00c405401e40ec06a03401600ae05102480e0032005,32,0x2ba64e7877513bf31003a0c72a080000dc1f7cc350c6030dc05980cf02af2cb02edc7168eae1be2294051a0d30057e0c98c36186f1a583a586929883⟩,
⟨1962,0x81429007903b81a80d005802b8124010005,6,0xd00df1055e34885e10d25⟩,
⟨249,0x67401b20b005402600f206a02b80e006c019,63,0x6109f21698303c39485888800296601b84cf07df30d42ec0c3702af02cc2edc7570eb21be2294051a0d300f54045cc4117672e225b9cc4180572d825b00b5e96c301f20060c2d185b270a5434b1c985d1a3835347660d2922a04bc0597052e0b14267c028804c1a50349415f832630d861bc6960114⟩,
⟨388,0x67442020e106081e40ec06a03401780b0057014806c032005,17,0x177715065d8c2f60eef1dd4046469801162a94552477b0e9830dc61a8c320d25⟩,
⟨2494,0x1bd7dbf6b235361fc08003d01e00dc06082040f806a03401900b004902300a4032005,20,0x2a8a574c7040eeb18bc3948741019e12380abc0d3806e2e285ba815f832630d861bcc38986e⟩,
⟨2494,0x36fd9d113307f02f010007a03c01b80c103c81d80d406803001600ae04902301000700290108078032005,31,0x175c3fc03dd01820444b6e96e91c065c4c72d81a730e43a080b31883137c3ab85280a341a603494c36186f1a5817149780b2e30e261b8c351864⟩,
⟨2888,0x67442f20f003501a00c005802b81240800290108078032005,22,0x2eb87f807ba01b874116dc2dce620c4df97672ecc5da4193186c30de34b02e292f0165c61b8c351864⟩,
⟨2889,0x11884001b40c105b82c0140040,7,0x2c3c58517df2f544bc059714b3⟩,
⟨2494,0x67444cc230080036416009803c81d80d406802b81180700290108078032005,22,0x4df0e972c0c583494e184a301434946958ecc1a5016287590a501690013008a0ded165c34a42970d4d⟩,
⟨388,0x67444cc11806c82dc16009803c81a80d005701c00a4032005,25,0x6e816145f7c4df01840a161424286003f01ca34a42e292f0165c14b8a59858a044c353415f8114064c61b0c378d2c⟩,
⟨388,0x19d113304601b20b705802a0130079035015c070019,45,0x16e705105d983fc04b81018290c54f02472a9455245168ef630b4082c85080180000005c0c20d1c30c235347660d2922a04bc0597052e00a201306940d25057e0c9808a07dd30d861bc69614b30b1461b8c351864⟩,
⟨249,0x1b20b005402600f206a02b80e006c019,36,0x1238015c0370e8221425b9cc418a33022e5b00b61818430dc52ccc3509990fba619007c82bf1a386184193186c30de34b06a68d290a5c16284cf8051009804506940d25⟩,
⟨388,0xce884041e00e106082a00f206a03401600ae04001d00e0048008,19,0xa20b7387f82ecc3a085218a412a9455245168ef61a381f74c36186f1a5861b8c351864⟩,
⟨2494,0x37afb7ed646a6c4961fc08003d01e00dc06082040f807903501a00c80580248118052005,20,0x2ba655147040eeb18bc3948741019e12380abc0d3815f2e285ba8160832630d861bcc38986e⟩,
⟨2605,0xdbf67444cc24b0fe04001e80f006e030410207c03c81a80d006402c015c09204601d00e0052005,19,0x5ba414417130ff0069c7410166310626f8692814505820c98c36186f1a5861b8c351864⟩,
⟨2605,0x33a226612587f02f010007a03c81e00dc06081e40ec06a03401600ae04901d00e0052005,21,0x15f0ff05b907270df11c062edc5168eae14a028d0698186c30de34b0c38986e30d4619074b8d25⟩,
⟨297,0x5e42300f004c01e40d406803001600ae04902000e0052018,24,0x252057c74103d52db85b9cc4189bf2ece5d98bb485c525e02cb800b854130d861bc696186e30d46190c2e8550⟩,
⟨2888,0x6dfb4dda40ce8e5d849622909403c01820b7058026010e07e03c81a80d006602480e8070029,23,0x51bc70f0ef0236a518c7cd8e521d0422243fc077a0f1a058c0af804b002e618c160832630e261b8c351864⟩,
⟨3635,0x36fda40ce8e5d8496229078030416e0b004c021c0f207703501a00b005702480e8070029,13,0x17120f545ba0b720b481a4c348800b82c1064c61b0c378d2c⟩,
⟨81,0xd905802a0130079035015c070036,54,0xb6081292ece28b47198e972c0c5820b06929c2fba6128c050a7016920610a5982c1028a26643ee8a7d002e6174c4385140a9815342a0854e0aa003e4695832630bc6184c36186f1a58353476605c525e037b4597052e1a5216284cf8051009804506940d25⟩,
⟨81,0x6c82c015009803c81a80ae036,9,0x185d0aa01f742c1880e00a261b0c378d2c⟩,
⟨249,0x67401b20b004c01e40d406902b80e006c019,39,0x3f0032f040b2bce00fc0648b112f305af4be297c71be204486088c131a4a3534a028051057e0c98c36186f1a580450b1c950d270a16286948f0200306168c2d985d22a04bc0597052e⟩,
⟨274,0xce8092c2020f006c83041600a904c01e40d005702480e006c019,45,0xe8217ea61b80d394fd30d45c44c22099e2ecc3cd47e08d301ef41978284850c081600fc07280c9022e2904aa515492bce3bd86a6899f057e0c98c36186f1a5858e4a8693851a523c0800c185a30b661748a812f0⟩,
⟨3635,0xce8099823010007803841b80c105802a413007903b01a00b00570248100070019,51,0x3a086300e89033c29dc0120eae0ebc294069817672ed4620cb8917132e1c5c5076995d7034e48a09150cde310a3de832f0509081600fc07280c90700347015f832630d861bc6960a9f2c7254349c28f0201c00060c2d185b30ba45409780b2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4033,0x33a010007a03c81e00e106e03041600a904c01e40ec06a03401600ae04902000e006c019,50,0x775154523ce61287bd0b490f802678c35166620be4eb8c37165802cc38b47570df114a028d0698176700ae5b04b5e96c31c66349468e099f108a0afc193186c30de34b0781001830b4616cc2e915025e05f1458893852a1a58e45971405⟩,
⟨249,0x33a00d905802600f206a02b80e006c019,41,0x17110f545b00b5e80e50a183f04b0316082c1a4a70c038b11022403e400c185a30b64e14a86963930ba34ac6a68ecc1a5234a08a812f0165c14b8026140500a2162815f832630d861bc6960114⟩,
⟨4033,0xd6384041e00e106081e40d406802c015c09204001c00d8032005,41,0x491029025001ee82af0be05b70b8897771dd43bbc28585090a1826fcbb397662ec85d8cbb4803f01ca08985218117147c5528aa48ef61a3817146f68b2e057e0c98c36186f1a583a6069280e0⟩,
⟨6280,0x1ac711287f02000f407903c01d20dc06081f00d406803201600ae04902300e804201e00d8064022005,15,0x551477596661d0459602370e2d034e37d0b8896c70b8e10546928d1c⟩,
⟨6280,0xce888c02000f807a03c01c20dc06082c015209604381f00d406803201600ae04902301000740360108078032005,40,0x2ce2584c4b711ab26aa1970c2d840b31103de08620fd3208a260cbe297cf2f625f6cbee17da14e034acc3085c522a04bc05971405163c61b8c3518640e6e60e0c25104e133261b0c378d2c⟩,
⟨6280,0xce884001f00f407803841b80da06403041600a904b021c0f806a03401900b005702481180800360108078032005,43,0x5960b330e2d2a8a37c4775170e2e2803502058fd3208a260cbed97c52fa21ba058885f2153c2a70c44104e30c217148a812f0165c267ca028b1e1d3061b8c3518641a4a61285a48737133261b0c378d2c⟩,
⟨6280,0x67442000f807a03c01c20dc06d03201820b005482580f806a03401900b005702481180800360108078032005,10,0x58a97da1dfc3bf0c44115025e02cb8a028737⟩,
⟨6281,0x1a6ece884001f00db06c83201820b70580260080021,6,0xbef86e83014542894e8b2e⟩,
⟨6284,0x33a217807a03c01c20dc06d03201820b005482580f207603501600ae04902301000700360108078032005,10,0x757188814a028d07660fc130dc61a8c320c22⟩,
⟨4033,0x8c036416009803c81d80d405701c00d8032005,57,0xeae09362500c4405d30bae06800a403dd055e5b70b8889bf2ed05d9cbb3176331185820b0315fa16926224284850f0e6e00fc07282261a563b3069405c525e037b459702bf064c2c784cc986c30de34b002880e01f8261b8c351864184403e402601140b1414b86948d4d⟩,
⟨4033,0x36416009803c81d80d405701c00d8032005,27,0x3ab852801662ece28cc02b96c12d863f046928d1c1a9a2cb8297099f057e0c98c36186f1a583088026011430dc61a8c3200f9⟩,
⟨4033,0x1b20b004c01e40d405701c00d8032005,17,0x17110f545b00b5e80e50a183f046a682bf064c61b0c378d2c184403e40260114⟩,
⟨249,0xd905802600f206a02b80e006c019,47,0xadcb888bf52ecc3a08a7e8a432a1861105208a3e2a94552477b185a043c3c0478d10a10030000000b8fc130dc61a8611186401f20afc68e1861064c61b0c378d2c1a9a34a48a812f0165c14b808a004c133e5014028858a⟩,
⟨4033,0x69bb3a20da06803041740b705802a4140091044021c08003a,10,0x53d8f5316245f147960f2925e02cb8a028fc6⟩,
⟨6280,0x1a6ece8e5d81c20da06c83041740b0054828010e04902000e806c009,30,0x57911b51f3c596ca170983275c3e207a990c42fba5f6cbe297d114e02c445a495e71f82102c15e82e5064c45409780b2e280a2c788270999⟩,
⟨4033,0x19d1cbb04041e00e106d03641820ba05b82c01520a004381e40d40570248100074038,20,0x1f823de820589bf148628f8aa515492bce3bd868e186c30de34b06a68017184461b8c351864⟩,
⟨6281,0x44a1f60cf03e01d20e106082dc1600a9050027c10e036,11,0x591c9b316711f0225b84c113551ff8501482717d1⟩,
⟨6284,0x24b11488943ec0f8074835817c0b805b82c015e0a904b021c098036,13,0xc612bae5a1ca369613236a59c47bc098d1304267c82717d1⟩,
⟨6284,0x19d112588c045222511083e01e40e907083041740b0054828013a094043815c098036,26,0xb2d966f275c46d48620f9e1efc623089b942e246a3178695915025e05014c351864209c2664c36186f1a5860e0be297ac⟩,
⟨3069,0x17803c81d80d406802c015c09204401c0030010005,9,0xbb71bec2ff4012075e097e294051a0d25⟩,
⟨3092,0xcff67472ec1a80bc83c81e00b705802a410e07903501600ae049,15,0x396c60a0e821d2c102cc4189bf2ec85da46928017184461b8c351864⟩,
⟨249,0x6c82c0130079035015c070036,75,0x1d1863c014b1c2c3a086f898832e1e5c38b8a02af1a442f085fe8c14033c62301c4116c2662152cc4497ac2f62581893097dd2fb65f68be295fa307029c05888b49051e3f04c44186e163c61a8c330c221332619053e801730ba621c28a054c0a9a15042a7055001f23494695985e30c261b0c378d2c1a9a3b3069485c525e02cb8297011400985014028858a⟩,
⟨3092,0xcff67472ec17907903c01b40d005d02dc1600a9050026c10e07903501600ae049,11,0x3ca47bd17c5081630504df8017184461b8c351864⟩,
⟨3092,0x33fd9d1cbb04041e40f007083681b20c105d02dc1600a9050026c10e079035015c092008,21,0xe5b00b83a58b8a0ef01dde34606980c142a94579c77b0d4d002e3088c388e9830dc61a8c320d25⟩,
⟨81,0x36416009803c81a80ae036,68,0x17d80ac8741170f31060080012819e071062308b613310a966224bd617b12c0c4984bee97db2fb457e8c1c0a7016222d241478c1430dc61a8c33188818442664c320a5e14fa005cc2e98870a2815302a685410a9c15402c18758097603e4a0280511a566178c30986c30de34b06a68ecc1a5217149780b2e0a5c162808a004c⟩,
⟨249,0x6f582000f007083781b40d906082c01500a004081f00f20570288124080028,20,0x29622d240b3181b30dc36f8c3516060fbe1f686928d2b30d861bc6960ded165c61f0c418cde⟩,
⟨249,0xce8036416009803c81a80ae019,67,0x2b7826f0b1716925f7cc0d8dbe2c0c4a70c038b11280a03e41488d8019bc3ab83af095109ce015c08b89f60afe2edc6098df114685d9cb7396f12d825b00b5e96c310160060c2d185b270a5434b1c985d1a4a34706958d4d1d9834a06f68d2922a04bc0597052e0b1401304d489f1057e0c98c36186f1a5804502790051⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨655,0x358e07903501a00b005701b80a4032008,2,0xc45988a⟩,
⟨2010,0x92c2020e106081e40d005802b812406e019,27,0x177827385cb30b40878258801800005d8c1238226101627b408b8ef630c217148a812f0135227c415f832630d861bc69604f2⟩,
⟨249,0x36416009803c81a80ae019,63,0x5f7cc250b202a8a5300ae99520296231787778eea02cc3ac87040e5b17d83a2451f931214a028d0c390e8230f85d9cc418a3300ae5b04b61880b21421f68a0287dd051e3a60c38986e30d43088c3200f9057e349468e0d2b30c20c98c36186f1a58353469492f0165c14b82c50114009826a44f88051⟩,
⟨2550,0x69b84960c105f82f4130018,7,0x4d402a5944b26626184c2e8550⟩,
⟨2611,0xd3767444961e008003841b80c105f82d814009f034016009204601d00e0052005,14,0xb7497130096069c3b78cde10f836f89a8130225e037b41608326⟩,
⟨2611,0x24b0f006702000f007083701820bf05b026012808103e01e40d405802b812408c03701900a4030014,36,0x2cc069cb7b801e09bc0e2027c116c0cb8152c5198d25135227c428a12f00b8a621cc308c2230dc61a8c32185d0aa00b041930145002e1504a588ade13ec61b0c378d2c⟩,
⟨2605,0x4001e80f007083701820b6058026012807903501600ae04902000dc052018,48,0x2dec37d826f0bb70a1228cc56f0b1730345f7cbd81849309428b4a589887002e1504b49022a1a4a145097805c530c228d04f684bf12a23ab85280129311661b8c35186405820c98c36186f1a5837b45970c2230ba15404d489f1⟩,
⟨2494,0x19d112587f02000f4078037018208103e01e40d406402c015c09204601d00dc052005,32,0x2b83370b8907660ee85ba0b720e030510396c3fc18721d04620c4df09f1184461c40a28e972d2408a816089a9064c61b0c378d2c30dc61a8c320d25⟩,
⟨297,0x3641600a804c01e40d4057,69,0xe8916903938b720e031be22edc4df17dd309429c05a494b3145a3ab893096081d2e27b45280a342bf65a481318184025208a80a2988b05821f746928d2b064c35346940ded135227c4028854e30bc1534c43858a1a52005c2a08a7d0a284bc02e2854c165c14b8c30986c30de34b0611004c022861c4c37186a30c861742a800f9⟩,
⟨388,0x1b4ed9088143500b805802a412208703f81d80e206a03401900ae049,9,0x78d1fa61d989d70e27176e38206f88d25⟩,
⟨388,0xd63e5d82020f007083681b20c105d02c01520a004d821c0f206a034015c092037,30,0xa1814b03085f147948f7a1d5c102c7778eea1cb626fcbb217632ed261c874109ed13fe5528aa495e71dec35344f8801730e23a606929405⟩,
⟨611,0x34dc1c008003041700b00500260080018,4,0x13ec4dbc58b8b2e⟩,
⟨2494,0xce8e5d838210007a03c01c20dc06d03041740b0054828010e07903b01a80b00570248100070009,39,0x5998aa28e081dd4396c51f8a3430e43a08bb398832e245c500d38bb3194448a866f0f2c08162bb815e82e5064c61b0c378d2c25e02cb800b8c2230e23a60c37186a30c83494c2317db⟩,
⟨2605,0xdebe68f2ec1e00c804001c20dc05802a414008703b01a00c005802b812408c037,21,0x46c081632887e0135e0cb813e02760d801b7c33780d3971430c261b0c378d2c002e61a8c32185d⟩,
⟨2611,0xdeb6ea758e2250fe07b02000f006c83541820b205481f00d4064,13,0xe082ba6396c9fc95452a4061c8775188330e25014b041606⟩,
⟨2611,0x1bd6dd4eb1c44a1fc0f604001e00d906a83041600a904381f00d4064,15,0x599870410451cb64eccaa2987214663ba8c419871280a5f14b041606⟩,
⟨2605,0x19a3cbb08943f81ec0f006402f010007803841b20d506082c01520a004381e40d406002b812406e008,37,0x19e056430e066f0dbe2bc03bc0744968d1c9c396c6510e0317662edc516971414663ab84f68a50146834b06a689a913e2005c61118711d3061b8c35186430ba3494b069606⟩,
⟨76,0x1b20b004c01e40d4057,63,0x337802c8f2c1cb63de8c39040b2e22620c4df97662ed228b44df181a2f306118c1197de2fb6098cb0316082538601c5888184280a04a4c37186a1844619000b985d310e15302a685410a9c154007c89f11352014402601140b143470695985e30c261b0c378d2c1a9a3b3069412f01bda2cb82970d29⟩,
⟨81,0x1a6dcfe032016207903501a40ae040,9,0xb1d0fbc3ee440e8d2530d82f94c378d2c⟩,
⟨249,0x1ac713303641800a804c01e40d406802b8124032005,34,0x2c81661cb628fcbb3171230e43a08b7396e82dd42d1c0880288028a487c3ef0afb1a4a34706a68ecc165c24d8026058330ca2cac29702bf064c61b0c378d2c⟩,
⟨249,0x19d0133036418009803c81a80ae019,40,0x1d0411b8c4180572d861aec205873216002c7407c8051057e61b85f2986a30ca2c985958d251a380c986a68d280098160c53e8a9f2a1a61b0c378d2c00306168c2d985d22a04bc0597052e⟩,
⟨247,0x69b33a00f806c8304162098035015c080019,17,0xf70d121cc890c87a31a9a24d854f950d1e040060c2d185b30ba45409780b2e⟩,
⟨276,0x1a6d064030416207903501a40ae040,10,0x58e87d91f722074692986c165c2f94c378d2c⟩,
⟨297,0x67401f00f106c83041620a804c01a80ae040,16,0xe641a243ec921b1d2061b0c378d2c126c3c08c2d185b30ba45409780b2e⟩,
⟨388,0x6f5f4dd9d005882a013006802c0100070019,14,0x1f6806e01925ba8b618326126c0060c2d185b30ba45409780b2e⟩,
⟨611,0x6f5b58f9d013305e01e00b105402600f207603501a00b00570248100070008,30,0x14416e907da5c4c064805600ae05983af0a3f14a034c06928d1c30d861bc696093600306168c2d985d22a04bc059718711d04396cc391883⟩,
⟨1418,0x1ac7ce805e41e00b105401a80d005802b8124080019,17,0x6e07da5b9c4df9766064c61b0c378d2c126c0060c2d185b30ba45409780b2e⟩,
⟨297,0x19d0133036415009803c81a80ae019,41,0xe500ae14300b30263148828fc2c50e5b30e43a08c3e1883030804a46928d1c1a9a160c00c185a30b661748a812f0165c61b8c3502bf17ca0c98c36186f1a58045007b8ecc01f201302970d28⟩,
⟨249,0xce809981b209803c81a80ae019,36,0x1d0411b8c4180572d8603241f813f5108a04a408a02bf30dc2f94c3500f701f20060c2d185b30ba349468e032630d861bc6960d4d1d9834a08a812f0165c14b80260583⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨297,0x19d112583c41820b104c01e40d005802b8124052019,17,0x16e702be5b0000b82f21e2a1cc0a22946124365228c30832630d861bc6960936⟩,
⟨611,0x358e26612583c00f206a03401600ae04901800a4032005,23,0x1640b30e5b147e61c874117662e24620cb7396e82dd4057c0880d251a383b302c182bf064c61b0c378d2c⟩,
⟨297,0x33a2266125830416209803c81a80d005802b8124052019,31,0x11b815b8e822e22620cb6016c305e41028398921c30b4087800c000004c604a4c2e185e30c24540978093630dc61a8c3202bf064c61b0c378d2c⟩,
⟨249,0x9981b209803c81a80ae019,39,0x3a08237188300ae5b0c00b82261e2a102c398150c27ce4fa490693f50fc21f7409482bf30dc04505f2986a1654619007c8d251a386184193186c30de34b06a68d28165c14b80260583⟩,
⟨611,0x1900c005881e40d405802b810006e019,33,0x46e08163a085800b1d31061f7802b96c3051e202c15f986e00a22f94c35185b164c005cc2e950e1e3661945950b2c1656349468e032630d861bc6960583⟩,
⟨247,0x67401b209803c81a80ae019,38,0x3ec8b1d1d04620c23700572d860fc0405828f00300afcc37185a02282f94c35185b01ee61746928d1c064c61b0c378d2c1d9845409780b2e0b06098c4cf80f9009814b86940d4d⟩,
⟨247,0x1b209803c81a80ae019,41,0xe8208dc620c02b96c3002e089878a840b0e6054309f393e9241a4fd43f087dd051e0afcc37011417ca61a8c3200f704c6267c07c85831a4a3470c30832630d861bc6960d4d1a502cb8297004c⟩,
⟨76,0xd904c01e40d4057,37,0xe5b01a061c8741171231065ba0b75040b02be61b890c148a0fc204505f2986a1654619000b985d0a9815042a7055001ee24d80260b2e0a5c6178c30986c30de34b06a68d28⟩,
⟨247,0x33a024b07903c41c20b0054829810e010,8,0x1f66102c207985b30ba4bc0b1c950d⟩,
⟨249,0x4cc24b03d0144092011,4,0x194a30fc236046b⟩,
⟨611,0x67404cc24b0ae02600f807a03001600ae0490228104022005,24,0xc1419181d58054194a30e461f822e033c022c67e82bf0aa00c98c36186f1a5804fc3848d1c30ba349423f80f9⟩,
⟨1326,0x1ba9ce809984960f207883a01c20b805802a413008a04381f00f405802b8124082011,31,0x41143af913c01303b4c61f8ca517660ab413196511dd4349468e0017057e1540c2e832630d861bc6960ded2a1a5b0cb9a96be2e225b0059980f9⟩,
⟨1418,0x1baadbd85f01e407d03d01e40d8041,3,0x2db45bb0ecc⟩,
⟨1326,0x4960f107403841600a904c01f00d605802b8124082036,18,0x7b852e209c4fec4b2899f1cc039b47320e6f1cc461b0c378d2c30fa38147130e11⟩,
⟨1673,0x33a024b07e83c81e20e105802a410e010,9,0xf1f1f423de807b840b081e616cc2e950d⟩,
⟨611,0x67404cc24b10484d813007c03d01d80c005802b812408203801b8098022005,17,0x60a007019c03ab84da09aa098c51402bf064c61b0c378d2c2e6a13c82a8185d⟩,
⟨2494,0x1b7cd64092c1fa0f407883a01c20dc06202dc1600a90358144092037,35,0x46dc51398321ef039a09e3947e21944f0483c95e12ba844f0b300ca218bc51d0236046b19bc3990c38986e30d439c4a8696510d1239bc73693fb209c3988c36186f⟩,
⟨2605,0x33a024b10c057029009803e01d80c005802b81400920460208058022005,24,0xc8c182802a03b6187208b80cf008b09d60ab467e82bf0aa00c98c36186f1a58171409f87091a386174692847f⟩,
⟨611,0x4960f407083701880b004c01e40d606902c015c092041,78,0x8d90e681ef0289c9e08f1e27925f20c17182d30645208af0966028e857686510bb3178e28b44df104e27f652c4131868909e427c429716511d04074c3dd8c1d103a390c450801b002e3988c3885830aa061746f6950d2d845b78b7896bd2e6a5c44b60187230dc61a87388eea0b145dc4b5f188330fc39c87368e601cba61f47028e261c225b0c5998e641cde61b0c378d2c⟩,
⟨2494,0xd4d88602a014807e83c41c20dc06d03401880a003b01a00c005802b814409204600b0040010005,14,0x62c9817195057506df040118bc36000cf04eb055e34b07481651⟩,
⟨2494,0xd4de740496218104854029011e08703f41e20e106e034018807603401600ae051024810406e02e0120064020005,22,0x3050088071e00800e3040117262ecc5e089be0036038015f832630d861bc6960ded2c723a4020784f2⟩,
⟨2494,0x375424b10c08242f01500a404a024c11e08703f41e20e106e03100f206b03401600ae04902080a4040019,51,0x18281c78338038c30e45d98bc1033c069c159008c137c23f04e509f1245c07603fa044504fa057c0a28d1c19fa3b3054908a11cde61b8c350e710036038000b8e620b060afc193186c30de34b06f697352d961628bb8987e1ce439b47300e5d⟩,
⟨84,0x4960f107083701880b004c01e40d606802c015c092041,70,0x30506700c8c134c02a095118722940067847f09e427c4344852e2850074c3dd89be1a3833f4450801b002e3988c388583057e1540c2e83261bda1c24b6116de2de25b44b5516bd2e6a5b9cb88972c2d805d9cb60987230dc61a87388eea0b145dc4b5f188330fc39c87368e601cba61f47028e261c225b0c5998e641cde61b0c378d2c⟩,
⟨84,0x1b20c005802600f2057,56,0x310c3bbc4cf8cc31a3027b47410b7c00a8098c775058a2ad65820afd931230f85d9cbac977131065b04b6016be2d862cccb1c92f0165654ec6958d4d1d9834a47380e5d1cbc39807368e641cde61b05f28d2830de34b0c3f0e7230fa38147130e1130dc61a8738804c⟩,
⟨611,0x92c2000f106082c014007903581a40ae049,37,0x14ae28d2518c8d88f851ef051b8bee90ca1cd02c4c82793ac276c596c822905f2f8a60e0588911e280a1eec40e8e431a563b307368e641cc42e38b1c950d1cde61b0c378d2c⟩,
⟨1326,0x6f5f3a024b04c01e40e006b034016009204001b00a4010005,16,0x2dc05bb40ec03f404fa057c06496ea2d8621e4450801b0b061540c2e8145⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1673,0x1a6e12583f41e80f107083701aa0c105b82c012206b,32,0x1faa4148b248ed1227c39a0bed97da2cb65454a291372163254807300e6d1cc83988a8694b3308861286df122e1bda606c5a49639171c4e147379547⟩,
⟨2494,0x2f206803300e006c02e0148090010006,6,0x13e81d62dce5b78bb31763⟩,
⟨1673,0x37ac24b0bc03d01e20e106e03541820b004881e40d606802c015c070036,31,0x3cb04b70b1729803ad07778a501a2e3ab87750689245c3988c3e8e051c4c384497817d1162252cc4b295472a1a58e45c713851cde61b0c378d2c⟩,
⟨1326,0x92c1e80f107083701900c105802600f206b02c015c06c029,41,0x17112d800350179040b0e641a244df052e028a22847130e6030b6006c00b8e620b060afc2a8185d064c3a405c715fb30f82d1813193852a8e2f9469596391cde61b0c378d2c30dc61a8738899f⟩,
⟨247,0x4960f407883841b80c806082c013007903581600ae036,26,0xb8896c001a8032407b904e0f7614b84b2899f1cc039b400b8e620b061540c2e8263270a39bcc36154717ca39c4c378d2c⟩,
⟨1326,0xdbe6c844960fe07e83c41c20da06a83041740b0054828011407a,9,0xed12a2a6110586111e2850551c5c71520⟩,
⟨247,0x92c1e20d905802600f2057,74,0x58c153d29663178a5880cf01a80fd011387bb0a5c54807788eea15c03ab852817672ddc5c44b7396c22d825b00b61880b13e203dcb0415fb262461c8c3e0b4604c64e14a869639171c37b49780cfd1a56353443c88a11cc0399000b8e6230fa38147130e1130e261b8c350583057e1540c2e8e6f064c61b05f28e71009834a0c378d2c1d20551c02a0d29⟩,
⟨611,0x1bd612505f82f80f107403841b20b003c81ac0ae036,23,0x3bbca418d1f1bc65f747658dce12b6267c72f0eea0b14620c597187e1ce439b47300e5d30fa38147130e11⟩,
⟨1326,0x6f5b7539d009b03f41e40f107403841820b0054821c0ec04101b809802c010,11,0x13687e289ba245c3de8205840f30b66174aa39520⟩,
⟨1673,0x7e83c41d00e106a83341820b0,3,0x51c8ae41547⟩,
⟨2395,0x1ac8d4d853019806c0250124022005,5,0x35c08d602080cf0c5e⟩,
⟨1326,0x3c41b20b004c01e40d2057,62,0xc03982f2538520434495d42b90256c29704f213e2098c0e987bb103a390c6958ecc114230c8c35001b002e3988aa380541a525b78bbb96f12d7a5c70775058a2ee25af8c418b2e30fc39c87368e601cba61f47028e261c225b0c2c080f717ca39c469405830aa06174737804c30d861bc6960d4d⟩,
⟨611,0x1bd612505f82f812809303c41c20d905801e40d606802b80e006c008,19,0x1eeca14004b04c607584508e260036005c731186c30de34b0c389872310661b8c350e71⟩,
⟨247,0x1e20d905802600f2057,52,0x3a6134c0ab895115a8244852804f2139427c4131852e2ece5b9cbb896f12eee5b78c4196c12d805af8b5e96c30b022cb807b8d1c1a9a3b3069488a11c4c61b8c35001b002e39882c182bf0aa06174737832630d82f94738804c1a5061bc6960054⟩,
⟨611,0x12583c01c20c105802600f206b03481600ae049,33,0xf7a0816255440580c92f8a5b0c5888d243106501474107bb183a207472180171cc461b8c350e7130b6160c2a8185d171c58e4a8693851cde61b0c378d2c⟩,
⟨1326,0xdeb892c1b20b004c01e40ae036,61,0xf7a0a6457e87960c5e16922c5c0cf0ef626aa0abc6980cde0cbc1424286050f0816015401f80e501925da4b8a16c31a563b307300e6d30d4005c731185b0b060afc2a8185d064c4bc05c71639270a29f4a868e6f1524098c07b8be51ce234a06948d4d133e52cc4b2804c30d861bc6960054⟩,
⟨1330,0x33a026608c04001e00e106e03041600a904c01e40d005802b8124080005,6,0x2860e3301ca160c2a8185d⟩,
⟨274,0x125836416009803c815c06c028,52,0x11d0059851f83e600aa0350bb396ee2e225d64b6096c00a6404483dd8d2510f2228472e8e5e1cc0005c7310583057e1540c2e8e6f064c61b05c7026300a82f94694186f1a5834a46a6899f1d0403dc989187c310614b8978186e30d439c40260d2b⟩,
⟨274,0x92c1b20b004c01e40ae036,61,0x27d03ac5ba4b6f17132e1c0154c430ed12a2a6128c220b492a4055247750a3f137c051408915fb1d0461f0c41852e12ca267c69588a11cc061f47028e261c2261b8c35001b002e39882c182bf0aa061741930b8e2c7254349c28e6f30d8098c07b805417ca39c4694186f1a5801306948d4d⟩,
⟨1326,0x12588142000ff07e83d01e00e106e03541820b004a01f80ec06b02c015c09203801b80c8050016,56,0x2bc036f865111a128742ecc8b613282ccc139c97890570bc21a18c0d18232f585f14bd2864b2a8a5f78bed97dc2fb41d8c26a84d3161a50143db81d30f762a484508e2630d439c400d80171cc417149780ded171c58e4a8693851cde61b0c378d2c2dbc5bc4b7c1520⟩,
⟨84,0x4960d905802600f2057,78,0x6df15e0303630e06510b49033c2ecca5882b2060e015448e0227108a14b877792611d6425447448eea2bf64c4852809ed147e3a08c3e17672e225b9cc4196c12d805af4b6187da101613c84f8811204c64e14b1c8b8e1bda4bc06958d4d1a522a4843c88a11cc0005c731187d1c0a3898708986e30d4160c15f855030ba39bc193186c17ca39c40260d2830de34b002a00f7⟩,
⟨84,0xd905802600f2057,29,0x99f1b9c27006078e822ece5d64c4196c12d805b0c2c08b2e00a803dc6a68be51a5061b8c350e710b061540c2e8e6f009861b0c378d2c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨247,0x4960f106c82600f2057,84,0x44e20743dd93f3133e611461f9519194a5750b2893320152582077506210c1457ec066058a008461f062f17012dce5dc4b6596aa31061ab4b6096c02d7c5af4b61813f08162d603990b2b10a639a86928d1c1a5635346948e7010f2228472e8e601cda3990c3f0e72002e3988c3e8e051c4c3844c37186a30b6160c15f855030ba0c985f28e711a5024d802a163914fa54347378a92009861b0c378d2c⟩,
⟨274,0x34dda4007802c413007903581a40b0049,19,0x5b0c5ac18831656214874107950f76307440e8e7010f22284732185d1cde61b8c350e71⟩,
⟨611,0x67404960f004c02280f206b02c0124082030,10,0x4600e822eb2620cb6016c3166661b8c350e71⟩,
⟨1326,0x6f5b58e24b0a403c010207a03c81a00cc05802b812407003601700a4010005,10,0xb30a3f00aa26f84cf8d25003605147411883⟩,
⟨247,0x24b06c82600f2057,48,0x311414b84740e822eb05c48b6098832dcc5ba00c2015f108a1ef05958263022403dc53e950d1a9a2a4873808a11c4c397472f0e601cc8005c731186e30d4160c15f855030ba39bc193186c17ca39c40260d2830de34b049b0054⟩,
⟨84,0x6c82600f2057,35,0x55c40e87931d042300bac96e731065b00b6185812a762cb807b893600a8160c2a8186e002e61745f2986a1cc439bc73888a110f20130694186930d861bc6960d4d⟩,
⟨247,0x41207c03c01d40d2054,2,0x67a8e0e⟩,
⟨274,0x4600b0057020807c032005,3,0x3d02af0582⟩,
⟨611,0x6b1c4960f80700364130057,3,0x362c6908054⟩,
⟨1326,0x6b1c4960e106d0364192078,4,0x1d8a3708ad00ded⟩,
⟨1330,0x358e24b08c036419209802b8104052019,16,0x2b44353c762852e1b841c202ba82f21a386184193186c30de34b06a68054⟩,
⟨2010,0xd63892c1b20c904c015c082021,14,0xad10d4f1d8a14b86e107080e4e3470c30986c30de34b002a0b8e⟩,
⟨2389,0xdeb892c0b005702080dc040019,28,0x1a3c134c1c786700b9661680fc81f20030000025c84c40200120411304f230c20c98c36186f1a5817148a812f02d865b5cb7b89a8⟩,
⟨2490,0x1bab0a004041f20f1060010406e020,7,0x1acc5588ef01dd65a2cb450ef6⟩,
⟨2605,0x11884001f20f106002dc15208a,2,0x7809066⟩,
⟨2611,0x69b049611903e01c00d404101b80a403200a,21,0x60a0ce0010434d831006121fd408702be0b0400682b88b8e153e6190b5e96be2dce5b00b8096c1⟩,
⟨2886,0x19d012588901e20e106082e0160040,5,0xb112a8e4e14b1c950d⟩,
⟨2887,0x11284001f20da06b03501920b8,5,0x14de2d1e5a38afb983b⟩,
⟨2888,0x16007001fc0fa06102f016004001d,3,0x1b4c6ee8643⟩,
⟨3092,0x1b4ed9083e41e20e9,3,0x597cb381667⟩,
⟨3635,0xd3606a01d00ba05c02c0152091,3,0x3d547bd0f1c⟩,
⟨3871,0x375610107d83c41c207b,5,0xed71de03bacb291651⟩,
⟨4019,0x69bb3a212807c03001500980248104030005,4,0x2ae14b061307dd⟩,
⟨4033,0x4600b005702480dc032005,2,0x405857d⟩,
⟨4037,0x1a6c08c81c80d404902080e8052008,8,0x102e0a2c0ab81450fea0068b7396c0⟩,
⟨6280,0xd3607002000c105b82c0140040,5,0x146328b62c5c58994b3⟩,
⟨6283,0x37adba9133092c2c010107c83c41c006102c015c092020,8,0xd9e2fc868e8eef1dd45a2cb450ef6⟩,
⟨6284,0x37adba90a004041f20f1060010406e020,7,0x1acc5588eef1dd45a2cb450ef6⟩,
⟨6285,0x4600b00570248104040019,7,0x8982c102bf064c61b0c378d2c⟩,
⟨6286,0x1b607b02dc14c0a104f826c10e036,3,0x263497f8ffc⟩,
⟨6287,0x6c8f3a20c005402600d40570248104030005,17,0xdf7102e0a1c0ab81450582203429607dd1a4a0c98c36186f1a585ba8c41987c⟩,
⟨6288,0x37afa6ece8e5d812005002080e806e0300148080010005,8,0x109c020413f023a2dd45ad80a2840b⟩,
⟨6289,0x50018007f03e810406e020,3,0x1acc5bc8ab1⟩,
⟨6290,0xd37674449611004c01840920300100060022005,13,0xaa0a2221380400081046811b428a12f00b8a618415e8326⟩,
⟨6291,0x33a224b08c838015007803501600ae0490208080032005,46,0xd0002219ea2d981b604970bca175c4a70beb06201f9447a80d100ae01b4037081b028a1f746928d1c19fa17149780b8e2d4c5af8b7396c02e025b046e4987c31065b0cc37186a30c80afc193186c30de34b02c100e0⟩,
⟨6292,0xa003000fe06102080f006e020,2,0x3598b67⟩,
⟨6293,0x1b7cda76c874dd9d112584a01500860248104070008,7,0x380c3a9829c0510244c61287dd⟩,
⟨6294,0x6eab4dd9d109403001500980350124082018,9,0x157103614b03ee986e30d4619000b8541⟩,
⟨6295,0x11804001f20e807083681ac0b8,5,0x14f12d1e5a38a70183e⟩,
⟨6296,0x3755a6ece884a015006a0248104074005,7,0x55c40d88f50fba61b8c351864⟩,
⟨6297,0x1b4ed4de5d82900f107083440b00570248104032005,12,0x130317820581492b9048b866f0d251a3834b0c38986e⟩,
⟨6298,0xd6383a41c007803901c00d4060,3,0x39106e30dc9⟩,
⟨6299,0x4001f20f607a03c81dc0e807203181700a6,3,0x60e49e414f1⟩,
⟨6300,0x7c02000f107703a019a0b0,3,0x5724a439482⟩,
⟨6301,0x1ac8d4d87381dc0de068031811c04e,2,0x64e8ca2⟩,
⟨6302,0x3d80ed07203301820bd,3,0x50eca259520⟩,
⟨6303,0x49623108003681820ba05c02c0140040,11,0x4d4889b12f128964cc49b78b172fbe5ea88a812f0⟩,
⟨6304,0x94019c09203801b80a4010005,4,0x4fa20603ba0145⟩,
⟨6303,0x19d012588c42000c105c02c0122040,6,0xc4f92052c722c28bef92f0⟩,
⟨6305,0xdd56b1c1cc0e4,3,0x5980c391871⟩,
⟨6306,0x674049611907001f40c205802b8140040011,14,0x33f060a0d9c029cb6596be2e805afc00c185a30b661748a812f0⟩,
⟨6284,0xdeb6ea44961600a004041f20f107003000c205802b8124082020,3,0x267cc46188b⟩,
⟨6307,0x6eab58e0e106d03641ac078,5,0x16072bf63b10c3e1871⟩,
⟨6308,0x1bd7ce803801800a803881840b00570140080032005,9,0xfc16c82cacc3287de125a61b0c378d2c⟩,
⟨6309,0x34d820d06002e813005802b80e8032005,5,0x6580224062cb5f8b26⟩,
⟨6310,0xdd5899849610107c838018207103081600ae020,8,0x1dae334c6680eeb1de01b24aa7154f⟩,
⟨6311,0x1b23d36092c2500a8038815c032005,11,0x1bc3ef092e1a4a0c98c36186f1a5839c4c329856⟩,
⟨6312,0x375610107d83e418207b,5,0xed71dd63bc0aa7154f⟩,
⟨6313,0xda76b1f4d824b070036815007102b8080032005,17,0x28804a820fc0a282be0ae81f784970d1c064c61b0c378d2c30e20380c329856⟩,
⟨6314,0x37579d1125838018009803881840bc05802b808003c019,25,0x17392d92185c2e38eee0ab21a8c47906c70da617985b20d1c19fa61842e292f00b042ca8c36186f1a585c0cba21883⟩,
⟨6315,0xdd584041f20c103d01d80bc03e,6,0x7780acc2a9e3bd8bbe9883⟩,
⟨6316,0xd91e7440e205701d00a4032005,11,0x1fe00378d25064c39bcc36186f1a585ba8c41987c⟩,
⟨6317,0x6d3b6439d103881600ae03a0148080032005,13,0x16e705105b003fc083f05e4051415f0574064c61b0c378d2c⟩,
⟨6318,0x5f010007d038818409a039,5,0xaa818f431cc52f8a6a⟩,
⟨6319,0x1baad9083c00e006a,4,0x2d3039487279882⟩,
⟨6320,0x1a6c12584a01500710248064014005,4,0xdc20703ef892e⟩,
⟨6321,0x6eab58e11907801a80b00570280124010005,4,0xae30706928d1c⟩,
⟨6322,0xdeb6ea42c010107c838018206102c015c0a0020,5,0xd1d1dde1b3caa78ef6⟩,
⟨6323,0x19a2125858022010e07002400e206903081600ae049017008003a008,17,0xcac0d9e0720490822e02f40200317064600360060c2d115025e02fc4205985b⟩,
⟨6323,0x33a024b0b0057022010e07002400f807103481840b005702480b8040008,15,0x1ab430b89210d98182c33f060a3166347067e915025e0616cc2e8bf1⟩,
⟨6324,0x41207203501a4092029,3,0x37c840b8818⟩,
⟨6309,0x1a6cce8092c18009803881840b0057,17,0x6a52dfe2d902c10930314a2c9854f950d0aa00060c2d185b30ba4540978072a⟩,
⟨6325,0x19d108c030013006102c015c092019,6,0xc468727165461b0c378d2c⟩,
⟨6326,0x29011803881600ae05002480a4032005,9,0x509034e01b040e0574064c61b0c378d2c⟩,
⟨6327,0x24b08c02600c205802b8064010004,15,0x12ec12302260e526168105801800006184193186c30de34b08a812f0⟩,
⟨6328,0x1b80d006683041600a004e8250122087,6,0xbcb97ae1f2645b08c39331⟩,
⟨6329,0x1bd7da767fb3a20fd076833409202400a0044010005,11,0x9404081a010c83820a2815d330e261b8c351864⟩,
⟨6330,0xdeb813409202400a0044010005,3,0x94041019e⟩,
⟨6329,0x1bd7da767fb3a21fc08003f41e80dc066830409202400a0044010005,2,0xc5c9545⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6331,0x1babce8892c1c00c004c02000c205802b8140060018,26,0x6200643025a32942888cac1a3a19f84cf86ca0d9e1a54ba217032da0620cc3085c525e0005c2a08b2a0e4e61b0c378d2c⟩,
⟨2237,0x2c20c003881a80d006102c015c09204101d00c0040005,24,0x110822641890bb3176e1aa846e88bd034e5c08bac97102ea25d0cba097402e7c3494193186c30de34b05f88b64⟩,
⟨318,0xce8892c1e00e006002600e206102c015c092018,45,0x99f187e1a5453b8643025a5c08b65976a194a1444b89970f2e1c32b068e867e027c1b2836788bd1cb63070c3918bb16c823c83938b2a1a3839bcc38986e30d4619028a12f00b8a618400b854130d861bc6960bf1⟩,
⟨2237,0xfd074039419a0c405c02c015208a,2,0x9d7111f⟩,
⟨4383,0x1bd7d37674444221d0fc03f41f20f4074039c18c0ba054829812e09403881a00ca05002080e804800c,18,0x46e8e7f1dec4f24a691291293c48e0a2693ac10c80d40479175c30cc29f470c9406⟩,
⟨6332,0x358e0f007303900e4070,10,0x6ff8e261c223a1c7270e972cbe5a48c388e84⟩,
⟨6333,0x1bd703401600ae0500248080032005,11,0x14240d382462e285b0c15f832630d861bc69600e0⟩,
⟨6334,0x1b2303501a00b00570280124010005,9,0xdf703402edc15901a71a4a5c50c41987c⟩,
⟨6335,0x37540e907002a40f0060,4,0x1b8e3ae8c3e0dcd⟩,
⟨6336,0x11283981c80e006c8358190098,4,0x2c1a4a6cb2c1807⟩,
⟨6337,0x358e0f807801e00e4070,3,0x3a0c74a1871⟩,
⟨6338,0xf807803841b40d903c01c00ae048,10,0xafe8e482b2e39c45f3986a30dc63046928d2b⟩,
⟨6338,0x7803841b40d903c01c00ae048,10,0xc370cfa17ce581cad018c21aac3a1068e0cfd⟩,
⟨6339,0xd63e7404960f807803841b20a803c015c090019,24,0x106801b83ef892e1ce25ba85f298830a5c628c6928d2b064c61b0c378d2c00306168c2d985d22a04bc0c611639⟩,
⟨6339,0x67404960f807803841b20a803c015c090019,28,0x2dd401b8c41882e1d8857f4acb87df125c39c45f3986a30dc630c6928d2b064c61b0c378d2c00306168c2d985d22a04bc0c611639⟩,
⟨6339,0x33a024b07803841b20a803c015c090019,20,0x2dd4629cc4195fb314661b85f3960717d25680c618d2b00306168c2d985d22a04bc0c611639⟩,
⟨6340,0xd6383c01c20da06c81e00e0057,6,0xb0398c12bf634946958e84⟩,
⟨6341,0x99849607f03e81c40a2049,6,0x61f8ed7194a2fd45f60bee⟩,
⟨6342,0x1bab133092c2020e106081c40a2049,5,0x18c51de03bacaa51549⟩,
⟨6343,0x1b7cd63e9b42900f803881a80b40580280124010005,3,0x16472d8c18⟩,
⟨6344,0xce8892c1b60b105481e40e206802c015c092005,18,0x4ad0b70137e2ca820593f2241c58dca8518611cde61b0c378d2c30dc61a8c320e90⟩,
⟨6345,0x6c8c1e007903501600ae041,2,0x5178a61⟩,
⟨6344,0xce8892c1c20d905882a4132079038815c092005,25,0x18be08dc0af4205950c241a1f8459518c925ac6320c3083261a9a61b8c350e9018304b74c320e6f30d861bc6960845⟩,
⟨6344,0x67444960e106c82c415209903c81c40ae049,22,0x59513f23192543096b185a1e34006000b98c830c245409780d4d1cde61b0c378d2c30dc61a8c320e90⟩,
⟨6344,0x33a224b07083641620a904c81c40ae049,28,0x1a0102c00b9714241c58dc78d18831cb64b5874a8e941d8a632069298611a9a3964c38986e30d4306096e98641cde61b0c378d2c⟩,
⟨6346,0x67444960e106c82c4132079038815c092005,36,0x23ea2ca82058b412c6e11b8b4912d6318e61c8c3e17662e24620cb7396e82dd4057c49b0d1c30c23534c37186a1d20306096e98641cde0b043ee98c8064c61b0c378d2c⟩,
⟨6346,0x33a224b070836416209903c81c40ae049,33,0x16ea03e2620cb3a166b30f857e896b0f011e34000000b98ca101c24d8695986122a04bc0c37186a25a0306096e98641cde0b043ee98c8064c61b0c378d2c⟩,
⟨6344,0x19d112583841b20b104c81c40ae049,36,0x17ea267cc6382fe002e5c50b7513191e34620c96b0e951d283b14c6502c10fba632096e89361a4a3470c30832625e0353472c987130dc61a8c320e6f30d861bc6960e90⟩,
⟨6346,0x6c8f3a224b05882400f207102c015c092005,22,0xc5f046e057a102ca8607e102be24d8c308326182e3494b75188330f82ca8c648e901cde61b0c378d2c⟩,
⟨6347,0x36479d112582c413207903881600ae049,27,0xadc23702bd0814087800c0000319447d459518c9064c6170c2f186122a04bc07480c171cde61b0c378d2c1a4a5c50c41987c⟩,
⟨6348,0xd9181c40d405802b8124022005,9,0x18be08dc0af4193186c30de34b060b8d25⟩,
⟨6344,0xce8892c1b20b104c81c40ae049,32,0x2ae1f74595120e23ea102cc6600172c6e3c6896c8ec531965ba8c418c1730f83724c6409361a4a61846a68e6f30d861bc696186e30d461907480dd8⟩,
⟨6344,0x67444960d905882640e2057,34,0x5e840b002e1f848fa96372a143c685950d4f319233e86c58dc9258c4b389668be53190376074809361a4a347067e98611a9a39bcc36186f1a5861b8c351864⟩,
⟨6349,0x69bb3a3976070036c1740b105482781380700248104074005,15,0x5ad805a18831b921bf42058e821d0848389fa093630c261b8c351864⟩,
⟨6350,0x1b2303901a809204101800a4010005,9,0xdf7102e0a1c0ab96ea310661f00a2880d⟩,
⟨6351,0x6f5f4dd9d1cbb02e816209e04e018409204101d00a4040005,12,0x168102c90d081902ae5ba8b5b09361cde61b8c351864⟩,
⟨6349,0x33a224b070036c16207002b8124082005,33,0xb42d68102cb74121a31303a08c4198cf0bd23724c6702c10fba633449b0d25064c17149780e6f30dc61a8c3213652a144d00b1b8a9d30c261b0c378d2c⟩,
⟨6349,0x33a224b070036c162099038015c092005,25,0x16b6016810e8c418dc91d043a10205948a23ea2ca8c668a9d2c6e4d00a851365126c6184c36186f1a5861b8c351864⟩,
⟨6351,0x1b23d3767444960da06c82c415209903c01c0092005,22,0x5a07230c024cc0a860a9c2d6c3690907841027e8620c7628e8430f824d8c3085c525e061b8c351864⟩,
⟨6351,0xce8892c1b40d905882a413207802b8124082005,31,0x5ad805a06012660543054e1883241e10409fa06f21d2a63046d292db319e24d869298610b8a4bc072c987130dc61a8c320e6f30d861bc69618c8⟩,
⟨6351,0x67444960da06c82c413207802b8124082005,23,0x5ba80ab98831c843a5496d98ce05821f74c6789361a4a0c9872c987130dc61a8c320e6f30d861bc6960c27⟩,
⟨6352,0xd6383c01b40d904c81e00e4070,2,0x96c98c1⟩,
⟨6353,0x1b23d3767444960da06c82ec13209003c0124060005,18,0x5a07232d6c3690c418ec530f861b8c35186415384cc030092f00b8a102ca861861⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6351,0x33a224b06d036416209903c015c092005,33,0x16b6310602d03918e951b4a4b6cc68840b0c024cc0a860a9c291463408fa8b2a319e24d869298610b8a4bc072c987130dc61a8c320e6f30d861bc69618c8⟩,
⟨5395,0xd91e7444960e006c83001620a904c815c092005,50,0x8ee110f2f78612892b94b12a2657f861d95d41a9e329462f00b4016a1ab437e93090c024cc0a8613061538483c20813f4126c347069598610b8a4540978186e30d461907420b32319e6334c640b2a30d861bc6960d4d1a4a5ad8c41987c⟩,
⟨5395,0x6c8f3a224b07003641800b104c815c092005,16,0x2be39083ee95132dd4620cc3e093630d861bc6960c271d98633cc6698c8⟩,
⟨6353,0x6f5f4dd9d112583001620a903c81840b0049,16,0x27e830883048a510c6c2ad832f869c0de424d8c308a6116ca2ca8b819769⟩,
⟨6353,0x6f5f4dd9d112583001620790308160092005,8,0x2be39083ee98d12dd424d86138ecc⟩,
⟨5395,0x33a224b07003641800b104c815c092005,44,0x1681804998150c0bc8483c20813f40de41f740af97022d665b9cbb417661668308c72d98721d04620cc688da52a26298459509361a3861842e292f01a9a39bcc36186f1a5861c4c37186a30c8633cc6698c8⟩,
⟨6354,0x3647a6e125830416207903801a0092005,9,0x15f0fb25ba858e98831d0861f049b0b8e⟩,
⟨6355,0xdebe9bb3a224b06082c41200790340184092005,15,0x2d020587230c024cc0a860a9c0fc2057cb7516b6126c61842e292f0⟩,
⟨5395,0x19d112583801b20b104c815c092005,37,0x16b42dd002d00af840b0fb21c8c30093302a182a7058e948a1d04620cc698da531a404508fa8b8e2a26633cc66893630c217149780e6f30d861bc696186e30d46190c640c27⟩,
⟨6351,0x69bb3a397712584401200610248104060011,9,0x23e08da1bb42e292f0153c618415e8326⟩,
⟨6355,0x36479d112583801b20b104c815c092041,43,0x37dc10e02a11c84362c6d218cf057a1f7420516ea2d6c44b888698831d0861f049b0d2530b86178737986e30d46190c640c2700000c9878d0efe1e00005ca86185a0030544c8a812f030c261b0c378d2c⟩,
⟨6356,0x34dd9d1ca4892c2200900308124082030,6,0xc67840a30b86178c30985a⟩,
⟨6357,0xdebec8b3a394912583e0162070030815c092041,21,0xe4e166a630490d18d42ed25ad849b0d251a3839bca86185a30c261b0c378d2c2d2461b8c351864⟩,
⟨6355,0x19d112583801b20b104c815c092041,38,0xbb296b2166863506128e5b225c443476218721d04620cc6a8da525b6634c49b0d1c1cde61c4c37186a30c8632078d0efe1e00005ca86185a0030544c8a812f030c261b0c378d2c⟩,
⟨5395,0xce8892c1c00d905882640ae049,38,0x180046d101c620c6d298d010323a08742040a29141f848fa8b2a31a65430c2d0f1a0030005ca8989361a4a0c98c2e185e30c245409780d4d1cde61b0c378d2c30dc61a8c3218c8⟩,
⟨6355,0xd91e7444960f106d035016207902b8124070004,29,0x1f105821f748970e412ce859aca8615fa30b43c0078080180000005c49b0d2b30c20c98c36186f1a5845409781864184e5ba8c41987c⟩,
⟨6357,0x1b23d3767444960f80540124060005,8,0x2be39083ee8c271d8a5ba8c41987c⟩,
⟨6355,0x6c8f3a224b07c03c41c20da06a02c414009902c015c092041,43,0x611c80b15cf2962574061d8c5e194a1ab405a86fd1e2a4c2430093302a184fa09f5120f08204fd89fa18d531a659445990a61126c3494c30986c30de34b02e2915025e061a8c320ded1d8a5ad8c41987c⟩,
⟨6355,0xce8892c1b40d905882640ae049,24,0x2e3c54c6a944528c22c7459518d31d084b5849b186130d861bc6960d4d30dc61a8c3218c825a04b749579513⟩,
⟨6358,0x3647a6ece8892c1f00ba05881c0092005,4,0x27e863547420936⟩,
⟨6359,0x19d1cbb03e81f00f107083781b80ba05882800c005802b8124082005,34,0xc0d18491b7c573c0d4965118bc396c5a900cf1d8861c8bb3171231065b9cb7416ea02ae102c72107dd24344fd049b0e6f30d861bc696187130dc61a8c320c27⟩,
⟨6358,0x19d112583e01c20db058828013207002c015c092041,68,0x18b055b8b3317f6202e3820c0b981b146852c46df005c18c430e065282bd0d5a02d420586fd241c3bc077b0eeb0fba2d405220a3002b45da4b8a16b618442984c418e4e31823a08c6b89361a4a347019311501cde61c4c37186a30c8309c6f6963526ca4d00b1b931126324c5498b12f031ac005c78d18612a1461b0c378d2c⟩,
⟨5395,0x67444960d905882640ae049,34,0xb75188301722038c608e821c84102c3f0948a27e447d459518d6002e58dca850f1a31a64abc96e9513184e24d8692986130d861bc6960d4d30dc61a8c3218c8⟩,
⟨6355,0x1b23ce883c41740b103c81840b0057,10,0x40f8b650fba2ca89fa148a1cde61b0c378d2c⟩,
⟨6358,0x1a6ece8892c2800c005d81e40c2030,9,0x6090c6c197c34e06f314c22d945951861⟩,
⟨6355,0x67444960da06c82c4132057,38,0x5e87d908164fd48fa98d6002e3c54a86144a28d0634cb8198831d0861f06a78be117aa24d86928d1c30c23534737986c31904b3467d12c617ca544cc378d2c19fa61b8c351864⟩,
⟨6359,0xd9183e00e406a01800a4022005,2,0x5e8ec5⟩,
⟨6360,0x33a224b07d03e00f006102b81040740300148080022005,28,0x8f408f04cf83ba04fc213805b0dfe04f40a1cb7516b631063a546928e5930e261b8c3518641cde051440682bc064c61b0c378d2c⟩,
⟨6361,0x34dd9d112585001b60c004000e0060020,6,0x32e065f0d4861849b28b2a⟩,
⟨6360,0x33a224b07c03c41c00db06002c40e0057,37,0xba105a5b98c4196ff2e0663645b298d81b92635c40686fd08161f7490d13f4126c3494737986e30d461909b2950a268058dc54e931925e0005c78d1861165461b0c378d2c⟩,
⟨6360,0x19d112583e01c00db06002c40e0057,23,0x6364b8185e916ca2984c418dc931823a0874218d8165424d8692986130d861bc69605c525e061b8c351864⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5395,0x33a224b06c82c4132057,32,0x2dd402e4c41880e10686304741040b0fc252288fa98d8002e58dca850f1a31a64b389668be52a266320c37186a1cde619049b0d2530c261b0c378d2c⟩,
⟨6344,0x6c8f3a024b07883801a80c005402400c205802b8124082030,55,0x60c0af215f82bc657507368ef01dd663385b38ef60d9c1e4072180ac076c0ea404600812b883178305023c04743288c35064608da02d415e813902f41ab42058d251a560c98c36186f1a58171454f963900306168c2d985d22a04bc0b5b17142e88620cc3e06f5⟩,
⟨6355,0x1b23ce8092c1e20b1048815c092041,21,0xe68319c0b0490892140fa224d8692832614fa2a7ca86986c30de34b000c185a30b661748a812f0⟩,
⟨6344,0x1b23ce8092c1e20e006a030016206102c015c092041,33,0x30807520204734060a047808e89f413ea0c8c11b415e98c802f4102cc6986f5126c0c98c36186f1a582a7ca86801830b4616cc2e915025e05ad8c41987c⟩,
⟨6362,0xd91eb1c4960f107003641800b104c81e00ae049,23,0x11b4217040b0e4a487c58e8b2b31905ad86d212d131063b14c3e093630d861bc6960d4d2c72616cc2e9513⟩,
⟨6363,0xdd5e7404960f407883801b80c406002400c205802b8124082030,42,0xbfc18481898546499915d41dd63bd836700ac076c0e20ae20c5e0c1408f011d0ca230d4191823680b5057a04e40bd06ad08160c98c36186f1a58171400c185a30b661748a812f02d6c5d10c4186f5⟩,
⟨6363,0x1babdbe6c873a024b07a03c41c00dc062030016206102c015c092041,23,0x396c734081e02ae484490a07d131b624d853e8a9f2a1a61b0c378d2c00306168c2d985d22a04bc0b751883⟩,
⟨6362,0x6b1c4960f107003641800b104c81e00ae049,32,0x8da10b82058725243e2c7459598db2d6c620cab596081d883a5098915fb1b4a4b6cc6d1871126c3494695986c30de34b09780d4d2c72616cc2e9513⟩,
⟨6363,0x34d824b07883801b20b104c81e00ae049,42,0xab96ea103c620c72d8ec41d264b4467e0dc71a9c04e021b048005406338160840b0fbc487c9fc186514e4615873889361a4a347067e832630d861bc6960a9f2c720060c2d185b30ba544c8a812f0⟩,
⟨6364,0xd91eb1f34423011283681b20c105602a013209003c0124060005,15,0x48e49d3125529505a38b3581bb02f45ad896d0da431063b14c3e12bc⟩,
⟨6362,0x24b07883801b20b104c81e00ae049,43,0x164b8a081e3106396c2368ec41d28369496d98dc057a44d889987d608164fd4a22946123ea39a8c6d187130dc61a8c6d89361a4a3470193186c30de34b06a696392a1a0060c2d185b30ba544c8a812f0⟩,
⟨6363,0xdebe7404960e006002400f206102c015c092030,27,0x2cac5b288580d9e02a833f060a0102191811d00c608da1c9400c185a22a04bc0b5b1744057a102cc2d985d064c61b0c378d2c⟩,
⟨351,0x92c25007902480c0052005,2,0x40e815f⟩,
⟨2892,0x6c8f2ec24b06002400f207003501a00b00570248104060020,45,0x17552d5c22140e0876b011619c03c28894055e1a6c5db8ab61bee294051a09f12962267c6200b4c00365c0cb8a1769057a0c98c36186f1a5829847770b321a4a1ab4b5b0ca5016a102cc41987c003061688a812f0⟩,
⟨5973,0x6dfb647976125830012007903801a80b00570248104060020,5,0xe041822304c5a60e5c⟩,
⟨6364,0x34dc24b07882c40d6028,4,0x1cd04fa09f507bb⟩,
⟨5973,0x36fdb23ce8092c18009003c81c00d405802b8124082030,5,0x1755086c102cc2d985d⟩,
⟨6365,0x34dc0f106002c4080028,4,0xfbc619458e8b2b⟩,
⟨5973,0xd91eb1f3a024b07883801800b103c81600ae049,26,0x6e30e9731b65d543e898dd31b8057cb75188330f824d86928a7d153e5434c36186f1a580060c2d185b30ba45409780e90⟩,
⟨6366,0x67404960e006001e40c20580248104060011,15,0x5accb8000c60c68191830500ac16ca0060c2d185b30ba4540978046d⟩,
⟨6367,0xd3767404960f1070030016209003c81840b0049,16,0x2dcc04e00af8e7031ba2cacc6f0725081624d800c185a30b661748a812f0⟩,
⟨2541,0x358e24b07883801b20c005882640ae049,41,0x99413da5d9879c8b652dce5e84595881d02be484490a110d243e1f447bc91f331be495cafd8da52eaa24d86958d4d2c7229f454f950d30d861bc6960f0200306168c2d985d2a26454097818da⟩,
⟨312,0x19d0125883012006a0308124060005,2,0x3928138⟩,
⟨2541,0x1ac712583c41c00d905882640ae049,29,0x1381b4a5b98c6b815f0fac102c9fa944528c247d473509ed126c3494c36186f1a5858e4a86801830b4616cc2e951322a04bc076618da⟩,
⟨2541,0x12583c41c00d905882640ae049,49,0x69b156c00cc528060a0f540108bb317122d585ac8b7f96e72dd05b9021b02a0103a057c160840b0fbe29845c7121f27f029c8c2b0e7130d461b84f698da126c3494193186c30de34b02e28d4d153e0060c2d185b30ba544c8a812f0⟩,
⟨5973,0x12583c41b20b104c81e00ae049,40,0x1cb63a4c40f028302ae20340a282c10fbe4fe072e0a7230ac39c4c3516ea30dc620c96b0ec41d903b1449b0d25064c61b0c378d2c153e0060c2d185b30ba454097812dd25b027b4b1c9513⟩,
⟨6362,0x364607903901a80d2049,3,0x37dc6088c13⟩,
⟨6354,0x36479d012583c416209003c81600ae049,23,0x2d3021b18dd31a46368c6e015f2dd4620cc3e09361a4a61b0c378d2c003061688a812f01d20102cc2d985d⟩,
⟨5973,0x12583c41b20b104c82400ae049,51,0x1a6c55b003314a018283d500422ecc5c48b5616b22dfe5b9cb7416e4054020740af87df086c29845c713f814e46158738986a30dc4b58c6902bd081624d8692832630d861bc69605c51a9a2a7cb1c801830b4616cc2e951322a04bc04f69755⟩,
⟨2541,0x92c1e20d905882640ae049,15,0x4b58c3718d330d42cacc2b121f23ea5d544f6986c30de34b0b1c9513⟩,
⟨5973,0x36460f006d036413207802b8124022005,8,0x30d461b873892d931983b147420d4d⟩,
⟨6352,0x3645ac712583c01c00da06c82640f0072,3,0x3764c680dc9⟩,
⟨6355,0x6c874d824b078026412006102480c0040005,6,0xc4196b6315e04e46ec8e71⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6368,0xce8092c1e00e006c826412007802b8124082030,33,0x16b60484620c2370ec41c904b4467e0d4e31a610d868e0cfd09000af4193186c30de34b0738986a30dc6340baa840b00306168c2d985d22a04bc0b1c8d25⟩,
⟨6368,0xce8092c1e00e006c830013209003c015c092030,16,0x164c6380c35186e31a03494a86975508160060c2d185b30ba45409781639⟩,
⟨6368,0x67404960f006c830013209003c015c092030,30,0x121046e086c39205930e712d6c61a8c41986e1d884b5896e98e02a1a120015e832630d861bc696175508160060c2d185b30ba45409781639⟩,
⟨6355,0x1a6cce8092c1e00990480184092030,10,0xc698725003061688a812f00900102cc2d985d⟩,
⟨6369,0x24b070036416209904801e00ae049,45,0x562e28396c40e046e31063a4c7240ec425a233f06e38d4e31a61e8c738986a30dc63406928d1c19fa353454f950d09000af4193186c30de34b0baa840b00306168c2d985d22a04bc0b1c8b8e31c027b4a898936⟩,
⟨5973,0x125836416209904801e00ae049,47,0x3a4c7010e5b03402edc02b02b2034e20702370e5c1c901e8c738971430d4620cc370ec41d904b5896e98e1171c6380baa82bd0900102c49b0d25064c61b0c378d2c1a9a2a7cb1c950d00306168c2d985d2a26454097809ed⟩,
⟨6368,0x6c8c1e00da06c82e816209904881e0092005,12,0x2ce1f48593186a30dc5ba896c98831d8a3a10c3e11f5⟩,
⟨6352,0x1b22d63892c1e00da06c82640f0072,2,0xc6812d6⟩,
⟨6369,0xda704a01e00da06c835813204902080c0052005,5,0x12d102b057f440f0157⟩,
⟨6369,0xf006d036413207803801a80ae04902080c0052005,20,0x25a257f476318af31065ba8c708e521d2e0a0872a0d251a560b04193186c30de34b00a2880d⟩,
⟨6369,0x7803681b209903c01a80ae04902080c0052005,9,0xdcd25b03b10c4196ea02ce05a86ec18e1⟩,
⟨5973,0x92c1b20b104c81e00ae049,22,0x59318e10fa439c4c35186e31a063808fa9755126c3494b1c950d00306168c2d985d2a26454097809ed⟩,
⟨6368,0x1b2307801e40b00570248104060011,8,0x2eb823802371883145e3a10c3e0a61⟩,
⟨6369,0x6c8b58f9d012583641320790248104060011,6,0xc6f0dc925ac3534b1c8b8e⟩,
⟨6370,0xdbf69b04960f003c81c00d406002c015c0920410180080022005,45,0x17352d5630e40e000a8011600cc44a02af0d362edc4cf8ab61c0631005280a34194a2d4002e00cf1ddc02d4bb497142e065b40b5b0c230d58620c72918af1a3833f42e2801b09000af4193186c30de34b05c70a61⟩,
⟨6371,0x1a6cce8092c0f20710248104022008,7,0x5accb8002420d8611b85c70436⟩,
⟨6370,0xce8092c1e00d904c82400f206a02b8124082030,67,0x562cc0f10173030606c6df15e029623bc00660c4016ee3bd83ef8c6019bc4abc6520ca50d4a057c35682422ce859ac6a70eee016a5c0cb7516d02d6c3a5cc3a86ac31066388c578d251a3858e4781001830b445409780c271d9812005c70a61086c634cc71986a30dc6384c700d4d057a0c98c36186f1a58102cc2d985d⟩,
⟨6368,0x67404960f006c826412007902b8124082030,10,0x73898e230d461b8c7098e01a9a102cc2d985d⟩,
⟨6369,0x1b2307801e40b005702480c0022005,7,0x2380bae18cc08dc620c742187c⟩,
⟨6370,0xd63e7404960f006c8264120079035015c092030,28,0xb25c405fc8e4e08da04e06ec96911b924b5869282bd064c61b0c378d2c1aac6384205801830b4616cc2e915025e0353468e1639⟩,
⟨6370,0x125836416209904801a80ae049,35,0x2edc6f881a7034011b806698af2e24620cb7416e42dd420740af87a330d461b8c710d251a9a2a7ca86801830b4454097804800816616cc2e98e02eaa27b4a898936⟩,
⟨6368,0x92c1b20b104c82400ae049,37,0xe821bb2620c6e492d62dd461b80af986a0f2a2cac73888a110f239c0c7118e131c0102c49b0d4d2c7229f454f950d30d861bc696001830b4616cc2e951322a04bc04f69755⟩,
⟨6370,0x6b1c4960f006d0364132079035015c092041,15,0x5da459a18831c9c3a086ec8bf92d22372496b0d251aac63246a68d1c⟩,
⟨6370,0x1258364162099035015c092041,42,0x6e692d8315e2dc069807aa11ce5d98b8918832dfe5b9cb7416e42dd40a8040e815f05821f48c35186e31c424d8692832630d861bc6960d4d2c720060c2d185b30ba544c8a812f013da5d548fa98e0⟩,
⟨6370,0x92c1b20b104c815c092041,39,0x37606e492d602b40a2440e8145058261b83dd986a10a439cc73888a110f263885308936064c58e453e8a9f2a1a61b0c378d2c00306168c2d985d2a2645409780c2713da3b30baa98e0⟩,
⟨2541,0x4960d905882640ae049,37,0xdc925ac3760c3e18af310661c4b75186e02be61a873803ed164c2cac58018e223ea11fcc70175513da24d8b1c8a7d153e5434c36186f1a580060c2d185b30ba544c8a812f0⟩,
⟨5973,0x6c8f58f9d0125836415009903c01c80e004802080c0022008,38,0x13f099f109e310005b0ca516cc2d9c5e884740d4a0a1c05d042e01645c0cb7516b61b48620c762987c153e39c40a2801830b4616cc2e915025e020343ef186530ac2f54b1c8436⟩,
⟨5973,0x358f9d0125836415009903c01c80e004802080c0022008,41,0x27e133e213c62000b6194a2d985b38bd108e81a9414380ba016410b8b8196ea2d6c620c76212db1b924b58baa8a9f1ce2051400c185a30b661748a812f0101a1f78c32985617aa58e42400436⟩,
⟨5973,0x92c1e20d905882640f0057,57,0x27e133e213c62000b6194a2d985b38bd108e81a9414380ba016410b8b8196ea2d6c620c6d18ec41d8a4b385f3986e2eaa10d815e0480101a051420587de243e4fe0c328a7230ac39c45ea89361a4a0c98c36186f1a582a7cb1c801830b4616cc2e951322a04bc04f68e90⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6368,0x1babd63e7404960d906482640f206a02b8104060020,32,0x2e72182c18705e10cca21b830506aa0d3818d05b28d4f2bfc4b189668d1c1a560c98c36186f1a5817146a68a9f2c722984b81974431063bb83560b8e⟩,
⟨6368,0x6c8f58e24b0788364162099035015c082011,21,0x13f80fbe61585f298e0017a61f049b0d2530de34b000c185a30b661748a812f013da5d5421b1513⟩,
⟨6368,0x358e24b0788364162099035015c082011,27,0x2f041696e631061f7cb7f970327f0239cc2b0dc925ac2f84c7009362c720060c2d185b30ba544c8a812f013da3a40baa8b8e⟩,
⟨6368,0x24b0788364162099035015c082011,34,0x6f880bb05425b98b7f96fd11ce368c15e00bd0fbe4fe0c2b0be730d461b8c7009361a4a0c98c36186f1a5858e400c185a30b66174a89915025e027b4baa8b8e⟩,
⟨6368,0x12583c41b20b104c815c082011,48,0x8e832940560c62133e182869008a6016418d05b297032d6c353c5b598832bfc61f096312cd30dc2f845f2986a31b839c47300e5e31c010d85c709361a3834acc36186f1a583534b1c801830b4616cc2e951322a04bc04f69755⟩,
⟨6365,0x34dc24b07882c4080028,3,0x1f64c6e8b1d⟩,
⟨6368,0x92c1e20d905882640ae011,24,0x165639a873800bd31ba2f8453918e0126c3494c36186f1a582a7cb1c801830b4616cc2e951322a04bc04f69755⟩,
⟨4809,0x4960f106c82c4132057,35,0x37185b292c9259a61b840f8be117ca61a87340b2b30ac484490a110e243e1f448fa840b31c05d548a812f01a9a58e4c2d985d14fa2a7ca86951330d861bc69609ed⟩,
⟨5973,0x1f20f006d0364132048,4,0x30dc2f9c96c92ce⟩,
⟨6352,0x12583c01b40d904c81e00e4048,11,0x37647240da325982f9cc3718d01d8a39c45ea9755⟩,
⟨6368,0x69b41b40d904c81800ae048,11,0x57f86a792c6259a61b85f2986a1a3834acc378d2c⟩,
⟨6370,0x1b23d3665d81e00ba05882640f206a02c015c074005,8,0x81602f48fa87a3164c632449b0d25⟩,
⟨6370,0xd91e9b32ec0f005d02c413207902c015c074005,2,0x73898e2⟩,
⟨6370,0x1b23cbb03c01b40d905d02c413207902b8120074005,5,0x18e231c037607420d4d⟩,
⟨6371,0xd916c8758fa6cce8092c1e00d906002640f2030,10,0xc4197031c9e239c6ec96921b924b58b1c8e71⟩,
⟨6371,0x6c8b6439d012583c01b20c004c81e4090030,12,0x31065c0cc5788e71bb2368c5f3986e31c639c45f09639⟩,
⟨4812,0x1b2006d0364132048,4,0x17ce61b89661871⟩,
⟨6372,0xd916c8758e24b07c03c01b40d904c81c80d403801800a4048008,8,0x31065ba8c5782881bb220d06e492d6⟩,
⟨2541,0x24b06c82c4132057,46,0x74b88381c040a8405e00bb2dd4620cc578e531bb2368c5f3986e31c80af0407014508161f888fa98e3259839c45f098e231a05d5496489ed00306168c2d950d2c722a7cc2e9513126c3494193186c30de34b08a812f0⟩,
⟨4809,0x1a6e12584601e20b104c0160092004,16,0x4d844f4c2e950c30b661680fc0f000a820060000001730c20c988a812f0⟩,
⟨5395,0x34dd9d1cbb892c2300f105882600b0049,8,0x4d8522815f950c0a9c0c98c2f1861⟩,
⟨6370,0x36479d112583c41b20b1048015c092041,21,0x13f40fba064cc6709361a4a61849648e6f057a102ca8996c3310661f04f68d4d064c61b0c378d2c⟩,
⟨6370,0x1b23ce8892c1e20d905882400ae049,15,0x5bca4518dd16546388c3092c92d86620cc3e09ed1a9a61b0c378d2c⟩,
⟨6370,0xd91e7444960f106c82c40ae049,20,0x319c0b043ee8b2a241e486cc710e6f126c349419312c92d86620cc3e09ed1a9a61b0c378d2c⟩,
⟨6370,0x6c8c4960f106c82c40ae049,29,0xe68242248506fb8732102e0444179006e31ba1540599985d31c44b24b7516c3310661f049b0d25064c61b0c378d2c22a04bc06a689ed⟩,
⟨4809,0xce8892c1e20d9058815c092004,33,0x18d41a9c2ca8c51921a29145accc41950c2d805b0cc2d0f1a2592006000b89361a3834acc30986c30de34b08a812f01a9a01504f698e230e061b8c351864⟩,
⟨6371,0x67472ee24b07883681b20b102b8124082020,22,0xc51988331265b0c9fa15132a181538695985e30c2353402a09ed1cde61b0c378d2c30dc61a8c3212c9⟩,
⟨6372,0x6f5f6459d112583641aa0a804c015c0920410180080022005,16,0x1b92581cc490fb3311a5ba8b6196b630d861bc6960d4d30dc61a8c320b8e⟩,
⟨6372,0x36459d112583681b20a804c015c0920410180080022005,27,0x5ad0c4916e800e403440ab8d4e1036628cc4198e40fba349468e03261a9a0150737986c30de34b0c3815fb1a5661b8c351864⟩,
⟨6371,0x33a224b07883681b20b1048015c092041,34,0x6a700b431465accc4196c02d8618040c9933015384fd0c72040b31c624d868e0d2b0b8a4bc06a6805431c461c0c37186a30c84b2437d986130d861bc69609ed⟩,
⟨6371,0x19d112583c41b20b1048015c092041,20,0x31305b9cc4196c02d864fd0c468a9d2a141534c7186fb30c235344f68e6f30d861bc69612c9⟩,
⟨6371,0xce8892c1e20d905882400ae049,24,0x5105b9cc5a16c02d7c15d00b7854c028a0b04a4518dd1654638c49b0d2530c20c984f68e6f30d861bc69612c9⟩,
⟨4809,0x67444960f106c82c40ae049,26,0xc4198a32d86624cc46854c2a141c18595121a241e486cc7192c930dc61a873798641a566184c36186f1a58353402a09ed⟩,
⟨6371,0xdd56c8b58e0da06c83580f0060,2,0x6e498a3⟩,
⟨6372,0x24b0788364162090035015c092041,34,0x3ef93f81f8a6158c35186e31c604e049b0d251a560150c710a9f2c720afc2a8032630d861bc696001830b4616cc2e96bf31065b0c599915025e04b244f68d4d⟩,
⟨6372,0x12583c41b20b1048015c092041,58,0x36606170cfc11b45b318e331461a58c37099f30d430fc7388e6031c83294054860a00845d00b8097352d54620c35696bf2d825af8b5e96c30b0404fc59989361a4a347067e8d2b1a9a0150c711639057e1540193186c30de34b000c185a22a04bc039909ed0816616cc2e92c9⟩,
⟨6370,0x92c1e20d905882400ae049,35,0x638cc4181382d7e5b0cc370e6a05e461a857d98dd14e42c74c720732126c34ac193186c30de34b06a6805431c42a7cb1c855013da0060c2d185b30ba4b248a812f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4809,0x4960f106c82c40ae049,35,0x55cb7388172d8004cc38481641cd02cac2c287d12422485090f920f2436638800c185a14fa1540c2d950d153e617496489361a4a61b0c378d2c22a04bc06a689ed⟩,
⟨6370,0x67444960f106c82c40ae004,32,0x31065b0cc3e05321aac1f7459515a227e85228131950c0a5c616878d05410030005c68e186130d84540978005413da2f94964986f1a5861b8c351864⟩,
⟨6372,0x1b23ce8892c1e20d905882400ae041,68,0x308e2d1ca2914b426721dbc43200322d38317805b0bab1dd661980590bd116cc3bd853e840b1a9e0a1c28f05140a9c0a200a80136101a051403385320fba4fd00c997032dd45b0cb5b15982b445680c418ec530f824d86928d1c1a566178c3085c525e0353402a0e901cde61b0c7107da30dc61a85f29864259261bc69609ed⟩,
⟨6373,0xd916b1c4960da06c8324130057,6,0xad102631aac14b868e0054⟩,
⟨6372,0xce8892c1e20d905882400ae041,61,0x99f071e11e81b5867e1b9200802e515a0175602bc05d00421d880a2cb8096b32dce5aa8b689883028a5b04b6016be2d7a5b0c16507dd0136102c9fa058201c04c6454e96372a141534c7298e40fb424d869298610b8a4bc06a6805413da39bcc360be5259261bc696187130dc61a8c3218e2⟩,
⟨6370,0x67444960f106c82c4120057,21,0x188330f85b0cc72816f2a145228c6e8b2a31c86184c3609ed17ca4b24c378d2c30dc61a8c3218e2⟩,
⟨6370,0x33a224b0788364162057,23,0x620cb61987c0a6463942a6150a0fba2ca890d120f24366388c370be530d46190c30986c30de34b04f692c9⟩,
⟨6372,0x358f9d0125836413009002b812008201f,36,0x6d60e3403d0242023619f85f298e331ca34acc378d2c00a82a7cb1c873200be102c00c185a30b62e38b6896bd2d665b00c3e18832d862d608a812f01a9a13bc2a8185d⟩,
⟨6372,0x19d0125836413009002b8120082030,48,0x1a9c19f867e038e06d65660ad0003300f409085f3986a30dc6390277860a008461f0b8096b32d545b44c4186ba2d825b00b5e96c30b042d605c70d1c19fa17146a68054153e58e4399005f08160060c2d185b22a04bc02a8185d⟩,
⟨1722,0x4960f106c82c4120057,32,0x168e5660a7a11330d745114a30948f0ae82f9457d98dd14e42c74c720732126c34acc36186f1a584540978005425922a7cb1c950d0aa06174c7109ed⟩,
⟨1722,0x24b0788364162057,34,0xc3e18e5310661b8b618be530d40590c2b058516561f4490f920f24361ae800c185a14fa1540c2d950d2c722a7cc2e98e2259261b0c378d2c22a04bc06a689ed⟩,
⟨4809,0x67444960da06c82601200570248104060004,23,0x6350c71987c2d66620cb6016c316ac006000b8d2b30d861bc696115025e0353402a186e30d461905c70c27⟩,
⟨6356,0x6c8c1e009804801a80b00570248104040005,13,0x54e311a102cb6198cc31063a10c3e185e30c261b0c378d2c⟩,
⟨6370,0xdebe7444960f006d036413009002b8124082030,32,0x11808d82370c192c0e63106e49892057a102c2a7188d2e285b0cb5b032630bc0150afd98d425921becc308e6f30d861bc6960d4d1a5661b8c351864⟩,
⟨4809,0x67444960f006d036413009002b8124082030,26,0x15f98b100e404f85f898a331c63a08c4198e231a84b2469583261a9a0150737986e30d461905c706fb30c261b0c378d2c⟩,
⟨4809,0x33a224b078036413009002b8124082030,24,0x8dc62c474118832d86102cc4682bf002e58dc2a68f1a25920c986a68e6f30dc61a8c3206fb30c261b0c378d2c⟩,
⟨6327,0x125846013009003081600ae004,16,0x3e662dc20505410030000000b832630b86178c30986c30de34b08a812f0⟩,
⟨6331,0x37579d1125838018009804802000e206102c015c060018,9,0x476081662ec2a7185e30c261b0c378d2c⟩,
⟨6331,0xce8892c1b40d905882400ae041,37,0x7dd020e01bcc5d8193316e2d90b7516c31a9e620cad10e8430f8098cc72852e1a4a34701930d4d00a839bcc37186a171c1becc30986c17ca4b2435d09ed126c6190c378d2c⟩,
⟨4809,0x67444960d905882400ae041,36,0x1b922d90ad018d91d883a08c3e170131065b04b61809b0816160800b96370a9a3c68c5d8be525921bec5c7093630c261b0c378d2c1a9a01504f686ba30e261b8c351864⟩,
⟨6331,0xce8892c1b40d905882400ae004,42,0x23b023e31c63a08c3e16b331065b00b6182f20fc207cca860a9e0e621028c2d05410030000000b89361a560c98c2e185e30c217148a812f01a9a01504f686ba30dc61a8c320b2a259261b0c378d2c⟩,
⟨6356,0x36479d112584a01b20b1048015c092005,20,0xfc254301f9040b3198305c49b0d2530bc61846a689ed1cde2ca8964986c30de34b074206ba⟩,
⟨6370,0xdebec8f3a224b06082c413009003881840ae018,19,0x10a841784760fc2102c28a054c0a9c24d8692985e0b8a4bc0737872030c261b0c378d2c⟩,
⟨1417,0x1babd91e7444960da06c82c4120057,49,0x11d926f05ef0bef15fa2bf2629830093300b1226644cf87e10fba040017918e20e40353cad1159817d22f94c6a14f41d8a3a1068e0d2b30c20c982e292f01a9a01504f686ba30dc61a8c320b2a259261b0c378d2c31765b0cb751883⟩,
⟨6310,0x69bb3a224b088026012006102480c0030005,6,0xc49072008161538c2f1861⟩,
⟨6356,0x36459d112585202200f006d036413009002b80c0030005,27,0x631c72b846e2c0e63106e498a6057a102c2a70d1c064c6178c308d4d00a839bcc3615fb1a562f94c72986e30d46190c378d2c⟩,
⟨6374,0xce8892c23011006c82c412006102b8124032005,21,0xb408161804998150c15381f841790720126c618419305c525e035344f68b2a259261b0c378d2c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1417,0xdd5e7444960da06c82c4120057,43,0x4c245fa87e1318e01b872b8c192c0e63106e498e6133e0afc7e098d417ca57ecc7285892e285ba8b6196b6310624d868e0d2b064c4bc06a6805413da1ae8737986e30d4619059512c930d861bc69618bb⟩,
⟨6356,0x1b4ece8892c13009003881840b005702480c0030005,16,0x2e200340b59040b314c1538c2f186130d861bc6960c2130e261b8c351864⟩,
⟨1417,0x67444960da06c82c4120057,34,0xb5a98e62e2662c402c82bf31a82fc46108be51cb66394c7198721d0461f02c498bb126c347069583261a9a01504f686ba1cde61b0c378d2c30e261b8c351864⟩,
⟨1417,0x33a224b06c82c4120057,31,0x396cc5698721d04620cb6182f20fc2005c3978a9d268054282a68f1a0b122ca89649861064c35344f686ba1cde61b0c378d2c30e261b8c351864⟩,
⟨1330,0x674449611806c82c40ae004,23,0x14c83ee8b561654483090e150c30b4150400c001730c261b0c378d2c22a04bc06a689ed30dc61a8c320589⟩,
⟨2010,0x1b23ce8892c2800f006d03641800a804c015c030005,21,0xd4f0a3e56883ed0be917ca623c7628e841a380150737986e30d4619040687dd165461b0c378d2c⟩,
⟨2010,0xdebe7444960da06c82c40ae018,26,0xab881917ca63943ed07dd1654483090c054c126c61844f686ba1cde61b0c378d2c30dc61a8c3205892dd45c0c29916c3⟩,
⟨4809,0xdd5ec8f3a224b06d0364162057,42,0x6a798aa2b44142c5f48be509020448c4685820e0c2ca890603ef0fba01bc7628e84126c349468e1861064c353402a09ed0d7439bcc36186f1a5861b8c35186408fe1624b7500e00fb414c8b619883⟩,
⟨6314,0x19d112584601b20b1030815c092019,14,0x179072607de4860c5a9861064c61b0c378d2c1a9a27b423f8589⟩,
⟨2010,0x6eaf3a224b06d0364162057,42,0x984920c17ea1f74c63806e1cae3064b0398c41b9262a84cf8fc1057e2f94afd98e525921f6829917142dd45b0cc4189361a3834ac19312f01a9a01504f686ba1cde61b0c378d2c30dc61a8c320589⟩,
⟨1330,0x67444960da06c82c40ae004,33,0x1711056e5b0010f01f80a8214c80000017064c35346108e5b30e439bcc36187117e22f94c72986f1a583a0835d18e330dc61a8c32187c0fb401504f68d2b⟩,
⟨318,0x67444960da06c82c40ae018,23,0x486009f054c30c261b06a685891d041ae8c7198a300a834ac5f298e530f81f68c37186a13da6190c378d2c⟩,
⟨318,0x33a224b06d0364162057,31,0x15c15f98aa027c14c85f88c2117ca396cc7298e330e43a08c3e07da1a4a347069583261a9a01504f686ba1cde61b0c378d2c30e261b8c351864⟩,
⟨318,0x19d11258364162057,34,0x741082931060a2c14b16c305e41c2015f014516541f7490c0017241c54282a68f1a027c1624c37186a1cde619049b0d2530c20c98c36186f1a5835344f686ba⟩,
⟨1330,0x358f9a208803c01b40d904e01e00ae05102480c0022005,5,0xdc931883a1023700c6⟩,
⟨611,0x6f5f58e24b06c82c4120057,45,0xd4f012e5688742026331ca14b85f2853204740200323060a09de1e8c1230b5805e45b0cb5b09361a380c98c36186f1a58353402a06ba153e58e4a8680e00e64017c205801830b4616c8a812f00aa0617409f09ed⟩,
⟨1330,0xd63892c2300d905882400ae049,44,0xf7a11f860e02b72eb45c40b5a16b20a12025c12302f2126c0c986a68a7d2a1a2a7cc36186f1a580380399005f003061688a812f00aa011d8c71963930f801504f68d2b1d04620c13186ba0816616cc2e813e⟩,
⟨1330,0x6b1c4960d905882400ae049,40,0x3166239845097402d665d64b9a96aa314462c4b5f96c02d7c5af429909361a9a1cc802f801830b445409780550314611d8c71963930f801504f68d2b1d04620c13186ba0816616cc2e813e⟩,
⟨611,0x358e24b06c82c4120057,32,0x108a62a43d18be831c82f9429918e531463a08c3e188304c624d8695986f1a58015035d0a9f2c7254342a8001830b4616cc2e915025e01cc84f6813e⟩,
⟨1330,0xd3666882300ba058826012008a02c015c074020,8,0xf462d60179032630d861bc6960550⟩,
⟨611,0x24b06c82c4120057,42,0x67e0d4e2b3056805f3846e00940118c578ec430f85accc4196c02d8614c8738986a30dc098c02f848008161cc849b0d1c19fa353402a06ba153e58e4a86855013da0060c2d185b30ba04f88a812f0⟩,
⟨1330,0x6f5f58e24b06c82c40ae049,34,0x6e498c41d082070037011a07da2c005998936064c353402a06ba2c7215404f68a7d2a1a2a7cc36186f1a580060c2d185b30ba04f88a812f008fe098cb6196ea⟩,
⟨1417,0x6f5f58e24b06c82c40e0057,25,0x7d202342f946e498e531883a10c378d2c1a9a015035d16390aa027b400c185a30b6617409f115025e0098cb618532⟩,
⟨2010,0x6f5c4960d905881c40c2057,27,0x41c5b20b0031480fbc08d072a1bda35342a809ed14fa543454f986c30de34b000c185a30b6617409f115025e011fc13196c3⟩,
⟨4809,0xd63e9b41f20da06c81800ae048,7,0x353cad10be917ca3470c378d2c⟩,
⟨4809,0x3647ac709403681b20b104881e00e206002b8120032005,11,0x1bc3e90e7125923b1449b0d25064c61b0c378d2c⟩,
⟨1330,0x37afac71258364162057,26,0x42287d231862f946e48dc225921f682c485322dd461bc69600540d7458e42a809ed00306168c2d985d027c45409780263⟩,
⟨1417,0x34dd9d0125846016209804881840b0049,15,0xfb45800b330234154053e950d153e0060c2d185b30ba4540978047f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1417,0x358e24b06c82c40ae049,39,0x307842908e6114221e4bac98b12d8016245f882bf126c0c986a6855014fa543454f986c30de34b000c185a30b661748a812f004c63a0835d18e32c7204f8c3e18830a6401504f68d2b⟩,
⟨1330,0x1ac71258364162057,21,0x18a524322f942c498e531c63a08c3e18830a6434acc378d2c1a9a01504f686ba2c72543409f0263⟩,
⟨306,0x1258364162057,45,0x15fd2b3062bc6950be7310663087e296c3026401242b88b260ae80af842292190fa439c4c35186e0a64098c00c185a0aa0616ca869639153e617409f06ba00a827b46a689361a4a34ac193186c30de34b08a812f0⟩,
⟨318,0x1a6ece8e5244961100480184092030,11,0x9042368724153c616815e840a30b86178c308326⟩,
⟨611,0x1bab08083e41e20c002080e0060020,3,0x1a8cb450ef6⟩,
⟨1330,0x36479d111804001b40d805c01e00e0057,16,0x29d2583872215fa1d7e34946958e6f30d861bc696186e30d46190c1f0ec5⟩,
⟨1417,0xdd5ec8f3a397712588c045019807883681b00c004c82200f0070030015c070030,16,0x21701cdc6e302632ca014c895e8ec530c261b8c351864165461b0c378d2c⟩,
⟨1417,0x1babd91e7472ee24b11808a03300f106d036018009904401c00c005702480c0052008,14,0x6fb829c054263682c48d251cde5ba8c41880d165461b0c378d2c⟩,
⟨1417,0x6eaf3a224b07882c4132090038015c092004,49,0xe42053e4af495c10a72544495c6c695fb0b123be83ee93f4227a34ac099186e30d46190b750c271e343c0478017822f3e3bf0bd40eff002e2a78a86185a057a1028c2e185e30c20c9809f001822a04bc0b5b188330d861bc6960936⟩,
⟨1722,0x1b00cc06201e00d806402c41500a004c8250120086,4,0x214e4af077d11e0⟩,
⟨2010,0x1babce8e5dc4600f007403841b40d806002a413209703c01c00b005702300c0022004,34,0x7867f250213b04cc8eb41de01140a0e16541dec583874918c11a4a6184b819883307c3a0cc3896922bf63a10695986e30d4619095b0b2a30d861bc696050f⟩,
⟨2010,0x6eaf3a224b058826412007002c015c092004,66,0x6de160a19bc3bac77b02b7146029105308c220fb443fc595126521704fc895b06ba2544495c7270d8d2bf65a4874205891a3834ac0990e6f30dc61a8c3217142ed2309c78d021e0000606c78097822f3e5f2477e17a81dfe005ca86185a057a1028c2e185e30c20c9809f001822a04bc0b5b188330d861bc6960936⟩,
⟨2010,0x37579d112582c413209002c015c092004,37,0x5cb0840109c59507e11032090415b846e1d201f6849b05c51cde61b8c3518642d6c5c50c41821e00002a78a86185a057a102800c115025e06170c2f1861064c61b0c378d2c⟩,
⟨1417,0x37579d112582c4132090038015c092004,77,0x1ef0f0e19e00fe8e1e001e5350940899908a03bc077b169e1654625ca0e13f221fe1ae893290b82544495c727160e257a3634afd969231823a102c48d251a5604c8737987130dc61a8c3217032efa309c78d021e000060f878097822f3e5f2477e17a81dfe005ca86185a057a1028c2e185e30c20c9809f001822a04bc0b5b188330d861bc69609360a1434645fd87da⟩,
⟨2010,0x33759771258104042011,5,0x5cb0840109c2e292f0⟩,
⟨1417,0x1babce8892c162099048015c092004,47,0x4a0414f88192636495485706ba1df41f849f90b2a0fb41cdc120846e1d20162415e950c153c5f24bcf97820814616877e0018002e24d8193185c30bc61848a812f0026439bcc36186f1a5861b8c3518642d6c5ba8c418c27⟩,
⟨2541,0xd9181a80ae04902080c0052005,7,0x63381608d25064c61b0c378d2c⟩,
⟨4809,0x66e84cc24b08802ec0980490180080022005,8,0x1521824652808018c201ec98492f0⟩,
⟨2892,0x37afb23ce8892c1e20da06002c4132090038015c092005,40,0x16982fecc6d05321ea052c49648ef60d2a1ab44b50f7f0dfa3c543009307266054309f413ea08204fd89fa12b60fba27b449b0d2530c217148a812f0026439bcb5b1703165461b0c378d2c⟩,
⟨6306,0x674449612807903c41c20da05d02c413209402b8124082005,28,0x25444448bd50e922ca04af472d8c26103c390c0ab815f0fba4fd049b0d251a56454097801321cde61b0c378d2c30e261b8c351864⟩,
⟨6313,0x69bb3a212808003681b00c005c02c415c0ac0540240092005,12,0x29c860ec6130e432f945f2cbe4815723bc1f7449b0b2a⟩,
⟨6313,0x1babce8892c1e20da06002c413209003801800ae049,63,0x596c7fa88aa247e5f3ca8a97a32f3e611c85310b0209c3d3c7bf93f631523bd87fd12b80d2a52c44cf95ca2592317835686fd08163c5498493050c024c1c998150c260c5128a3418a224ae3724afd969216982ca849b0d2b30c261b0c378d2c0b8a4540978013230dc61a8c3216b62dd45c0cc418589⟩,
⟨6314,0x1bd7d91e74449610006d03601820bb05c02400e005702480c0052005,27,0x37dc40b80b7044e20104cf92c90d5a1cdc9bc17df0a6434948a812f01cde5ad80af96ea05820c98205950c30c261b0c378d2c⟩,
⟨6313,0xdd5e7444960f106d02c413209003801800ae049,26,0x8889378255a495c6e495fb31541f649fa948f29144af0c5489361a5661b0c378d2c22a04bc0099186e30d46190c418589⟩,
⟨6314,0x11084001fa0f407883601aa0c80508274136094,4,0x2ba848d897c1846⟩,
⟨6323,0x1babce8e5dc4960f106c03541800a804c82400f006102b8124060005,54,0x3c009450d36126431b00e10c3e62a867c8eeb16cc0fd8c678cfd30bc309c13d05e42e0617146fa0df6102e39bc692828705820c980a28fe924ae3c0809f16b622a04bc0c1d14e92c1c098c40686ed30c2390c95e8c2602ae1f7459516ea310661b0c378d2c⟩,
⟨6288,0xdd5e7444960f106c03541800a804c82400f006102b8124060005,38,0xeb00aa3120171c2368042081662ccb6316ab2dbe37ccc5a08170bc80a1c13d0157101a0b040a287dd1a4a347019305c51cde5ad8b7517033106006c3768b2a30c261b0c378d2c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2892,0xdd5e7444960f106d030016209904801c00ae049,30,0x5a06012660543054e041027e86240afd86ed1698634459509361a566184c36186f1a581714978013230dc61a8c3216b6310616245fd18a9⟩,
⟨2892,0x6eaf3a224b078836816209904801c00ae049,20,0x168102c39186012660543054e148a169862a449b186130d861bc69605c525e05ad8c418589⟩,
⟨2892,0x37579d112583c416209904801c00ae049,48,0x16f23bac778161f29ce3714ae40c5e2ca04af4c6c86ad184c390c40686fd01741f745950ded08164fd0a4518cd262c4c5498c9637268054289b29635169824d8c30986c30de34b08a812f0026461a8c3216b62dd45c0cc418589⟩,
⟨6288,0xd3767fb3a39a30a004001f20f407903a01b40d806002e81620a904c825010e020,23,0x21c434d8864285c19c09d6065c218a26a07fc8ffe133242987a817a4307c53a495d893630c22ca895b0f7f⟩,
⟨6313,0x6b1c1f20f007482a40e4070,3,0x62f0a109423⟩,
⟨6323,0xd3767442800e806c03001520990438200060020,6,0x4b50ade0d2a1aa85950f7f⟩,
⟨2869,0x6eaf3a224b07803681b00c005d0264120070030815c092030,56,0x279259d4a37942e31784eb09d710c520003ff885317a4307260f877814e925762d9c77b18b3315258387bf98c11e041bb459a813e1a4a3470c30915025e05ad8b819769256c1f741808b2a1c9c5a4873796ea31060c98c36186f1a58495cafd8d2b30dc61a8c320e84⟩,
⟨6288,0x67472ee24b0a004001f20f407903a01c20da06002e81620a904c82500ae020,16,0x1e026240a700d2b22a04bc009912b630b6619853e8a9e30c261b0c378d2c⟩,
⟨6288,0x6eaf3a397712583e41b40c005d02c4132090038015c092020,54,0x3d808029fa172c20518440cf03c08780899f1de062cc34a86aa2ca8594c77b189031525838692985c30bc61842e2915025e05ad8b8185890fba0c045950e4e2d2439bcb751883064c61b0c378d2c24ae57ec6958dc9166a04c849b0e84169861b8c351864⟩,
⟨6331,0x1a9b0a404001c20dc06c02e014009904a02280d006002c015c092005,10,0x5d98ca2034e576066f0dbf1b78606c8890d2c⟩,
⟨6288,0x37579d1cbb892c1b40c005d02c4132090038015c092020,46,0x98d92a4255262ecb050ef60d5829105308c2218083920c480d1c30c2454097818712e285da42c492b60fba0c045950e4e2d2439bcb751883064c61b0c378d2c24ae57ec6958dc9166a04c849b0e84169861b8c351864⟩,
⟨6339,0x19d10a003e41e00e106d03601800ba054826c132087038015c060020,20,0x25445ea87f494e01dec62ccc548d2530d861bc6961692256c495cafd8d2b30dc61a8c320e84⟩,
⟨6288,0x1babce8892c1b40c005d02c4132090038015c092020,62,0xc0b8dc5249657807040c38194428d0b078ef61de002d402e06ac14882d405308c2218083920c6195ca18bc0af478106ad08166168c480d1c22a04bc0c3896b62e065c50bb485890fba0c045950e4e2d2439bcb751883064c61b0c378d2c24ae57ec6958dc9166a04c849b0e84169861b8c351864⟩,
⟨6339,0x1babce883c01c20da06c03001740a9050026c13208703c01c00ae030,35,0x22a84cc96531ec05a78a720f3d2c1c391cc608e6f30e23a5c6928b2a30d861bc696183e222445407bf90192d245e7cbd00fe624ae57ec695986e30d4619074212b6⟩,
⟨6350,0x1babda76c8b3a20f006c03541700a004c82280f206002b8124082005,18,0xb0518bb1dd63bd85180a4414c230886020d1c2e285da4c4192571b9261b8c351864⟩,
⟨2869,0xdd5e7444960da06002e816209904801c00ae049,38,0x3ed185a07ac3c08c6198ce0e6e62406e48b3530c2454097801320b64162495b07dd06022ca872716921cde5ba8c418326126c61b0c378d2c24ae57ec695986e30d461907420b4c⟩,
⟨2869,0x6eaf3a224b06d030016209904801c00ae049,47,0x3fe8a5890a625925e8435697cb1efe1bf420591e11e2a1804998150c289451a059a92572bf634acc3085c522a04bc009916b60b124ad83ee830116543938b490e8430dc61a8c320e6f2dd4620c1930936169861b0c378d2c⟩,
⟨6288,0x66e84cc24b088036c0980490180080022005,9,0x5ca01520200652807b18c2171498c92f0⟩,
⟨6339,0x33a214007c83c01b00c005b82a4132087038015c060020,15,0x50007a80ef6316662a4692986c30de34b0b490e8430dc61a8c320f7f⟩,
⟨2869,0x37579d1125830016209904801c00ae049,64,0x308c4c60c0b95d31b8a382061c0a34016a01703560c2218083bd87240695318626a0a58899f3120317815e86ad1bda102c37e98cd262c4c54b1b934026ca3c6859a87dd06022ca849b0d1c30c20c988a812f0026461c4b5b16ea2e065c50bb498830b123938b490e8430dc61a8c320e6f30d861bc6960b4c⟩,
⟨6339,0x1babda767444cc24b07c83681b00d506082e816e09904801a00c205702480c0010005,41,0x124b29fa534ca6b94ee31505e80bcf9844307c30f87f31112194a31782060bed17e62fac2368f0200ac04f85fd0ded30c261b0c378d2c22a04bc0c38986e30d46190b5b171431064af092b960e⟩,
⟨6353,0x6f5f5360f907803841b40d8060826412008a038015c0920300120080010005,30,0x30f80430d5a3178ae5133a248c55b8c5e167129dc60f8c4b91122a904ab4692985e30c261b0c378d2c2d6c4af092b960e2bf634acc370e84⟩,
⟨6372,0xdd5e7444960f006d036018209904801c00ae04901800a4040005,35,0x2fcc984805631862fe86e498d11332267cc6082fe10320b040af81451a4a0c988a812f030e25ba8b8a18831c9c5a48737986c30de34b0afd8d2b30dc61a8c320e84⟩,
⟨6372,0x6eaf3a224b06d02c4132090038015c092020,49,0xc22140c3920775954a2a904de458d9111255a267c6e492c901681ab42058601260e4cc0a86130615381f84c72093630c217148a812f0026439bcc36186f1a5861c4b5b18830b122e3895e0b3524ae57ec695986e30d461907420b4c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6339,0x6eaf3a224b06d02e816209904801c00ae049,60,0xc3e102c02180ce18bc572899d12462adc3878c5e167125c05308aa40dc9318658384cc899f31820bf840c82c102be05143f089361a4a0c98c2f186130e25ba8b8a18830b123938b490e6f30d861bc696183e22241cdcc72013224ae57ec695986e30d461907420b4c25782cd48a812f0⟩,
⟨6339,0x37579d1125836816209904801c00ae049,38,0x6980c22180834987240ef02a90552877b0dc926f01c8cc6191110e6e639092b95fb1a3834acc30915025e004c8737986c30de34b0c38986e30d46190bb498831d082d3095e0b35⟩,
⟨2869,0x1babce8892c16209904801c00ae049,59,0x3158b33156e2b86534caeb97f612f6318462f111b302e6058c0d98ba1b7e12ecaa4099f053e0a20c6082fe10320b040af8145255a37b420587e1319a4c5898a9319153a58dca850f1a31862cd45a609361a4a6184193115025e004c8737986c30de34b0c37186a30c85ba8c418589⟩,
⟨2892,0x23107083681b00ba05c026c132094,4,0x25444448bd51150⟩,
⟨6339,0x23008003e41e40e106d03581700a9,2,0xa151897⟩,
⟨6372,0x6eaf64210007c03841b40d806a83201740b8050026c13209004382040e2041,25,0x116d2664467097891e326cc57606de0dbf204658287780b7416e43a406ec180430362d3088811502f4a5e7c7f31257⟩,
⟨6374,0x6eaf6459d112584001b40c005d02c413209002b8124040010,58,0x4688bec18bc364c925156e2cb659c4a54898d13143fe89e9899915bc62cc34a86aa31c85f3cbd0179f1fcc0f58206893630c216c8b818c27182a630c5a612572bf604c89780dc91bb04ad83ee816716541624b7518831a5639bcc36186f1a585a4859a8d2530e261b8c351864⟩,
⟨6374,0x6eaf6459d112584001b40c005d02c413209003c015c092020,41,0x8b055c2f0011b046e01a00af4c730e5b1cae3054c618d25064c39bcc3896b62e285a485a612572bf634ac6e48dd830dc61a8c3212b60fba059c5950b350b125ba8c41986c30de34b009912f0⟩,
⟨6375,0x6eaf4dd9d112588c02020f907903841b00d506002a41320900388124060020,31,0xaf4120840a30b463147810eeb1de062ccb2994cf28545838193185c30bc61848a812f02d6c60f82f606aa0b8a267c4cc86951dec5c0cc418b2a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7200e001b8036006a00d00198032317262e80188bfd006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005cc5b8589002c00548508014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xea01d003998b000e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e07aa00b60168c63805900b0015cc58805600aa62f8029805200a06280027804e009a012c02500490090011c023004531a2011002180420082010001f803e007a00f001d803a else 0x16802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b009501286248049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e00fa01f003d807a00f201e003b8076)) else (if page<4 then 0x1d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d1319803404df80cf019c256c06680cc019603284ad00c90190031c06318e1018a031006180c20182030005f80be31ae02f405e00bb017402e405c00b7016c02d4c4812c9 else (if page<5 then 0x24604880908120023e626408f0fc1023a202c08e011b02340464c5b01183158045808a811302220440087810e021a0430085810a021262f40840107020c0414c49810402060408080810001fe03f807e80fc01f603e8c5680f801ec629007a811201e803cc07900f101e003bc0770fb3311e03b4c5318d4 else 0x2ca05900b1816202c205800af815e02ba05700ad815a02b205600ab89ed02ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027a04f009d813a027204dc09b0135026804cc0988130025e04b8096812c025604a80940127314e04980928124))) else (if page<9 then (if page<7 then 0x34406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f314463380c7018d0318062cc4c018a031206200c38186030a060c0c10181030005fc0bf017d02f805ecc6a817a027005e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b40167 else (if page<8 then 0x3bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038426f80e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a8c6698ca035262ec0d401a7034c06940d201a3 else 0x43c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df)) else (if page<10 then 0x4bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f else (if page<11 then 0x53c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d26228147826804ce0998132826404c40984130025f else 0x5b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac155189505520aa015382a6054a0a901518fc505440a84150029f)))) else (if page<18 then (if page<15 then (if page<13 then 0x6360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f414660bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd else (if page<14 then 0x6b40d6488f835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c else 0x7340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b)) else (if page<16 then 0x7b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b else (if page<17 then 0x834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db else 0x8ae115822a845408a6114822898cf31bc1140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b84360fb410d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b))) else (if page<21 then (if page<19 then 0x92c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f01f211b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c8458 else (if page<20 then 0x9ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497 else 0xa2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d7)) else (if page<23 then (if page<22 then 0xaa8154c2a905510aa0153c2a7054d13ec1530c43854b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a74638829c85380a6e14d829a8534312c14cc29885300a5e14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c0517 else 0xb221640c5a858f0b1c16342c6058b0b10161c2c305850b08160c2c10581030816002bf857e0afa15f02bd857a0af215e02bb81290aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a4c46856812aa159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab0555) else (if page<24 then 0xba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c98592 else 0xc221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d2))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c602d20317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a18503098612 else (if page<27 then 0xd221a40347868e0d1a1a30345868a0d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c3290651 else 0xd901b1c36318e631161b1436206c331181b0836086c00d7e1af835e86bc0d761ae435c06b70d6c1ad44dd18910d681acc35918940d621ac0c5986af0d5c639c35686ac0d561aa835486a831b21a9c35302630d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a503498692)) else (if page<29 then 0xe0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836498b2 else (if page<30 then 0xe8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c283848708 else 0xf0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a48748))) else (if page<34 then (if page<32 then 0xf8a1f103e187c20f821f003df87be31b81ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb4c6e87ac0f561ea43d407a70f4c1e943d207a30f441e843d018840f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c48788 else (if page<33 then 0x100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c6 else 0x108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b10342064c5a0818102e205840a8814102620484088810101e2038406880c101420244040807)) else (if page<35 then 0x110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847 else (if page<36 then 0x118e231846288c41186230846088c0117e22f845e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887 else 0x12062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce635847308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd119804f8c6998db1196232846488c8)))) else (if page<43 then (if page<40 then (if page<38 then 0x128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e24184828904 else (if page<39 then 0x1308260c4c10981130025fcc44897e311c25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095912b0255c4ab095412a625484a88950129e25384a6894c129625284a48948128e25184a28944 else 0x138e27184e289c4138627084e089c0137a26f04dd89b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c30985)) else (if page<41 then 0x141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f513e827cc4f909f113e027bc4f709ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8 else (if page<42 then 0x149429245240a47148c29145220a43148429045200a3f147c045c51e8a3c147628e851c8a38146e28d851a8a34146428c45180a2f145c28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a else 0x15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca62b85320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b))) else (if page<46 then (if page<44 then 0x15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a else (if page<45 then 0x16082c0c581189f16022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee310a2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b84028811415c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c56718ab159a2b305658aca else 0x16822d0059f8b3e167a2cf059d8b3a16722ce059b8b3616682ccc5990b3131902cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b4616442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c44c440b4916202c3c5870b0d16182c2c5850b0916102c1c5830b05)) else (if page<48 then (if page<47 then 0x17062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e663905b90b7116e02dbc5b70b6d0b142db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d2c5a50b4516882d0c5a118c9 else 0x17862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b84) else (if page<49 then 0x31a4632c5fc0bf717ec0598c430bf5318c63145fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be325982f885f08be02eaa2f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd531a02f505e98bd217a22f40c6118e0179e2f385e68bcc17962f285e48bc8178e2f185e28bc4 else 0x186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d98da17f23ee460d0c191830305c60b0c15182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff8a8998df166a2ff05fd8bfa)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x18ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36 else (if page<52 then 0x196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f189d193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c76 else 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5)) else (if page<54 then 0x1a5604c8c728d2a1a5201506940d271a4c3494c6c18c40a6434900260d231a4434846900d1f1a3c347468e0d1b1a34346468c0d17314a345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e807b8cf919f033dc67b0cf5 else (if page<55 then 0x1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c else 0x1b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c518e3317e36246c40d871b0c36146c20d83313436086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c))) else (if page<59 then (if page<57 then 0x1bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da9 else (if page<58 then 0x1c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de9 else 0x1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e51315e39407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07190e311c6038bc7170e2d1c5838ac7150e29)) else (if page<60 then 0x1d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d0262f0c5498c11d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e69 else (if page<61 then 0x1dc23b8076f8ede1dba3b7078f98a81db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d86628c2970ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea6 else 0x1e423c8078f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f050d743c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee2)))) else (if page<68 then (if page<65 then (if page<63 then 0x1ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f22 else (if page<64 then 0x1f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f62 else 0x1fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc41f863f087e00fbf1f7c3ef47de0fbb1f743ee07db8fb61f6a3ed07d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa531703e907d18fa2)) else (if page<66 then 0x2048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe5 else (if page<67 then 0x20c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c8131025 else 0x214a429085190a22140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c8331065))) else (if page<71 then (if page<69 then 0x21ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6 else (if page<70 then 0x117a4494892112322444484890111e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e6 else 0x22c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc516912e225a44b0895912a225244a08939126)) else (if page<73 then (if page<72 then 0x2348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b31165 else 0x23c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a5) else (if page<74 then 0x244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241638cc90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e5 else 0x24c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a62a891a1233169848c89189230245e48b8916922c245648a89149228244e48989129224))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then 0x25404a7c94f129d31804a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca49909319262 else (if page<77 then 0x25c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496592ca25904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a1 else 0x26444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e3)) else (if page<79 then 0x26c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c949921323 else (if page<80 then 0x27444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b21363 else 0x27c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e3989b278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a3))) else (if page<84 then (if page<82 then 0x2840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca0118c3280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e2 else (if page<83 then 0x28c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca111421 else 0x293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b313851e8a3c947828ee51d8a3a947428e61a24a39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca311461)) else (if page<85 then 0x29ba5370a6d94da29b22d1ca6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f else (if page<86 then 0x2a3a5470a8d951a2a325460a8b95162a2a5450a8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e1312e5380a6f94de else 0x2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a406278a8f951e)))) else (if page<93 then (if page<90 then (if page<88 then 0x2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d else (if page<89 then 0x2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d else 0x2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd)) else (if page<91 then 0x2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d else (if page<92 then 0x2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e0c142cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe6284b2f165d else 0x2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b))) else (if page<96 then (if page<94 then 0x2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db else (if page<95 then 0x2eb65d68bac97582eae5d58baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b else 0x2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c)) else (if page<98 then (if page<97 then 0x2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c else 0x30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc) else (if page<99 then 0x30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c else 0x31066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 40, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6376) : wantedMask i=outRhs i := by
  by_cases hh50 : i<3200
  · by_cases hh25 : i<1600
    · by_cases hh12 : i<768
      · by_cases hh6 : i<384
        · by_cases hh3 : i<192
          · by_cases hh1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases hh2 : i<128
              · have h := outPg64 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := outPg128 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases hh4 : i<256
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases hh5 : i<320
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := outPg320 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases hh9 : i<576
          · by_cases hh7 : i<448
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · by_cases hh8 : i<512
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
          · by_cases hh10 : i<640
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
      · by_cases hh18 : i<1152
        · by_cases hh15 : i<960
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases hh14 : i<896
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases hh17 : i<1088
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
        · by_cases hh21 : i<1344
          · by_cases hh19 : i<1216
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
    · by_cases hh37 : i<2368
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
          · by_cases hh26 : i<1664
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases hh27 : i<1728
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
          · by_cases hh29 : i<1856
            · have h := outPg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · by_cases hh30 : i<1920
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
        · by_cases hh34 : i<2176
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
          · by_cases hh35 : i<2240
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases hh36 : i<2304
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
      · by_cases hh43 : i<2752
        · by_cases hh40 : i<2560
          · by_cases hh38 : i<2432
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · by_cases hh39 : i<2496
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases hh41 : i<2624
            · have h := outPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · by_cases hh42 : i<2688
              · have h := outPg2624 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases hh46 : i<2944
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases hh45 : i<2880
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases hh48 : i<3072
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
  · by_cases hh75 : i<4800
    · by_cases hh62 : i<3968
      · by_cases hh56 : i<3584
        · by_cases hh53 : i<3392
          · by_cases hh51 : i<3264
            · have h := outPg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · by_cases hh52 : i<3328
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
          · by_cases hh54 : i<3456
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · by_cases hh55 : i<3520
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := outPg3520 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases hh59 : i<3776
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases hh58 : i<3712
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg3712 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
      · by_cases hh68 : i<4352
        · by_cases hh65 : i<4160
          · by_cases hh63 : i<4032
            · have h := outPg3968 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
          · by_cases hh66 : i<4224
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases hh67 : i<4288
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg4288 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases hh71 : i<4544
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases hh73 : i<4672
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases hh74 : i<4736
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
    · by_cases hh87 : i<5568
      · by_cases hh81 : i<5184
        · by_cases hh78 : i<4992
          · by_cases hh76 : i<4864
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases hh77 : i<4928
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases hh79 : i<5056
            · have h := outPg4992 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases hh80 : i<5120
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
        · by_cases hh84 : i<5376
          · by_cases hh82 : i<5248
            · have h := outPg5184 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases hh83 : i<5312
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases hh85 : i<5440
            · have h := outPg5376 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases hh86 : i<5504
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
      · by_cases hh93 : i<5952
        · by_cases hh90 : i<5760
          · by_cases hh88 : i<5632
            · have h := outPg5568 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases hh89 : i<5696
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases hh91 : i<5824
            · have h := outPg5760 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases hh92 : i<5888
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases hh96 : i<6144
          · by_cases hh94 : i<6016
            · have h := outPg5952 ⟨i-5952,by omega⟩
              rw [show 5952+(i-5952)=i by omega] at h
              exact h
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
          · by_cases hh98 : i<6272
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6276, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297) j)) : ∀ i<6376, Replay.Sat f (wantedMask i) := by
  have g0 := seedInit f h
  have g1 := Q7RupNew.run_good 7 s0 g0 p1 ok1
  have g2 := Q7RupNew.run_good 7 s1 g1 p2 ok2
  have g3 := Q7RupNew.run_good 7 s2 g2 p3 ok3
  have g4 := Q7RupNew.run_good 7 s3 g3 p4 ok4
  have g5 := Q7RupNew.run_good 7 s4 g4 p5 ok5
  have g6 := Q7RupNew.run_good 7 s5 g5 p6 ok6
  have g7 := Q7RupNew.run_good 7 s6 g6 p7 ok7
  have g8 := Q7RupNew.run_good 7 s7 g7 p8 ok8
  have g9 := Q7RupNew.run_good 7 s8 g8 p9 ok9
  have g10 := Q7RupNew.run_good 7 s9 g9 p10 ok10
  have g11 := Q7RupNew.run_good 7 s10 g10 p11 ok11
  have g12 := Q7RupNew.run_good 7 s11 g11 p12 ok12
  have g13 := Q7RupNew.run_good 7 s12 g12 p13 ok13
  have g14 := Q7RupNew.run_good 7 s13 g13 p14 ok14
  have g15 := Q7RupNew.run_good 7 s14 g14 p15 ok15
  have g16 := Q7RupNew.run_good 7 s15 g15 p16 ok16
  have g17 := Q7RupNew.run_good 7 s16 g16 p17 ok17
  have g18 := Q7RupNew.run_good 7 s17 g17 p18 ok18
  have g19 := Q7RupNew.run_good 7 s18 g18 p19 ok19
  have g20 := Q7RupNew.run_good 7 s19 g19 p20 ok20
  have g21 := Q7RupNew.run_good 7 s20 g20 p21 ok21
  intro i hi
  rw [outEq i hi]
  exact g21 (outRef i)
end U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
