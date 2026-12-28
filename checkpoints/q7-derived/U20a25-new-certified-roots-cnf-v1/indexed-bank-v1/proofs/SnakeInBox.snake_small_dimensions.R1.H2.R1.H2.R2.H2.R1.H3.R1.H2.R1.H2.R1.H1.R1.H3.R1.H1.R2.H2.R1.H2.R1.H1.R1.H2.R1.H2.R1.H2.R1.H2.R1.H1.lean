import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x19d5b2eab02bb552b4020080501c3041910040430a302bb685820050631d703a337190f190808080401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704042a030612040602e933c6710704040801020c0a032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b50309032118080808090430e301c92a01960807040c060502080b0902060c040903040816025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d06032d329401cd01c007110f100803070710140e0330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,609) else (if page<2 then (0x1e531ca01fc0d32602024080334e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c0301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290f0903051000,621) else (0x33b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803012c01cb2f8502db0f09172850051407150e03378a010603c0010603bc042510040331863b040801991c0c030c090135af018a010918070b0e01061b0b0201c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010201fb01082d01f931c1091728060431c60417030631c1090b0c21070188070333e509172803018506033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24110502110e050c140b0d070231880180043d3b050402a5318801800437251c080c090230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f07035b33ab5b68031510140c090330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c04050300,553))) else (if page<4 then (0x1cf210b042005035a33de205137050434a601b730030401c02702045b01f631d10f0907061a60090631e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b0418050238019f09100f0505018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b020437241b0a0e05045b30fc03e312060719070c090301c0201c030403d1110817081806050e3103060f0903070301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f213807080c050700,561) else (if page<5 then (0x1f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231884f350704323b070331884f350704311b21080331880180043706050631880180043c011f011b080304b33288041b09132501031404080c02028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f011904052d5a34ce1807020f083009025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11090334a93741080709100f0809270b02018903ab30fe780708190f080a260b023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e180c050b00,659) else (0x1c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114050800,533)))) else (if page<9 then (if page<7 then (0x1952801c8010d01091b0411080b03048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a08044330df7a02040858010e09032f9901ed0c740c141c07180905328a260e0c170505019d5b2e8f02be01991004030702080f1008110f0430b0360180210712060711080a0401e233c90201b3080a0707091b0a01318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060404048631d97b052f0d040105090c0b02038c0441060e07060236da250335040303ad0403082d050301c708111c0403029001f6329019082718180818090b033191247428251a0a070808030b0201bb061a22040301bb061f1d04032c3b7907180d011b0102180b0133d160100309062f070236de241a03140916050800,667) else (if page<8 then (0x30b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060331d91719120e47190711090231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b9180e01210f0a090301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0205019d31d9504718050501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f240411080724050d00,597) else (0x1b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e94041280602019d31a90c740c0c2807061a090b022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a064017050304b430fe68100708190f080a0a0231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a930300818782b050a00,569))) else (if page<11 then (if page<10 then (0x338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c0301f9010e0918201207050201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c021144050700,582) else (0x3e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100e060c00,475)) else (if page<12 then (0x18a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f08032ed702bb101f090b151807690a0530e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e190722070700,591) else (0x634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a08060505025d2d34a107211705050710201c0620060f0203120201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c070907050c080a00,615))))) else (if page<20 then (if page<16 then (if page<14 then (0x300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705025a2d01cb31c0130c10081803160b0412460f022d01cb308f01b1100f10060502160204011703040909271f15023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e051c080c00,569) else (if page<15 then (0x30bd02b81e01402841070401af30081107051a07013192740c1f103110070231e6100f091f080a070709160b0133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100a030c03038908060102071404030c09080c0f0401f90c33090107070203040c0b0230a103bb1f1b020b1207070507090c0201c12e0907040301e0010e090106050a08015c2d34a9780f09100f080a260b0233ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e080706011731873b20202f11080315050e0213050406110131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f01090400,532) else (0x1c020020501cf1c02181c050401875b30e002e97e07111f08110a0501d101f93f0a0710060401eb021804140403070301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f32071030301895a34c7010603050912060f070307260f0103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a0a0800,489))) else (if page<18 then (if page<17 then (0x40010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b0617070233d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b0101f8319030101f0917191809072017081108081102542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb251c0309080c0800,490) else (0x40010320010302040c0301329c060841370906012008020204040803012f8502cc02313302018607022d01cb31d00e0109070917050507130412761002202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e09130d0800,467)) else (if page<19 then (0x1b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108010201bd41011804012010100f0400,442) else (0x33fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f020601c10e3003061b060230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a26262a100600,538)))) else (if page<23 then (if page<21 then (0x3398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b025d2d592d01ca2fad7b01a9040a0102020507220f4f20091815026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09060430e2402817030e1007190f30030608100f026001900f091f1a0f0f110900,500) else (if page<22 then (0x2d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a0150741c1f030e20100f0a27241c0d0301c0011f011b050301b55b34c70711101a0304170a0336fc1d020633a40287018c1c0216030912090302e9019d329b3607071123030307080504030f0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903032f32fb0a0e0220180712160a031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031001032d339b1f051b05082d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f4020110500,582) else (0x36fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510140900,422))) else (if page<25 then (if page<24 then (0x31dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e0109160700,452) else (0x2d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f21069050231a3020b1109081818031627480c012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c30060133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f09070104872f88029c0f100818030620070a26410e02172ed902ae1c4603071004040709010a1c25011b1202028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f037a020103180700,590)) else (if page<26 then (0x33ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a1606025b019d31e00f192021070e112010110d02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a0180180300,537) else (0x38b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f0302022108013291186f20190500,458)))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then (0x180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f3c0309181a0600,423) else (if page<29 then (0x80830030102e9019e328f180809370703038c0b060605200602018902d231df0907061a0523080a070721172410014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b1b0600,499) else (0x20010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b040739050120010304083803012001030410301d0400,456))) else (if page<31 then (0x30e60180430419050235af3c473804032d34e347030530060301f72fd701dd04180e0110091709200809271f100301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830040432c202e97e07111017050c0902028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042fc001d04001271703070710070909070f30100433c9020c5738200a070335aa08380180040534a30608783705060435ab7e07111017030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070101b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e02401f0400,598) else (if page<32 then (0x18a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502328f019202044807181118090232ae01980c0c0a063f03060902432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e0404018702d2328f0203051720071110170505170f0135f7630c10061d030a11090132e102c908018841050230a102bb01802f181910200800,640) else (0x3c401032540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c030331d028170901071007090903328a01042eef03b30204329c06020432880105020408030331f5031c0407110703064f0a0231d01f091709010717080431ef200a1b031206032f8602ca2029040631d01f200a1e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f0303019d31d8070110081829080607071108180a0718070a260b03202002022f890d2a02810810091729090631ba1f060317050831ba1f05010b0f21080809271f200d010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800818210400,425)))) else (if page<36 then (if page<34 then (0x38080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c0182718050427041418096706014302a50915202202090d090227041418040307071108180a07110e0a0a02019d2fb5029c300f0a0710030c0901660d0131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a04034003151803072640210900,476) else (if page<35 then (0x32d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c04250300,367) else (0x33bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070234aa07311908100907023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070231d9420e4718050335de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b20971030337092051061206012eff01fc03070911210f0a025b0a0f0d0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0135de0711201910113a040904018934a91820191008093b0308110c0231fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff01057132901001830204280700,551))) else (if page<38 then (if page<37 then (0x1b632f134480721060333cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e0e0c21070234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f040330a302cb0e1a17091008071216400c0208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905025b33ce07020f091729070a0a0734a9090f0910071910080916111708110f02019d2fac01fd282820081002020b0a1f280e032d2f32c3290e11090116091f12151c01151011022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c280b00,524) else (0x2e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c0f290a00,420)) else (if page<39 then (0x4332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d7018740290600,409) else (0x1f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f200819050430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d101802e0400,514))))) else (if page<47 then (if page<43 then (if page<41 then (0x2f04b1f0303019d32b81018040331ef201810080a160703180a1503031030020233c62020191817092f080231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040134aa07311921570601018858338e104011500701339f1d1040110f09070201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b05042d32a501d32b0518140c410f0a0432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022021d300800,521) else (if page<42 then (0x4040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad041d03090501452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb1f3010310700,418) else (0x1f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a26070301942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a501024001020408330300,612))) else (if page<45 then (if page<44 then (0x32f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f1101370a0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e01050c1060360800,518) else (0x801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005025b32cf01f80708171107022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070201b432ae403f0a0e0907080b06280c0334a20f314804045b5b01f730d838480631020305171010072110032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a370900,545)) else (if page<46 then (0x1d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040335ad0181041131370600,531) else (0x1807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e09012c01b531f501970840190741090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513090228380a0607090f29080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a0f20380800,514)))) else (if page<50 then (if page<48 then (0x32df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc0201413a0600,523) else (if page<49 then (0x7110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803390601383d0200,561) else (0x31cb01fc0d171b48071a080301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f51400900,529))) else (if page<52 then (if page<51 then (0x28f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c01102028030320190f5004022028123e04021d0818280818300702081828200927060234a50678071818060233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a0f08410700,543) else (0x40027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030133ca020c10090b0c0523580a0132f93d1806570501020d0f0702171907050f0f07020b0c03160b04094f0c013f040d020e07030e47090101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060133b56b01be0601100b02130505051c060906033d120103105f04040202023c030131d11f091007181009090e0a0234a30e6f08040202060202040438030110201810120f060235d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103db31d0021d2018100909070711270d0103d931d950470402202838030235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750191f410800,494)) else (if page<53 then (0x1e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180410300,382) else (0x34da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050132fe1048030234c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133960104338c0840450c480600,435))))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then (0x31bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110490600,383) else (if page<56 then (0x34e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052024c0b00,563) else (0x2087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010104d0400,407))) else (if page<58 then (0x38d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c03012001031008784f0400,397) else (if page<59 then (0x2ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e41103010398010503940105039104031110540600,391) else (0x32ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c91078040202bf338407061d02010307080903040909070721120134a22068041d050101f807030e10580600,418)))) else (if page<63 then (if page<61 then (0x1f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f05061f09090e04065b33c70e1104050b0c0a180e0b03011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c040301018001032001032eea03e7051902025d070035af7c06030301fc03030e105c0600,511) else (if page<62 then (0x3011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c0802019d31d2020b0110090b080504180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060401e01f0909022d060302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906035b31cb1c01e00303031607021c1c0c030f02a10e030905070208220e030c0231e901e0280831023d07010401dc041b0304020434043c0b0101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040201c1010d110504201807390a01338c0818062238060102a80e1109040430093709011503020401070a2608033d01e0090610090b0f060111060a0d0201f91f06031a1e010936090101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071128600800,623) else (0x2d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c0202080870030101f9030903090725020a024d0b01043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f0302040870600800,356))) else (if page<65 then (if page<64 then (0x4020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e80180640300,386) else (0x1e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030232eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f040001806d0200,431)) else (if page<66 then (0x180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108010104010102730200,447) else (0x28170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828080b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b00,503))))) else (if page<74 then (if page<70 then (if page<68 then (0xa350505070709011709020f0402b70a040305072c090360030199030b06040c040f0d0f0d03150f022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711061301860800,524) else (if page<69 then (0x19f1031030501c020020501af121f030501af18191004041c140c0309040f0703011e0504080f220e080302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c0101870b00,462) else (0x19d2eeb4a029c0f10081809190a0407070a0706030807111801020c0d026004018c030c09073110040a032d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb042405031009170a040431d00108281703071e050301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402cb0e1802170918070402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030402ca46030711050412200703040b1d100106050302ca49020501d70a1a0304140c111304041808190b04050302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a09063305033f03010d10070604038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b05070305030701870900,488))) else (if page<72 then (if page<71 then (0x1c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007032d6001900801061002040518020a02020e10036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020502a407110818050501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b12041020c0a01870800,531) else (0x1c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a040331a21f090b0c0901071309032902a10f10090f0811080b0a030a07070507050307070208070d04100803040b0202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf102907050d01870800,442)) else (if page<73 then (0x2ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a071001180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c0708043006021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd310e09071201870700,490) else (0x711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d06010707310302050707091901870b00,513)))) else (if page<77 then (if page<75 then (0x1a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041404113101870a00,534) else (if page<76 then (0x2001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030d030e01880800,515) else (0x1c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c030108380801890400,404))) else (if page<79 then (if page<78 then (0x818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010018d0400,429) else (0x1c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f09050201b718111807050301910800369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d100709020c100818030706090b04090b0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d018f0700,509)) else (if page<80 then (0x2060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429030c01910800,426) else (0x2c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d129030320010310083801910400,412)))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then (0x1f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c010238080202040401950300,413) else (if page<83 then (0x2ab28020402af010602a81d07080430060102ad180403112b06011820020201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d921020401e10102212001040e080302d928020430d60a0e021e0a0709070901400103200206030134a6041844040201bb061f011e050202ca031c07021705020307130b02018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f03020c3001980700,485) else (0x1e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c3001990400,379))) else (if page<85 then (0x1fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d031008010c0801e8030507080d0c030518080b0e0101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e0204019b0400,448) else (if page<86 then (0x703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838019d0400,468) else (0x40802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a011c01e00309130603081409021c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c27050c1001a00a00,438)))) else (if page<90 then (if page<88 then (0x1f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380801a50300,384) else (if page<89 then (0x2d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a07070701a90a00,430) else (0x3c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e3202001a90400,419))) else (if page<92 then (if page<91 then (0x7601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c06030191030b01050b0b0204140a02030c0903041406030191030b01100b020403110c0b0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c01ad0800,454) else (0x1f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d01b00800,438)) else (if page<93 then (0x5b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c071906022301fe010508110a0316090201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917090101b7090003b1010101f503070e3301b60600,509) else (0x1ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e021706020402a00b0102020c0b0213070b014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a907110e022001b80700,500))))) else (if page<101 then (if page<97 then (if page<95 then (0x20602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc031404092001bc0700,436) else (if page<96 then (0x81802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c01c10400,327) else (0x21e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200801c90700,352))) else (if page<99 then (if page<98 then (0x80103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c030120010302080801cf0400,325) else (0x2b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c01d70200,371)) else (if page<100 then (0x3589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba0c0201e40400,297) else (0x1f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501f30200,289)))) else (if page<104 then (if page<102 then (0x1c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f802a10200,280) else (if page<103 then (0x19d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb02cd0200,280) else (0x1890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a102f70200,282))) else (if page<106 then (if page<105 then (0x6901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d039b0200,240) else (0x3d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c90200,216)) else (if page<107 then (0x2b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004103ef0200,251) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d34ef0200,118)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6874 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6874, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2841,0x3841b20c104c81e4092041,45,0xcfe2ae6321c58913b709a60e9cd6a1ac632c66b64ce319c716446ac877d83ef356a3d3858c8b4a19a832186d494a829762b5cb808f8b199c34006450c89346c433cd589ab0355e4344d629ac2357c434c6440edf⟩,
⟨3206,0xfe07083641820990488200092041,58,0x99989e01bd04dcc6b38e2a142427e09519293214828dcc3a984c2f7233f89708b1225f64edca540ad72e023e2c6670d0019126abc8689a1f3516433ccf690cb1dbe53308098da719146b50839996433746b64d5a9ac035866b2083a90ab20e82c64a5d9ac535846af88698c88⟩,
⟨3207,0x369db22d6385200e206802d0160092011,7,0xb2c1be854e07de6b00d619ac8⟩,
⟨2834,0x3841b20c104c8200092041,42,0x67f1573190c2c48a540ad72e023e2c6670d00191268d88679964276e134c643997435b241d077d905d35a841cc6d3901319146b1476f9ac2357c434c8688c8835646ad4d601ac3359041d458c94bb⟩,
⟨2834,0x1c20d90608264092041,46,0xab9978b0f3a33605230bfe1836206858913b709a6321cd591ab5358065d0d618efb35a86b64d64105d20e6369c809907420ea2c6476f94a829765c045708ad71f1633386800c8a21a268d88679ac535846af88698c88⟩,
⟨2841,0x1c00d406602000d806082f016e0a90520280132091,4,0x257a4b0497d93b7⟩,
⟨2841,0x7f038418209904001c0092041,72,0x282051aca20000b0e4e13e027807b7016e14c82698b191bd05decadf0fbe1f9622205ce178b15ce2bd82d70b47168642aca5b94a82e023224d4e9a1f346c433ccfb90cb162440a0d66102331f036a4d589ab0355e434459199641b0c2b60ce39ad9204c2b8456b8f8b199c340080994bb358a6b08d5f10d319106ac8d5a9ac035866b208138c8a⟩,
⟨3206,0x38019808003601820be0548280132091,6,0xa2492b72aee4bec9db94b7⟩,
⟨4801,0x6f5f4dc10006c030417c0b70580280132086040010406e011,19,0x13b4299072713c01d6c4320b52217e68d886799f721966ac4d581aaf21a26590d591ab5⟩,
⟨6874,0x33759770cc05001b00b805b8280132088040010406e030,5,0x9e0288051ac95b92bd⟩,
⟨6875,0x1b4ed90e6eb34626712508b04481980bc04782000ff06c02f81780bb05c02c41520a004e826412008003c81a0082011,21,0x5ba1e3013e061117940eb62e705a885fe2a1253d0386105528204e20a200ae115ae6a8cb7a1701⟩,
⟨2841,0x38418209904001c0092041,63,0x5c80c30145a28a051ac4f01adb26106b68b7a161019f029b096084d3190c5c4058c8efb35643618d5a8ad83580671ccb2193a35862c8cd6c8da93590408c8131013204e52dca5414bb2e022b8456b8f8b199c34006450c89219a68acd1b10cf33ee432cd589ab0355e4344d629ac2357c434c6440b12⟩,
⟨3206,0x2670d406601b00c10548280132091,8,0x25ac5118a3a12b7257a4bec9db94b7⟩,
⟨4801,0x1ba9ce885041fc0f807802000f20710340124082037,8,0x160231f4ce190aa35b26580caf1964⟩,
⟨6876,0x66e828010006c030416e0b0050026412008604001c4082037,8,0x16362d4885f90d1346c433ccfb90cb⟩,
⟨6877,0x1bd6da76c841fc0fc04001e40e206802800e006e030,9,0x19c3336c2e705091054168a428c8551acd⟩,
⟨6878,0x69bb3a214008802000e204902080dc03a011,8,0x86c265416f84f409e02b841be83ef⟩,
⟨6879,0xfe070830416009904001e4092041,67,0x113816f931a09f061743ad946e28d65040a20072735bc6468d6e8efb1b0c0e9cd6a18f8358c27685a097b919fc6b70960837d0a9c14ec2699ab207de6ad4d601ac316c652dcb808ae115ae32288671a0335626ac0d5790d1359a6b14d611abe190c2c48cfb90cb343e433c6448f8b199c3400a540d9d163252ec8698c88⟩,
⟨1542,0x70830416009904001e4092041,71,0xab800002e300702768c8b87a10a9c1dbccb0996409a61d6cd6e1ab20c0c28f81f79ab535806b0c1cd94f0265832f895b976c2d045e2ca24886416a442fcab997102f746b7c35c14b72e022b8456b8c8a346c678cd0010ce35626ac0d5790d1359a6b14d611abe190c2c48cfb90cb343e433c6448f8b199c3400a540d9d163252ec8698c88⟩,
⟨2622,0x6f5b58e0fe04001e40e4071034014009204101d00dc06000a,8,0x15f40f681ec0b4521546b64d669ac5⟩,
⟨5157,0x1ac7ca4892845822811206703300fe07c03c01c20d805e02ec1700b705882a414009904802000f20710340124082037,38,0x22702df263413e0c2e875b28dc53d0a12941027105248a20072735bc646851f054e260e0e6c2699ada35640fbcd5a9ac035864b045b19acd358a2e6cd589ab0355e2b845360be4⟩,
⟨5266,0x1b2207f83841b40be05c02dc1640a6050026412c086,11,0x5c80c30145a28a068ac86799f721966b08d5f10d3⟩,
⟨5266,0xdeb05001fe0e106d036017c0bc05c02dc1640b10548280132086040010406e011,35,0x2ff4851879e295a13e03b7985d0eb651b8a35949226104c1cd6d0ae1219e4338cfb90cb35606abc8689acd358a29b0c7c1ac2357c434cd5a9ac035866b20d681ad9⟩,
⟨748,0xdeb038418209904001e4092041,70,0x21b08c005be0bb0278072735b6645cce1993532c26580caf14921df636201d3837d09a66ac8d5a9abd35806b0cd6a1ac8358c0fa8d681ad913066b145cd9ab135606abc5708cfa19f25bd0a12961019f018186ce8b19190c687c5891ac2357c434cd0199f72196433486710cf21a232206448c8a2e022b5c7c58cce1a0052eca5414b7⟩,
⟨935,0x6b1f3762300ff07f02000ff07803841820be05e02ec1000790340180092041,18,0xb85987b30be5df8bba0cbe1df66b0cc7c8b6935806ad8d5a970115c22b5c7c58d00⟩,
⟨5266,0x26711207f833010007f83b81b00be05e02ec1700b10500274132090,8,0x2f2a2d44a8494102710510056b9701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨748,0x38418209904001e4092041,59,0xb8c24904f026be51ac39389e029244014507854e0736134cd6d1ab2074e66e8cb2191a05d85094b080cf819f233e85360606296e2b5cb808c8a219c43348681aaf21a26a74d519a0334144330d611abe190c2c48cfb90cb343e433c6448f8b199c3400a540d9d163252ec8698c88⟩,
⟨748,0x1c20c104c8200092041,55,0x26284d3878c05da1e7827c076f0eb651aca0814400e4e6b781be853b09a66ac81f79ab535806590c8d1ac335b26b2083a107505d8367458c94b729765c045708ad735626ac0d5790d1358a6b08d5f10d3190c2c48cfb90cb343e433c6440c891f16333868014a8⟩,
⟨1542,0x3757ac711408903fc1fc0f007001e00e106c03041520a004081e40c0041,23,0x5c2cc3d985d1eac5df8a7297742de85840ab9978b31f04290813907c19be337466a17011f163400d6290af⟩,
⟨748,0xe10608264092041,49,0x170b30f6419c7ab177e29ca5dd0b7a16102ae65e2cb880cd80f3a404c3030ce9148c2ff860d881a215e0bb05891ac535846af8d359aa3346c6a7486990d0219a433886590cf1910322464514b7295052ecb808ae115ae3e2c6670d00⟩,
⟨2834,0x1fc0e106c83041600a804c824410e08003c81c00d0041,50,0x35d877d0da639bc3ae81aa22c429ec5f20a2c0f3c1ce8394081c22be2bd8bdb9963326a42a80d6893735626718ce099c712166ae05968d5d1df66b0c7a718f835902c2cb808ae115ae3e2c6670d001dbe6b34d629ac21abe5314176000f⟩,
⟨2841,0x6ea81900a803c81c00d2048,8,0x1aba6b0c4859ac812ce6b40d610d5f⟩,
⟨1852,0xfe07083641820b0054026412208704001e40e0041,36,0xe501cf08af8f4e12ec2cd849d090b1a805e2c74b90a4172032985a299c721566b6458c9ab11fec3fe458914bb2e022b8456b8f8b199c340076f8d5e3584357ca6282ec⟩,
⟨2834,0x6781fc0e106c830415209c04c824410e08003c81c00d0041,34,0x53417b70f1a1ce8812076f0e506b643ae881e3562671cd5c0b2d1aba463877d9ac31e9c6b2058594a815ae5c047c58cce1a003b7cd669ac53584357ca6282ec⟩,
⟨3208,0x1e20e8070830416e0b00548264122087,15,0x59a88ff11962f6e67bcd4191f334384684a2311bd23da52a0a5b924c⟩,
⟨1852,0x7f03841b20c1058026412208704001e40e0041,46,0x3cf081e14a43000d5c0b5c1720357457b11eb338e6590d6190ab166c6b645a398f816c640988140b4a19103fe4589115e341647a88f691f30e7852a0a5d970115c22b5c7c58cce1a003b7cd661ac53584357ca6282ec⟩,
⟨2834,0xd906402a013209004001e40d0060024010406e005,18,0x26a00fc35606528d5899c412166ae05968d5d1df66b0c7a71ac816163b7cd610d5f⟩,
⟨2362,0x7f03841b20c1054026412008704001e40e0041,47,0xda0aae081e13b61e781be093a12ec150c4858e871a803a5c60010a41720329826a0af6168a671ccb2191a356042acd6c9ab116323fd858914bb2e022b8456b8f8b199c340076f94ca29980fbc6af1ac21abe5314176000f⟩,
⟨1987,0x1c20d906082f015209c04c824010e08003c81c00d0041,31,0x1f0c8ff17b70e7440543941ad9103c6ac4ce39ab8165a357477d9ac31e9c6b2058594a815ae5c047c58cce1a003b7cd669ac53584357ca6282ec⟩,
⟨3208,0xdeb08903520fe07b03c41d00e106403041780ba05b82c015a0a4050027012008003c816009004101b8080028005,26,0x1fe009e09a82cd43941ab02d1e6ac49901ab8265a3574b589ac3146e63e0d641ad035b23400d669ac53584357ccf297b7⟩,
⟨2977,0x6ea82f014007b03841b20c105e027013208003c810407c020,19,0x1ca0d58873a35701e785d08a371ac06b40a54170115c22b5c7c58cce1a000bb076f94c5⟩,
⟨2977,0x1fc0f107403841b20c105802a413209004382000f2041,46,0x98f932d2d1e5b188520ca6168a42ac5d099c732c83220413966a2e0e55705ae0c2423fc5edc56b8edf356a3578a6282ec001e47a8cf29a8323e643cc2db1a1c25ac51188de91ed295052dc898924c2e023e2c6670d00⟩,
⟨1852,0x3f81c20d906082c013208704001e40e0041,38,0xd5c0b101aba47acce3996435862cd8d6c98f816c640988140b4a17423fe43e190f323d444c48f6893a0e7852a0a5d970115c22b5c7c58cce1a003b7cd661ac53584357ca6282ec⟩,
⟨1987,0x34da0fe070836413208003c8120082037,13,0x19c717026b645829ad035906b0c74b8d5d1a802b8476f94c5⟩,
⟨1852,0xfe070836418209904001e40e0041,40,0xe741e78394081e15ec659095d0b3321566b647a716f4204c2d2848711312c2a260c49d0cf9276e29b039e11d43562434cd5c07c32e022b8456b8f8b199c340076f9ac53584357ca6282ec⟩,
⟨1987,0x7f83c41c20d906082c013209104382000f2041,73,0x401325e1ca0ce1081c35622cb4d5c0ff91aba4654d6192ac29c43274c189519312e3c3c6538fce1eec3becbbe18bc232e4168a2e145d22a2453c22712a4227e50308d894b729762b5c76f94ca29986b086af94c505d8457ccf21a3333e269bcd1b1a84346a16d88e7944721da67e4d1a157322aa689c95d912d29504750bdd17102e023e2c6670d00⟩,
⟨2362,0x3c01c20d905402641000790380120070037,12,0x1216357449b9ac331f06b205a50edf358a6b086af94c5⟩,
⟨2832,0x37afa6cce803fc1c20d906082c013209004382000e4041,33,0x14f529be2078414989806443d381be01ad01e6150c48594b729762b5c1f78d5e3584357ca6282ec001e47acbdd14a82e205c047c58cce1a001350d581ab1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1987,0x1c20d906082c013208704001e40e0041,45,0x1a372ae66a90601979204066368c4c0fb91fa241687a78b8117206b0c74b8d5d1a802c4053f0b8f338e6b6458c8ff616241f0c49d11eb001e52a0a5d8ae115ae3b7c6af14c505d85ee8b88073c2e023e2c6670d00⟩,
⟨1987,0xe106c830416009904001e40e0041,35,0x630c7e7170519382decc7d1ac82ed85e2cd618e911d2c55dc6ae8d4035466a5cd1b10d3219e1f0ca5b94a815c22b5c1760edf298a5ee8b88073c2e023e2c6670d00⟩,
⟨2832,0xdebeb1f4d99d007f83e01b20bc05b82b81580a8050026412008704001c80c004101b80c002200a,10,0x414923606443d381be01ad01e6598c485800f⟩,
⟨2832,0x1e20e106c830413208704001e40e0041,55,0x68b0d5212182f245bd0c6d1250120862607e8905a123e3d3c5c08b9035863a5c6ae8d4016202e3cce384a435b26ac458c8ff6162459ecb4e16150d7052a0a5d8ae115ae3b7c1f78d5e3584357ca6282ec2f745c4039e17011f1633386800a6c276e33e03e1800f⟩,
⟨1852,0xe106c830413208704001e40e0041,45,0x73a0e50276c761123635623fe4b319ab816f23574ce399641df66b0cafd95fd35b23d38d64093a204640985a50b10296e52a05708ad71dbe6b14d610d5f298a0bb0b88073c2e023e2c6670d0014d84edc67c07c3⟩,
⟨1852,0x70836418209904001e40e0041,26,0x4849615123e2decd589ac31d226ac06ae8d40355e434c868873c14d81f0cb808ae115ae3e2c6670d001dbe3578a6282ec⟩,
⟨1987,0x6c884ce0c805402000f207102d0160090041,37,0xbc707a416104d701c21f962264457007b1f7421941a7086b1ac06528d6c99c433846704ce38b2d035a25d84858a6515c22b5c1f78d5e358a6b086af903700223574d619ac8⟩,
⟨2362,0xe106c830416009904882000f2041,46,0x3cf19600ede3f983ae87b5231c28f45709acd358a4128d059573346847cc8f5081e0e741ca087991ed295044c43e18efb1e9c6b086af8edf2e02434cd589ab81aba6b0cd640b4a206e1cf056b8f8b199c340017614c5⟩,
⟨2362,0x7083641820b004c82000f2041,48,0x9e62bd8cb010ab1fcc3fa43da853b09a824e839d0728103c55cc8799a3423d447b48f994a82e022b84d669ac520946ac0d589ab822621f0c77d8f4e3584357c76f90d31aba6b0cd640b4a206e1cf056b8f8b199c340017614c5⟩,
⟨2832,0x36c1820bc05d82dc1620a004e8264110087,5,0x19f9271443cca2013b7⟩,
⟨2834,0x6b1f53826707f032010007903901c40b0041018008003a011,12,0x9e62bd8cb010ab1fcc3fa43da8ae115ae6b34d62873a⟩,
⟨1852,0x3841b20c104c82000f2041,47,0x65804ed8fe6246c2cb458903fc013c04a039d0728103c2c402520cf8276e29b0487093a2262260c3e19ab121a60044d5c0d5d1df66b0c7a7104a35902d2881b873c0d7052a056b97011f1633386800edf3584357ca6282ec⟩,
⟨1987,0x1e20e106c830416009904882000fe041,52,0x2d645e2c6f4113f214802a4227072b080e1d7486f8be414581e78094073a0e5020708af940c225a52a0b808ae129945330d6418f820ea0044d589ab832686590d6c907429766b14d610d5f298a5edc66e10d31a940bb039e0af615ae3e2c6670d00⟩,
⟨871,0xf107083641820b004c8240100041,43,0x55dc1b3955c10c62078414832200f4150c26a14b729502b5cb808f8b199c3400a6514cc20ba6b0cd64107532346b6483a14bb358a6b086af94c535606ac4d5c17b7035a242c66e10d30022352839e02ec⟩,
⟨871,0x7883841b20c10580264100041,41,0x57b34de67c4d1b157722aa6260b8801280e7442ac39407c31038457ca060367296e52a082e801135626ae08ea10d31a945c047c58cce1a0064d0d6c90740e7852ecd629ac21abe531417617b7⟩,
⟨871,0x3841b20c104c82000e0041,39,0x262c0768899116803f01d00be3094829b01b381ad1216337080986b815c22b5c7c58cce1a000fbc6af104a20ea00448699ab135703528ca69ad920e81cf0a5d9ac53584357ca6282ec⟩,
⟨1987,0xdd5ed3b58fa6c070830415009904001c80e2041,37,0x81c2f721e30852098b10f8108c44c808400ec3ee826a0865069c21ac07e81ad12e4242c53294bb2e022b8456b8f8b199c3400d62801121a66534cb21ad935606ac4d5c1037⟩,
⟨2076,0x6c873a00e106082c015209904381e00e2041,30,0x26a0a3d09e61e7457b073a21561ca040f157321e668d08f511ed23e652a0b808ae115ae3e2c6670d0032c86b6483a14bb35606ac481b9131⟩,
⟨871,0x1c20d90608264100041,42,0x91b09db0f1c1ce8394081e162033e09db8a6c121c207089889830f8640dc1b3996435626b50d6c90d33570412882e907320e8352883a873c295052ec56b97011f1633386801ac53584357ca6282ec⟩,
⟨1852,0x13383f81900a803f01e40e00580240104060005,23,0x2df47dd08b810d206b4446090b1aba6b0cd6419c7329a2c646b01ad0215442ac5708ad7359a6b14d610d5f⟩,
⟨2362,0x3fc1e20e106c83041600a804c824410e041,64,0x356207d83941ac308026b20ca699341e1e329c6758f762ef8465c82d145c28ba473c8a8914f089c511c2db12a4227e43b48d89a8434de67c4cfc9a27346a68d8d199a34257655dc8aa915f281844b4a5b94a829763b7ca6514cc358a6b086af94c505d842bc40d0a4606ce003c8ea17102e023e2c6670d00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2621,0x1baa07883841b20c105802a013207902080a4022005,38,0xb9417942ef86a7cd199a322ae66270bc58ceb329a62600788f4e31f02c64d6814a829765328a661ac53584357c85797100e78337866a0a4606ce531476f82ec2e023e2c6670d00⟩,
⟨2621,0x7883841b20c105802a013207902080a4022005,41,0x17282f286270bbe1866353e617cd1b9a3334643ed84b1957301dc03c4bc5994d21486b6451e94a815ae5328a661ac21abe42bc66e97100e78337866a0a4606ce531476f82ec2e023e2c6670d00⟩,
⟨2977,0x35920ff07883841b20c105802640f8041,25,0x17282f285df0d4f9a33346455ccc4e178b21486260d680f4f31f46b20a5414ca299842bc1b397102e023e2c6670d00⟩,
⟨2621,0x1e20e106c83041600a804c821c0f2041,23,0x1350d580a3d3562242cd5c0d5d35862e8449d0cdd0e78003c66f0cd4148c0d9ca628edf05d83e2c6670d00⟩,
⟨2621,0xe106c83041600a804c821c0f2041,44,0x2e503f48bca0869353e06b4d19090b2ae63574c4e178b329a6260d6190a435b23d38d641023204c409c51e97100e7852a056b97011f1633386800edf358a6b086af94c505d842bc5230cd419ba33781b3800f⟩,
⟨2621,0x7083641820b004c821c0f2041,33,0x17842d1e61c8d68165e2138337c83e17072e205a78d4d91eb23d447c48f98a3d29505c047c58cce1a005330d669ac53584357ca6282ec215e337466f0367⟩,
⟨3208,0x6eab4d80f107083641820a804c821c0f2041,59,0x34e468902db006c033c04f072805d44e40cc61918325e33ac3ae994b3290653491b00f11e9c2c64d6814a829765c04d629ac21abe20685ff13b719f233e039e0cde19a829181b38edf1f1633386800be32cc659ecb4e01ad001e0df02521ab1357028f435c03ef1abc5314176090b⟩,
⟨3208,0x34d80f107083641820a804c821c0f2041,36,0xb1204a07f708ae0e5003c41d01390329a4290d6c8c88094806b4d58890b35701ae0b808ae115ae3e2c6670d0007de3578a6282ec17fc291866e8367001e4edc67c8a3d⟩,
⟨3209,0x353ba6ecd109281fa0fa07883841820be05e02dc1620a804e01e40aa03c0180080030005,20,0x353260d8a7116f41bd21c304820187019203c839404a42d3859ec74b193435b26b40d641ac3⟩,
⟨1852,0xf107083641820a804c821c0f2041,46,0x2c081ad1fec2418d588c8931384e408521ad935a03d3cd641ac302563a5c6ae8d40191059ecb4e06b829762b5cb809abd1abc20685ff0cdd276e33e467c0a3d0e78003c66f0cd4148c0d9ca628edf05d83e2c6670d00⟩,
⟨1852,0x7083641820a804c821c0f2041,26,0x7884a412ec6ac448581f61aba6534d619ad935904098813873c0d7052ecd629ac21abe53141760a4619a80d9c0078a3d⟩,
⟨1852,0x3841b20c104c821c0f2041,66,0xbc017f4053c6a649001a8934e668a424914e529c45390059070c1cc603247bb07280948526058816f435622438d5c0d5d312c6270c9a191a31306b0c8521ad91e9c6b2066f9026204e44c4b0a89830e7833e067c8a3d0024003c35c14a829765c047c58cce1a006b14d610d5f298a0bb0857881a148c335066e8367⟩,
⟨1852,0x1c20d906082640f2041,29,0xba2329a2e8483d90ab35b2409cd681ac835863574d1b10d3219e1cf066f0cdd19a852ec5708ad71f1633386800d5e298a0bb08578367⟩,
⟨2621,0xd7b6b23537a6c133847823810007e83c81e20e106b03501820bf058026412203e01e008003e01d,23,0x39d40c384581bd038a824910e422de4a90b5a168f2cc65c1cb4f14a815ae5c04d6100112f1644b4869940c⟩,
⟨2621,0xfe07883841b20c10580264122041,65,0x145a30ea511c928117d21da6a10cf8977c33c867e4d439a27346a68d8d199a3425764ee451e875d0e503cd08af940c225a52dca5414ca299842bc60d8bfe35966b20c7c107535626ae08ea10d31a945c04c9a193a35b25e2cc4b0798103429181b3907429766b1456b8f8b199c340082e873c3584357ca6282ec⟩,
⟨872,0x7f03c41c20d906082c0132041,72,0x34de57847bb0b5c25106114c2103681cc638a839402dc05b604a005305891f8a22b845c8fd21a863fe41d0007a01dc03f026a0a3d312c1e60a54170115c22b5c7c58cce1a000fbc6af10af10342ff8523036720ba4128d6a107335866b2083a991a329a6b6483a14bb358a6b086af94c535606ac4d5c1037035a242c66e10d30022352839e02ec⟩,
⟨872,0x3c41c20d906082c0132041,48,0x257644dcd4f9aa22f246368b940fd21ff203b807e04d412746260b88036812163370a540ad7215e29181b3905d00226b50839907523a8434cb808f8b199c3400ca69ad920e852ecd629ac21abe5314d581ab13570352839e02ec⟩,
⟨872,0x1c20d906082c0132041,50,0xbca1728353e3f48d19086b035a55cc485989c2f166260b88081c19b01e74814036829505c045708ad71f1633386801acc215e206860d8bfe148c0d9c82e9ab80022434c6a51ad420e641d4ca69ad920e81cf0a5d9ac53584357ca6282ec⟩,
⟨2076,0x1e20e106c8304132041,41,0xed1316350c19780ee01f806b403d090b17c6337081b8ae115ae3e2c6670d00148c0d9c825001121a66b0cd641075329a6b6483a14bb358a6b086af94c509480da0d589ab81a941cf017606b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨871,0xe106c8304132041,67,0x230420f808008e4370c04f02ea0164036c3940e630eba2c407bb123617c844c4a4c090e12166258c4c00fd19b01e74814081c094833e01b4194d32346ac4d6a1ad921a60044d5c1abc3590417483990741a9441d439e0a4617fc306c40d10af06ce6b30d629ac21abe531435c14a829765c045708ad71f16333868002ec⟩,
⟨872,0x1a6c08803c41c20c806082a013208704001e4082020,36,0x1e741d747318e2a08e6658016e02db05a60d3c0520d601abe0bb0bdb93a0123e6b6419101ad06f8023c007890b0a861350d581ab1357045c81b38ad72e023e2c6670d00⟩,
⟨1055,0xd3603f81e20e106082c015009904382000f2041,37,0xd10e503c3c8ef8f7334e067e0bfe949d24140da01908af621540c8856b93a1104c5edca5414b70a8606b41be090b011e003c26a1ab035626ae08b903672e023e2c6670d00⟩,
⟨1055,0x69b01fc0f107083041600a804c821c0f2041,38,0x7b89a7022405ff4a4e91321f6e258c58c8ff901dc03f0d6a994d35b042a88558cde083e52a056b82ec001e40dcbdb93a11216150c26a1ab035626ae08b903672e023e2c6670d00⟩,
⟨872,0xd3603c41c20c806082a013208704001e4082020,25,0x1916069e0da06b002ec27406b6419101ad06f8023c007890b0a861350d581ab1357045c81b38ad72e023e2c6670d00⟩,
⟨1852,0x69b01e20e106082c015009904382000f2041,28,0x1a21ca078791df1ee669c0cfc17fd293a48281b40ad7001e2098bdb94a8296e1350d581ab1357045c81b397011f163338680090b⟩,
⟨2076,0xdd56c8734410007f83841900c105802a013208103c81c00820300148080022005,25,0xe6305b83d9cc8c0ceb3296653405200f131f06b2058c9ad0295052ecb808f8b199c34001b3837c011e6b086af82ec⟩,
⟨2362,0x1bab07f83841820b004c82040f204101800a4022005,25,0x5b60b1250544570fee2ae60e8007e178b329a4290d6c94b729505c045708ad71f1633386800367011e06b45ff0cdd⟩,
⟨1055,0x34d80f107083041600a804c821c0f2041,38,0xc9800cf09e41ca078791df1ee669c0cfc17fd293a482840e093a17fc1cf020f854312162b8456b800f206e4e8041317b7295052dc26a1ab035626ae08b903672e023e2c6670d00⟩,
⟨1852,0x6c030416e0b00548280132087,2,0x8ff91ed⟩,
⟨2076,0x3593ac707f03c41c20c806082a013207902080ec062005,53,0x10a42b5254d85ef07260e5030602030fd701542224d588e8c1f7e3ee42c68ff61ff22e40101812b16da3a5c73e8ae721562d1ca5b94a829762b841b38d5a05d828d851a0a4614f62b5c7c58cce1a006b3cd6a903e31f44130c9a19c733b66b64d681ac8⟩,
⟨2362,0x3c41c20c806082c013208703c8104062029,43,0x55cc87c039b17963bec1a10e7d1f7221bc26a01de12f414880d694b715ae6ac8d5a8a36148c63e8ca69ad935a06b2040e1ac31aba28a46ad02ec22e46b08d5f041f0e780d9cb808f8b199c3400a54000f⟩,
⟨2621,0x19d00e084701fe0d805c02dc14009904380ec04000c,5,0x4070b6c478ca461415⟩,
⟨2076,0x1e20e1064030416009904381e4082031,47,0x101c8a6812826cc5aa892719fa0e5024108df95362d045124ab98a3d014a1350d581ab1121224e8b88081c32686b64d681ac835863574a5b800f35846af820f87fe17c828a46ad02ec22e41cf01b397011f16333868014a8⟩,
⟨2362,0x6eab643ac711803c41b40d80680324110087,5,0x1120302a63e0d631ad0⟩,
⟨2977,0x375626711087c038010007883401820b8058028010007f03c817807c03b,14,0xb3515772d1e5e2cb6b10a4200a2f306090b4515ae5c04ced9ad9⟩,
⟨2076,0xf1070830416009904381e4082031,49,0x10002dac28e082a16aa214833b0bc5957321562e84cea1ad912743c607879a361ee83dc47b99a8634e067eccfc17fd293a4828899081c1452291851b14b723a85edc6ad02ec274045c8d611abe083e1cf01b397011f16333868014a8⟩,
⟨2086,0x1ac9d3704001fc0e106082c015009904801e4082030,37,0x1511283867fc7bb957728285064d3815482918510039307280e745e2c3cf0798104c6ac4484891f15ec337885594b729505c045708ad71f163338680036732c86b64d681ac8⟩,
⟨2977,0x674038214007f83601700b70500264120087040010406e030,6,0x39d09db0e50478ca461ab1⟩,
⟨3208,0x35920f1070830416009904382000f2041,34,0x8e4156c341624104ed949f2ed85a0860195771742242448f94b715ae4750cb21ad935a06b20b880826103845c86ad02ec2f6e1cf01b394a82e023e2c6670d00⟩,
⟨2076,0x1ac907883841820b004c821c0f2041,40,0x28c85c8089b177c257a473cc271442288e67e4d138f4b282a68ccd1a1a322ae63d9cbc590a419ba32204131ad031f46b20a5b91d40e7852a0bdb8d5a05d845c81b397011f163338680081c⟩,
⟨2086,0x1bab11087c038010007f03c41a00c105c02dc1600a003c8178082037,16,0x2cd455dcb47978b16863fe4b6b16d2200a304857b0b4519bc42acced9ad9⟩,
⟨1055,0x7883841820b004c821c0f2041,48,0x20005b5865d905419ba5aa88520cec2f1655cc41319d435b23c6049d0f0f346c3dd07b88f73350c69c0cfd99f82ffa527490511321aba6b0c40e1ac2357c107c9d011722f6e52dc56b82ec23a81cf01b397011f16333868014a8⟩,
⟨2076,0x369dac8d4de9b01c20c1058026412208704001e40e2041,40,0xfa01ce83b78be40e5020783ae90e422ba45806f409fe1c5445bccf819fa257a44b456b91d4358a6ac4d5c0976083e6b085329960336c21b80d6800f12161cf01b3970129503e2c6670d00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨256,0x37540fe07083201820b004c821c0f2041,43,0x400580881f338842a827e194a328e653407884d4103829946b01024296e003cd66897612161cf01b3970129506abcd581ab135703574d618b6319be6b14a5d9ac21abe2b8456b8f8b199c340020f82ec⟩,
⟨256,0xfe07083201820b004c821c0f2041,53,0x34200ec3ee8203955c204628b08af91700f0c1e7826a0c0001f82bd840f858103bc6590ca699340b5c42ac5a09ad902006ac00d689763562242cd5c0d5d35862d8c66f9ac53584357ca5b94bb15c22b5c176000f0e780d9cb808f8b199c3400a54041f⟩,
⟨2076,0x6eab4dd9d107802a0082031,6,0x8121ac212586af84849ab8⟩,
⟨3208,0x33a00e10648304160099048821c082031,30,0xc6c98bf28ba2924bed914f19fe4ba897811431e6a45d08b71400296e475089919f733f26914a4e836733e067e890514a82e023e2c6670d00⟩,
⟨3208,0x37540f007083241820b004c821c082031,15,0x14ec26a101519106ac0d58881c0e780d9cb808f8b199c3400a5414c9⟩,
⟨3209,0x7083241820b004c824410e041,45,0xf602fa25f4899a965e2de85168c6c98bf28ba5f6c8a78cff21c04ba897810e222863cd48b7913c22b845b8a0014b723a81cf089919f9347a6914d351a70293a0d9cd1399f733e067e890514a82e023e2c6670d00⟩,
⟨3210,0x6eab4d810007f03841820b004c821c0f2041,28,0x9f803c426a1aaf356025dc40f9ab112166ae0a5b8ad7001e1cf01b397011f16333868014a819be4e80d6c0c88202a3224080041f⟩,
⟨3392,0xca402000f2071034010406e0300148080022005,2,0x27e00f1⟩,
⟨3418,0x2000e205c02080f807002000e8044018005,5,0x192f32be100427a0128⟩,
⟨3778,0x37adbaace804001fc0e106e830416009904381e408203e,38,0x2a99add1bd055208f007281ab43c3c5708ad719be4e8064410151ff452ec20f9ad4358c6b0840f97011f16333868014b701481350d580c8902006b20d68000f35626af86450367⟩,
⟨3778,0x1bd6dd567402000fe070830417e0b004c821c0f2041,42,0x7e910d613b84dc0731983d1e303dcc7bb8ec221542b5c8ea113234e052741b399e833ee4828a5413a12740322080a8c8902003fe8a5d841f35a86b18d611abe19143090aae169e2e023e2c6670d00⟩,
⟨3778,0xdd567402000fe070830417e0b004c821c0f2041,49,0x5531bd003988f008bc0e501e3027719ba32c8646876109b40eba59a8aae073c299267e090514a835906b406a004d4355e6ac0d58881f2e020d9ca5b8ffa35846af864514bb202a322066f93a01912040020f800f15ae3e2c6670d00⟩,
⟨3778,0x6eab3a010007f03841820b004c821c0f2041,43,0x276c87a0cd32fde4168a2d124e19d85e2cb7b0c032aee3b08a5b94bb15ae47508991a8c293a0d9cd1399f7346c67ec90514a82e023e2c6670d0019be4e8064410151912040020f9ad4358c6b08d5f0c8a⟩,
⟨4073,0x1b4ed916c8753621d0f005c02000f607083601920a004e826410e08003881a00c0030,12,0x2a8061807b88f7324525fe071509fe1bd03d6cd641ac2⟩,
⟨4437,0x369db22d4d84001c20c906082fc13209004382000f20710340104060029,27,0x13506a009e01636209c7f4955c16b82b5cd5a94c933ee4828d38149d29505c041b393a032c066d843701ad001e3e2c6670d00⟩,
⟨3210,0x375410007f03841820b004c821c0f2041,47,0x26c4489909c21541e184cb978b18061e30abb886422aa658043701ad12123b08d6a1ac61ff46b08d5f0c8a296e52ec56b800f0e780d9ca649a3633f64828a5417011f16333868013a119be4e80d680c88202a3224080041f⟩,
⟨3778,0x3753b7ed9083f81f80f003c81c408203701800a4022005,11,0x2c04ce210aa16e66528ca3994d01e225dc5708cdf⟩,
⟨4437,0xdeb6ea769db2107f03f00f207102080dc060020,5,0xcd30f242d1485190aa⟩,
⟨4444,0xdd489282800fc04001fc0f206802080dc060020,5,0x79e17fe2bd85a28ae1⟩,
⟨4445,0x6ea769db2113384041fc0e106082000f20710340104060020,14,0x6110b9c0f3c41505fe909a22b8671ccb211551a002b8456b97b9⟩,
⟨4450,0xe106c033c1920be050027c132087,2,0xab211e4⟩,
⟨4503,0x37559d007f03841820b004c821c0f2041,49,0xfc71f74426871c8e3b141c283ccdd1add0aaa38a88b1082922ba6b50d630ffa35846af84858ec209a86ac0d5894bb15c22b5c007873c06ce5c047c58cce1a0052a09d08cdf27406b60d641ad0191040546448100083e33fcbdc8c8a⟩,
⟨1407,0x6d3b6422670bc81e40d003c01c00c0052005,9,0x57f00f621941a7194a338c671056b81ad⟩,
⟨4576,0x37adbaadd4ed3b64217807f03f01f008003c80e006e029,5,0x94020a82d1485190aa⟩,
⟨3208,0x1baa07f03841820b004c821c0f2041,37,0xfba123c07788f0057f10064574d6a1ac635846af84b689093570465cbdc8c8a202a3220a5d8ae115ae003c39e03672e023e2c6670d00295053249d08cdf27403224080041f⟩,
⟨3210,0x3f819c08003f41e80e106082b413a099,6,0x9a297b426265520a2014a8⟩,
⟨4503,0x19d008e027813809001d8080028005,6,0x4f04d40e506ac02039ab1⟩,
⟨4579,0xdd5e9b84421fc0e004001fc0f007083041600a804c82400f20700340104062005,45,0x5cd0bf43ee8737902031f06b08d5f09093570465c645166a2ab855dc7e590582f162db45ce0ec00b5c2d0ca5b94a82e022b84d02193432b4671c5a28af60ffc2b9c5148ad71f16333868010ab19be4e80d6c9027⟩,
⟨5008,0x369d9d010e85f819c0c906082fc16e096048022010e08003f81d809e03e,11,0x38e87e90c1221ac1dec9b8075d2d3c5570cf413a0⟩,
⟨5008,0xce804001fc0e106082c013208703c81c0082031,60,0x1d4a024c5e60ca60e504290a9b178b2aee4e4081018f81c540290d611abe0a861350d581ab1296e475089919f719be4e80c9a19c733b66b645a28af621562b5c5149ac8204e48a87fc91e319103224d1b19fb353c67e090514c9083e1cf00079a45293a0400a5417011f1633386800367⟩,
⟨4579,0x4001fc0e106082c013208703c81c0082031,26,0xd610976357c2424d5c139023c6003c39e041f299267e0d4f149d06ce68d8cfd920a29505c047c58cce1a0032240800c88⟩,
⟨5008,0x34dc0a804801c4082031,6,0xd581ab109a8242429d892c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4579,0xfe070830416009904381e4082031,36,0x1c7038b060c122a17bc2f307fc90a4168228e8bdc91e3272028a439e14c9348a5274a54170106ce337c9d00c890200107cced9ad9168a2bd88558c8815ae3e2c6670d00⟩,
⟨4349,0x33a010007f03841820b004c821c0f2041,49,0x134521fa4c4caa410a028803fe4b350728173855dc39d0c002f161e783c90798103e6ac4a5b8ae122646a78a4e8367340867e0d1b19fb241452a0b808cdf27403224080041f32c8671cd6c8b4515ec42ac6440ad71f16333868011e3⟩,
⟨5157,0x369fac707801c00cc064,3,0x40807db902b⟩,
⟨4349,0x10007f03841820b004c821c0f2041,54,0x64508272cd45570abb87b720b05e2c5ce0ec0168625aca128fba358424780ef1abe12126ae087e94b715c2003c39e1ab529926a78a4e8367340867e0d1b19fb241452a0b808cdf27403224080041f32c8671cd6c8b4515ec42ac6440ad71f16333868011e3⟩,
⟨5266,0x6f5f645ac7d3702a010007f03e81a40ca05a02c813c07803a01b80c005000c,9,0x9cd1cde22f05f6041b1f86221ccea19db⟩,
⟨5266,0x6b1f3a00fe070830416009904381e40e0041,71,0x59788e4152b13683c6084a88bc1824306028b8fd7116a3ee8a4900a41c546af8485902312ec2f2400791d40e785324cfd99f9341267dc9050cdf2740676c5a28cff19fc2cd87fd94bb10062bcc8520af635b242ac9150ff916826914a4e94a806ce409c20f8829103c5c043cc17b921fa478c6440ad71f16333868004d435606ac46448100⟩,
⟨5272,0xd90eb182fc0f006702a010007f03c81d80d203e,11,0x38e060a0c17208440f84ba897712166af87161ac2⟩,
⟨256,0x7f03841820b004c821c0f2041,50,0x7b917f62a7a37a078c09ff180e38ec7151492103c6af8484890b12ec52609150ffb1ff242903cc0b412f7243f48f18af6168a676ccdd10ab35b2322066f93a0191269c0d22949d29920400a5d8ad70e780d9cb808f8b199c3400a54041f⟩,
⟨3208,0x3755a6dce803841820b004c821c0f2041,47,0x4720ab609db19a62cf87e911cf19d85e2cb7b0c032ae668d8d139a0935a867ec95d9ac6241444c8d610d5d357c2b5c17611d4274033509c81ac035866b20d681015083e45c0b8817ba02001cf01b397011f16333868014a8⟩,
⟨3208,0x1baace803841820b004c821c0f2041,26,0x27e01011216322026a1aaf3560207cd5894b715ae003c39e14a819a8405420f91702e205ee808003672e023e2c6670d00⟩,
⟨3208,0xdd503841820b004c821c0f2041,59,0x428c82a091e12803f4861111cf0afe1e78bc596f618066580432157310dc68d8d139ad433f64aecd63120a22646b084b581ad1aba6af84849ab819104e40d601ac319a86b2080a9ad029762b8456b82ec001e475039e14a8083e4e849d011702e205ee808003672e023e2c6670d00⟩,
⟨2621,0x6eaf6459d007f83841820b004c821c082031,42,0x7b1956c080e37a009400d50e504290a9b178b2ae628f4c7c149d01486b086ae9abe0a8628a4176000f0e7852a0c9a1ad935806b0cd64081f296e1350d581ab122e05c40bdd03672e023e2c6670d00⟩,
⟨2621,0x6eaf6459d007f83841820b004c821c100041,26,0x8e4156c341659784ed949f2ed85a086019573174228f4a5b94a815ae47508b817102f740d9cb808f8b199c3400cb21ad9⟩,
⟨3308,0xe106082c013208704001e40e0041,40,0x2f162e74ab98b3e346c3ee8cfd902312ec4828d6101de1aba6af84849ab8147a6b00d619ac8204e2b8456b82ec001e1cf0a54041f274045c0b8817ba02000d9cb808f8b199c3400d6c8c88⟩,
⟨1281,0x6eaf3a00ff070830416009904382000e2041,33,0x9b12148040cbc583d52ae6272c5fe078c0f222e84280853b09a86ac040f9ab1296e52a05708ad7011e003c8b817102f740d9cb808f8b199c3400cb21ad9⟩,
⟨1937,0x1a6f0708280132048,2,0x6af14a2⟩,
⟨1055,0x70830416009904381e40e0041,35,0xd384bb090b35840e6c6ae8d5f257a4820cfc9a342ae65e2c8521ac319ba2918d640cec204e2b5c17611d40e780d9cb808f8b199c3400a54041f02006534d6c8c88⟩,
⟨256,0x3841820b004c821c0f2041,46,0xd1b086433f61edc9050ec010d807d845808b81f542e6cd61886510d607784b581ad129224249c8050119a8107cce39964329a45c0d6c97102f743220080073c29765c045708ad71f16333868003670f220bb0a54000f⟩,
⟨872,0x6a733a00f1070832018209904382000f2041,22,0x9c614f4103c20a4b3183681aba52dca5402ec06ce4750b808f8b199c34009db8cf82c2a5a70b3d8100⟩,
⟨209,0x37559d0078838418209904382000f2041,41,0x181125684774a20072801a2242cd5f1ac212743c3c7b88f7334e05ff4a4e913206d01290d5886b8296e52a056b8367001e4750b808f8b199c340067d0cf827404edcb0a967b02006b0cd641ad0⟩,
⟨1055,0x1baad90e9b42000f1070836016e0a004c821c0c0048,12,0x1ee269c049d17fd293a44c8d610d5d357c6b0cd641ad0⟩,
⟨1281,0x1baa07f038418209904381e40e0041,42,0x8900f7134e05ff4a4e91321f6e258c58c8ff910d203f0ca690aa19bc12900d680d13562242cd5c041f2c2a6b5480a9ad80d7052a056b97011f16333868002ec06ce003c5360cfa27424e809db8100⟩,
⟨2977,0x6eaf3440fe07883841820b104c8200082020,22,0xa0c939328801ca039d079e0f3052a0570836714d84edccb21ad915ec42ac56b8f8b199c3400b4e167b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3208,0xdd5e7401fc0f107083201820a804c821c0f2041,29,0x138c29e820784148ba11208247cd6183682cf65a70a5b8ad706ce1e4417614a823a85c047c58cce1a0029b09db8cf8020033788559ab1⟩,
⟨3208,0x67401fc0e1064030415009904381e40e0041,32,0x1f825dc4858d5d207c6b0c82518f816c6409c64414bb15c22b5c7c58cce1a00003c9d013b7329a6b6466f10ab0a021290d5881000d706b086af82ec⟩,
⟨3308,0x37579d008003f81c20d8054826410e080030010406e030010004401c00c,15,0x552079c87281cc61ce81f8879e0f302b84c8d196435b22bd88559ab1⟩,
⟨3208,0x33a00fe070832018209904381e40e0041,57,0x138c29e820784148cec09240a78c5f96f422226878b2e1a27014863e07fc99fa33ee6a305b1902719a047fca4c95fb2bfa44c4b0a8c883584357ca5b94a829762b8456b82ec06ce4750b808f8b199c3400009000f14d84edc67d0cf919f03378855850109486ac408006b8⟩,
⟨2977,0xdd5e7404580fe07883841820b104c821c100041,17,0x138c29e8207841496dc174252dca54036723a85c047c58cce1a004edc67c1ab1⟩,
⟨3280,0x6eaf3441e00ce06302000fe07083601920b10500264120080030010406e020,14,0x99793131eb65100394073a0f3c1e605708a6c32c86b6457b10ab⟩,
⟨4349,0x37afa4007803841b40c906082a013e09d04c821c0fe07903801a40c8041,47,0x124823109bf228c47207eb88b5121461387dd097620464774a4c14b723a829b067c13a033b633785a28af615ae6824cfb916219f24c549978f5b19f469c0a4e836733c84edc0801a0433f04828a5417011f1633386800ff9⟩,
⟨2977,0x19d007f038418209904381e40e0041,53,0x161021fa2f107e18bde197632f082a0b4321483c3c9899315265e53d07ad938c28802078414882019a02e84d0219e434e067e4cfd99f8293a48286441ab1296e2b5c1b3879105d852a08ea17011f16333868013b719f433e008019d435b233788558501⟩,
⟨3208,0x19d1070832018209904382000f2041,19,0x247cd6189091aba338056b97011f16333868003670f220bb0a540a6c276e33e80801ab8⟩,
⟨4349,0x1bd7d3767444600f107083601920c1058828011008704001e40c0041,21,0x112030223ed80ef0869035a3dc448497fd2c2a2b5c7c58d00001e29b067d194d35846af8d5c1a70⟩,
⟨4579,0x6f5f69db21133830410007902080c0052005,6,0x7dd01de10d206b456b994d⟩,
⟨1281,0x7f038418209904381e40e0041,73,0x14e331284df4bc20f772cde5f64c3617f626e0449cae712ec25e00a8491511112de84b5c93790162bf657f4926090d1212478c81f104a31f0408c81390fd343c67a0d4f1a9834f669c0d2299fa33f067dca4e920a22643220d611abe35702e8466f10ab35b21404a5b97011f16333868003670f220bb0a540012001e29b067d0cf919f04e809db8100⟩,
⟨2977,0x6eab3a00fe070832018209904381e4082029,60,0x1e704d209ce983d262a3aec7b98f7734da6960d020b012a9067e4cfd19f833882078410050f21546528ca38d4023c6040476114b729502b5c1b3800f23a85c047c58cce1a0029b067d0cf827424e809db903719a86b60d6804a402001ae0d579ab0356235807f61ac21abe0bb028094bb⟩,
⟨2834,0x6b1f53826712503f819007f03c81d80e4071034010406002000e8044018005,19,0x3f686050fac33aa0ff87e5996032bc2db45ce04f307f82c48094073a15c2335057b0ad7⟩,
⟨2834,0xda76c8b3440fe07083201820bb054826410e07f03c81a0082020,53,0x1155338e3d685ce150920aa2c409c614400e502c485708ad714d833e867c13a127404edc66a050135866b080520d5f05d8003cd6404a40d70413c8989a70353c5264cfd905a28b4689ccfb91ff06ce52a08ea124c19f20400b7a17011f16333868014b7⟩,
⟨3930,0x19d007083041760b104c821c082021,14,0x9c614f4103c20a4a5b94a806ce4750b808f8b199c34009db8cf8⟩,
⟨2834,0x37559d007f03841900c104c821c0f2041,57,0x1101bd03ce42a98e6307e264d0c8d10aa16243d6824902a12fde5168d1399fa33ee6a30b7a11ff29324930487090b17423fb00521ac21aba35806af94b7295052ec176036723a85c047c58cce1a0000480078a6c19f433e49d093b70a026b0cd641ad009486ac408006b8⟩,
⟨2977,0xdd489281fc07f03c81c80e206802080dc06002000e8044018005,19,0x3f686050fac33aa0ff87e5996032bc2db45ce078d09e60ff0094073a15c233505a28af6⟩,
⟨2977,0xda76b2334419c0c603f81c20c906082c415009903f81e40e40710340104040005,32,0x19a64570989932f1eb651003940ba101486af84858d4014d833e89d093a0276e335025206b8355e6ac0d38149d29505c041b38b4515ae3e2c6670d00⟩,
⟨2977,0xdd56b1f3a00fe070830415009904381fc0f2041,54,0xcdd0a0c35ba3f48731971e247e4a147b2186026264c509978f5b28802078414882017426b50c7c0fec20966b18a5b94bb15c22b5c00791d414d833e867c13a0276e040066a050135906b40d589a70293a0d9ccf21a0433f0482858914a82e023e2c6670d00⟩,
⟨3778,0x6dfb3a00fe070832418209904381e4082029,36,0x265e4c4c7ad9440103c3500761096b15ae003c5360cfa27424e809db903719a8140425201000d706abcd581ab134e052741b399e4340867e090514a82e023e2c6670d00⟩,
⟨5266,0x6f5f591a9bd3767404ce24a07083601920be054028013209004381e40e40710340164082030010007402200c,30,0x71c88931f5c3f2c71503f91a622e708b1070c07f03a304580c2213b6032427700cf09e804a039d170115c2003cc9a19c70f18335056b9964⟩,
⟨5812,0x1ac8d4d878033818c08003f81c20d806482c414009d04c824010007e03881a00c0011,9,0xa020aa64c4c6f4132f1eb6510053613a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2977,0x37559d007f03841820a804c821c0f2041,50,0xa490728103c5ad058799c721546b505d08fec20966b180521ac2357c242ca5d8ad70f220bb00078a6c19f433e49d093a0276e33502809ac835a01290d5881000d7069c0a4e836733c86810cfc120a29505c047c58cce1a003b085891ad8⟩,
⟨2834,0x1baace803f81c20c104c821c0f2041,60,0x29c662509be97841eee59bcc3617d22fec57389b8112705424bb097812d72454444493796392de85174b0815fb2bfa49305d09a1e33d06a78d4c1a7b34e06914d1e99f933f467e0cfb949d241444c858914b729500d9c8ea17011f1633386800012001e4edc67d0cf919f0040081b8501⟩,
⟨2977,0x1baace885001f007f03c81c408203701800a4040005,21,0x194a10ca67101d58b9c0b601edc3c3019c15c2023c66a0fec35a86b18d611abe357006b45a28af6⟩,
⟨2977,0x3755ba9d90e7444ce0fe07c03040f207102080c0052005,30,0x7378c0a16283f687dd0fcb16da2e70651057f10062e8457b0b4533ae6580855086e23c606b45708ad719a86b407f61ad4358c6b08d5f1ab8⟩,
⟨2834,0xdd503f81c20c104c821c0f2041,73,0x3da14045e105ce0de82cde3f2cbe917f61cc6573882d0fbe25d84bc096b922222225bd05f2126f1ab657ec926090d12122e84d6a1a1e31f03fb08259ac6353c69ecd229a3d33f46b08a4e920a22646af86441ab816246b20d6814b729765c045708ad71f16333868003670f220bb0a54008f001e29b067d0cf919f04e849d013b7020040dc66a0501⟩,
⟨3778,0x6eaf4db9a207f03841820b104c81e40e2041,43,0x323482a10a41e1e4c4c98a8de8265e3d6c6ae9ac316c66b08d5f14bb05d84edc67d103719a86750d380726282852dccf2941928801ca027984a40d702bd8cb21ad921562b8456b8f8b199c34001b394a8⟩,
⟨1267,0xce803f81c20c104c821c0f2041,46,0xa8415ce2a90237c3cc145d1eb44930487090b1d8467dcd4f138c0c621c9839404f302021290d5886b8296e52a05708367001e4750b808a6c276e33e867c8cf802001404ca6996435b22bd88558b1215ae3e2c6670d00⟩,
⟨3778,0x7f038418209904381e4082029,60,0x319e59d0b3f922a2f0a5e207151095180e2c607528620331a41607d50b9c1d802e6c5a1886f123c07784b581ad0d700bb00078a6c19f433e008019c733b66b645a28af621562c48d229a7b353c527464414a82e020d9c5b19ac2357c6ae027994bb19a82b8456b8f8b199c340081b8501⟩,
⟨1267,0x3f81c20c104c821c0f2041,56,0x1e303ddc60397d22fec38a897612f024544444937963928ba49304848ec2343c2d8cd381a45347a67e8cfb9ac2293a48288991abe19106ae02798af6168a676c8559ad91624335081b8501296e52ec5708ad706ce1e4417614a823a85c047c58cce1a0033e867c8100⟩,
⟨1281,0xdd566882000ff07083201820be05d82a013209004081e40e004101800a4022005,33,0x1a9f34d65e4c7ba18473088398c71502e105b65dd0c8c0ceb329665341d280a4163235806af94a829763338176036727406b20d681ab0202a20681be008f⟩,
⟨209,0x1baace8038418209904381e40e0041,54,0x394139309e433acc8b191a05b638b0050984412743dd07b89a7033f25ff4a4e920a226414041be0bfe1034242cb3180d1083e59ecb4e1615202a52a0a5d8ae115ae0bb01b391d42e023e2c6670d00011e003c5360cfa19f24e809db84f309486ac408006b8⟩,
⟨1281,0x37559d007083201820a804c821c0f2041,52,0x1ea24e7491b9a6d34b068249c60ced2ad867e4cfd19f7103c20a4410050f1a803fb04859ac21aba357ca5b94a829762b5c1760367001e4750b808f8b199c340053613b719f433e467c04f335866b20d6804a402001ae0d579ab0356240dc66a00d1⟩,
⟨2134,0x19d0070832418209904381e4082021,28,0x30be5c80aa008561eee510091e956c103c20a441014b723a84edc67d0cf8020013cccfc920a34e05274a5417011f1633386800367⟩,
⟨2834,0x3290079038810406e0300148080022005,3,0x35004b58cd4⟩,
⟨3208,0x6d3b643ac8d4d89281c20d106482000e206802080dc06002000e8044018005,21,0x6dd0e181e3006d80c90804658cc8c192f325066e4cdc19b5336827f86f40e2a2fec5fe07318128⟩,
⟨2934,0x1baad37674049410007f83e01c20d806482f81500a004c824010e0790388180082030010007402200c,41,0x3fe1d32276c5bb18662ad8428c7ba0f751910524858783fc02501ce857093a127406b2066a19f8241469c0a4e970120963fb0c7c1ad035a86b18d611abe12162c48d579ab03562003c56b8f8b⟩,
⟨1281,0x1baace803841820a804c821c0f2041,56,0x30be5c28a8f931419dc4cbc7ab0f5b27181ca05bb18f801486b08d5f090b16242158d0219e435486a60d3819f8293a482828094b729762b5c1b3879105d852a000791d42e023e2c6670d0014d84edc67d0cf919f013ccd641ad00948040035c1aaf35606ac481b80d1⟩,
⟨209,0xdd567401c20c104c821c0f2041,46,0xa708f5630be5108a1018d12e405fd0a2d11cf2c765bd096b9a1e2cb851748e49a2733f467e0cfb9a7634e047fca4c95fb2bfa44c49260501206e0344a5b94a829760d9c8ea17011f1633386800cfa19f233e008004f3⟩,
⟨1281,0x66881820b103c81c40820370148080030005,5,0xb12355e1290d580a6c⟩,
⟨2934,0x369db21d646a6c46017008003fc1e40e106c032417c0a004f826410e08003881a00c0030,6,0x4ff0de81c543d8c8b1156c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1281,0x1baa070830413208703c8104052020,59,0x27507150a0f2ff0398c79b90a313142ff44d3879e0ede1d6c280878c0d702b8456b9ab50f224e848f1996016ec66d843701ad001e6b50d6318f81fd833a4d6114bb293a409820f97011f1634006ae82ec35866af8d5c00d135906b4027993a0276e33e467d0a6c02000d9c66714a8⟩,
⟨1055,0xdd5038418209904381e4082029,57,0x131430c05c809978f561fd23d6c9c608270a022dd8cdb086e035a52dcd5a8791001e47505360cf919f013cc6748fec204c107c67d13a0276e0400a5d98f833ee69c0a4e836735a86b18d611abe33c86810cfc120a1aba6ae006882ec35866b20d6814a82e023e2c6670d00⟩,
⟨209,0x6ea81c20c104c821c0f2041,31,0x4b5c8e48d5b2498242420f9a1e33f467dca4e920a22643574d5c00d135866b20d6814b706ce1e4417614a823a85c047c58cce1a0033e408004f3⟩,
⟨872,0x67401c20c8060826410e08003c81c0082029,20,0x6d0408cd6191e3123e2b5cb808f8b199c34000078a6c27404edc0801ad901a26b086af82ec⟩,
⟨1055,0xd6484700b20410100074022005,4,0xe020324067873a⟩,
⟨1281,0xdd5e7401e20e106082ec16209d04c8258100041,22,0x5fe90a413b64e4ca7a141927185100a5b94a815ae3e2c6670d0006ce29b09db8cf832c86b64b4e167b⟩,
⟨872,0x67401c20c806082a013208704001e40e0041,48,0x17203a5c61103f80f3c107c27701280e741ca02808f5a17c82410b3d969c204e3af08261ac8014a6b0c6ae890b06d02b8456b83670f220bb0a54000f23a85c047c58cce1a0029b09db993432c8671cd6c80d109486ac408006b8⟩,
⟨1281,0x35379a2070830413208704081e4082029,41,0xf75237e398c2db02dc0b1202904570fb612c625e87f703a006f821a407e01ad296e52a05708ad71f1633386800367011e003c53604f332346534d6c84a402001ae0d61081a17fc429066e80d1⟩,
⟨2934,0xd64847009a03c0100074018005,2,0x4a8128⟩,
⟨872,0x33a00e1064030415009904381e40e0041,36,0x28324e4ca20072816ec37a4678167b2d38409cd6400a5358635744858501214833745ff081a06d0357ca5402ec06ce003c9db8cf809e664d0d6c80d109486ac408006b8⟩,
⟨1281,0x674049419e0a004701fe0e105f028012c090040010406e0300100074022005,6,0xa2a156c0e18276c064873a⟩,
⟨3309,0x19d0070832418209904382000f2041,52,0x30be5c2c91e956c13b62ff4a8f90a426284c4c9978f561eb64e30a2007280a0252dc56b800f23a829b09db8cfa19f233e0279993432c86b6406884a43562040035c085634e06a60d52149d06ce6824cfb99e4340867e090514a82e023e2c6670d00⟩,
⟨3312,0xdeb899c1fe0fd070832417c0b8050026410e08103c818008203c01800a4040011,23,0xb7073180a61e6e1624a2e88ae11723fb81d0037c01f806b45708ad723a8023c007991a329a67dc9051701⟩,
⟨3392,0x6b235379d00f004402000ff07083701b00a004c82581100600180080022005,8,0x1b638a83ae8e63308855b07b98f3f⟩,
⟨3778,0x19a208e03f41c20dd01e0080022005,4,0xe50033caa40f0f⟩,
⟨872,0x19d0070830415009904381e40e0041,39,0x409cd6417fd1a803dcc7611abe121633c08520cdd17fc33b4d380856293a44c81b414b729500d9c00791d42e023e2c6670d0014d833e867c84f3323464d0d6c80d109486ac408006b8⟩,
⟨872,0xce8038418209904381e40e0041,51,0x33c39d0f0f0e50350046f8d5f1ab658ec7ad12d7343c5970a2e91c9359067e8cfb9a70204e47fca4c95fb2bfa44c4926161513060da0a5b94a805d80d9c00791d42e023e2c6670d0014d833e867c84f3323464d0d6c80d109486ac408006b8⟩,
⟨2134,0xcd103fc1fa0f007083041620a804c825808201c,13,0xf5634e033b89c607260e5052dca540cce06ce4edc67d0cf8⟩,
⟨2134,0xce803841820a804c821c0f2041,35,0x107c278085616726b2065f1ac3173c357448594bb15c22b5c17611d42e023e2c6670d0009e664d0ce390370202003c2521ab102001ae0ca69ad901a233b466a0368⟩,
⟨872,0x67401c20c104c821c0f2041,60,0x2f6855205ce98d1319e1ca082d17f40a0251688e78ff91eb45bd096b9a1e2cb84724d139a0933f467dcd4f1a7623fe5264afd95fd2262493042b0ced19a840dc1b404a435621ae0a5b94a829762b8456b8367001e4750b808f8b199c340053613b719f433e408004f332686590d6c80d1⟩,
⟨2134,0x3841900c104c821c0f2041,32,0x1f9616047dc807b10d20d380d69ac3121235747fb0ce029762b5cb808f8b199c34001b3879105d852a00078a6c276e33e8080194d35b20344d5c0368⟩,
⟨3296,0xe1060826410e08103c81a0082029,42,0x81197fd1f743cdc7e5945d0b0222e403d8865069c52dc57091d419f24e809db84f335846af8d5c036833ee482842b14a82e0221a45360100329a6b640d6800f15ae3e2c6670d0019a8429066e80d1⟩,
⟨3296,0x70830413208704081e4082029,28,0x1e6e5ff47db097612c633808520cdd29505c042799ac2357c6ae01b4085610d229b0080194d35b203440d6800f15ae3e2c6670d00⟩,
⟨209,0x38418209904381e4082029,69,0x145c30da6270bda1788200028387318ebb1e6e41603100ec0173a21b0cc688b811723ea8437886517363ed8811897603bc478c87e8ce010d206b435c14b729762b8456b879105d8003c8ea0a6c19f433e467c13a0276e0400279994d3374671cd6c80d135846af8d5c0368226467dc9051a9e293a2158a5417011f1633386800367⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨209,0x1c20c104c821c0f2041,26,0xb1c92d728ba4724926090901a26878cfd19f7241444c842b036809e633e408014b70f220bb0a5411d42e023e2c6670d00⟩,
⟨256,0x33a00e106403041600a804c821c100041,38,0x191037c0a44135040f91722f6e404c3e194b715ae023cd581ab120946b508388d4e2e023e2c6670d0006ce6b6483a1ac53584357c0d6890b1aba0bb0d619ac820ea0344a5d800f⟩,
⟨872,0x67401fc0e106403041600990438204082029,51,0x4a0394058908f03f1445702d31a863fe407700a407400df01d184d42f1645c83cc078e19ac42ac5708ad7011e6b20d581ab11a9c5c047c58cce1a000d9c825107532346534d6c9074358a6b086af82ec297603440d6800f215e20685ff0a46⟩,
⟨256,0x19d007083201820b0054026410e041,62,0xa0b924a0b6c5ca02c48e2a1f8a3f4845708b905b6350c4b90ff901dc03f405203a006f80e8c26a11702e200da05230bfe103442bc08014b729502b8456b808f35606ac48251ad420e23538b808f8b199c34001b3991a329a6b6483a1ac53584357c0d6890b1aba0bb0d619ac820ea0344a5d800f⟩,
⟨256,0xce803841900c1054026410e041,46,0x4cf89bf01da59ecb4e032f1a8625c807700fd06f80e8c2520a6c020006b448586b815c22b5c047800f35626af06ae9ac33590412883a9ad420e23538b808f8b199c34001b3994d35b241d0d629ac21abe0bb0a5d80d1⟩,
⟨872,0x37579d011487d82000fe07c03dc1c20d805b82a41320870400180082037018008002200c,6,0x15084922fde33b0009000f⟩,
⟨872,0xce803841900c104c821c100041,51,0x1ca046f850123920da056b8d4e32686590d6c9074358a6b0831b1a8c293267e85360cfa1eb4682405204a40d70003cd588d5f23945bd048709831aba0bb0d619ac820ea0344a5d91d419f21cf0d1399f723fe0400b808f8b199c34001b394a8⟩,
⟨256,0x67401c20c8060826410e041,44,0x1a803b083c70cd817fc0da07ad04a419f429b0d381013121c1cf0a4c8cdc2262260c080193432346b6483a1ac5358435746af86b829502b5c1760367001e4750b808f8b199c3400d619ac820ea0344a5d9ab1⟩,
⟨872,0x19d007083041600a804c821c082031,39,0x10180940f0f0e503dcc05211df2ffa5edcd5f10130a864e403c882ec001e6b2083a99f8241469c0a4e94a82e023e2c6670d0006ce1350d581ab132686b6483a13a019120400a5d80d1⟩,
⟨1144,0x1bd7cd1038419c0c104c821c10004101800a4040011,20,0x5b638a80521abe06442b5cb808f8b199c34001b39ac820ea0344a5d991a035a0df0047800f⟩,
⟨1144,0x33a00e106082c01320870400104060029,40,0x1c7638b060b904a12d2404cbdb881f08f048a87fc83a3296e023c0079a45293a52a0b80836709a86ac0d58994d33b66b6457b10ab147a41d483a13a019120400a5d80d115ae3e2c6670d00⟩,
⟨1267,0x37579a20f007003380fe07083041600990400104060020,24,0x290a3d58a4897070e5055dc39d178b2f721e783cc14b729505c04570836732c86b6457b10ab15ae3e2c6670d00⟩,
⟨1144,0x19d007083041600a804c821c100041,56,0x23ba3d54bfb141b1bd03fe44ff8a061c76155471510a4202651008b117b919fc33fcbdb881e1052207c2799abe121611e08558a3d296e6b2083a9a70293a0d9cd0219f8346c67ec90514a82e023e2c6670d0009a86ac0d5899ba35b241d09d00c89020052ec0688368⟩,
⟨1267,0x6c873441e008003f81f00e106c032414007803001040780370180080022005,8,0x1ee65ff4761078e0f3064d0d6c9074⟩,
⟨872,0xce803841820b0054026410e041,40,0x1ee63c3cbfe80cf20261ca066c15362f1655cc2798bfe103442bc23c036832686b6483a04d427403224a5d8ad7001e0344d581ab134e052741b39a3633f6482808014a82e023e2c6670d00⟩,
⟨1144,0x19d007083041620990438200082020,54,0xc2f970b247a55b04ed8bfd2a3e429098a1313265e3d587ad938c28801ca02808cd0296e2b5c00791d434e06a60d52149d06ce6824cfb99e4340867e0905010029505c047c58cce1a0029b067d0cf919f01290d5886b832686590d6c907427404edca5d80d1⟩,
⟨1281,0x2f808003e81cc0b803c,3,0x2fd08211040⟩,
⟨1987,0x364212807c01c80e204101b80a402200a,2,0x4b483a3⟩,
⟨2078,0xce803841820a804c821c100041,72,0x1fa4282cb8f123f250a6b50702855530c041cc6f40e2a35846af848587c30a024290787931426264c54809932f2db83d6ca2011621eb420784148820100611e0a5b8ad723a8023c0079ac820ea67ecd38149d06ce6790d0219f824140400a5417011f1633386800a6c19f433e467c04a435621ae0ca699ba33a86b6483a13a0276e0da0a5d80d1⟩,
⟨2079,0x11804001e40e807083601a00c9050022010e060,3,0x44807b89a70⟩,
⟨228,0x25011008003841920c105f026410e04101800a4040011,31,0x25c882500e42ffa398c40f945d11723fe41d003a3035a52dc5708ad723a8023c007907501a252ec899149d06ce67dc90514a82e023e2c6670d00⟩,
⟨228,0x67401c20c1054026410e041,61,0x170a2a3e3d7080993140e481ca066c132f019e3b080880f0f31f03500d611abe121603902798bfe10342078ca6993432346b6483a13a0094833e067c8cfa276e29b01b406b815ae003c8ea1ac820ea0344a5d9ab1226469c0d4c1aa4293a0d9ccf21a0433f0482808014a82e023e2c6670d00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨228,0x33a00e1060826410e041,41,0x11c909e64b5c5ff163908f051747ad04a419f233e853616100e7849306a880e4343c69c0cfc99fa33ee5274905113202006ac435c14b7295052ec56b82ec06ce003c8ea17011f16333868000d1⟩,
⟨256,0xdbe6c844600f107083601920c1050022010e060,7,0x44807b898152ffa5edcc7f9a70⟩,
⟨872,0x1c20c1058026410e041,68,0x1914209c3c7166a2ab855ccabb90582f165ee42c68bc72148262843e0423010801ec03b0fba069c21ac0dd9390130206b44848c890e7852dc5708ad7356a1e440079ad4353c6810cfc1a3633f64828ca69ad920e8404c080149d2e023e2c68011321aba0bb0d619ac820ea41c81b38cce295052ec0689ac535846af8d5c00e4⟩,
⟨1144,0x1c20c1054026410e041,79,0x48b0b94186628b85d94c3698962f105ed082c167f0b1a2f90a5790a413144e0443e042321ac22e4042007b00ec3ee87e90865069c21ac0dd8981035a2424a5b8ae115ae1e4400791d435a863fccfb99f835306a78d1219fa24146534d6c907420260400a4e97011f1634008990d5d05d86b0cd64107520e40d9c66714a829760344d629ac2357c6ae00720a6c19f433e467c0368⟩,
⟨209,0xe1060826410e041,59,0x301c78c0cd615ec3ddc85597d22fec5ca082d0e2a317e4bb040f92bf245444449379060249811e067d036820260400ced9ad9343c41d0d381a45347a67e8d62949d241444c8d6118ff1aba6af88391ab801c86b0cd64107501a24750a5b94a829762b5cb808f8b199c34001760367⟩,
⟨228,0x1ac9d3709282000f807083601900a8050026410c060020808003e01d,52,0xbe016e819685ac0da60e6c2b88a2b258e3c60787891f1ee23dd07b9907b2818134c81183a312923fd8475170115c26ac8d5a83ef346c433ccfb9a6b21966b08d5f10d335626ac0d5790d1359c41d4c9a193a329a6b64d681ac80e741dbc56b8f8b⟩,
⟨228,0x1c20c806082c0132041,52,0x2f1655dc852107c19ba278029904ed09a63218072075b10681c9c85f8b52296e5c041b39ab2356a1e44a541a1f346c433ccfb90cb35626ac0d5790d120ea52ec5af9ad5207c4130c7d0ad71f163338680196435b26b40d641ac31aba0bb086980d1⟩,
⟨228,0xe10640304132041,66,0xc3d970b30c23d58a7314ad2ee84c1cb7a0b63197c6b68486890919a80e8c8138ff31744134c67c0cf9276e29b00721964329a2d7cd6a9ad9207c41d4d68104c31f46b20d618d5d296e52ecb808ae115ae3e2c6670d0006ce6ac8d5a83ef0f220bb0a541aa3219e67dcd3590cb35846af88699ab135606abc86880d1⟩,
⟨872,0x7083041600a804c81e4082031,35,0x2d0c4bb10262f725edcabb957316a0512495e93a225f8291c52d14b715ae5c047c58cce1a000d9cd1b10cf33ee432cd629ac2357c434c07208ea01a21e4417614a8⟩,
⟨1144,0x6ea82000f10708304132041014808003e01d,39,0x6782b3325e64d4ca419470746132c78c0f0f1ee23dd07b997fd06ce6ac8d5a83ef0f220bb0a541a6b2196039039d076f15ae3e2c6670d0012f852ecc7c1ad035846af886980d1⟩,
⟨1144,0x6ea82000e1060827813809903c8104060029,33,0x8801f5821b848e996013c033a4813047835a86b1882594bb15ae3e2c6670d00358a6b08d5f10d30e4e6ac841a075b35606abc86880d1356a1e4417614a8⟩,
⟨1267,0x100070830416009903c8104060029,29,0x178b2aee429083e0cdd13c06590d6c8478217e2d48a5b8ad72e023e2c6670d0006ce6ad43c882ec29506abc8689a36219e67dc86580d1⟩,
⟨2078,0x19bacbb86601c20d806482e016e0a004c8244082021,6,0x41a146b28804af49d112fc⟩,
⟨872,0x3841820b005402640f2041,46,0xce211e0329465341d184d3103c4574d6a1026358c2d0c4bb17b92f745edc85784f306d052dca5d970115c22b5c7c58cce1a000d9cd591ab507de6abc86899f721966b34d629ac2357c434c07208ea01a21e4417614a8⟩,
⟨1267,0x8003841820a804c81e0082031,22,0x7b890b82800404c5238a5a199c0d9c3c882ec295069ac8659ac501c863e083a94bb35846af886980d1⟩,
⟨691,0x2000f10708304132078020808003e01d,38,0x2b3019e132c78c0f0f1ee23dd07b997fd06ce6ac8d5a83ef0f220bb0a541a6b21960390c7c1075326864e8d6c907429766b14d611abe21a6034439d076f15ae3e2c6670d00⟩,
⟨1267,0x4001c20c105802a0132041,44,0x2f1655cc66c079d20260acc4f004f30ede1ce83ad88340e4e42fc5a9170115c22b5c7c58cce1a000d9cd591ab50f220bb0a541a36219e67dc8659ab0355e4344cb21ad920e80da0a5d9ac535846af886980d1⟩,
⟨872,0x1c20c105802a0132041,39,0xe6cd6d034e14b4260480997b7215e13cccb2194d35b26b5083a107320ea0da047514b729762b5cb808f8b199c34001b39ab50f220bb0a541aaf21a267dc8659ac535846af886980d1⟩,
⟨872,0xe106082c0132041,19,0x4b58a231474256e4af49820368296e52a07c58cce1a000d9cd0f90cf33ee432c06880e4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1267,0x3755a6e07f03e01e20e105882b81580a8050024010c08003c810406e020,28,0xf964e4c57b11e021544334d669ac5069a0df05360ae135a86b18d611abe21a66534ce2194a074625f047504d321a26ac8d5a83ef⟩,
⟨1144,0x1baa07f83c41c20c104c81e4082029,22,0x7ae047830f655b08680a6c1ee85ff40720cce19f40da01b39a6b219652a0c7c1ad035846af886980d1⟩,
⟨1267,0x1baad3703f81f00f107082c415c0ac054028012008604001e4082037,26,0x39384f0272613cc8f00ae1219a6abcd669ac535a86b18d611abe21a66534ce2194a074625f047504d321a26ac8d5a83ef⟩,
⟨1144,0xdd503c41c20c105402640f2041,31,0x337827990aa08f065341d1897c29762b5c7c58cce1a000fbcd669ac535846af886984d3276e4344d591ab511d403443c882ec29505a70b3d8368⟩,
⟨1267,0x1a6ece885002500b7040010407403701800a4040008,6,0x4ca879e10fc22181900ae1⟩,
⟨2080,0x66eb2ee23008003c81e20e106f83601920a00300104042011,8,0x1eb8559c393875b09e013e0d591ab0⟩,
⟨1144,0x3c41c20c105402640f2041,52,0x30be61ec7b590ab2148337866e84f310401474ca69ad908f03dc47ba0be42ffa5b7cb80836721a069ac8659ac2357c434cd589ab0355e039067d034d06f80fbc26993b721a26ac8d5a94bb14d80da047500d10f220bb0a540ae115ae3e2c6670d00⟩,
⟨2080,0x6eab69db210bc05001f008003f81e40b204101b80c0052020,5,0x7b712802bd85a28ae1⟩,
⟨734,0x6b234dc14008803fc17c0b70540280138099048021810007102080dc060020,22,0x21b099505bc51ac3e589e00e4e2b84d0510cc357c434cd589ab0355e0df047503ef09a64344d591ab5⟩,
⟨1995,0xd916b1c4481e00ce066031810007083601920bc05c02dc1620a004e8264120060,9,0x1860263451b89978f5628203d6c9c41440⟩,
⟨734,0x1c20c105402640f2041,58,0x85502de0f0c13c039d07270f966b20674902635a06460d6c994b329a0e8c4bb0478296e5c041b390cd355e678ccfb9a0334d6432cd669ac535846af886980e419f433e467c034d06f80fbc26993b721a26ac8d5a94bb14d80da047500d10f220bb0a540ae115ae3e2c6670d00⟩,
⟨691,0xe106082a0132041,55,0x51407b0946b0eb60acc80987c309e065343939ad90f964128834907420ea0b7847514b729762b5cb808f8b199c34001b383ef219a4340d4890cf33c667dcd019a6b21966ac0d579ac535846af886980e419f433e026993b706d043440689ab2356a1e4417614a8⟩,
⟨209,0x708304132041,40,0xd901c30a7318f6313658eca20146b258a4adc95e96f4260858441598cf819f20da00721ab135606800cfb9a1f355e434086710cb219e4344068879106ce0bb0b808f8b199c3400a5b94a8⟩,
⟨228,0x6c8b58e10007083641a00a004c824410e040,20,0x186868dccf399f234d669c0d5c8f76356e5468c4f8f4e2a2c53b87d28c7735806b0cd6414cc⟩,
⟨691,0x6c881e20e106c83041740b00540264122087,30,0xb6916a42bec5a54c6e18d418b83160d3b185f21b63118c4f9ab8357c6b0807210e3281844b4a5b94a8297653b863b80d12f6e5314a6514cc⟩,
⟨734,0x36459771258364132060,11,0x6af8d611ab81e9c6ac4c4e9ab0356a6b00d619ac8⟩,
⟨748,0x6c881e20e106c83041600a804c821c062029,16,0x1e9c627cd6105210a4813501598a6935806b0cd640bdb05bc3e9463b80d1⟩,
⟨691,0x36440f107083641820b00540264122087,11,0x6af8d5c1ac22eec0390159940c295031dc06897b7⟩,
⟨871,0x6eab58e266125836419009903c81c00c00300148044010005,22,0x716854a1b8a01bc08a0d5d32e46ae0ca5951d313e3bec0789ad41e9c259cd6314ee35866b20d680edf⟩,
⟨871,0xdd509981e20e106c83041600a804c821c0f2029,41,0x48a05aa02b81b9854a307838b46e2811431ec6460cb9185c329631b4c4f8952039a6ae06af9abe35840d9c03d04d405660bb016f14cc2994531476f94b71f4a31dc068800f206e6b0cd641ad0⟩,
⟨872,0x7883841b00c10580264122087,15,0x453095212bd33e267e4d1b1a3418b045a8a06112d296e52a006897b7⟩,
⟨1144,0xd3765dc4cc0f207883841b00c105d02c0132087,46,0x99098a5265a3d5c7bb955730a460b0ab393531ec86168896152034de6988cf219fd34124c04a2111e921f05230d1b9a35346c68ccd19149f283267e4a4d0c5a35626274d5814b7295053b87d28c7701a25edcd5a8368⟩,
⟨1987,0x1b4ed6469b73a00f207883841b00c1058026410e07901b80c4052011,33,0x22d1f7435740488342226416d8ca490f828320f50a4d00a418da2f9cc4f9ab1296e52a0bdb81ad001e6b0c9d003680a480df01f306ca18ee034428e051a⟩,
⟨1987,0x3755ac713303c41c20c105802a013208703c80dc062029,34,0x7b20be128845230d1b9419210e526862d06fa17ca14843e1854309a811e0d6a18f8358c52dca5406ca1f4a5edcd5a9ac035866b201b4036714d231dc0689ad0⟩,
⟨1987,0x1baa13303c41c20c105802a013208703c80dc062029,10,0xd581ab109a86ae02921abe35841f0c1b40367⟩,
⟨1144,0x69bb2ee26607903c41c20d806082c0132087,4,0x8f05dd463b80d1⟩,
⟨1995,0x1b22d63e74041217807883841b00c1058026410e07903400e0052011,33,0xb8620b4346474b923f01a453bc744185a226c1ca0cfe944221f05230d1b9a32283252687740c6d313e5dd877e9ab1296e52a0a770c7701a2003cbdb98f8⟩,
⟨2100,0xf084001b00c10580280132040,6,0x62c149f346e69b4d3814b7⟩,
⟨1144,0x3755ac713303c41c20d806082c013208703c80e0060029,50,0xc1e0dc5308053c47ba0f64305837a005a8d5d2264616887c1abe35701f2cce2194a329003bc26a047831f0259c81b81ad001e6b00d619ac835a00da0d1b948c0b6c5108a0c8c5a296e67f4d19149a1eac20d07d294ee295031dc06897b7⟩,
⟨1144,0xdd509981e20e106082c015009904381e406e029,47,0x37acc7b183c1ec83d48c160dea016a65200e684d41abe53bcd5811322eec6ac461b9ab8357c6b0823c19fd288416d8a461a3734645064cfc949a18b43d5841a07c306d00d9ca5b94a829dc3e9463b80d12f6e2b880d6800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1987,0x33a00f107083641820b00540264122087,28,0x2298435495a95f628926370c6a0c5833f2617cd3b10db18da3118c4f9776296e52a0a5d94ee18ee0344bdb94c529945330896940c⟩,
⟨1995,0x1e108003041600a004c824410e040,8,0x18b045ccd1b99e733e469acd3814b7⟩,
⟨2134,0xf004001c20db0680280136060,3,0x3dd8a8d1519⟩,
⟨2621,0x1bd707883841b20c105802a013209104381e406e029,43,0x8a41168fcb1f6c6b0880016d12bec0f00c6e18d41aba6170d399ac318b43d3c42b07cb12e86af8d5c07c321c60acca06112d296e52a0a5d94ee1f4a0f983650c7701a25edc0d6800f329a5314a6514cc⟩,
⟨2915,0x375626607883841b60c105802640f2037,25,0x16a32cc22d0cb410c5c2af63160d1b8ff934e030b042b18520e165474a8d1519296e52a036514ee1f4a31dc06897b7⟩,
⟨3116,0x358fa9cce809984961780a404a01e60c805402400f206802c00dc052005,25,0xbbf0a9e2d140388b66339635747db03d50a860cc41a1051b01de0df026a1ab017ce3bf4d5883e60d942b880d698f6⟩,
⟨3116,0x6f5f58e26612583cc1c20da06c82a013209003c80dc052005,35,0x3c2c716825b06dc2cac114822d16cc3f2c7748fb6125e0f000e680851aba6ae061609711e9c0f983650ae2035a6534cba19c71dbe5314d601ac31e9e3e9482398f6⟩,
⟨3116,0x13303c41c20d906082c015009904381e406e029,26,0x26a1ab00a486ac40e69ab81abe6af8d610c2c30b828f4a6614ca298a31dc007994d35b231685b184782f6e0344a5b94a8⟩,
⟨3209,0x4cc0f207883841b40d806082e81600a404c825812008e,36,0x26425970c52932d1eae3ddcaac98523058559c9a98f6430b43e94a4f8834346a68dca21141918b46824cf21a62346653bca4614b729dc67f4d19149a295031dc06897b7⟩,
⟨3210,0x1ac7ce809981e20e106082c015009904381e406e029,52,0x315e37147ba16d204606148afb0fb631ec6370c6a0c8900380d0804f04d4226444c0896039b0e506ac0319177635621ae0a5d8fa5035a003cca69ad934e647a4cfc8368106852302db141918b452dcd421a3529342d8c23c0c2c295031dc06897b7⟩,
⟨3209,0x4cc0f207883841b40d806082c0132087,39,0x5a5cb6b16ce1c1e60906f5983c308061987ba0f7330a45424b508c89226044b0c2d10f829dc3e948f499f906d020d0d19944228323168a5b9a7c34646a10d1a949a295031dc06897b7⟩,
⟨3278,0x1bd7d4e69b7375977133092c3300fa070837c1b00a004e026410e024,12,0x1bd60148c1e039b1aba559087a91e72a401c9c0079ab2⟩,
⟨3210,0xd6389981e20e106082c015009904381e406e029,47,0x3f2c7db0570068403d81be04d4199c6ad8c7c98f8357032281f306ca15c406b4007994d35b267e41b4148c293416d8a0c8c5a296e411cc6298d431b86b0cc7d0f7430a463d86448b6308f03e9463b883418585edc06894a8⟩,
⟨1144,0x9981e20e106082c015009904381e406e029,26,0x29201cd09a8357cd581132356230dcd5c1abe358432281b40c2c33f231685b1994d35b211e0a5b94a818ee034400797b7⟩,
⟨3116,0xf107083041600a804c824410e028,17,0x1ac33580618442b0909299853283e587c306d05030a5414ee1f4a31dc06897b7⟩,
⟨2915,0x9981e20e106d83041600a804c81e406e028,9,0x1ac335906b00d68090916c6627c63b80d1⟩,
⟨3210,0x133092c44a0e106d036415009904801e4050005,33,0xe75045801b01b7054a1c5a371408a04d435606aacd589974010a2424d6c8ff031ec3574d601ad030b86b0c7a70f4f29985328a628edf1f4a6b08d5f090b⟩,
⟨1144,0x4cc0f107083041600a804c821c0f2037,51,0x6090b63183c168657d87f8156426be44c8898112c29de18c8bbb0f7412126148c6298c6350867f4d0498f631b86350a461a353464322441a149a191469cccfc8c5a16c630b0d611abe121611e035c14b7295052eca770fa518ee034400797b7⟩,
⟨2621,0x7883841b20c105802a013209104381e406e029,4,0x35a06b641598a3d⟩,
⟨2621,0x3c41c20c105802a013209104381e406e029,4,0x147a45c8b808478⟩,
⟨2915,0x375410007c03841b60c805b82c01500a002c010007403701800a4010005,27,0x1bc7319ad432e42158d63194b34de6b081e11a361aba6af87fb0bb63570627c77d94ee1f4a6b0cd641ad007900f983650c77⟩,
⟨2915,0xdd503c41c20d906082c015009904381e406e029,55,0x4938a2e965c2cd45a1cb68982c1bd40450cb9194b346668c8bbb01cd12a43154d5c15f61abe6af8c6e18d435846a18c2e1a731e9c315062d0b6306f8135017602de17b66b40a5b94a829763e941f306ca18ee034400797b723a85c0423c0a3d1dbe5314a6514cc⟩,
⟨3278,0x32ee24b094036c1900a803c80dc052005,9,0x9b9041c06f06af1ab517c06274aa3156b⟩,
⟨3280,0x1b22d3684a01e20e106c83041600a804c821c0f2029,9,0xd5d039a6b0c1761ac818ee034400794c5⟩,
⟨3280,0x7883841b60d906082c015009904381e406e029,28,0x16fa22e07d8005d170a25d0668034206f813506671ab8313e0f983650c7701a22b8823c01ad001e28f476f94c5329a671cd6c8b63⟩,
⟨3292,0x6b1c4ce17809403cc1b40d606a01e40cc05801c00a4010005,7,0x22e002e8b7d12e23ed8c301047⟩,
⟨3296,0x99c49617809403cc1b40d606a03200f205801b80a4022005,11,0x7342920d5f358433701a1037c07cc1b2857101ad⟩,
⟨2621,0x3c41c20d906082c015009904381e406e029,38,0x66e03c0010a6b086ae9abe35706ac4d5804d419c06b00c2e1ac318b43d3c66819c7329a6b645b194cc2994531476f94b729503e941f306ca18ee0344bdb8ae208f006b40078a3d⟩,
⟨2915,0x23010e83841b40c105d02dc14c09c04c825812a08e,10,0x9a9945d2ab853bca5b94ee18ee0344d0499fd⟩,
⟨3280,0x1b2212583e01980c805d82a013209001c00a4028005,16,0x16a37a0ca400ef1aba13507fb0a692eea6b00d619ac8035a6af8d5c1776⟩,
⟨3292,0x7883841b00c105b82c0132087,37,0x17871eae62f8c3e171e28b85168a2e95092e0e2d8c89a112c288e4af4a281a9e34ca5230d19149f283268a4cfc8c54293431687ab0834296e52a0a770fa518ee0344bdb91d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3296,0x92c1f00db06b03501900a804801e40e006002c00e0050005,36,0x335a66584e907211be23c2801b8071036665d0114803006c66b64116012b1d286b40743823c35900df4d618b691fe43578d6004d4121262745f2989f1df60f983650907⟩,
⟨1144,0xf107083041600a804c821c0f2037,57,0x9052d405a1c5a196d1306c60b06f4011409a86ac0d58997412126b64afb0d5d35806b407f818f631ea6370c6a1aa4353c6a18d399ac330c0617c62a0c5a1e9e3380d611abe1858242c51e94cc2994531476f8cdc2e0211e057114b7295052ec7d28c7701a2003c81b97b7⟩,
⟨691,0x1e20e106c83041600a804c821c06e029,36,0x1abe0cd4d61185c20ba31b4c4f8ff601de0bb00d68938296e6b5483c1ac02994533003d04d405bc3e9463b80d1001e5314d619ac8329a6b6483a13a0056641d4a5d8478⟩,
⟨691,0xf107083641820b0054026410e037,15,0x4174d61189f357c242448582b318ee0344d601ac3359041d423c14bb⟩,
⟨691,0x7883841820b0054026410e037,44,0x66a14900d6893809a8242c6a6113407366ac0d5f063235626b08839194d31f063fccfc9ad91912316883a17011eac4e8066e083406d00accd6a907820ea11e0bdb86b8296e52a0a5d94ee1f4a31dc068800f⟩,
⟨228,0x1baa07803841b60d9050026412208703c810006e029,35,0x3908578e6316440b2cce219723294652c1e2838012543574d601ac335a82f6cd641ac6204c6b407d283e60d943b7ca628efb359462804bb1ac2357c6ae0c4f8c77⟩,
⟨748,0x6b234da14806603200d005802800a4014005,7,0xdc01c0022b1aba37a0d619abe⟩,
⟨228,0x7803841b60d906082c013209104381e406e029,50,0xd4f979425764168b880b8621563a5c59910271d0e6b2017611d42e026b54a03140d1cc640f842b0b850f96671ccba0b3635b2039089694a81f4a0f98365000f15c43b7ca6294ca2998626ca8d151d29dc25d8d611abe3570627c63b80d1⟩,
⟨748,0x6eab643a6d12583c019009e04e02400d005a02c00e006e029,16,0x190e65c86ae994b35866b501d104c835906b188131ad007cc1b28d611abe⟩,
⟨228,0x3841b60d906082c015009904381e406e029,32,0x35801484d618bdb359003bc08104d4199c6534d6c82ec01c825d8d611abe35946ae0ab598a02a8c627c77d94bb1f4a31dc068800f05662b8876f94c5⟩,
⟨1144,0xdd503841b20c105802a013209104381e406e029,45,0x178531ec63d0c251a9e30b8436c6230c5a2af65e2cbdc90a316606710ca5194d039a5dd85329ab81abe6af8d610f4e12ee4098d681ad8296e52a0a770fa518ee034400782b31dbe5314a6514cc359a5348072112d⟩,
⟨2621,0xdebea684960f3078032015007901d00dc052005,15,0x8a41168fcb1f6e2690815898b14ca06f00eb01cd1abe6af8ca68975⟩,
⟨3278,0xce803841b20c105802a013209104381e406e029,39,0x612886d97852af65e2c8520b3020186b0851e9a9e188c2f9cbbb14ee18ee003ca62912d338e6b6482398d431b863d0c7b097530b8316859b04781dbe0344a5b94a829940390a6602b3⟩,
⟨1144,0x3841b20c105802a013209104381e406e029,41,0x711f6029448060f4e164007580e6838035843574d5f1ab8199c25d4c6e18d4208e617062d1974329a2cd8d6c8478296e52a01f306ca001e0acc76f94c529945330d618f4f01c83e9463b80d1⟩,
⟨938,0x6eab6420f006d03641900a804c82400f206002000dc052005,44,0x1a560ea87d5022c0254180c5c282d600e20dcc0570370064c6710c9f991832e41538ca5194b328e357cd5f010106f86b0826a0a5e1e9c0b784bb902635a06b6035c03e60d9431dc5710edf035a6b00d618f4f⟩,
⟨2621,0x1bd7ce8092c1f00f307803681b20c8054026412007903000dc052005,9,0xf4e02046b0826a0a3d35602f9cd58994d⟩,
⟨228,0x1c20d906082c015009904381e406e029,35,0x297880601cd35843574d5f1ab8147a6370c6a104730b83168ca68b3635b20ea823c1ac0358653487a780e4296e52a0a5d8fa518ee034400782b31dbe5314a6514cc⟩,
⟨938,0x1c20db06c83041600a804c821c0f2037,40,0x280c215813487cb163e1320ce3811935b2409cd680e941d0e6b20857823c35862da47f90d5e35802424ab59546313e3beca5414bb29dc3e9463b80d1001e0acc5710edf298a5328a6600e4⟩,
⟨228,0xe106c83041600a804c821c0f2037,42,0xa77909f2ac26a68d4f99fd346668c8c7b18f52af66170bbb10ab21483168484902e205a2cd8d60102716946b40d618f4e1e9e0ea8d611abe12160390a6614ca1dbe52dca5414ee1f4a31dc06882b3⟩,
⟨938,0x1baa07803841b60d806082c013207902480dc052005,41,0x8341ee842bc731893d00de6710cb9194a32960f146c40380295052ec7d283e60d943beca8d14ee12ec6b50d631ac2357c6ae04950be12a8c55ac8131aca31406b00d619ac835a0627c63b80d1⟩,
⟨1144,0x3841b60d806482e01600a004d8264122060,4,0x34e03d549d71400⟩,
⟨2621,0x4001c20db06c0304160099,7,0x3d5841a14a829dc3e9463b80d1⟩,
⟨938,0xdd503c01c20db06c030416009903c80dc052005,37,0x11e033886528ca6810109a811e06ae83aa313a6ad4d601ac335a86b20d63102635a052dca5414bb29dc3e945711acd35946280d611abe3570627c63b80d1215e5ee8bdc8a3d⟩,
⟨938,0x3c01c20db06c030416009903c80dc052005,10,0x5a083aa147a25d8d611abe3570627c63b80d1⟩,
⟨3278,0x19d007083681b00c10580264122087,35,0x4c5499914ef2cd45570b8084cc2ec8315cabd984f18903168d1b1a04255445d0cfe9a9833f267eccfc19f70c6043bc965912d0ac41ae0a5b94a829dc5dd863b80d1⟩,
⟨3296,0x2050bc01fc0f2071034016806e029,14,0x448089d1fb434c47d50e671f962db47600b9a17382d148170ae2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3308,0xdd567401e00e106c030416009904381e406e029,39,0x4d7c898112c29de67f4d048632291868c8cfc949a18b45ee88550ce033886528ca3994d020225dc80a84d427404e846671ab02eec3bf4d5886b8296e52a0a770c7701a20ea80079ad8⟩,
⟨3309,0x37559d112584a01f008003c81c40d004f02480dc052005,25,0x197133880db86c40b22045a1bd47dd092a03ac0734a771ac035866b20d681ac535a86b18d611abe35700e001f306ca⟩,
⟨3310,0x6eab69db2109483f81f80f804001e406e029,6,0xce211e0329465345711acd⟩,
⟨3309,0x6eab3a20e106d03601820b004c824410e07903881a006e029,36,0x257a67e48a610de228650006ae8ced19dc38a88b795752f725ee885790f721f045a489694b7295052eca770c7701a2003cd619ac8358a63e0d681ad4358c6b08d5f1ab8⟩,
⟨748,0x37adbaad36892c33c17807803841900c104e025812008e03c816006e029,20,0x5d83be09af90aa205c24f45711ab535806b0cd641ad012ec4090d669ac535a86b18d611abe⟩,
⟨748,0x6ea82000e106082c015009904381e406e029,67,0x37a07b180e22ace135030186e51df00f7877e07471b100bb0ce2193f32306528ca5994d1aba0d4c899113022580e6cc2d1a09288443e0a461a3734645064a4d0c5a0d7052dca5414bb29dc3e941f306ca15c46ad4d6298f835a86b1852f0ced12ec0ea8007902435846af8d5c0cec01c80accd601ac335906b4063b80d1⟩,
⟨748,0x37540e106082c015009904381e406e029,47,0x478011481c2135c26287e58be61f74021026a086906a606ec1d10cee2f725ee885782ec14bc33b4d6a1acd358c40904bb1ac535846af8d5c0cec356a6b00d619ac835a052ec1f306ca18ee034457101ad07540390159800f⟩,
⟨2338,0xdd583c01c20d806082c013209104381e406e029,29,0x92a12442f8480618c521ea5230c6e18d4208e67e4a4d116918b42d044bb1ac2357c6ae0667112d296e52a063b80d10754003cca69ad9⟩,
⟨3308,0x49612807803200f203801800a4022005,5,0x1ac21abe25d80e680ef⟩,
⟨3309,0x6f5f5e9a9cce804001e00da06c03041600a8050026410e07902000e0052011,29,0x22c1d103574d6105430a4833b000e009e22641ca0a2105b60c645230a0c99f92934316835c14b7035a003cca69ab106f80f983650c77⟩,
⟨3309,0x33a00e106082c015009904381e406e029,45,0x1f0131637a844c97f6074048342920d5f357c6b084ba89761ff242905918b412f7233b4d618ee83590040826a1ab017ce3bf4d5894b7295052ec1f306ca18ee034457101ad0754003cca69ad912440bb007202b3⟩,
⟨3312,0xdebec873a20f003c81c00d006602480e006202e012006c028005,15,0x26284d20570358008a41168fcb35863ee8d641023204e6b08d5f1ab8⟩,
⟨3312,0xdebe7444961e00e6072838810007803841b40d806a03201500a004e02400f204901b80a4028005,33,0xdd720005f20c150f65089c093c114022d1f9c09a4d6180961f706b002640a5e074433c00de01d6039a3e941f306ca15c406b4ca693a012ec6b08d5f1ab8⟩,
⟨3312,0x6f5f3a224b0f0071038210007803841b40d806a03201700a8050026412008703c80dc052014,18,0x1ac039b14bc43e081398fa35906b0c6ae879119e0003cd5c148c348c68c8d261a33⟩,
⟨748,0xe106082c015009904381e406e029,39,0x135007b904730c054805f090f8356a483c8f39132299233c0a2105b629185064d1d19f9293420d062d0b4112ec6b08d5f1ab819da2488d6c82ec075452dca540c7701a2003c15980e4⟩,
⟨938,0x369db22d3684001b40d806082c014009904381e40e206802d010002200c,28,0x32e6006c643822c1af235740da0e8822640e6cc2f14420b6c43e0d1b141933f2526862d14b718ee003cc7c1ac2357c6b0cd640ee8⟩,
⟨2338,0x3755ac7cbb03e010007903881a00b404901b80c0022005,4,0x20a2c886c41ad0⟩,
⟨3309,0x1b22d36892c46021d07d03841b40d806482e014009904381c40a2011,24,0x31825c78bed922925d4618094211c623a838a86f417010abc15542a9855f1cc663e0d611abe35866b208991a45⟩,
⟨3312,0xda76c842f010107083040f207103681a00aa037,10,0x7e3909a1f742d1459e8b6d1d2e2b88d6690af⟩,
⟨3392,0x1baa07083041600a804c821c0f2037,60,0x1f7428307e5909a16e82dc873c8cf0141c671ccdd1add19da5d90d4c19f721de4b2c8990d5d12445ee4bdd10af0754029026a0a5e1dd06ac0667189f2eec3bf4d58890935806b0cd6a1ac81ff46b188121ad0296e52a0a5d94ee18ee034400782b315c40390d669ac535846af848582ec⟩,
⟨3409,0xdd5e9b41e00e106d83601820b004c82440f2037,14,0x5cf0b41215e11e051e94b7295053b87d28c7701a22b88ce39ad9⟩,
⟨3409,0xe106082c0150099048821c0f2037,19,0x45a4c7d0b2335863578a511ac0121233386a894b7295031dc06882b301c8242c1760d40⟩,
⟨3599,0x6eac1c20db06c03041600a804c81e406e028,9,0xd5e29442c8c4848a3d313e52a063b80d1⟩,
⟨3930,0x358e2300a404001e00e106c035014009f03c81c00d006002d0124014008,7,0x398c1658f641b0c63e08119027⟩,
⟨4280,0x3647a6ece8092c2e00a803f81e40e40710340140050011,7,0x3ec050608c80a7e6aa85f3902e⟩,
⟨4349,0x67404962300bc05c029010007803841b00d406402a014009f03f81e40d004901b80a0022008,15,0x2e5c85c0b22173415388170f5a1f4a0f983650ae235846af84858efd⟩,
⟨4349,0xce8092c4601e00bc05c029010007803841b00d406402a014009f04c81fc0f206801b80a0022008,12,0x1cc642e08138f6520986b20d618d5d0f2243f47d2890b⟩,
⟨4349,0x37579d0118078033c19a0cc04001e00e106d03601a80c1054027013209004381e406e028,35,0x36ac8118d5d205c6b0c5cf0ffb21fa42ac9af84d4226444c0896039b29de6ac09659776356252dca5414bb29dc31dc0688ae2358a6b08d5f090b32e866e8ce39ad9⟩,
⟨4450,0xdd5e9bf37424b0cf038418209c04b024011c0790388124070010,7,0x40b88558b6926be3bf026404d4⟩,
⟨4464,0x46010007903841b00d7066828013e060,2,0x7b19567⟩,
⟨2100,0x10007083041600a804c821c0f2037,52,0x1b120b3c77c11701bd202dc8b1112c073606d08ea90f8204e6184c7d1ac835863578a511ac0121243f4cfe9a09288416d8a461a3734645064cfc949a10683168a5b94a829763e941f306ca18ee034400782b315c4241cd6c8d511c1e350017600e4⟩,
⟨4349,0xd916bd33fc21d0e005301bc0da06c03501980c906082e016e0b0054028012c08703e81640a004d02000dc05000c,15,0x2310b4109ad18ae10b05ae0e8c1a3251889428e8830c06b08d5f090b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4349,0x1b2207083041600a804c821c0f2037,82,0xa9b14ef18ae43d09c109bf21ac494094309cd318239e4a608e9921fa4750b808de82ffc613cc2817f61cc6483477418f812146b08cc099db166c42ac8520efd35746aa8cfe99f7346c67ec96580a409a86ac06a8800f35625d90d4c17ba2f7238a89151a4521de5dd84848791164644c870780e429dc31dc06894a8296e2e788578ae2338e6b647fc8ffb168220d06a014bb05666af848582ec⟩,
⟨228,0x7083041600a804c821c0f2037,49,0xde81ce827fc7578e961c7629787f3902721fa38a89151a4521de5dd8d55890922641e445cf0ffb1ff242908558b2316825ee4bdd10af1068383c6a899c733746b646a01ac2357c242c17600e415c452dca5414bb29dc31dc06882b3⟩,
⟨748,0x92c1f00f0070836c1b20a804c81e006e029,23,0x65341a71ad912540e0083a10251a946b287fb107235706280c4f83e60d946b00d619ac8298a2f6c7d29075⟩,
⟨748,0x4960f807803841b20a804c81e006e029,16,0x784253c532994d1abe6af8d6c9ac2202641d082e94d205d80f9836514c5⟩,
⟨748,0x24b07c03c01c20d905402640f0037,11,0x4174d61189f357c242448582ec35806b0cd641075⟩,
⟨1144,0x24b07c03c01c20db06c02e01600a004c81e006e029,29,0x4781aba13501e103a2329a6b64495098120e84094d6a1aca20e46ae0c4e8be53140627ca770fa507cc1b28d5a9ac035866b2083a8938⟩,
⟨2100,0xd9003841b40d806082c0132087,6,0xd5c1abe199c6b089d01ac5⟩,
⟨3392,0x19d007083041600a804c821c06e029,49,0x10a42af6107487c009f2264262c6af9abe3584412844c896c12d20ccc1d003a206f8297826a1ab0199c2f9cd5883e60d946b5483c1ac035866b2083a8938035a003c809994d35b241d041a0478295052dc17602b318ee0344a5d80e4⟩,
⟨2353,0x1babce883841b00c1054026410e078038812406e029,24,0x2148091cbdc8fb1126207581e114b729500f983650c7701a2003cd601ac3359041d4ca69ad912da63fc83914bb⟩,
⟨3409,0x6c8b58e24b0c803841b40c905d02c0140099048821c0fe07d,8,0x21ec67e4b8090de214a5000a771132⟩,
⟨1144,0x7083041600a804c821c06e029,53,0x41d00ec26281a98be6126413506a890ab2f744290a4d157b2aea43dc87c11321aba24c4d6103a231fe6b50d5f01bb12da41c8d5c0d40329a6b648099074106811e00d68938296e52a01f306ca001e6ad4d601ac3359041d417600e4056631dc06894bb⟩,
⟨3392,0xd7a6b1c2000e106d03601820b004c825810e0780248050018008,17,0x1d03683aecc2f1450346c67e4a4d0c5a296e52a063b80d1001e63e083a94bb⟩,
⟨1450,0x7083201820b0054026410e037,55,0x3f687dd10ab141e2828bdc97ba215e35008e9875d0b540b5801900e80a9c369c03d0d5d29501b287740efd35a841ccd61053f3554404c05204d435603338d5f090b001e6ac4c8d19ba35b241d041a189f121211e0d601ac3359041d417602b318ee0344a5d80e4⟩,
⟨228,0x3841820b0054026410e037,59,0x27fc71d8de81c545fd8915120d1ff2284867690ab2ec85ee885790a435306914cfb949a2af643bc96590f8226416a8cdd1ad90a7e6b50809907409a863e0839883435606b08d550cce313e5dd8d589abe1212242c23c02ec35806b0cd64107501c80acca5b94a8297653b863b80d1⟩,
⟨691,0xf1070836c1b20c1058026410e036,45,0x2521ba82b4899617c82f1459a8b4116cd2dac317062c0c5b2af66a10d3c1a4c347468dccf387cb34dc69b0d369a6b34e02158c2917b7296e52a0a5d8fa5001e2b5ca6294ca313e5518a8c951d2a2a53b863b80d1⟩,
⟨748,0x6eab6439d1133092c1f40f006c83201320790300168052005,23,0x65c8165994b1aea07341c0092a1aba6b00d619ad417b66b208131ac635a00f983650edf12ec6b08d5f1ab8⟩,
⟨1144,0x100070836c1a00c10580264122087,7,0x21583e594a829dc3e9463b80d1⟩,
⟨1450,0x69b42f0101070832018207903401680b0029,8,0x127e2de0bdc97ba215e6b08d5f0942⟩,
⟨1144,0x26608003841b60c10580264122087,6,0x23c140d2a3a53b863b80d1⟩,
⟨1995,0x1a6e12584a01b609003400e0052005,9,0xef0a421350c4e8be1356a627caa3156b⟩,
⟨748,0x9981e00e106d83641820b004c821c0f2029,33,0x1027359029440e69ac303ae2e5c6af1ac00f9611e02d519c7329a6b64176097612843e940078edf298a3beca8e94ee35946280d611abe3570627c63b80d1⟩,
⟨748,0xe106d83641820b0054026410e079,40,0x1f72091c69390a41c2c5ee469c0478225a08d026a19741aea0464d6c902735a06b20d618ff21abc6b00c4e8909120e0bb0a54000f15ae3b7ca628efb313e5474a8a94ee18ee034415980e4⟩,
⟨691,0x70836c1b20c105802a0132087,36,0x12120e00d60006f32e86b0c6ba9ad91b4e6b50d64101320e83528839107505d80accd611abe35946ae0a8e98a0313e3beca5d94ee07cc1b2863b80d1001e2b5c0720edf⟩,
⟨748,0x34d81b609403d81700b2054026410e03801b00a402200a,8,0x11722b008ea03a015ac150c0d6800f⟩,
⟨748,0x67401e20e106c83041600a804c821c0f2029,43,0x2b008ea08b91308146c0dc01bc1fe0357417604d435606aa83e18be735620f98365000f298a6b00d618f4f1f4a31dcd1498f52df0617062d17b701a252dca5414ca29980acc4a1194d35b20d9c56b80e4⟩,
⟨748,0x1e20e106c83041600a804c821c0f2029,32,0x117206e056011d41aba2b48d5c02ec329a6b641b3800f15ae0390a629ac035863d3c7d28c77345263d4b7c185c18b45edc06894b729505328a6602b3⟩,
⟨748,0xf107083641820b0054026410e079,13,0xc8a18580bb063b800f15ae039062d17b705660344a5b94a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨748,0x7883841b20c105802a0132087,36,0x29de43cccfe955c226868c85588ac018aa475056b1abe35845dd8839907220ea0bb0c7f96f831ea6170d1499f918b45edca5b94a8297653b863b80d101c85328a6602b3⟩,
⟨871,0x34d826608003841b40d606a03041740b70580264122087,12,0x281a63d886d985c18aa3168a5b94a829dc31dc068912d⟩,
⟨1450,0x1baad90e9b04960fc07c03c01b40d906402a013208003c8180052005,17,0x105421462e1cce2194a329a07346af9ac214ca3d384be902635a03b7cd668942⟩,
⟨871,0xd3603841b20c105d02c0150099048821c0f2029,32,0x170e671c4ba905435b2617085205aa21bc6130bdc90af06ce44b4a5414bb29dc3e9463b80d1001e2b5c76f94c529945330a6902b305d8250856b00e4⟩,
⟨871,0x69b33a00e106c83041600a804c821c0f2029,42,0x6958faf1cce08d0116822c0a9c04446af9ac21e9c2e144be902635a06710cb91ad932986528ca59947329a33b02a184d406ce52ec7d2800f1dbe5314a6902b305d8250877e977618ee0344d581ab1⟩,
⟨871,0x33a00e106c83041600a804c821c0f2029,42,0x11a03cc14a209d845089150378017419c9974329a6b648139ad020883d381c0095235843574d5f036717ce6aac1f306ca0024039076f94c529945330d618f4f05663e9463b80d105d806b40078942⟩,
⟨106,0xe106c83041600a804c821c0f2029,47,0x39d4774806a14a2060037a86fa114224a85c2805d0672671ccba194d35b2409cd680f4e07006b086ae9abe1fec6ae01b38942035a52eca7703e60d94003c56b80e41dbe5314a6514cc35806b0c7a782b31f4a31dc06882ec⟩,
⟨871,0x26608003841b40d606a03041740b004c8258122087,15,0x436c62c140d289263d895a985c33f23168a5b94a829dc31dc068912d⟩,
⟨106,0x7083641820b0054026410e079,46,0x7d802471fbe42908558ec02f725ee8857836709a8671c08d1ad9204e6b406d10f4e20886ac0d6111d42eec6aacd588d5d357c2338484890b00d4003c56b80e41dbe5314a6514cc35806b0c7a782b31f4a31dc06882ec⟩,
⟨871,0x1bab133092c2020e106081c80e205802480c0052005,12,0x141e07286b990a421565ee4bdd10af32e866e8d6c894f⟩,
⟨106,0x3841b20c105802a0132087,42,0x562185c345231681b3904511723ba00db11d42eec3bf44a78a6515ac242cd5c0d5f357c6534d611ad920ba404c83a107500d40bb0a6902b329985328a628edf296e52a0a5d8c7701a2003c56b80e4⟩,
⟨691,0x6eab643a6ece889984960fe07e03e81e00c803c80e8052005,15,0x28540e68d751aba6b0cd6a092a35906b188131ad012ec6b08d5f1ab8⟩,
⟨691,0x92c1fc0fc07803841b60d8064028013208003c80d8052005,26,0x7aa9a70281a4ebc3e5994d35b20acc5f08ad2172e3e9456b8efb2a8c55aca8e94ee359462804a1097635846af8d5c189f⟩,
⟨748,0x19d1070836c1b00c905002640c0036,6,0xa4e9a7015a43db8a648ad7⟩,
⟨691,0x4960fe07e03e01e00e106d836014009904000d8052005,26,0xec0d7517c23574d601ac321486b64d64101320e841d41598ad72a8c55aca8e94ee35946280d611abe35700bb0c4f8fa5⟩,
⟨594,0xe106d83601820b0054026406c005,43,0x4ebcd3804d41eaa0464c13102730783624d640deb1bd23694d6182521abc4120d60189d119a242448382b305d86b08d5f17b92f745edc8579ab8147a5474c4f989b1df652a0a5d94ee1f4a31dc0688ad7⟩,
⟨691,0x3c41c20c105802a0132087,44,0xa3665344c204d435b225084ba033122640e6cd5818c620d263e00d6863235542f9cd589ac2119c2b48d5f18c5351e67e456b18dc31a8316866e036819125edc35c14b7295031dc0688ad704a401a8072000f⟩,
⟨871,0x19d008003841820b705802a0132087,22,0x5b19134225818c8a461a32283267e462a149a18b41ae0a5b94a804a401a8072000f2eec31dc06891d4⟩,
⟨872,0x69b33a00e106403041600a804c821c0f2029,45,0xfc710e63ea868c8fdf170e2db482a0e6721462dcc8550b9a2f725ee8857836712fa4098ce21ad932946520ca3994d19d8150c56b14bb359a20d015981ad1dfa31dc06884d435606ac4667025201c8003c0350942⟩,
⟨938,0x3755b21d3684001e00da06c03041600a004c821c0f206802d010002200c,7,0x6b501d51ac6204c6b40d611abe⟩,
⟨938,0x67402000e106403041600a804c821c0f2029,47,0x6b0c6ae9ac81eb404080809974329a6b641d5009e29de1ca0cfe9442291868dcd19141929343168a5b94a8297653b87d288341dfa5dd81be04d435606ac4667025201c8003c03503e60d9431dc068897635846af81b402b3⟩,
⟨1450,0x6eab643a6d07f03f01e00c803c80a4022005,14,0x2a70d5d142a6b0cd6a01010a466b20d63102635a025d8d611abe⟩,
⟨872,0x33a00e106403041600a804c821c0f2029,38,0x45202760a360ce402e8fdf329a2e748559ad90b545ee4bdd10af075425d8d611abe06d0004841a02b3035a2f9c1be04d435606ac4667025201c8003c03503e60d9431dc0688942⟩,
⟨938,0x3755b21133092c1fc0fa07802000f203a01800a4022005,20,0x7b82e685070a0f338866d8855194a3292651cca6855f020225dc8131ad807cc1b28d668942⟩,
⟨1987,0x7803681b00d006482e014009904381e40d2029,3,0x48344ba8ff9⟩,
⟨938,0x364226612583f81f40f004001e40d003a01800a4022005,5,0x194d35b203bc1d50942⟩,
⟨872,0x19d007083041600a804c821c0f2029,55,0xa3402e8fdf3284651c5ce90ab07a60f488121ac20a34297828e052407541f0cbff17642f7442bcabd8c5a346c6a60cfc99fb21de4b2c89914c906d02508a5b94a829dc004856b883405665dd85f3837c09a86ac0d588cce04a40390007806a07cc1b2863b80d1⟩,
⟨938,0x6eaf4d99a213304041c20d8060826412007103400c0052005,31,0x1b5c193072617e81574d4c0bae17484238a8f00ef0a5e52dca5414ee1f4a0df026a1ab007cc1b2863b80d132346534cea1ad9215e5ee885217b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1987,0x1a6cce803841820b0054026410e029,45,0x48413160b5420e80a10aba2ed0825104212d20ea885210ab2f725ee8857836723a82b5856b81ad06f80f983651075202614785f38c7701a20acc26a1ab035623338c8d1ad920e80da0a5d883404a40390007806a⟩,
⟨2429,0x1af4d3684001c20c105802a013208703c0050018008,21,0xd5d1a8044c889810f8293452dca540c7701a2094803500e4001e6b0cd6418f835846af883a94bb⟩,
⟨872,0xce803841820b0054026410e029,49,0x55d211c284829790a421565ee4bdd097d0b5e0d4c4b91ad4209441cc0521ac2357c1f0ccdd194d35b23ba0d64051e202641d083a836806f81350d580cce17ce3bf4d5894bb1f4a0f983650c7701a22b5c41a025201c8003c03502b3⟩,
⟨1987,0xd9167443821b607083681b00c104c825410e036,23,0x5c1c5b18abf15a444d08961ac023aa43e0d61986031f06b20d611abe357068c8d1b948c295052dca239442⟩,
⟨2429,0x8003841820b00540264122087,21,0x12a3281a4530c7b12bd22d244b456b99f918b452dccf89a36293452a063b80d104a401a8072000f⟩,
⟨2429,0x10007083041600a804c821c0f2029,48,0x1abc479c8b10ad114bc2d8c19c913422580e6c87a870923a613204be8101329a6b648139ad00f866824a461a3734645064d1499f929343168a5b94a80d9453b863b80d104a401a807201ad001e25084bb1ac2357c6ae01b402b3⟩,
⟨3116,0x6c8b58e101070830416e0b00540264122087,23,0x503486f17642aea67e4d4c10f821ec4ebc89694b7295053b863b80d115ae094803500e4001e5ee8bdc98f8⟩,
⟨1450,0x3755b21d36892c1fc0fc078032012008003c80c0052005,17,0x19c416d0652877e01cd09a835742d5094212ec6b08d5f1ab535806b0cd641ad0⟩,
⟨3209,0x1e40e907083601ae0d0064830416e0a604c824010e036,23,0x4dc0b4f1229247e2b08c6c98c02fb60a5c97512850024003c8ea113233f66914a4e9a2733d067dc90514a8⟩,
⟨1043,0x1b4ed90ebd34819d109404041e40e907083601a00c906082dc13209004381e40e206801d00d8060029,40,0x13b030284df8ea433b6671cb4f0c242134428c561041330ea3a8064488b900ec21941a994bb18ee0344d6681ad001e6adcd611abe3570250885797ba2f724750d46149d344e67dc90514a8⟩,
⟨3209,0xf207483841b00d706803241820b704c824010e036,6,0x96e8c89250a44c890514a8⟩,
⟨1043,0xda76c8b6439d109404041c20da06c03241820ba04c824010e07903881a006c029,30,0x2098bc41dd02f9877e04d40202003cd5a8932241a5ff8bb21a98293a2b48d601ac335905ee8bdc8ad718ee0344c7c1ac2357c6ae0a5414b7⟩,
⟨1450,0x1baa07083041600a804c821c0f2029,60,0x170e188082a19c43322428c5b9994a329665342098e9930b4322490697fe2ec855d4d4c19f7241252749050db10b5424c86160ad235806b0cd6a18f835906b188131ad00d7052dca540fa518ee034456b9acd10680948072000f00d425084bb1ac2357c6ae01b402b3215e5ee8bdc897d⟩,
⟨3116,0x36459d108083841820b00540264122087,9,0x1ac015a46b0c6161ac801c86b08d5f1ab8⟩,
⟨3210,0xdebec8f3a20f0070828013207d03a01c80d006601c00a4036005,12,0x12540ce42b8008402541e4443e02471f60409c0d6994d⟩,
⟨3292,0x1bd7d916c873a20f007083681b00c1054026412008703e81e40cc05902b00d8062029,31,0x3224bfb11271bd0482889902511f9c3a646ae8ea01f7439bc6c30ee8204624bc52f14a818ee0344007897631f06b08d5f1ab815a46b00d619ac8⟩,
⟨1450,0x7083041600a804c821c0f2029,60,0x241a3224c28122c1d4067dc77410f61df835741cd84d4039a0ce40788cdc15a46ad4d601ac3185863e0d640c8a170e3f7c82d1054338e65345ce90a421562dd4d6c85aa17365ee4bdd10af12fa25d84a114b7295052ec3650c7701a220d012900e400d40acc0d6800f35846af8d5c0368⟩,
⟨2429,0x8003841820b0054026410e029,17,0x7c3283268a4a4d0c5a296e52a063b80d104a401a8072000f06d041d42d514bb⟩,
⟨2933,0x6f5f3a20f803e81e00e203a01c00c0052005,16,0x11363ec44c5087c083a021003b0865067206b44b6994d35806b0cd641075⟩,
⟨3292,0x6b233a219c0cd05c01c20da06082fc1740b704c825010007f03881a0074030,19,0x28104ec0de8137e5074a77969e17825570a5414ee18ee0344d5b9abe35702f10d601ac3⟩,
⟨872,0x3841820b0054026410e029,71,0x494496e8ac219b82f9826a14420a5e61d4c2d151e340867f4d138c892aea6a60d4619f833ee4834904949d241444c86ae8d731cc6284849910a4215630b0bdc97ba215e25f48ea0ad2356a6b00cdd1ac335a825b4d6c98f8359041c8809907420ea16a8d611abe35700da0a5b94a8297653b87d28c7701a22b5c41a025201c8003c03502b3⟩,
⟨281,0x1a6f07c03c01c20a004c8168022005,9,0x119204e36247fd9ac835863578a511ac0⟩,
⟨1450,0x1b4ed916c8758e0fe07e01e40e206802d0124060011,10,0x50919b8214642a8cb91974190e15386c31acd⟩,
⟨2354,0x1bd6da76c874dd9fe0e003f81f80c105c02c01500a004001e40e4071034015c0a004001d00c005000c,21,0xc2418ae3028b4109d8118822f0cea841e336822147518a1216e40f6885190aa07cc1b2863b9acd⟩,
⟨2429,0x369db21d3705c015008003f81e40e206802800e8060028,3,0x3ee850608c8⟩,
⟨2354,0x6eab6459d007083041600a804c821c0f2068,68,0x28663ef86f40fc7140442684be8a0e337424c8a210ea030b43224906855f2ffc5478d4c19f833ee4824a4e920a1aba16a8d6a053f358c4098a5b94ee15ae6b3441a0be735746aa885797ba2f720d9c4670119056652eca5418f820946b087740efd18ee0344d6180a435901350d580cce04a403900079abe12160da0d58806a⟩,
⟨3116,0x1bd7da76c8b643a6d07f03f01900a804001fc0f206802d0044018005,15,0x7011605af1cde2de00d90d7e1b0c01e86ae9ac2357c6b0cd6419c7⟩,
⟨3392,0x266125888443a0fa07903841b00d5064831c128087,6,0xc121433307862f09421286⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3116,0x1bd7da76c8b643a6d07f03f01c20da06c030416e0a804c824010e08003f81f40f206802d00d802200c,33,0xfbe04a25f6c6f412ea238a3500a21185a19124834bff151e35306914cfc19f7293a48288990c2c296e52a0a770c7701a2003c56b91d4359063e0d611abe⟩,
⟨3392,0xce803ec1c20c105802a0132087,36,0x151444d0a2394f10c8843bca46941734046a60a8f06b8296e53b8bbb11d42f745ee41b388ce02321350d581ab1199c09480350efd18ee0344159800f297652a00720368⟩,
⟨2354,0x37559d007083041600a804c821c0f2068,2,0x4991ad0⟩,
⟨3409,0xdd5e9004cc24b07f03f01f40a803881a00c0011,2,0x297853f⟩,
⟨2354,0x19d007083041600a804c821c0f2068,39,0x2906161ac82046409c6a890a421566b644990fa515ae20d0d611abe12166aa885797ba2f720d9c467011909a86ac0d588cce04a401a877e8c7701a20acc00794bb295003901b40d40⟩,
⟨3599,0x6c8b4da26612583e81f00f007083681b00b8050026410e069,11,0x4834bff0d5d1b4a4128c7c1ac2357c3fe4d618ffb⟩,
⟨3599,0x34da26612583e81f00f007083681b00b8050026410e069,12,0x241a5ff86ae8feb1b3c409c7079ac31ff63fe4d611abe⟩,
⟨871,0x67401c20c105802a0132087,32,0x1aa2404c83a09321c1e3500bdc97ba06ce6aa8467011909a86ac06670efd356252dca5414bb1f4a31dc0688ad710680948072000f00d40acc4858368⟩,
⟨106,0x4001c20c105802a0132087,31,0x5c1c5b18abf226844b0a2390f834645064d148c2b18a8526862d14b729503e9463b80d104a401a800791d4119a0390c7d1ac3358024241b38368⟩,
⟨106,0x1c20c105802a0132087,36,0x1b123b003820fdf1fb43ee012290a421565ee4bdd10af00d4676cce39ad9204e41d4d680ffb35906b0c6af14a220906b00484836706d00acca5414bb0d9431dc068800f⟩,
⟨228,0x358c1fc08003f41f40f4078838417806802c0124022005,13,0x197c32de10b01158549014004508000f0f1bd45e20bc29836⟩,
⟨594,0x133092c2900fa03c81c80d005a02c0124022005,14,0x7328d261a4e08b0038837306dc15287168deb02280df41f306ca⟩,
⟨228,0xdd4eb184cc24b0fe04001f40f407883841900bc03c81c80d005a02c00dc022005,25,0xf0a170e16640958e6a10f608b40d98b2b1f542e1858f9054338a428ccb8997232de65b8cba025201c8357cd610ae2⟩,
⟨691,0xd63e7404cc22510e87f01fa0fa07a03c41c20d906082f0132087,26,0xaac935e229c474cb2e183c29de5a3cc449824213e5e20bc29836215252a0a771776313e31dc06894ca29985edcd0499fd⟩,
⟨228,0xce8099844a21d07d03d01e20e907083641820bc054826412008703c81c80d0037,40,0x1e14167c114823102563ec073a8b3e16562e185c3905421480accce39ad920283d380720ae21f4a003c6179aab1dfa3b7ca6294ca29986b34a69189f2ae231dc06894a82f6e1350d581ab1⟩,
⟨228,0x33a00f107083641820b004c821c0f2068,46,0xd6c997420280948d610d5d357c2b2007204d421b668c8c290c582e0263d8c7a104723ea47ec8f991fd343a67e463697b7296e52a0a77000f226230bc0350efd2eec627cd581ab11dbe5314d61862e1f4a31dc06886b8⟩,
⟨228,0x19d007083641820b004c821c0f2068,33,0x17f431b86350c2e11fb34e6316859b0ad5189c2f0cd5f1ac21e9c409c81300e429a45330a6514c51dbe52dca5414bb1f4a30bc0351776313e2f9c63b80d1⟩,
⟨228,0xce803841820b004c821c0f2068,43,0x9488250d863584356cd5f197415ac6b64a8f0b43204e4098bdd110209a855b86368c5a35305c0441a12cb199c47e08fc94970e780390a5b94a829dc003c8988c2f00d43bf4bbb189f18ee0344d581ab1⟩,
⟨228,0x67401c20c1058026410e079,29,0xad6166c3fc0633902630be5348a6614ca298a3b7c3190c6d18b444088fd91fc1ff2039035c14b7295044c4617806a2eec627c63b80d1⟩,
⟨691,0xce803841b20c1058026410e068,55,0x39d8693022c06e60db82a50e2d1bd604501be84d421b6614862c170131ec47d48f991fd343a67e4cba0d5f18da5edcd6c9ac2202641d082e94d229985328a628edf296e52a0a7703e60d94003c8988c2f00d45dd8d581ab11dd041d407214bb313e3bf463b80d1⟩,
⟨871,0x67401c20d806082c0132087,13,0x101318da20d08fc94b7295052ec617806a313e31dc06880e4⟩,
⟨228,0x33a00e106082c0132087,16,0x23f631b47fc9013056653481b380e4313e30bca5b94a8297631dc068806a⟩,
⟨691,0x3c41c20db06082c0132087,18,0xb80985223d4215862c1a6d346847f4bdb94b729503e94035189b2a3a53b863b80d1⟩,
⟨871,0x69b44cc24b07d03c01b20c804c82400f207003401800b4005,15,0x9486ae997409a86b0cd6c904a05bc6b208131027358a6b08d5f0edf⟩,
⟨872,0xdd504001c20db06c830416c0b004c821c0f2068,55,0x493496b18c8343a5738bd99a342f0a55c4abd978b214640b4cba092204a43574d619ac820966b18d6814b7226201a8d669ac535846af876f95190a7a2b48c4e9ab5023213201b3951d29dc5314d5c00e41f4a55ac23c17012a8c3bec159800f297652a063b80d1⟩,
⟨2100,0x8003f41c20db06082c0132087,21,0x124d25ac62f8d0e95ce2f6668d0bc295712af65e2ca5b94a8226201a8c4d95192a3a53b863b80d1⟩,
⟨871,0x4001c20db06c830416c0b004c821c0f2068,28,0x15a4046459804c8338e0d9c8521ad908f00da0b8094a829763e940079ab801c83b7ca628efb2a8c55aca8e94ee18ee03441598834⟩,
⟨871,0x2000e106d83641820b004c821c0f2068,9,0x1a3418b047cc8f50367296e52a0068806a⟩,
⟨872,0x19d108083c01c20c105b01e40e0068,11,0x6b005691ac316826b208131027358a6b08d5f1ab8⟩,
⟨2100,0x6eab3a224b07f03f01f40c805b02000f207103401800b0005,32,0x1b8a38147168e481a4e3f6811a0fba32e266dc12310aa21466710ce119c7164235d45690d5d35806b0cd6a1ac8358c6b40d669ac535846af8d5c1701⟩,
⟨2100,0x19d112584041f40f007083201820b603c81a00b0005,17,0xfb8048e3f7c6af0ec015a4671c85590a416826b6441a03681f4a42bcbdd17b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2354,0x6eac2020e106082dc16009904381e40d0058,9,0xa88338e2d04d6c80d1344e47c8a54006a⟩,
⟨2915,0xda76c8b5379760c803f81f80e1058026410e08003c81c40d005a02c012406e02f,24,0x1c54349c8b7889009a822946438fba13b02d14cb882462154428cce219c23382671c590800f359a6b14d611ac8⟩,
⟨871,0xe106d83641820b004c821c0f2068,67,0x3ef812310a3319c6708ce3987415102b005b1898a1aba6b00d619ad405bc2f6cd641ac6204c6b4049909b42cbc5a7862b9447346867bcd439a2721da47cc8f511f223da49308ea08342f725ee88578367296e52a0a5d8fa5001e44c40351acd358a6b08d5f1ab801c83b7ca6294cc1df6547438586ca29dc31dc06882b3⟩,
⟨1144,0x34dc100070836c1820b004c824410e03a,11,0x68d05db11f32e0211e0a5414ee18ee034403500e4⟩,
⟨2915,0x4cc24b0b805201f408003e81c40dc0680338160092005,7,0x37ac7168e051a4e392011a0d75⟩,
⟨871,0x70836c1b20c1058026410e068,66,0x44b08a51c5426fc8b7969e33de47b08f98b3f2e022b5c5b198741fb43f807d89a8c048e459485210ab30985ee4bdd10af08f013505e20c87358066e8cba1ac335b26b5016f0bdb35903528809907420e441d41b382b30e16547477d94a829761b28a770fa518ee0344007806a356e6b14d611abe3570039076f94cc⟩,
⟨1144,0xd646a6c4cc24b0fe07a029814808003f41e60f107483841b20c805e01a0092005,16,0x85801d86b2836e1c5a08ac8000f0f304837a0bc41779306c3b7cc7a18f6⟩,
⟨1144,0x8003841b20c1058026410e068,61,0x18472dac60f08000deb048809447d80b1f20a82d0c852047835086148d1a97f418b055c4c7b18dc31a8411c569170123ea61708fd91f334e66874cfc8c5a296e52a0a5d800f00d43b7ca6514cc20ba6b006ae9ac31e9e5314cba1981338e6b64d680f4e06ce3e9463b80d135846af8d5c00e4⟩,
⟨871,0x3841b20c1058026410e068,19,0x2b484990b4108f06b00d681ac31e9c41747a783671dbe3e9463b80d135846af8d5c00e4⟩,
⟨1144,0x19d108083f01f40f007083201820b604f027013209003c81a00b4005,21,0x1ac31aba6b206c41ad00a5e14f408c84c810680da0a5414bb1f4a31dc0689ac2357c6ae0b8097ba⟩,
⟨1144,0x3841b60c1058026410e068,38,0x8c8a6009902824809907408f0503473197ba1edc3d541598a3d2a3a55acaa30efb297653b87d2800f358a6b08d5f1ab801c85c0439e1a70292e55b88fc036700d431dc06894a8⟩,
⟨2354,0x133092c4480fa07083681740b00548280122087,3,0x50348bc94ee⟩,
⟨2621,0xda76c842f017004001fc0f2071034014006e030,6,0x7e58b9c1f742d145060ae2⟩,
⟨2354,0xdd503841820b004c821c0f2068,55,0x3ee859e81f920a8426851e99c733746b745298ae21b0c35d456908341aba6b00930920335866b50c7c1ac8358c6b400079acd358a6b08d5f1ab8215e24c8a8f17ba29dc55b8d4c14972aea47e0b808c7706d01cf0bdb8c5a08f047e41b3806a01a252dca5400e4⟩,
⟨2354,0x3841820b004c821c0f2068,42,0x78887050e063ee06c4824710686b0c6af14a235802b48ced90ab16864290d6c893206d052ec365000f01c81cf085797b72a3c5ee862d047823f252dca77156e23f031dc0689a98292e0d9c03514a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x17a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a16ec026404c0097012c025404a00931ab4322004900910120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x1f603e807c80f801ee03d807a80f401e603c807880f019d803bc07700ed01d803ac76100ea01d203a007380e601ca038c07100e11624038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a0107c06780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be else (if page<5 then 0x27004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c0910cd00242048008f9197023c047408e011b023204681290118022e045808a8114022604480888110021e0438086810c021604280848108020e041808281041244040c081010101fe03f807e80fc else 0x2f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139))) else (if page<9 then (if page<7 then 0x36e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c08c8a030005fc0bf017d02f805ec0bd0179 else (if page<8 then 0x3e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207603e581d703ac07540ea01d303a407441d501d0039e07380e681cc039607280e491e3174207200e381c6038a07100e181c2038207000df857f16ea06f80de81bc037606e80dc81b8 else 0x46208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f2)) else (if page<11 then (if page<10 then 0x4e209c0137826e04da09b0135826a04d209a0133826604ca0990131883404c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232 else 0x5620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d01398272) else (if page<12 then 0x5e80bcc17902f105e00bbc17702ed05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b2 else 0x6660cc81988330065e0cb8196832c06560ca81948328064e0c98279832506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f5)))) else (if page<20 then (if page<16 then (if page<14 then 0x6ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a8334 else (if page<15 then 0x76e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea41d403a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb8376 else 0x18580fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec0a3e07ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8)) else (if page<18 then (if page<17 then 0x86e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083c107420e041b0834106420c0417082c105420a041208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f6 else 0x8ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438) else (if page<19 then 0x97012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d0479 else 0x9f013dc27b04f509e86b7827904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9))) else (if page<23 then (if page<21 then 0xa6e14d829a85340a6614c829885300a5e14b8296852c0b5414ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d10b80a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a0013fc27f04fd09f813ec27d04f9 else (if page<22 then 0xae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac035442af855e19da15742ae055b0ab415642ac05570aac15542aa05530aa415442a80c870a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c8538 else 0xb6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf057d0af815ec2bd05790af015dc2bb0575)) else (if page<25 then (if page<24 then 0xbec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b7 else 0xc6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f7) else (if page<26 then 0xcee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c8638 else 0xd6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c8678))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then 0xdee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b8 else (if page<29 then 0xe6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f8 else 0xef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e761ce839c8738)) else (if page<31 then 0xf6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f2445548ae07900f1e1e383c6878c0f161e283c487880f0e1e1841007850f081e0c3c107810f001dfc3bf077d0ef81dec3bd0779 else (if page<32 then 0xfee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f941f243e407c70f8c1f143e207c20f821f003df87be0f7a45743de07bb0f741ee43dc07b7 else 0x107820ec41d0839107020dc41b0835106620c84188830105e20b8416882c1056207841508291050209c412882410462088410881d1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f8))) else (if page<36 then (if page<34 then 0x10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d else (if page<35 then 0x117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e else 0x11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c912fa232046388c6118a231046188c21182230045f88be)) else (if page<38 then (if page<37 then 0x127a24f049d8931127224e08f00937082624d849a8934126624c0497892e125a24b0495892a125224a04938926124a249049189211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd else 0x12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f86770ce0) else (if page<39 then 0x137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097c else 0x13f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d833704f589ea13d227a04f389e613ca27904f18a3d13c427844f009df35b427784ee89dc13b62768d6e89d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd)))) else (if page<47 then (if page<43 then (if page<41 then 0x146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c143628687f48a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f9 else (if page<42 then 0x14f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c1496292840e0a491490291c5230a451488290c5210a41148028fc9c80a3c147628e851c8a38 else 0x156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215421f0c5500a9f153c2a746448a9c15362a6854c8a98152e2a5854a8a9405d82a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a79)) else (if page<45 then (if page<44 then 0x15ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6 else 0x166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938cf0164c2c945920b2316442c845900b1f163c2c7458e0b1b1634209858c0b17162c2c5458a0b1316222c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc9608afe15fa2bf057d8afa15f22be057b8af6) else (if page<46 then 0x16f02ddc5ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36 else 0x17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b79))) else (if page<50 then (if page<48 then 0x17f02fdc5fb0bf517e814045f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba else (if page<49 then 0x187230e061b8c36186a30d06198c32186230c06178c2e185a30a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e526060b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf9 else 0x18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a)) else (if page<52 then (if page<51 then 0x197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c85074e32106418c821902320063f8c7e18fa31f063d8c7a else 0x1a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c867880d119de33ac6750ce919d0339c6730ce519c8338c6710ce119be337866e8cdb19b4336466c0cd719ac335466a0cd319a433446678ccd1998332c6650cc91990331c6630cc51988330c6610cc11980181865f8cbe) else (if page<53 then 0x1a88350c6a10d411a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d04 else 0x1b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ac8d581aae35586aa8d541aa61e446a90d501a9e35386a68d4c1a9635286a48d481a8e35186a28b19)))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then 0x1b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d85 else (if page<56 then 0x1c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc5 else 0x1c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2a38507098e121c2238407070e0d1c18382c7050e091c10381c7030e05)) else (if page<58 then 0x1d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e47 else (if page<59 then 0x1d8e3b187628ec41d863b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e87 else 0x1e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec8))) else (if page<63 then (if page<61 then 0x1e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e62207c0800f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f08 else (if page<62 then 0x1f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b68f6c1ed63da87b48f681ece3d987b28f641ec645c07b10f611ec03d7c7af0f5d1eb83d6c7ac8f581eae3d5842b0f551ea83d4c7a90f511ea00b787a78f4e1e9a3d307a58f4a1e923d207a38f46 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d494251f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f85)) else (if page<65 then (if page<64 then 0x1ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41c1e3fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe81fce3f987f28fe41fc63f8823c036712640da07f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else 0x207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e40188029004200640088009000) else (if page<66 then 0x20fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040 else 0x218042fc85f10bd217842ec85d10b9216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e42188429084210642088409080)))) else (if page<74 then (if page<70 then (if page<68 then 0x220043fc87f10fc21f643e887c90f821ee43d887a90f421e62c4087910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1 else (if page<69 then 0x227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e449889291242246448849d11212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101 else 0x230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e245bc8b7116d22d845ac8b5116822ce45988b2916422c645848b0115f22bc456c8ad115922b0455c8ab115422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140)) else (if page<72 then (if page<71 then 0x238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232c46548ca1193232446448c8118f231c46348c6118b231446248c41187 else 0x241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b439e11ec23d647a88f491e823ce47988f291e423c447848ef11dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8) else (if page<73 then 0x248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a8914922801c80acc9139226244a489091192222442488090f921e243a487090d921a243201a890c1217242c485490a121324244844908120f241c4834906120b else 0x250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248))) else (if page<77 then (if page<75 then 0x25904b1c96312c525884b0c96112c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288 else (if page<76 then 0x26124c209839306260a4c10981930226004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c9 else 0x26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c54989931226224c40987930e261a4c30985930a)) else (if page<79 then (if page<78 then 0x27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b else 0x27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb864313ad27584eac9d513a927504e9c9d313a527484e8c9d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c8938f271c4e349c6138b) else (if page<80 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc else 0x2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca13142428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then 0x291a5230a45948a29125220a4394862908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d else (if page<83 then 0x29a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499292e5258a4a949429265240a47948e else 0x2a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d1)) else (if page<85 then 0x2aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca891511 else (if page<86 then 0x2b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa91551 else 0x2ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac91591))) else (if page<90 then (if page<88 then 0x2c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d1 else (if page<89 then 0x2ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb091611 else 0x2d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb291651)) else (if page<92 then (if page<91 then 0x2da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691 else 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d2) else (if page<93 then 0x2ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712 else 0x2f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba99752)))) else (if page<101 then (if page<97 then (if page<95 then 0x2fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc99792 else (if page<96 then 0x30226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d2 else 0x30a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c099812)) else (if page<99 then (if page<98 then 0x31226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c299852 else 0x31a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c499892) else (if page<100 then 0x32226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d2 else 0x32a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c899912))) else (if page<104 then (if page<102 then 0x33226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca99952 else (if page<103 then 0x33a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc99992 else 0x34226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d2)) else (if page<106 then (if page<105 then 0x34a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a12 else 0x35226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a52) else (if page<107 then 0x35a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a92 else 0x35b26b60d6b9ad635aa6b50d699ad2))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6848 : ∀ i : Fin 8, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6856) : wantedMask i=outRhs i := by
  by_cases hh54 : i<3456
  · by_cases hh27 : i<1728
    · by_cases hh13 : i<832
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
          · by_cases hh11 : i<704
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases hh12 : i<768
              · have h := outPg704 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
      · by_cases hh20 : i<1280
        · by_cases hh16 : i<1024
          · by_cases hh14 : i<896
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases hh15 : i<960
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
          · by_cases hh18 : i<1152
            · by_cases hh17 : i<1088
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases hh19 : i<1216
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg1216 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
        · by_cases hh23 : i<1472
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases hh25 : i<1600
            · by_cases hh24 : i<1536
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases hh40 : i<2560
      · by_cases hh33 : i<2112
        · by_cases hh30 : i<1920
          · by_cases hh28 : i<1792
            · have h := outPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases hh29 : i<1856
              · have h := outPg1792 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases hh32 : i<2048
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg2048 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases hh36 : i<2304
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
          · by_cases hh38 : i<2432
            · by_cases hh37 : i<2368
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
      · by_cases hh47 : i<3008
        · by_cases hh43 : i<2752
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
          · by_cases hh45 : i<2880
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases hh46 : i<2944
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases hh50 : i<3200
          · by_cases hh48 : i<3072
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
          · by_cases hh52 : i<3328
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases hh53 : i<3392
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
  · by_cases hh81 : i<5184
    · by_cases hh67 : i<4288
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
          · by_cases hh55 : i<3520
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases hh56 : i<3584
              · have h := outPg3520 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg3584 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
          · by_cases hh58 : i<3712
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases hh59 : i<3776
              · have h := outPg3712 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
        · by_cases hh63 : i<4032
          · by_cases hh61 : i<3904
            · have h := outPg3840 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases hh62 : i<3968
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
          · by_cases hh65 : i<4160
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
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases hh74 : i<4736
        · by_cases hh70 : i<4480
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases hh69 : i<4416
              · have h := outPg4352 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
          · by_cases hh72 : i<4608
            · by_cases hh71 : i<4544
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases hh73 : i<4672
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases hh77 : i<4928
          · by_cases hh75 : i<4800
            · have h := outPg4736 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases hh76 : i<4864
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases hh79 : i<5056
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
    · by_cases hh94 : i<6016
      · by_cases hh87 : i<5568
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
          · by_cases hh92 : i<5888
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases hh93 : i<5952
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
      · by_cases hh101 : i<6464
        · by_cases hh97 : i<6208
          · by_cases hh95 : i<6080
            · have h := outPg6016 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases hh99 : i<6336
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
        · by_cases hh104 : i<6656
          · by_cases hh102 : i<6528
            · have h := outPg6464 ⟨i-6464,by omega⟩
              rw [show 6464+(i-6464)=i by omega] at h
              exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases hh106 : i<6784
            · by_cases hh105 : i<6720
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases hh107 : i<6848
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg6848 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6874, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762) j)) : ∀ i<6856, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
