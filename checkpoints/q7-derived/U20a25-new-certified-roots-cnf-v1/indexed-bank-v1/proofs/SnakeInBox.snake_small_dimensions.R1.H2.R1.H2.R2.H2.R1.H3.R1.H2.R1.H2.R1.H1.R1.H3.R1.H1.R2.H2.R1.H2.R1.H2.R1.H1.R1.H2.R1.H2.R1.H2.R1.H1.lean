import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1404081d070503019d0c40030d03150702028d432eac02eb064238080f111f0b0335aa1110210e100603019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,554) else (if page<2 then (0xc01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a0425071503050700,535) else (0x31861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c0408050400,519))) else (if page<4 then (0x1c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c046421034107025b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f450366105023193681840570502051338484f05022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b301804020270602018901b532ee020a1238280719290b0301b532eb0f01111f192f190821260c02338e260c02042f193008033192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c050233fb300801c704035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f11050301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e08210f0c050c00,576) else (if page<5 then (0x32fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b009071808111708022d33fb01b7030533fb420273040533f930018601300504182018030330a302f043082810200f080301c00120030410570a4f270a0e07032d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050301ef382801980721171110090302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418060802028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f2029070231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f111f0311050700,575) else (0x1da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa08190406050336d7030413020a02170a050e1f0c012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a025d2c01018633bb2808072907150307021a06010512130231e628100b04190603019d5b30e672020c2f180f0a0a035b2c5b32cf3842027c07180702170d0502eb33ec03300c0a07100802318a018040200f0503328a260e0c17110709080230b724740c1c251a0a0708081b0c0133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c030403953804061203031508012eef02b33720201117213f090201e0130c032d14050700,603)))) else (if page<9 then (if page<7 then (0x230fc01d3780e010908130c09081020071f100401892c5b32cf01f80304180702210b0235a30304111b16060233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020501b435a30721040610038c1c0903190406080201b55b34c707140b060733e76007140506021c0401052d0c012e019d31a93030081878080230b71b02ff4c06010807045b2d33ca401107070109380a0201f730cf0180103137060230a402cd01840108091820080235a3010607040635a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f32070030335a30707010913081508090201b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050101b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f101790404029030fd02ea6719300724050900,639) else (if page<8 then (0x2ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436de08020536e303090318050236e6090310040336da0421030436e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a32050900,548) else (0x2d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070131b80180081721050232f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e0808542850050700,559))) else (if page<10 then (0x30a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f0101c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301101070a00,507) else (if page<11 then (0x1c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020050330a402d2183822064808100902019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c080700,592) else (0x40020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f08050301c031070721050101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f29070509060301a70e231104044e2b0190030501c0300807051c080700,483))))) else (if page<18 then (if page<15 then (if page<13 then (0x19f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e06032d32db01df1108074101150e3b021e0d0101cb2fa1018801b63a0107019708025f01031030020220200202380810090400,507) else (if page<14 then (0x2bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090101b401b5019d32df01022e07131b0a0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c4105032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050404182504060e0403080301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a083f0a0900,507) else (0x2d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c0309380c0800,436))) else (if page<16 then (0x2eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b05011b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d2907022020020f0400,448) else (if page<17 then (0x1895b30e11b02ca071a1f421e090b0332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18060806012d02bc2f8a132d280401c40e010908260a070e03110707180702380503071b0101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d901091f05052f8502d90a18071917070330a302cb0e0130181007032f8502d901210719100712090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a61100500,621) else (0x2001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235ad01850809191f060201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b0303040418030101e331d001af10310e0109191f08170c0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a0f110b00,423)))) else (if page<21 then (if page<19 then (0x3a10105039637020432fc7d0334040407061b1c0414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e05090202e9019d2eea03f33307020f0203100b0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b0602328f201030061d02051e090231a76977201005024028170505180605080101be1d021c010207070201c02018070302140700018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d1290838110600,547) else (if page<20 then (0x204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a40106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d437041410140600,426) else (0x2ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c4603071004040709012606430f015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e01807030301f8050211040201e01f020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a317086110060130fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e0408140131e120018503023288010431db047c030231df40037a02040601329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802012d32867501c03106080e1407071130210e014331d9066104024040020238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f0908100908012018080301400103200404170400,514))) else (if page<22 then (0x2bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070202e902a531b108282e11070210010230a402db01c0030335bc03072a040330fe03d241080710060132ef01032eef03905a400402083802022f85048a02032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703019d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a1019040330a3039a08110705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101b52eef02f2106905022eef6b01e001021c090830083848180d00,542) else (if page<23 then (0x4b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a17050301ef3822019e0718060317111001051a0e0033ac01a702010180010130ff02d208106067060101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802020233cf019e030334d8010432d4516e030333e7671f030335bf010434e8010433cf0197020433a567070140050108023e030101f80711030301ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e20182805012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050231b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e190300,453) else (0x30a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b0700,432)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x20200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac0102338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182021c0a00,497) else (if page<26 then (0x35af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f1809042e01b633c90c720721170a090335aa08380180040534a3060878370505070301c03f0604040334b07b02019b2009060432e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a060301e332cd7d1c05120803071e080a071f091709010e091401308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f20021f0600,530) else (0x1807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a080629070132b61701991719100f0a07031c0917210e010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170f031e018060010618060b0f0a0a02018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c908018841050202e933c610121e050332c41d038d3d07113807022e01b630e01d02c90f7207110708290c0230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f30040402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a3003060810200a00,652))) else (if page<28 then (0x2eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c0460307700702019d31d1180e2a072101471f0a010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f2048050233de1759030132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011060402bc338e5907072006025b5c30fd1a02b0020c121f053c0b065c30fd02ca0e121f28080a0707110d02390f01018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f0803029030fc01b11b041a42201e05120b160f080a070103061515035d018630fc02c90f12083f080a07071107090f0231ad01f0030c090830301f03060b025f30700504030180601f03020438070132e6018f0838111f09013709010180601f03020c060201eb01e01f030432e102c921600718060b080203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040830200800,547) else (if page<29 then (0x36da0c09030434e04d0190030536e3010603a40106039d0106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050234c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c02045720210600,443) else (0x32d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c240802028e31d901f00f21203c0c022220240c00,379)))) else (if page<33 then (if page<31 then (0x30a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f0205060903021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040137092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf30100183040233977902026f32aa2003036f2fb402d7300509015906280a00,503) else (if page<32 then (0x8043c030132ee103060040202eb30a202ca20430412071f380a0133e76710093705012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0711030433cf08701008070731080135a307070c0e2f06012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f0302400102081002012d33a901f80721050301f807120f21050233ab01f80721040435a307071a170a060202010234af027007091820010e090133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050201e430fd02c911690e094008022d34a30711101a070529024f080c023492370742040336d7071230040336a03707142e07070701400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da400189280500,461) else (0x32c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235d3010334d0010333f6010334dd7a020334b3010433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a90186010840050110010308023e030110043c290400,391))) else (if page<34 then (0x32f37c0708091818070235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030232840f28074205022d34a2404807012119080235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711083f0b03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e2d0200,417) else (if page<35 then (0x4004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030101b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f0302043806015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090231fc01f00f09180102130a300a00,547) else (0x3cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050131bb1d018a01c0440418070302d231da3505051748070231d802ca570907122f27080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070234ac350505174817100801018001030e161a020e05010180040c310400,442))))) else (if page<42 then (if page<39 then (if page<37 then (0x1c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a0801018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50802014040020201c1370721210502780802020404020103da010303d6010303d30403330400,549) else (if page<38 then (0x2d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040301fe0109080d06060333ef01021f02011a07022d33a901ff081905035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a10050334a57e07130e050333cd018318090403106007190805035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a1605023485018006731e0c140a0801400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d090201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b013605025c33c610111f5135070201020708021021070235aa4048030436d701061e2005020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060103069050333d401f8071110200137080004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763360700,520) else (0x33d970071f04035a34c907030534ca06110e0220060131b8018008391f050101f807030e13050201f80711070c050201e36f2fb402ab0a0e010c071607180a07071809031d130132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a06380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b20081949070101b633c906067b0502060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b17710304806032d34b17a027c050434b3700721040235a3071110040208105a0620050334ce10111f48190807025b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f050101f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c90678061c060301fe010504181d0a370800,526))) else (if page<40 then (0x32e102ca20081c0c1007110107071e0d0231b2018d020826050334c9030418062006016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d060235a4020b1103021b030309010201012d32df02c9106a070703041107021a02013b100031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101019d32910a7d040171329b0e2f040202f033101f4005013c01010820200301329b0e67030202f03310570402380802010439020031bf0450280a3e060134b10969070938060132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133ef0703150722060130a102b30180083805022d328202af010b19042029280a0201f80703021c050201f807061b040234a24048030435a30106110403339e3111710e050301f80705030401ff03020c040335af0183080910050201f807050d0f05022d5b32b301ff0918203007090535a40611070920380700,539) else (if page<41 then (0x19d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101885c01f72f86018a01c00e12240c10200718090f0206080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220203b0400,496) else (0x1c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e090131ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418200601056502144005000180010102043c030103f001020404380301040c303f0400,584)))) else (if page<45 then (if page<43 then (0x34b2101769040213081711070940070201b630a102db180f3039070210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a040234c901020418061a070133e967110e19050134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060234a7040182030301fb04031e040235af010501b533a97c0183040435a4061110040234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e180603171001318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e0602085d01c00102110403180408070a0d022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005041860400800,545) else (if page<44 then (0x20010208010204100201700103101008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c0301105f020335b9011110202a0508080202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020232f330660520410600,416) else (0x32cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07014031060228050101f008020506020703021c06010188338d060103023b3918090133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463210450a00,439))) else (if page<46 then (0x32c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204490400,406) else (if page<47 then (0x2fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d040533080318010b090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e4c0d00,502) else (0x33a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c0301200103100103020878030120010302404003010e022003011001030208180301101002021e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a01804d0300,427))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x1e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418510400,366) else (if page<50 then (0x1e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c0301020e0202040c10030130a40383303704026020020208180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d0010433f6010433d47a18070159060032e102c91078040202d22f8602da09081f070a0711070a0e210e0101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f2203011c01010810100301180741370a05011801021e020803010401011e0102180802020602570300349c01022d33f1018003010235ce1a1852560600,399) else (0x34c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0101e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050233d71067030313382f1009050101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608011c045b0300,509))) else (if page<52 then (0x1e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c09080f210902030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a01011e09080f2106051f03020c121e0109082e0a0103110b090b042903112c0a011f0302043807030e28090138182203020711070c05071118080302b00f0907090f19101909021f0908010e0a181808025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08035b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de01102127080a090201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a26600400,634) else (if page<53 then (0x2d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030102021c030101cd2ed803b21f040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109083040600900,375) else (0x2040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040133d702770302019d31de4b2f10050135b2082850040235b23020300f050102020c030131d908483609050133cf050182030232fa2b57030231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e979020102e92059030130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e80180640300,396)))) else (if page<57 then (if page<55 then (0x5b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba602003010216111907090712080201e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f3149060270070001806f0200,418) else (if page<56 then (0x35aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060030a303d202010180010101e133ad0f04085c06014f010101a201b811051b101807042f8502da0927110711070a0e0a011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b000180770200018001010402060301040475030035db010135ad010134ff010134d6010101e334d4730300,469) else (0x3a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c09182007022eef02cb0e01210304192a09012eef039d022604012eef02da40080402338627040607070602010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a07020186090001800181020001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b080202d32f8502cb030b0121031d100f090109027c10000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30467b0600,507))) else (if page<58 then (0x30a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f080708300803018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080301c8070a160a15060402ca01090287010901ff010901e70a160a1005050a01b60a20030d050a080302ca2117190404029f3807050418080704020720060307050908020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a701860200,526) else (if page<59 then (0x19f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a30030502892e020807210101870800,462) else (0x43401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a1608070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac2237030402d9082003050708090729050609100f110810060402e12002060c011d040708070a0709070b0302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b05070305030701870900,504))))) else (if page<66 then (if page<63 then (if page<61 then (0x210707050b05030185019f07183a050401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d10030c0a01870800,508) else (if page<62 then (0x1c00f02051008010612050402b00106071a1a071708030117110807030611080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804052d34b10a0e111906051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e050d01870900,416) else (0xa0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c0708043006022f852602b32908280602029e1e0a0e120503550401d10b100f0b06011e0a022f8502d90a18071b021308022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040302ca030c0b1d0b15070302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df19030431d802cb0e1811081107042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf18111217071201870800,522))) else (if page<64 then (0x2d2801c80e01091009080402b00e01091008010619290a0102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d60208050402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030302d22f8602cb01020c090c0c070f0a0c0301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af301907031f01870700,503) else (if page<65 then (0x1c0201f030401e018020537040c04080703020c090101d70910030501e007090f0335060230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d0807192901870a00,539) else (0x818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9102f030402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c0201807050c01880700,531)))) else (if page<69 then (if page<67 then (0x420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c03010838020220180801890400,396) else (if page<68 then (0x1e01f03020408060102c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d06010818020101fe01091b040220010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021020018d0300,427) else (0x202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b37040201ab01c0051b1f11060101c0201f03020c060130873602c910100b0d1007090202e80b1103030109070101c0201f09040201c03f0302040801900700,485))) else (if page<70 then (0x2cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c9270303080403210318060201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a201001910600,377) else (if page<71 then (0x2aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e0501940600,423) else (0x2a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07111001960a00,459)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x2b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c02010918060102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c0350a09040201c03f0302040f060101c01f1907030d060102af281904060e0b070131ef400202083802022f85038a200801990500,407) else (if page<74 then (0x60019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130019a0700,428) else (0x10e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010202043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004019d0400,427))) else (if page<76 then (0x1f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0504081001a00900,429) else (if page<77 then (0x1e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f804032004011801011401a50200,404) else (0x1ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060134e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140701a90700,426)))) else (if page<81 then (if page<79 then (0x1a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b0010501910710112f01a90600,390) else (if page<80 then (0x501030401031007030105040503060a0e0802030c09030a05030c090304060b060206080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210010304083801ad0400,477) else (0x2a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309152001b00700,443))) else (if page<82 then (0x1f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e020801b70400,482) else (if page<83 then (0x23e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b3001b80600,494) else (0x8010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c020210102001bf0400,373))))) else (if page<90 then (if page<87 then (if page<85 then (0x2d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010334b1010402be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c6080010010208010204200201201001c50300,327) else (if page<86 then (0x390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb0400,372) else (0x432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d40500,339))) else (if page<88 then (0x34aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b1010302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef02f001db0400,333) else (if page<89 then (0x1f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce020308080801e90400,301) else (0x1bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc02990200,284)))) else (if page<93 then (if page<91 then (0x1910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c402c90200,284) else (if page<92 then (0x18401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020034de0101019f0101019b010101970101018f0101018b02f9020001a10101019d010101990101019602f70200,283) else (0x6701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b01010187039d0200,236))) else (if page<94 then (0x2603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb0200,218) else (if page<95 then (0x18d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012903f70200,257) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200,67)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6095 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6095, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨664,0xdd509281e00e0054026412208704001e40b0020,67,0x17a8517035206d01f4002d06780530187426f8610207c3b80366099f12d0386ca738e1a0cbe2cd83658aee2cea5aa0b2516ca2ca05b4c6af96c82d8e5b14b6216c902ce25443dd0d731be42dc04eb143300183ac06f80f5028604484a6697cc1b4836806d996181b863678bd397ae2f685ee06ce0d1912e02540aea8a99⟩,
⟨1739,0x37adba9da66b184941b60c803f01c00b204c824410e08003c81840b0020,17,0xf4b1aa626484e106b21b8a38546f809d6153225408938f502860575489094cd⟩,
⟨1740,0x1b22d63092844210007e83c81c00c905e02a413209104001840bc05801f00f0070020,17,0x6b92d502e84b3a11240cf04e8046f91371532448499f1127286650c0aea94cd⟩,
⟨1740,0x6d33645ac612508841fa0f207002a413209104382000f206102c00f004001f,47,0x14301d284b12ca05b14b6209ca02da35286a015ec2b3037207b114e715dc1b306f909d600183d8090c854a0b685e107b484df1e763d8c1ea8ec22f685ee03260a9912a019585eb8f1c1fc050cca1815d51be0449c89094cd⟩,
⟨664,0x6ea84940f0070026412208704001e40b0020,61,0x39106d01b202dc83ab2d545950b2786cb0d981958326061d17ae18dc1ea97170c203c7081c11ad2e0c4de07610f201eb2418c7f00d8f1e763d8c7b40fc905305e98bd38da02f5c36ccbda17cc261458606e197b81b4836786ce0d1912e02a644a81433286057547580df02f8c449c89094cd⟩,
⟨1739,0xdd509281c00a804c824410e08003c81800b0020,44,0x96a240c26e87d011aa19b46e28a211c363854a7214e32cea059cbd38d5f2d905b243dd17ae12e85ed06578d0c2f865ee065c0d0e1a2834406f909d615322540a1815d500185f188939121299a45a414c0df0⟩,
⟨1740,0x33210007903c41920c105b8264122087,18,0x9d00f15257c54d8b98177c2dd63bc4b7b96f42dec5bd4b7996f22866449c8909169⟩,
⟨854,0x6b183200e006802dc1600a0048821c10007d03c81840b004101b809004001d,10,0x1ab090507421ac875f0df013ac288407c800c⟩,
⟨854,0xdeb6ea7645ac6cd109282000fc07903c41c0099048821c1000790308160048020,26,0x333099211be4b00b9816ec06ac46bc81f06cc0c203b844eb0a9912a050cc75811271ea050c0aea9121299a45a46f80e15⟩,
⟨854,0x6f5b753b22d6366884940fc07903c41c0099048821c1000790308160052020,20,0x1f565bb432f86b213262bb81ab0e1513ac2a644a814302baa449c89094cd22d237c00b3800c⟩,
⟨1631,0xdeb6c8358d9a212505e41fc0f207883801920a804c824410e08003e81840b0020,22,0x31406c80c20197077006371f565bd0b8216ed2dd45ba03590a99286057548939121299a45a4b5416c7⟩,
⟨322,0x37adb22d6366884940fc07903c41c00a804c824410e08003c81840b0020,53,0xd4a1a760508515890313e60fe830505ea13d4381c36106c80d7228b862389681c1e197ca7216a82d2c5a7cb6516d31abe5b1cb6316c52d88262c6160c4612a2261c40a8dc32f905f0c1ab0b701be053344eb0a99092e2540aea800c1b5c1ee8bda17b8⟩,
⟨322,0x37adb50d916b1b3a024a07e03c41c00a804c824410e08003c81840b0020,29,0x66611a453905768aee2dda357c3590aac1c2a2048b0e16182c2236f00a10df013ac2a644a814302baa449c89094cd2f4e1ee8bda17b8⟩,
⟨854,0x1b20ce802780f207503901980c205a01f00dc04000e,6,0xb2883ab1a5430506a50c38⟩,
⟨1631,0xbc02000f2074033016007803801900a4048014,5,0xd2e100012d44e284bc⟩,
⟨558,0xda767402f00e005b827810007903081680b003e01e00e006e0290120080028006,24,0xd840f38117167a2d4813d032c05021ad634a86948c14130c0d586a50c380cbe1f843f1090516e037c031d84bc⟩,
⟨854,0x69b0494179080038015009904382000f2072,6,0x69488001004357cb6207ba⟩,
⟨854,0x1baad3609282000e0054026412208704001e40b0020,33,0xd361b663528be5065f045c1f8448283560978051c30e80f90c98184031d8ee11dca27584a814302baa003cbe597cd2f4e2b243658df21532059c3dd000c⟩,
⟨1212,0x358d9d00b003c81e20e0064830417c0b704e826412208704001840b0020,18,0x35c865617422f5c31a8f001e383eacb7597042dee5bd4b790ee0224e3d408909169⟩,
⟨322,0xdd56b184940e0054026412208704001e40b0020,56,0x2dd040b477e0eca11aa08b833c09681c1c0590254061d01f2184025e17ca2f9036cc6948d3b1a6c1f8448289c9031a5b24b55167602845390a718aee06ac059c3dd17b42f7027584a814302baa3ac06f8000f00185f18be597cd2242533414c17a715921b2c6f90a99⟩,
⟨1212,0xd9109282f00bc05b828010007d03c816007c03c0190090040014,8,0x118637202558aae1b8a53344eb0a99⟩,
⟨1268,0x6f5b69db22d90899c49417808003c41d00db06802f01600a004001e40b003e01e0080028005,17,0x8c31b9012ac4e50d4a1a7c4ff470a84bc120a05b0a6689d615322540a1817c3⟩,
⟨1631,0xd916a6c49417908003c81e20e006482f01600a004001840b003e01c008003a005,19,0x4f8cb98972c11be23545cf867802a659d4b2516c82d8a50cca1815d5299a5ef830e8a99⟩,
⟨854,0xdd509282000e0054026412208704001e40b0020,59,0x14082750c170ee035ac61c0d392cdc12d80d884f4120a25b40b6065f235e187407c864c207c5ed0308063b0d980d587708ee513ac25400060eb02f823d408b497a715921b2c6f90a992c285f286471586242e4864774153b2f765ef089394332860575489094cd053037c00a117c6⟩,
⟨1268,0x6f5b3a024a08f04681fc0f1070036c1920be054026412208703080e804001c,21,0x5b90cb840b431a96eb2e085bd4b790ee00b8a184054c89501d603d40a1815d522425334bd38c8e⟩,
⟨1268,0x6f5b7539d012505802020f1070036c150099048821c10007903901840b0020,34,0x1fd0bdf0d80054c30b862809e827c8b4b164a2c8659404cf896814425b18b6296c41c3638544c98b701be0125c4a815d5001836b86470aee1532538ca7214cd⟩,
⟨322,0x6ea84940e0054026412208704001e40b0020,52,0x182e258c61c0d55139434e44cf81b111802308707090512da056c0df16d82d9259d827a095229c8538c1ab0c8e2b0c485c90c8ee82f9454ecbe18dc02f785eec0a10ac90d9637c86f809d615322540a1994302baa0030be097c6224e4484a668298⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨347,0x24a07883b01920b70548264122087,27,0x57e47b113cc15dc5008a018f1415324dc4bbc177e1ed208f4b8d0ff01f92003c0060f501cae5ba87b4112722d24484a668eb0⟩,
⟨322,0x375424a070026412208704001e40b0020,26,0x85d90c52182056c8378ed41d7c40b477016e12dd45cfc7b18f681ed24dc40a111690530448489394cd286057547580df0⟩,
⟨664,0x1bd6dd4e9bb34424a0bf05002380fd05f02dc1620a004f826012208704001d80e203e01c00a004000c,25,0x86d1476386ca4f8e0724741de0b82884106c64928a12087d0cf01eac47a97b3153203e02aa000c1d943d48a5994cd⟩,
⟨607,0x1baad3703c01c00a804382000f2020,77,0xe1b145e32a0a738d511e0c4af872417042e5e5bacb74102b053052cc36704b82cea5aa0b2516d30a18144428a8f5225583b28b6416c72d8a5b10b64849803740c5c4bc17c700b4018c4b997ca2f865f0812f8d9c2c283700bde17bb2f705ed03dd00f802641550bd38ac91ae625c06f9034c13ac2a644a8143328605754a66800c1d6037c0bdf17c602841b4836b8df3⟩,
⟨664,0x6ea81c00a804c02000f206002c010406e020,11,0x1ee833097b412e632bcbdc0cb81a1c34406f917c6⟩,
⟨854,0x99c2f007d03c81600820320120080032014,8,0x930590028a84b4155c371451089d6⟩,
⟨867,0xdeb6d3b64224a0bc04001e20e005e02c014008704001e40e8058,18,0xb9892c01f8a3f3470d8d51133e27084e50df013ac2a644a8143328605754a6697c3⟩,
⟨867,0x37adb4ed9089282f010007883a01c00d0058028010e08003c8160040019,31,0x5248a1b94af25804af8bc9178b2e625de8bbc977e280857c09fe8d3e1a940d8ca598e1506ac24140b60a9912a050cca1815d5299a03e000617c3⟩,
⟨1208,0x24a08003c41c00c9050027c122087,19,0x498095f10cd1e145cc0b7c17042dd85ba08168f5225583b28a1994302baa3ac08af94cd⟩,
⟨867,0xda76c873a024a08003c41d00e0050026012208704001e40b0020,16,0x2d8e0d8cb201642037412e054c89502baa00308af94cd22d237c02aa17a7⟩,
⟨235,0x69bb3a0267050826012208003c81c80b0005,19,0x3ac27d064c0c3a18ec18b83ea226a0d30a6689d6153237cc24b8950286003e02aa17a7⟩,
⟨306,0xdd569b81c00a804382000f2020,49,0x15601db2566c7500ec71e145d58b9e175f2e085bb4b7516e8205a3b280dd058729c82bb81b180eb2a765f286e017bc2f765ee0bda07ba02641550bd38ac9053045a412f8df2153253344a814302baa00307580df002841b4836b8df3⟩,
⟨607,0x24a08003801920a9050027c122087,10,0xb0891371cee4ab0758114a1e1c50c0aea94cd⟩,
⟨664,0x1baa12504001e00e0054828013009104382000f2058,38,0x516099f2da6386cb6216c914884b004ba1137267c5f28be18d9c1aee5850bde17bb17aa5ee0bda098404be3c707880f0e1be437c0a1994302f7c5f188a514cd12e02540aea8a99⟩,
⟨867,0x19a212508142380a104c02000f207203401840b00370100050020005,13,0xc0c095201e8033805a02420fa80230554299a27584b98a99⟩,
⟨1193,0xdd4e9bb3a217908c03f013809803c81c40c205801f00dc040005,23,0x14741ae031b011012d44818dc51168230070a867e069853344eb0a991be603f4bd417ab2d925b20b2516c5⟩,
⟨1268,0x8c0160070037010007c032014,2,0x27d0498⟩,
⟨235,0x6eab4dc0f0070028413008003c8160040005,52,0x1c3a12942dc06240946240c2e304a11168230028e852009e83868254864c0c720d8cb3a964a2ca05b20b6296c412e825cc07597ca2f8636706bb8dc02f785eecbdc17b4130803f489a91311be45ea0bd594cd13ac125c36b897012a0575454c8df3⟩,
⟨867,0x69b049417808083c01c00a9050027c12208704001e40ec058,48,0x21824e9ca7391502ac040a431994ea2bc23b1078316ec0464435c72411bf1cc85c10b8d17162ee65d8c81c105e261e371c6bb09ca18b02758a198eb01be0003c006114a1f922bb8a668a990cba3b287a914302baa5e98bd397ae⟩,
⟨1187,0x6ea449417907e01e40c203e0190090040014,10,0x25a8dc51180385433f14cd13ac2a64b6496c8⟩,
⟨1193,0xcf06482c014c0a004b024411c087,6,0x118900b22ce3ac0007800c⟩,
⟨1187,0x6eab64224a0bc84041e007903b018409e03e0190090040014,10,0x70d94e71458128c6cf17c3299a5b24b6996c4⟩,
⟨867,0x1baad6309281e00e0054828012208704001e40b0020,49,0xc0c175a2ea45d086c920523b107f016181b86128c5eb84a92d505b1cb6203630a18144428a8498024216582aa005f00c63d4876517a700882610bd717b42f702758a19800c1d6037c08a514cd1f9250c04b809502baa2a6414c0142⟩,
⟨1187,0xd916b1f4dc2050c805801c00ce058028013c09804402000f207203881840b0020,24,0xc20189081b863918182e7c5ee065617bc1ad836006c217b42f54bda09841be05eac54c86d712a057546f997be⟩,
⟨235,0xdd569b81e00e004382000f2020,45,0x6c2180e32a07620f061d94128cb5417042d8e5b1078e171612ee3f807f117ca1b3835dcb0a0dc02f785eec1b18aee053003ac4b80df215322540a1994302baa00307580df02f8c0508369114a02641b5ca668df3⟩,
⟨664,0x24a07883801520a004c024410e079,47,0x42c89ca0e99284857b07a313cc15dc5008a018f141c8c5674ad211e229fc41bc76a0ece1d7c395c78e102d1e2637c854c8eb022d25c60b9b973f2eb25de0bbf130f26e23f248a517212e2c5bb0b8d0ff028605754a668df0⟩,
⟨867,0x21d0f8064031810007e83c41d00d005f02e016e0b004e0244110087,12,0x1da64068a1215eb217640d8af813c422ae5c84a021405⟩,
⟨1187,0x37adb4ed90899c46017807e03c414c08704001e40b0038,10,0x6a889c21f8a37144c90e151be02540a1817c3⟩,
⟨1205,0x37afb22d63e6884940e0050826010005802b0050020005,9,0xc130954043430e83ea0aa82a64a668d10⟩,
⟨1187,0xdd569b82f00e004382000f2020,63,0x30e025b0c130c3a042428e84f40c7212d4b279642094624140b609d6092e03f400617a82f5631307f512da2f763440be317ca2f785ee0bda0984226a25401b18ae315c82a64898829802841b48b76171a2dc05c5cbbf130f1f925c587f8137122d203ac8a501321d6037c0a1994cd286057546f986d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨235,0x6eab4dc0e004382000f2020,55,0x30cc6098aba1426371451096cd1c2a5b14b6484a306c65f0c68817bb2f7035f062617b428083fa84c20ae315c84b6889a913105305bb0b70177e2e345c5cb8b130f1fe04dc48b480eb1f92452809901420da45f1854c8950286650c0aea94cd1be63ac036b8df0⟩,
⟨306,0x1bd7d6309282000f0070033815009e04e026410e08003f81e40b203e,32,0x18141fe86220c2e17c42afc25e8a361b3e187407c86570ca218400c681670c765e9c3dd17ae2f682f5cbdc0df0299a275854c800c2db0267c4a815d5⟩,
⟨322,0xd6389282fc17808003c01c0099048821c10007f03c81800b2020,21,0xc4312fe14c8be589bb0da036d06cf8abc196e34405b80df0299a27582c70a99133e2540aea9234⟩,
⟨306,0x34dc100078038013208704001e40b2020,51,0x19ac45b8d6a13fe32046420d9d182434646220c2e028448d0bdd81321c3829109600eec1dc23b946f90a9912a050ccb2796c92db05f380758c6e1de25bc8b7a17302dec3c70b7596f5208c3d40a1815d518e63ac06f8112722421b5ca668df3⟩,
⟨322,0x1babd91e9b04ce24a08083c015008003c81900b2020,14,0x348096711dc25504088d9f299a275854c8950286059d8be707ba⟩,
⟨1187,0x1babd63092833819008083801920bc04e826412208804001900c205602a013c04001f,31,0x30286dc0a2b1300145470e04e129ce17f070b1182175e327c3630ba40d702e8481b91a52ca85aa8b6c17ce224e4484a66864c15322540aea8656⟩,
⟨1187,0x1babd63092833819008083801920bc04c824410e08003201840ac05401c00a404001f,30,0x2dc85c620521f405d0867802a6187430804a30cac193054c89502baa0030758164f2ca859d8be70bd71e38449c89094cd2f4e5eb8bda17b8⟩,
⟨1187,0x1babd6309282020f0070026412208704001e40b2020,56,0x237c403090c0e6c1dfc57809cb103d234a42e48688e48215e395476d0eca0c6618d431d84a3188830b855f8142031a1ee8bd717b42f702758a19800c2f9c449c63711282dec5c1077896f22de85bfcb7996eb2dea41187a814302baa31cc7580df022422bb8a668a99⟩,
⟨322,0x1babd91e9b04ce24a08083c015008003c8164040005,6,0xc681420f742a64a6697ce⟩,
⟨1205,0x1babd91e9b82020a804f02000f207203881a00b204f02680f806e005,20,0xca218ec70e07b829ce1cc8635874b1c2c34bc4aa01bd03e853344eb0a991be65994b6c17ce⟩,
⟨1213,0x22c0f4072036c190078036019a0c105f02dc1600a8050024410e079,16,0x28483b4c9cb15f721644cc475f0e571e323c6081491661be450cc7580df0⟩,
⟨322,0x34dc0f0070026410e08003c81800b2020,56,0x12cc387065414e717c23c1870b0d2f096a06f40fa0b9f17aa5ed00a109671b3e32b865b8d101a2237c84a8000c2db05f38b820f1c2468128c07584bd15dc04c854c96eb2dea5c84b7916f6208c3d407580df02edc5cfc894112118dc449c63994302baa1b5ca668df3⟩,
⟨306,0x1a6e078038013208704001e40b2020,56,0x7045ed058308b020dc1a681d08ed41aec3af88158e9e180e5ef83620c8e1b3a367c6090d19188830b80a104bd24685eec2518aee02642a644a8168e2f9c03ac637173f2edc44a0b7b17212de43c70b7596f5208c3d40a1815d518e63ac06f8112722421b5ca668df3⟩,
⟨306,0xd37038013208704001e40b2020,37,0x10b229ee4e8083711be1da83b44ad215bd2b2a54c875f102d1e3e3bb48b481322dd65bd4b7996f22e7e5cdc823112822423d40893943328605754a668df31d601b5c6f80c73⟩,
⟨322,0x37afac712503c01c009803c8180052005,6,0x3ea018015342dc06f80a99⟩,
⟨1187,0xdebe9bb3a20e004001e40d005901800a4040005,16,0xd2012b43b5805f0cec1cb016709d615322540a1815d51be65994b3b0167⟩,
⟨1205,0x6eaf4dc24a08003fc1c00d005d02c0140098048822010e06102d80f807803b01c0090040018,17,0x172f2dd64b0072b051f0a765eaca199430299a593cbe717a70aa8240c4a815d5⟩,
⟨322,0x1a6e078038015008704001e40b2020,42,0x8484b51c3825684ad86d30ff0367c45b87d41180230846a88f50946050840d01670f7037c8bd594cd13ac2540aea800c1d601b5c6f8164f2d545f3807597b82f685eb8bd385540264163854c8df3⟩,
⟨1205,0x26711207f02000fd07a03b01d00e507003041780ba05802a4140087,6,0xadd148c295852b87de9430⟩,
⟨445,0x34dc0f0070028010e08003c81800b2020,72,0x145a387029914e712b612d46be08b411aa2fbc3480be11870371c4178e161a7e34bc4aa0ba5033806f40fa0b9f1e322f54b8c17962e7e5f2c78d8e83261e36d07f01374157c32b854d0cb71a2034445b809d612a050cc0060eb01be059d8b5e96d82f9c03ac63997b82f685eb8bd385540264163854c914a1f923c38a1815d5299a37cc0a106d7⟩,
⟨1205,0xd9169b83200e0058028010e08003c81840b2020,32,0x21602e7c28e8ebe0d7018585ea86d318be5ef8bd417ab12a05754758164f2ca85aa8be700eb2f705ed0bd717a70aa804c82c70a991be63c706f806d7⟩,
⟨1558,0xd9185f82f008003f81e40e2068030810406e01f,8,0x1a9e27404bf09800cb6267c6f909d6⟩,
⟨1631,0x10007f83801920c105e02dc1520a60500278122088,14,0x94e16122b4856f4aca979c2ec65cb489b905925805100a19914a⟩,
⟨1558,0x34dc100078038014008704001e40b2020,37,0xd441a5e36e030b097e1300196c4cf8e1c0cbe367c25a863904be3c40bd589501d6037c0b6496d82f9c03ac2aa01320b1c2a648a50fc91e1c50c0aea94cd1be6050836b81bd⟩,
⟨1631,0x6c8b4dc0e0054828010e08003c81840b2020,19,0x3f8025a96141be050cca1815d52f705ed0bd717a70aa804c82c70a9922941b5ca668df3⟩,
⟨1633,0x3757a6ece884041c00ce04001fc0f207103401840b2020,22,0x4ad88b4156a1a405ea89d01458267c4eb16762d925b60be717b42f5c259c4a80a99299a50c0aea8df3⟩,
⟨1633,0x6eaf647a6ece884041c00ce04001e40e20680308164040005,28,0x1f61ce4079816d181824186a389551b8a28844a989d11c2c539c70e0661139e37c8a6689d615322540a1815d51be65f386170c44⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1633,0x34dc190078038014008704001e40b2020,44,0x1458387041794e703382b085cf8f192e7e2f549878d651af031a86bb06611e3837c86f8095000185b60be700eb18e65ed0bd717a70aa804c82c70a9922941b5ca668fc9286057546f986161b3e197c0de8142⟩,
⟨445,0x1a6e078038014008704001e40b2020,38,0x31c84e712ce3d4828b0c5b1ad246fc7f016e80cc2367c32f8aee0c2c06f46f90df02f562540a1980eb2f705ed0bd717a70aa804c82c70a9922941b5ca668fc9028450c0aea8df3⟩,
⟨1255,0x1bd7d3703c01c0098030016409004101f00dc06202000f8074030014,19,0x16dc6218532185a12982e304a1120622d054d0cb72c9e5950bdc17b42f5c5e9c2aa061d⟩,
⟨322,0xd3703c01c008704001e40b2020,53,0x14f320123fecb9f8ff71d064c3c8b31374173e317c62e8c5b02a6042427388c20c72148028e80fd226a44c40de8fc9229405085b817a82f562540a1994302baa53340060eb00dae37c0b2796762f9c03ac63997b82f685eb8bd385540264163854c8df3⟩,
⟨445,0xdd5eb1c4940f1070036012208704001e40c0029,25,0xf3027fa34fc70b17cb12aa26746da09d31a1a1ff065b8d1013ac25406d7115f22d237c00c68a992baa5f3800614cd⟩,
⟨1205,0x3645a6e070028010e08003c81840b2020,21,0xf362dda323825a8c5f2c2837c063997b82f685eb8bd385540264163854c915f028453346f986d7⟩,
⟨1255,0xd3706401c00a8050021c100079034016404001f,40,0xa3a0d5472b04db116e23544aa04a32f505eac4eb09501d60593c0c695d52f9c003025a81bd0f705ee0bda17ae2f4e1550099058e153231cc07583a11d7c45a46f8115f028453346f986d7⟩,
⟨1255,0x69b832010007002a014008704001e40b2020,42,0x4be8656258036e05ea913a101631a840a0d7609ce4f2472b8f1c12a050cca1815d51d60457ca669169096a06f43dc17b82f685eb8bd38c7301d618e425c01420dae37c02aa01320b1c2a646f997ab⟩,
⟨1187,0x69b82000e0054028010e08003c81a00b2020,58,0x62d95e212b44eb470e1392258044e028f8d5d121422dc46008d51a5e255025189cf1be42758a1994301d60457c8b48167031a5f3800614cd096a06f43dc17b82f685eb8bd38c7301d6193031c84b802841b5c6f8055402641638bd58a9912a057546f996e82e605df4b7604e7⟩,
⟨1187,0x34dc10007002a014008704001e40b2020,32,0x2bc44034800103c1adc35d8251973c2dda5ba82738eb022be53348b48df0096a06f43dc01422f705ed0bd717a70aa804c82c70a9918e603ac36b8df3⟩,
⟨1187,0x1a6e07002a014008704001e40b2020,28,0x116e19c84ae94e429c6128c25a94cd12a05754b3b17ce1b5c06f43dc01422f705ed0bd717a70aa804c82c70a9918e603ac36b8df3⟩,
⟨445,0xd37038015008704001e40b2020,42,0x2d029906aa202c45b814e0c3a18e4290051d01fa317c89a91310212128c0de81670f705ea0bd594cd13ac1b5c4a815d50018593cb3b17ce01d631ccbdc17b42f5c5e9c2aa01320b1c2a646f98142⟩,
⟨306,0x69b81c008704001e40b2020,28,0x1eac46fc81e0fea2e7e2b8c5721716261e0a607f813711f9206f48b4915f028404c86398a99286650c0aea94cd1be63ac036b8df0⟩,
⟨322,0x4ce24a0bc05002300f005882a012208003c8160040005,12,0x2f4e35a82aa06940234449c47a8df2299a27244eb0a99⟩,
⟨445,0x17804001e40d006102d0160070037,3,0x26e84c309c9⟩,
⟨558,0xce805e01e00e005b827810007903801840b405801f00f00700370148080028005,9,0xda11b6808b84090167001e27246d181bd⟩,
⟨364,0x37af9d008003c01c00b70540278138099048821c10007902c010406e020,34,0x2810c1209d430e03b8099a096c34e40b601b11b365eecbdc17b40f7408b80de861d01f219303080c810c765e9c4eb000c2c9e59b848296c9132a37c868c8970⟩,
⟨665,0x37afa6ece883c01c00a804001e40b0020,19,0x1a7c45b896a037a1a5062c0d6a1be459d84e489d6120a5b24a18097012a0575454c8df3⟩,
⟨364,0x37af9d012504001e00e0054026412208704001e40b0020,7,0x5b07708ee515322540a1815d5⟩,
⟨364,0x37579d012504001e00e0054028012208704001e40b0020,37,0x1730257c5bb01b1102b0d9c01689560eca2f6803e002301ba040c15500b609d6286650c0a668eb01be05aa84b80a992f7c26546f9095002845b24b3b16422f9c0030aea97a7⟩,
⟨1187,0x1b22ce8099c4941780a002f014008003c81a00b0020,7,0x23786e4069418b02a64a669430⟩,
⟨558,0x6eaf3a024a08083c01c009e04001e40e005a02c00a4040005,24,0x45c289026d89ca133e3870a738e1602c82758482943012e0193031d81670fc22540b64818d15325754be714cd⟩,
⟨558,0x6eaf4d99d012504041e00e005402781000790380160040005,17,0x5b6117017744ad822e0f745334b2a16762d545b24be7097012a0575454c863b⟩,
⟨1205,0x1babdbeed3b645ac712504041e408003c81a40c205a02c00f806e005,19,0x34e46aa8d4a146c27284c689a01c38539c70b01be1be453344eb0a992d925b60be717bb⟩,
⟨558,0x6eaf3a024a07803801500a004f026412208704001e40b0020,35,0x3e1090e0c8e096a36746cd92342f761b38bdc17b4045c193031d8df0286650c000616aa2f7c35d82518aed02d853344ca8df22d9259d8be70d1912e02540aea8a99⟩,
⟨1255,0x3757ac612504041e00e0054028013e099048821c10007903481680b0020,55,0x446cb7f90cf17425ba4b7408d50d7240ac33c0c470d8e289060a09ca12d6267c4b40e1c29ce38583ee8da002c8204840a818d0fc2059c3dd17b42f7037c84eb0eb01be05aa848281422d9259d8b2117ce00182bb8a668f502860368c68c897012a0575454c8eca⟩,
⟨1255,0x1bab12504041e00e0054028013e099048821c10007903481680b0020,22,0x33514e71184385825a81be1b3a366c91a17bb09ce533400616c92f9c26546f90d1912e02540aea8a99⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨558,0x37579d012503c01c00a8050026412208704001e40b0020,33,0x7ba101e48707d511fb2dda5ba88158c070d8832382738eca045c3ac06f80970028459080060d7609462bb40b614cd153226546f909502d9259d8be715d5⟩,
⟨322,0x1a6e07803801500a004382000f2020,50,0xbbf95142dd008c481589af29ce1b3846f0e161ea43b28bda011a06ac0c6c07c01ba040c15501170aed02d80d30a668eb01be0003cb550905286025c054c97be132a37c84a801422d9259d8b21000c2baa1b5c6f997a7053204c8be700eb⟩,
⟨322,0xd3703c01c00a804382000f2020,10,0x88b041402840a646f984970dae5f380758132⟩,
⟨364,0x1b22ce8092838014008c04001c00c905482801220870400160070020,19,0x184030e8ee10cf029100dd08df257c097c54c8950286600308a517a71e1c50c0aea94cd⟩,
⟨558,0x1babce809281e00e0054826412208704001e40b0020,66,0x60503ab1aba0f54acc09a529ce19306a50c381c2c18d481c04aa0c3a27285570d8f09be18406e411bf1f0a40f87700f621a323d40a199654139225c0bd317a72f084c3cb8217162dec5c68577016c2e5e5c6482f0d7609463c38b648eb022943f24a1803f5092e26546f909502baa59d8b2117ce13ac37c0a668a99⟩,
⟨364,0xdd5e7404940f007002a412208704001e40b0020,40,0x2ba226944798f061d9404680dd0554045c2bb80b6172f2e085c64b8b105e261e35d82518f0e07ea5e9c4eb0a99092e00307580df02c8459d8b6497ce132a37c84a8114a299a3f24a1815d5⟩,
⟨558,0x1bab12504001e00e0054826412208704001e40b0020,25,0x66a258036747b008dd1a3244844b80a992f764cf8b0a17b82f685eb80b609951be425408a50df0286650c0aea94cd⟩,
⟨854,0x1a6e08003c01c00a004382000f2020,41,0xe560a400468a1b88df257c097c78717ab1532003075816422cec5b2436717be2d545f3899f0fe02c285ee0bda17ae02d826546f909501be050cca1815d5229453341170142026403ac36b8df3⟩,
⟨1187,0x34dc2670bc04702300a104c02000f20680308160040005,15,0x12600848515037a31604eb0a9912a003f489894cd1be61b5cbd417ab⟩,
⟨1255,0x34dc2670bc050023009e04e026010007902c00c0040005,6,0x290011a2f562a646f98950⟩,
⟨1311,0x6f5f37424a0bd027813809803f01840ba05a01f00ec064018,8,0x18f016f431405c60c7214742aa17a8⟩,
⟨283,0xdd5e9bb3a20f007002a413c09c04c02000f206902d0160040005,45,0xc130236048428f8e1d131a1b0036116cb11b2359045a0d9b2f9405780d897ab28665aa84e489d6120a50c04b8114a0dae5eecb0a17b82f685eb84ca8df212a0230846004e72d9259d8b2117ce2baa533454c8df3⟩,
⟨283,0xd3704001e00e004382000f2020,33,0x10b09e812a8084811b1180139c25180fd226a44c41ab022e2f505eaca6689d600185908b2796762d925f384b809502baa2a640b60142026403ac36b8df3⟩,
⟨350,0x6eaf58e24a08083c01600a904c821c100079030816006e020,23,0x19a8a7388c21c2c12d40df0974191c36746cd8d8f1a3237c000616c92f9c5eecb0a09951be42b90a668a99⟩,
⟨433,0xd91099c4941780a002f014008003c81a00b0020,7,0x230c6e4069418b02a64a669430⟩,
⟨283,0x69b81e00e004382000f2020,57,0xe562848139c76988c32b3a4788a7f106f20d45d64b9f905e261e35d80d8815e1d943b507620ae415da2bb808d90631fc0585036717b82f685eb80b60fc922940508bdf099512e037c854c8950286650c0aea94cd1be6003075806d71be05908b3b16aa2d925f380758132⟩,
⟨322,0x1bd7d91674049410007883801500a004c824410e08003c81800b0020,46,0x5be169e02ca021c69484bc094212981b0018d0fc2059c8d788b80f7440f8bda06cc2f7034386881433299a3ac0b2789c9120a5b247a800f9001819e030e86102f4e3b84a1809d60c9818ec25c0df015322540aea9676⟩,
⟨322,0xdebe74049410007883801500a004c824410e08003c81800b0020,44,0x27fa34fc55781b01316311858f8c172f96487c90b92192f7036d077417b4195a35d83dd099003661f800a10d131be42dc0a19800c1392275848296c912a0457ca6691691be0187430817a71dc250c0aea8a99⟩,
⟨350,0x6c884ce24a08003c81e20e806482e8140099048821c0b0031,23,0x3c5481b177c2dd85b809f297312e5e5cc0b96972c11be46bc81f06cc28663ac08af94cd22d23d407709430⟩,
⟨350,0x364426712504001e20e806482e8140099048821c0b0031,18,0x7e591bf20884f2857608c324385844ade815e15323ac07a80ee822be50cca1814cd⟩,
⟨364,0x3757b23d63e7404940f2078838019a0ba050026412208704001e40c2058,29,0x13e52e625cb051811af207c1b30a198eb022be53348b48f502860193031d84b81be035d80de8c812c9e3168b6497ce12a057544eb0a99⟩,
⟨322,0x37579d012503c41c00a8050026412208704001e40b0020,57,0x774237e13a870814400a0426204c5896c182e31ecade816c173e5ee0bda0c1f0f7406cc3f0015e242e48647740d76037a054c640814211aa19e030e864c0c2018ecbd389d6153250cc0060eb02c9e59b8b3b09052d925f384a8115f299a12e06f80f501dc250c0aea8c5a⟩,
⟨322,0x1a6e07002a014009904382000f2020,53,0x172f280e4b0070b06a202c8323869911af24385f28be5903e1efe1f886da06cc1a205eec69a8d382f701f7c0c687e102ce5ed03dc17ae02843d40a19800c1d6027244eb0a99120a5b24be7143012a057548af94cd22d237c036b8c5a023603ac0990df3⟩,
⟨350,0x6eaf6fbb22d3689281e20e006802c014008003c81980c805a02c0090040005,30,0xb9792be280e52cca200e160d440590a1994cd120a50c04a815d518b434e06880d322f9636d069a89c92d925f384eb0a992f765ee0bda0df0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨322,0xd3703801500a004382000f2020,48,0xb6c22dc2ee869f02bc5f283f1064c1a205eec31c97b80fbe06343f0815902ce5ed03dc09840374050825c17ab00185908b2a16762d5427244eb0a99120a5b24be7143012a057548af94cd22d237c036b8c5a023603ac0990df3⟩,
⟨322,0x69b81c00a804382000f2020,50,0x2dc0c0a0b8c12a061c0d100a3a34a431c84b62f701f7c08b818d0fc205640b388b711805ed03dc04e701fa26101fa9135226244840a117a82f56533424b86d700185908b2a16761392275854c890502645b24be700eb28602540aea8df3⟩,
⟨350,0x4421f00e006402000f107403401820b70548280122087,6,0x9d012be1e2a3c38a19915f⟩,
⟨235,0x34dc0e004382000f2020,65,0xd1018662aa860509c201e62ae850989881b8a5ee070b08c02f680d8c27380fd13082b8c89a9131224205786be14042e5e5bb0b70177e2e325c68b8b9716261e3fc09b88fc9028431688b4915f023624144e481322da45b24b3b16422f9c03acbd417ab13ac2a644a8143328605754a668df300183ac036b8df0⟩,
⟨283,0x6ea81c00d805c02c014009104382040f2041,13,0xee82a7407386860adc2f8c37c86f8000c1c3c2b5868a0ac3⟩,
⟨283,0x12503801b00a0048821c102079,28,0x1a1a54d8bdc113a2e625ed0960098429663bb070b0e1c1bd8046c25c0df012a050cca1815d51c3c2b0c56a0ad322be2b5854c94cd⟩,
⟨306,0x37adb2112503e01e40f107403801a00bc058028010207e,12,0x2e5e4b00a038e1b15c02a64a1994302baa533470f17c3⟩,
⟨322,0xdebeeab4d824a079038015007903000c0028005,16,0x1952352839804ae02ce1ee86578df2153253344a814302baa32e0be31665⟩,
⟨283,0xdd509281c00a0048821c102079,43,0x3b98a1b8fbd226e050809911af01f240f830806cc242e3b847a817a713085eb8bda153a2f70343056e0add1be42540a1994302baa003075808ce15a83450561915f299a45a425c0e1e15ac2a646f8011b⟩,
⟨283,0x9281c00a0048821c102079,27,0x54d86f591bf1da23b3881696ec2e625cc0b9612be296638586f6011b286650c0aea8eb01c3c2b4c8af94cd22d22b5854c8df0⟩,
⟨235,0x1a6e070021c0f2020,41,0xfd40f7050240c003f52a6e36d070b0e1c2f9c34346880cb715ba5ee0bda098415c644d4890811b22d2457c68a0ad615a62b504670ac301d600306f90df01532533424b86d712a050c0aea8df3⟩,
⟨283,0x1baad36e7444942300d40380122079,16,0x20c845288400b372c282b94be30df216e037c054c94cd28605754bdc17b4⟩,
⟨306,0x34dc24a07c03801620910430200070020,13,0x2f30a841ee01571127229423d41a614cd2f4e5e98bd28e42⟩,
⟨322,0x1a6e07803801500a004c82000f2020,42,0x2530c5f0c1e240c6cf91a509be22dc46108e5208021cc63982992f505eac54c8950286650c0aea94cd2de438f0bdc17b42cec5f3808d97a72f4c5e94721171a1c80391072080eb1be641f436b8df0⟩,
⟨322,0xd3703c01c00a004c82000f2020,21,0x137320c8050891a107d1be050c0aea8e412e343900bdc17b41c8804c807586d713ac2a646f98df2⟩,
⟨350,0xd3703c01c00a804c02000f2020,25,0x8e515340c742d607b805322dc06f8034c15325754be7011b2f4e5e98bd28e422e3439007220e410dae37cc2a100eb⟩,
⟨356,0x4940e005802a414009104301e40b2019,10,0x55f0e2a0b5831cc6f80a99286650c0aea94cd⟩,
⟨322,0x69b81e00e005002000f2020,36,0x608585012e099502c80578bdc85b30a8405081a60950286650c0aea94cd2f705ed0b2117ce02365e9cbd317a51c845c687200e441c8204c807586d713ac2a646f98df2⟩,
⟨322,0x34dc0f007002000f2020,41,0xcc00b580c10bdc8498053a16cc31c850f0c1e134c2a11135226244840a117a82f562540a1994302baa5334b2117ce02365e9cbd317a51c845c687200e441c8204c807586d713ac2a646f98df2⟩,
⟨350,0x1a6ecbb866028011c06c02e016e0a8050026411008002080dc04000c,14,0x1aa860f0c72469426f91cc116e410082308732f505eacbd397a6⟩,
⟨350,0xd3703801500a004c82000f2020,57,0x13c925804f7c3511405191c54d8be5121c2c283304bdf07e20fc03168639815e0f702540a1994302baa5334b98177d2de45eecbdc17b42c9e59d8b6497ce02365e9cbd317a51c845c687200e441c820e8480e107d2dd038f08b481421be004c807586d713ac2a646f98df2⟩,
⟨350,0x69b81c00a004c82000f2020,34,0x62d12be18e64d7071a911d26e205786f8143328605754a668e3e2e605bc871e011b2f4e5e98bd28e422e3439007220e41026403ac36b89d6153237cc6f90142⟩,
⟨364,0x34dc0e005401e4040019,33,0x4e509f415802d405ac18e6097045b88c205e60c743dc034c153253344a815d52f705ed0b2117ce02365e9cbd317a51c845c687200e441c8203ac36b8df3⟩,
⟨350,0x34dc0e005002000f2020,33,0x12be18b44d7071a816426e205b02a1015e1be050cca1815d5299a38f8b98011b2f4e5e98bd28e422e3439007220e41026403ac36b89d6153237cc6f90142⟩,
⟨306,0x1a6e07002000f2020,40,0x198041902d61371210012600b6050f09a6150889a9131224205780a101321be437c0bd417ab299a275854c895028605754b2117ce02365e9cbd317a51c845c687200e441c8203ac36b8df3⟩,
⟨235,0xd3703800f2020,22,0x56a916922be330056b0ac30264046cbd397a62e345e947220e411c8039080758df0153253346f986d7⟩,
⟨283,0x358e0f807983c01c8069,4,0x1b0e35a4afd0dbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨235,0x69b80f2020,31,0x345469114301c54419008d8e2b21001e7c40817b82f685c6857594de283835d87220e411c8044fc36c0d61201003ac36b8df21be02a64a668df3⟩,
⟨306,0x6c8f5e9ac7d37099c3f81fa08003f81e40da05d02740f2068,18,0x6149291137652484d0099e1be4275837a00eb299a2a646f989502f8a5b24be717c6⟩,
⟨322,0x6c8f591a9bd3708843fc1fc0cf03fc1e40e005d02c413e09d04381e40e407103400a0034011,31,0x4ac494894bb1c0e36002de890310de229c4f7848708982f547dc09d60e521b8037a06e501d62540aea941c15d22a64a668df32d7a5f38be30db4⟩,
⟨306,0x1a6ece803c81e00e006c02c4150099048021c0f2060,55,0x31d44be01321c380508be58db4196e32b8bdc17b40f74492c2fe00d022040f8c37e06fd2f4e37c84a8000c28382ba0a6685b42de65bd0bc817962f3847e0b8216f2240c5c78b7a90461ea050c0aea8eb30e5203ac6888d9f2cca5f38be30a9b153237cc5b80df0⟩,
⟨306,0xd3703c81e00e006c02c4150099048021c0f2060,17,0x17b803005ed03dc17ae02645f38be30a9b16e037c037000eb299a2a646f9800c⟩,
⟨322,0x3643a6e08003c01c00a804c821c0f2061,22,0x6938d392f701f283e497b42f9c1ee0bd70d1915921c446f906e00de803aca668a9912a050c0aea8df3⟩,
⟨306,0x34dc0f007003601620a804c824010e079,27,0x4cc47d215fa2be404c8bb7173f2e6e5bc88fc10461be41ca4075943315d22a64a668f50286057547598df0028450706f99112⟩,
⟨306,0x1a6e07803801620a804c824010e079,15,0x26880990a9b02842dc06f806f401d6533454c89502baa4448a0e0df3⟩,
⟨350,0xd3703c01c00a804c02400f2005,23,0x9844e7806510341ee054d87280dda37c85b80df006985ea0bd589d60dc01bd007594cd15322540aea8df3⟩,
⟨208,0x34dd9d007903c01c00a8048021c0f2060,49,0x10611cc8402c5ea8487180e21e0be58db4196e5ee0bda07ba01a01cac20812ac2f4c1bf4bd38df20dc004c86888d9f2cca5f38be316f22e605bd882309a215362dc04a806f4299a2a647a814302baa37cc759815e001837c039480eb⟩,
⟨306,0xdebe9bb3a20e005401e40c0005,10,0xbdc01802f681ee0bd706e001d6533454c8df3⟩,
⟨208,0xd3703c01c00a8048021c0f2060,15,0x104007397a601a05e9c09917ce2f8c2a6c6f90b701be02a646f9800c⟩,
⟨208,0x69b81e00e0054024010e079,21,0x17b80f9a5ed03dc17ae2f4e5e986c804100284346422180d002bc1b8007594cd153237cc0061112⟩,
⟨322,0x6c8f3740f007003601920c105b82c4152099048021c082021,31,0x424c37d90be29f03990a8d1070205e3a387fb0ff426e65c64b7f96e0237e5d4cb9f97372dec5bd4b7996f223e83dd87a8072928663ad87e48ae9⟩,
⟨322,0xd3703c01c00b1048021c0f2060,65,0xd52200448f05f08d80293e227c4378897090e2f547680faf21a240b8be593741b68343465b8cae2f705090bda04101ea449289a597ae0aa61be437c072802844cd05748ae82f505eac4eb07290dc050cc75b0fc901a050c06888d9f18e616384b806f401d653344a815d52d7a5f38be30a9b153237cc5b80df0⟩,
⟨322,0x69b81e00e0048021c0f2060,48,0x10f05f2c2438db417aa32dc73217b82e2c1cacbda0e8308203d4895617ae26e84cf82a986f90e502af863781420b1c31cc6cf8970153634445b817a82f561ca437006f401d62a644a81433299a3ad86f80fc901a050c0aea8df3⟩,
⟨208,0x34dc0f0070024010e079,26,0x925063922044d28bd30f632de810407ad12860dda18fc22186ee028403406f817a82f562a64a66872901d650c0aea8df3⟩,
⟨322,0xd91e9bb4d826705401e40e2005,17,0x19f139c20143dd09d60dc01bd037200eb299a2a646f9895028605b24be717c6⟩,
⟨322,0x69b81e00e0054021c0f2060,52,0x17c234bc44b01f4196e32b85ea8b9f2f705ed00a10f1c097a5bacb908aee2edc5cfcb7b16f52de41bd88940f7f0aa80f8cbd381322d7a5f382c70c731b3e5f184b80a9b1a222dc06f807290dc01bd007594cd15322540a1815d51be6003024b80d0⟩,
⟨350,0x1a6e13383c01620a8048821c0f2061,52,0x173e40900ba16eb1a4e34e4bdd97070f941f24bdc10cd2f9c5ed07a90eca249428283e5881a15925eb831c93980f6a1bc039083e322aa454c8938ae91be45eccbd417ab13ac1ca437006f4299a2540a18000c092e3ac06f8063f0ae203ac54c8df3⟩,
⟨356,0x33a00e0064830417c0b70580264122087030808403c01c,29,0x158524304030af010b9046446fc3198efe2dd6392092516f72dec5bd4b7907141dc03b28308063b0e205e9c3949433001e00307580f50⟩,
⟨364,0x69b81e00e0054026410e079,25,0x17b80f9a5ed056487b82f5c059057705fe1a3237c86f817ab0dc05334a1806180c7e03ac54c815e02840340aea8df3⟩,
⟨322,0x34dc0f007002a010e079,73,0x100c2b025ba41189130206e45986398dc70704323862c04a90e6630283b9877400ce016869a8d271a5234e44c4874e059c5eec3e507c92d925a38b328734139e5ee0be701670f962068bda0f521d942b243dc17ae0c721bc0390855402d805782b8863f028437c8bd417ab13ac1ca437006f401d6533454c8950286057546f9800f00183ac00680df0⟩,
⟨350,0x34dc0f0070021c0f2060,37,0xed41d8841d00d6973f196e32b898797b826e85ed055f054a0b1c31cc6cf8970153634445b807290dc01bd00758a9912a000307580df022940340a668fc9028450c0aea8df3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨364,0x337424a07002a4132091044021c0c2021,16,0xc723b28308070f1cd62bb87b185fe0e5250c0aea914a299a186031f8a99⟩,
⟨208,0x1a6e078038010e079,18,0x12f86390dd615500b605710c7e05780a10eb001a037c0bd58a99299a37cc39480eb⟩,
⟨213,0x34dd9d007002c4150099048021c0f2060,24,0x22044928b7a00d51eb40f8c37e06fd2f4e37c039486e001d650c0aea800c15d02a649d813d101a053346f985b4⟩,
⟨306,0x69bb3a20e005401e40c0005,9,0xae52f705f38bda01322f5c37c854c8df3⟩,
⟨322,0x3757ac60f804041e20e8064830416008003b01c80cc06403001680b205402080f806002e00c0044014005,20,0x2a3850085d08d7c0336034419c0d8013f028b46218d2b0a642dc070b14e31c385390b6c17ce⟩,
⟨214,0x3643ac6d3708743e010107403801600a804f825811008703c8180030011,49,0xbe0130028e86dc014217ae399007e0774052e0adc1878c6918d41f283e496d82cca38704ce89602f9c0bc40b380d70f740358bda17b81be00d304eb06e00de81b9037280eb15322540a1815d501ce00306f914e329c853346f980d0⟩,
⟨215,0xd63e9b81c00a804001fc0fa06c03001680b204f02080f007403701800a0022005,10,0x4318c080eee284806896d22db05f38be30d10⟩,
⟨215,0x6d4358fa9bd3707201e20e8070032415008704001fc0fa06903001680b204f02080f807803a01b80c0050011,17,0x19b173e1ddc809044a0ee034fc6978d4301ae00306888cb72f9c5f186880c73⟩,
⟨197,0x69b81c00a8048021c0f2060,66,0x7bf151e17aa035cbda0c731c3838584ce89602f96257406280e9132c5f186da0d10196e0358a7214e3257c5cc0bbe173d2a6c5bdcb7b16f52de4039c7ad128608204ab07598f500b681bf0bd300d50dfa1ca0bd381321a2237c86f807290dc01bd037206e501d62a644a8143328605754a668df3001836b80681112⟩,
⟨213,0x92845822407883801620a004f8274132090,6,0x924910228384a18a669730⟩,
⟨197,0x34dc0e0054024010e079,46,0x4058ab318be38704ce8c5a12c05390a718fb301aa5ee0bda0ac90f705eb831c97a72e605e98b7a16f62de410407ad06ed0c7e110c37700c51be437c0bd417ab0e521b9037280eb15322540a1994302baa53346f980d0⟩,
⟨214,0x3c41920c105f02f016e0a004e8264122087,26,0xadd118220864944a120fab272446fc8578ed11d7c395c81696eb2dfe5bdcb7a96f32de43b808d294331d60457c8b48f50⟩,
⟨214,0x33a024a0788380192099048821c0c0021,28,0x19bc265831c10cf18e65bacb740f7f205a3954765063b0c22184006b0aed15dc1bd87a80a990e522540a1815d51d60457ca6697a7⟩,
⟨214,0x34dc0e0054021c0f2060,40,0x2ac03b64acd8f061e145d58b9e175f2e0854e8a7216ea2dd0263825c12ac205a16402c707030dea155006b17a7026434506f90a99299a1ca40758950286057546f9800c01a03ac00628df0⟩,
⟨215,0x34dc0e0054026410e079,35,0x202c5598c5f2f7038704ce8c5a12c05ed056487b82f5c0590a7214e315dc17f86f90df02f561b903728950286057548af80c5299a034030c063f01ac03ac54c8df3⟩,
⟨197,0x1a6e07002a010e079,39,0x28644058e160e18317cb6917b829c6267462d09602f9c5ed025c0ac90f705eb831c87210aa8035c2b8863f01ac03146f90df02f561ca437a06e40dca03ac54c94cd12a057546f980d0⟩,
⟨214,0x19ba12506601e20e807002a4132090044021c0c0021,16,0x1a202658bdc0f5c2f681bec36d0e6b18e02a64a66872912a050c0aea881f⟩,
⟨143,0x37afac8d3767444ce1a907903c41b00c9054823c10e07f03e81d009e03e01e00e0060011,12,0x11e066c5cf951c180e41a876a03d500183ad8bda17ae⟩,
⟨143,0x34dc0e0048021c0f2060,70,0xab0051b20183b1c8668232011e10402a98c690b1c31cc70e0e16133a5f384cb17c61a205ee05ea91bf29c8538cbda0e641ea44ab03158fb32f5c1be437c06400e50035868897a82f56275839486e00dc81b940758a9912a050cc007800c1d6c5d8c98793711f924d3cb8217162dec5c68b9797191fe00314a1815d5299a37cc0680df0⟩,
⟨143,0x1a6e070024010e079,18,0x7ad06ed0ddc023cbd417ab153203acb7b171a1fe00314a1815d5299a37cc0680df0⟩,
⟨143,0xd37038010e079,33,0x10c5217641bc8608ed41cd6056c75f102d053045a404796f62dd85b80b9f971a2e2e4c3c7f81371269e3f2475b00c501a037c0a66872901d650c0aea8df3⟩,
⟨197,0x19baca486601920b805b8240082021,15,0x42148bb103e2398469431c860f085c10a420787272f501ca4bd317a5⟩,
⟨208,0xd370380132079,35,0x1f7c639879f10e638a483e91270e521b8037a09502f4a5f2c6da0cb5198059d8be717c619821c3406296f21c7839080479433299a50c0aea80eb153237ccbd58df0⟩,
⟨143,0x69b81c0079,43,0x44dc62d098f25581e7c6398639250c15f02b005610e02150806800c52f965f386da17c62f4c32d46600cc12de45e943868e3c1c84023ca19943012a057546f90df02f505eac39486f401d6533454c8df3⟩,
⟨208,0xe003c41c20c105f02dc122021,3,0x1cac8af94de⟩,
⟨143,0x34dc079,40,0x23638ac832114a21001e7c40800d0255218e4a1817b82f4c345468297b42e605c6839397a50ac235d83868e441c82390072105421ac24020909008f0e5203aca668a991be65eac6f90df0⟩,
⟨214,0x33a024b078830416e0b1050026410e079,8,0x1ef85704a508df02c2c5ee4bdb008f⟩,
⟨215,0x24b08003041760b7050026410e079,11,0x3e002fd92ca1be05858bdc97b6011e48382df9243⟩,
⟨214,0x92c1e20c105b82c41500a004c824010e079,25,0x410018e41349ca87b22820504406b80d627a24ec0a0b08f52c2c5994be717c62f7c5ee4bdb008f00183acc6f8120e⟩,
⟨231,0xce8030416009904381e40c2040,19,0x124853304081f4c5704a508c901b3e361868c96162f7c5ee4bdb0dbd011e37c09218a99⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨233,0x38210007002e816e0b0050026410e079,19,0x307c0ff8c8e27c63e00b98972c1be05858be717c60018367c68c8d0f2f7c5ee4bdb008f⟩,
⟨215,0x2000e006082dc1600a004c821c0f2040,13,0x16f42742398c9db91af14fa29e007480d71d6637c09070a99⟩,
⟨233,0x6688496101060828013209004381e40c2020,27,0x301c7c206c5166a124894a8410041a5e985b816aa2f9c5f180060d862c2c36f46f8120e1c3c538c6cf8d192f7c5ee4bdb008f⟩,
⟨235,0x125838010007f03c817004001f,14,0x3640c5c0cb61754b5517ce2f8c5ef8bdc97b61a1e023c2df9243⟩,
⟨215,0x3801820b7054028013209004381e4080020,37,0xc5d0d8a1b246038f84166a4ad431c80eb01d232603db0e1c1c2c1ff8a7214e31c3c035c06b0b702d545f38be30d9f1b0c346468796162f7c5ee4bdb0dbd011e37c09070a99⟩,
⟨233,0xcd1092c1c00c105882a0142099048021c0f2020,51,0x5e48b9d94af165a34fca8e01db24bc17ec0ff84ce0f64307c62e062901f2031c083820d0a3c0f8c6f90b702f965edcb2796652f9c5f180060d862c2c36f46f805bf2486155c2da11eb11ea505896693b027a2367c68c8d0f2f7c5ee4bdb008f⟩,
⟨283,0x12583801820b10540284132096048021c0f2029,48,0x1c943540aaf951c0ebc2cd40ff8c381c2c17ec60f8c5c18ec5044645077407c2104039600c602ce1f904098df216e036f4b3296c92f9c5f1800605b41d6637c02df924323d647bc47a941627a2367c68c8d0f2f7c5ee4bdb008f⟩,
⟨283,0x92c1c00c105b82c41500a104c824010e079,47,0x4bb4af211ac20023eb88c017262dee5cec7d50b2d2a3856680ff8c7b166a307c2fd942419101ec83ce811b27a24ec09670b702f9c5f180060d9f1b0c346468796162f7c5ee4bdb0dbd011e37c090705bf24863d402ab85b4⟩,
⟨306,0x24b060828413209003c816c052005,17,0xc708a410402f28c8a19105994be717c62f7c5ee4bdb008f0b7e490c8f591ef⟩,
⟨322,0x3801820b7058028413209003c8100052005,29,0xa8b28803858a8e0e1c1a3607fc4de87f9183e317009907e410265f38be30d9f1b0c346468796162f7c5ee4bdb0dbd011e37c09070a99⟩,
⟨350,0x2000e806d03401820b004c821c0f2040,15,0x29b053317312e783ea85968b701be05858bdc97b6011e48389218a99⟩,
⟨350,0x100070030416009904381e40b4040,36,0x2e8a5de85ce93ee2bc803dc9fa126c24e049a00af0df218aa3618b0b0dbd24862a6407e01f018703170a8e01ff183e0030be717c61b3e346468797be2f725ed80478df0⟩,
⟨215,0x1c00c105b82a013209004381e4080020,17,0x49202bc322020907b60284046c06b800c1b3e346468797be2f725ed80478a99⟩,
⟨283,0x133092c2000e004381e40e005a02200a404e014,34,0x98a900b1aa03720aaf95620ebc271070b0b8503fe07c061c04cf137a307c62e16c92f9c5f18687800c1b3e3618b0b17be2f725ed86de8df01026023c3f20774⟩,
⟨283,0x4cc24b070030416209004381e40e0029,30,0xa0885c2191e1754313811b00be019c208072c05a003180b387e4102637c86de96652f9c5f1800605bf248623d4a0b0d9f2f7c5ee4bdb008f⟩,
⟨322,0x12584001820bb050026410e079,14,0x7380b350bf64b285b816162f725ed80478eb31be048382df9243⟩,
⟨322,0x9984960e006082c41500a004c824010e079,17,0xfa627281ec80a1011b27a24ec0a0b0df02c2c367c68c8d0f2f7c5ee4bdb008f⟩,
⟨356,0x10007003041600a004c821c0f2040,14,0x73811f5166a32380af0b702c2c5ee4bdb008f1d6637c09070a99⟩,
⟨231,0x1c00c1054028013209004381e4080020,35,0x301c7c206c5191c31cc4e6899612ae267c3c38e1c0ffc539070f016401ce0508b5517ce2f8c367c6c30d191a1e5858bdf17b92f6c36f40478df0241c2a64a1800d7⟩,
⟨233,0x133092c1c00c105882a0142099048021c0f2020,34,0x5d10bd803e030e00580c1f18b8123831c8c88082449783ce87b2023603a49e893b011ea58d4be717c60018367c68c8d0f2f7c5ee4bdb008f2486155c2da11ef⟩,
⟨306,0x24b06082a014209904801e40b6005,3,0x1ed80990c88⟩,
⟨215,0xe006082a013209004381e4080020,22,0x3c387fe1328057862e013201d2155c073943001ae5f1800605b41b3e346468797be2f725ed80478a99⟩,
⟨214,0xe006082c4150099048021c0f2040,13,0x1430028403586cf8d191a1e5ef8bdc97b6011e2a6439480d7⟩,
⟨214,0x700304150099048021c0f2040,52,0xeec21a84218ca30bd617d05ef8e19183e2f58ab101ff2a3c54707c20b350bcc1c6864c0dc50f6c387070b07fe29c8538c70f016401ac1c7039480d70b7e2a645b816d22db05f38be3000c1b3e361868c8d0f2c2c5ef8bdc97b61b7a023c6f8120e⟩,
⟨215,0x4001c00b704381e40e005a02080dc060020,34,0xbbd9570288a57e08068d502a38557c6ab01ff0cd425c44e68c1f156a3170bdc17b52f8a5f38be3000c1b3e3618b0b17be2f725ed86de8df013ac2b0c687808f⟩,
⟨231,0x8003801700b7050026410e07902080dc060020,25,0x6b817ac2e80a8f151c1f082cd464700d716e05aa8be717c61b3e361868c96162f7c5ee4bdb0dbd1be02b0c687808f⟩,
⟨233,0xe006082c41500a004c824010e079,30,0x6a96f42dec18e47ad03e30ddc18fc22180e72f5021e4a0e08f51be016d06cf8d192f7c5ee4bdb120e1586343c04789502860575457780d6⟩,
⟨306,0xb704001e40c205a01e00e006e005,11,0x6cc4828c1f18b85b24be717c62f7c5ee4bdb008f⟩,
⟨322,0xe005c028013208704001e40b6020,23,0x1ae05eb0ba02a3c54707c20b35191c2dc0b5517ce2f8c367c6c30d191a1e5858bdf17b92f6c36f40478df0⟩,
⟨231,0x70030414009904381e4082020,22,0x7388c018b404c862e01422f8c00306cf8d192f7c5ee4bdb120e13ac2b0c687808f12a050c0aea8aef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨233,0x7003041500a004c824010e079,35,0x4ab039586391f005e984b00c8e082004c843c863f08861b9437206e001ce03a46f816162f8c00306cf8d192f7c5ee4bdb09d61586343c04789502860575457780d6⟩,
⟨215,0x100070030410e0790380168082020,12,0x1180035c099000c13ac2b0c687808f12a050c0aea8aef⟩,
⟨343,0x19a308002dc1600a804f027013209004381e40c205b02080dc060020,37,0x173c2ef62cb42458c0701641dd842086780c98104031c81570cce1f2c43c8b702c6a593cb3b17ce2f8c00306cf8d861a325858bdf17b92f6c36f40478df013ac2b0c64717a7⟩,
⟨384,0x10007003041780b0054027813809003c81c00b604101880a4040005,51,0x501cbca0c07295e1b187038e1c11f219404ad065a116c18e8bd4060f00c4385848502c5082025544aa0d3f1a6e11500b3818d10265f2cbdb96652d545f38be30d9f1b0c5858bdf17b92f6c36f46f809d61586343c04789502baa2bbc46108c0⟩,
⟨214,0x3801820a804c824010e079,46,0x1e006c6074e23e42e8890308c8104030781480cb418e4bd407b6030023080ab97a7020e035c8f791eb15c42b84572072901d250c04a815d515862bbc06b164f2ca85aa8be717c62f7c5ee4bdb000c0b683464687808f⟩,
⟨233,0x7003041520a004c821c0f2040,44,0x2bc82e7407b81ff03e003f061c0c5c1850538c9361268191c56480b20f851ed437c862a97ce2f8c0030ba4933f241c5bd8b8d0f9a1b0c58586de8df02f965edc9a78d9f1a32343cbdf17b92f6c023c9218a99⟩,
⟨343,0x8003801820a904c821c0f2040,14,0x647015e1f2c37c0b0b134f1b3e346468797be2f725ed80478a99⟩,
⟨356,0xcd2092c2020f106082701200790308168040005,14,0x3078410029a124860f8c5c2f9c3858a7197c62f7c5ee4bdb008f⟩,
⟨233,0x380182099048021c0f2040,39,0x301c7fd0b350d8a32380b2063a01d6326070e0e1629c8538c70f015723de47ac39480e915322dc0b5517ce2f8c003099f8df02f965edc907134f01ac367c68c8d0f2f7c5ee4bdb008f⟩,
⟨231,0x7003041520a004c821c0f2041,25,0x1320dc832380738f6a00183618b0b0dbd1be048389a78d9f1a325ef8bdc97b613ac2b0c687808f12a050c0aea8aef⟩,
⟨214,0x1c00c104c824010e079,40,0x1ffe2f5858f06b803fe2e8006b8fa015c81ca40738ac315de03a4bbf173f2e2c4cfc7cd134f01ac48385b817cb2f6e5aa8be717c60018367c6c30d191a1e5858bdf17b92f6c36f40478df0⟩,
⟨231,0x7403681a00b8050026410e079,8,0x1f082cd45b80df02c2c5ee4bdb008f⟩,
⟨233,0x36c1800a804801e4080005,11,0x3282080791141656fcae097b92f6c023ca668a93⟩,
⟨343,0x3801b40a004c821c0f205a,22,0xb7b8faa1f0a5470acd01ff18f6307cbe717c60018367c6c30d191a1e5858bdf17b92f6c36f40478df0⟩,
⟨356,0x30015009003c816c080005,13,0xca08201e4464785e519205ee4bdb008f0b7e490ca668a93⟩,
⟨384,0x3d01c00da06682dc14209904b024010e079,31,0x392087895e41daa4bb48d291ac2300482c7599243299a035859a8faa2e745cec596951c1b3e361868c8d0f2c2c5ef8bdc97b61b7a023c5b80df0⟩,
⟨415,0x1c00da06b83341700a104c824010e079,40,0x26564718119125521e2579076a92ed234a46b081f800f00183acc92194cd01ac2cd48060f512e745cecb9e8b2d16e03eb8b7b8faa2a38367c6c30d191a1e5ef86de96162f725ed80478df0⟩,
⟨429,0x380150099048021c0f2040,70,0x4a609a00f7227884e687f724bc583c70f14ab2958327c26581442abe076c0b680f71aba34fcaf212ed260052104ef019f03005e487d7173b2dee2cb47d50f512a3856680ff80fc02ae31ec60f8c5c02c803a46f90b702f705ed4be597b718aa5f14be717c60018367c6c30d191a1e5858bdf17b92f6c36f40478df00b7e490ca6680d6⟩,
⟨432,0xe006002a414009904381e40b4040,58,0xa180f6217444a68ab113dd2bd64fc4a011608299657901028b9d27ca5ca0bd017492e2c3dc87b98e7f1d004d44a8e126c24e049a02fd8a92256a57040ff81f01870055c60f8c5c1be45f38be3000c1d66367c6c30d191a1e5858bdf17b92f6c36f40478df00b7e490ca66920a⟩,
⟨432,0x7003001520a004c821c0f2040,26,0x4f11351148a3db02f28c90186432380d817cb2f6e31546cf8d861a32343cb0b17be2f725ed86de808f1be016fc92194cd⟩,
⟨433,0x70036813209004381e40aa040,15,0x67cac3920a036006b406b0c3a03fe0030be717c62f7c5ee4bdb008f⟩,
⟨435,0x7883a01c00db06002e01520a1048022010e040,11,0x5c6073f93512e1817ec54911052b8216fc92194cd⟩,
⟨429,0x1c0099048021c0f2040,40,0x18cc1afc3628c071fb04d444f105f10be432404fe0a45183e06c459a81b30e5206c090501ad16e03154b5517ce2f8c3acc6cf8d861a32343cb0b17be2f725ed86de808f1be016fca6680d6⟩,
⟨432,0x7002a0140099048021c0f205a,35,0x29082470691016811902e1841002a8282cadf92702b821bbc61c09cd02ae31dc60f8c5c2cec5f38be317be2f725ed800605bf2486533406b09d6158606b4687808f⟩,
⟨231,0x7002e01500a004c824010e079,41,0x30a2e7e0b404098e660f6c22f0a8e0c070e301bbc07381422cca5f38be30eb31b3e361868c96162f7c5ee4bdb0dbd13ac2b0c0d68d0f0be217942df9243299a035859a8c8e03602dc06f8008f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨433,0x9984960fd070028013208704001e40b6020,30,0x5ec06b81bf02e8090b15871f0a5cf4b7b8b2d1f54301c3628b702d545f38be30d861a32343cb0b17be2f725ed86de808f1be032382fa05bf⟩,
⟨231,0x3801500a004c824010e079,35,0x1d60428872c0f94059c409894a0f6c22f037781b12860482c0738e160bca17b00d816652da45f38be317be2f725ed800605bf2486533406b09d6158606b4687808f⟩,
⟨432,0x6601fa0fa07603a01b80b70548280132087,6,0xa5591af23665e4c79d8f77⟩,
⟨432,0x24b07002a414009904381e40b4041,53,0x1397266e4c2c99f971b1f8e55885d114300360557c07b8fca1aa03a406ab0dc824d849c02fd81ff03e003f061c09cd02ae307c55a8c5c1be45f2cbdb8c552f9c5f180060eb31b3e361868c96162f7c5ee4bdb0dbd1be016fc92189d61586343c047920a⟩,
⟨231,0x1c00a004c824010e079,27,0x3de4748104b0e302cd40a10c8e036048280738b701d66367c6c30d192c2c5ef8bdc97b61b7a37c0a6680d6158606b4687808f⟩,
⟨322,0x700368150099048021c0f205a,79,0x116c29104141482213c3c389f01bee25c870e125e279052ac7fe97922f16482ca42173e2e765ce87d7019f1ea23aa05969587166a2dc02da0eb31b0c585892185d80e52039c2df94cd01ac59d861d0dc80f72204ca8e0d4d201a37c0aaf80f71aa037c86de8c5503fe367c68c8c9f0996076c69b8d56139a27585618ab5035a5f38be317be01f8003062e0d0f183e5ee4bdb008f⟩,
⟨322,0x380150099048021c0f205a,51,0x1910348885608c83ff0208170c0f6e170cadf95c0220a57040a1100d1aa005506ab0dc81870204c4e68c77183e2ad462e000c1b3e361868c96161b7a37c092189d61586176039480e7035a343c2df94cd01ac59d8be717c62f7c5ee4bdb008f⟩,
⟨384,0x7002e016e099048021c0f205b,48,0x17ac2f2c35c100c24aa43c4aa08ba018503b540c011a8234a46cc8c00f50248630c874f17402e945ce874f8b3516e03acc6c30d192c2c36f46470c070d8a533406b072901ce2b0c0d68d0f2d545f38be317be2f725ed80478df0⟩,
⟨432,0x700334170099048021c0f205b,35,0x30a00cf9216186438582f605bf2da45cf474f8b3516e03acc6c30d192c2c36f46470c070d8a533406b072901ce2b0c0d68d0f2d545f38be317be2f725ed80478df0⟩,
⟨384,0x380170099048021c0f205b,23,0x2f6035c0df8174006c0a1801802d545f38be317be2f725ed856181ad1a1e023c39480e70be816fca6680d6⟩,
⟨432,0x3f41b00a003f41800b605882a014209904802000c205b0288104074038,16,0x1bee123c24703fb10602104348867a221423d43948c8e0be816fca669430⟩,
⟨322,0x1c00a804c824010e079,58,0x1fd80ca12941e1c4c094090360482c0c0177d2f165cf8b9d17201d3e3a786038e16166a1b142f605f40be4324064701421be42dc0bdb97b82f6a5aa8b69000c1d66367c6c30d192c2c36f46f809d61586176039480e7035a343c2df94cd01ac59d8be717c62f7c5ee4bdb008f⟩,
⟨415,0x1c00da04c824010e079,16,0x33e561c0738c3a03fe307c0c0120a02840030be717c62f7c5ee4bdb008f⟩,
⟨214,0xe004c824010e079,30,0x9a3934c2e185c282fd9105033e35406ab09cd156a0600905014201ce2b0c4eb01ad248616fca6680d61b3e34646f817be2f725ed8687808f⟩,
⟨231,0x4960f007002a013009004001e40b4005,34,0x1e38519011c1aec05504890820154c4ea85270b4426fc6d08d781be45edcbe216352d545b24be717c62f7c317060f97b92f6c16fc92197a80e2e31dc687808f⟩,
⟨322,0x67441e20c105d02c4150028,3,0x1ec89e893b0⟩,
⟨384,0x67441e20e006d03041700b7054028010007902d0100070005,42,0xbbf0a732808050892f15c41500327caaf94b3099603dc0ed8d501a6e07f840989c2139a26f86f90dbd18aa5b2462e0d0f187003f09218a992a6e5858a8e01ff183e5f38be317be2f725ed80478df0⟩,
⟨384,0x1c00da06082e016e0a8050026012008003c8168080005,34,0x960972c250c4f8c28e8a73015412480a104100a9e154c3f2058913aa06006f8161604103170b2101ff183e5f38be317be2f725ed8bd40c771a1e023c0738a99⟩,
⟨415,0x33a20f107003041700b6054028010007902d0100070005,42,0x92f15c41500327c0a1155f2966132c0df80f703b61e1c6a80d3703fc204c4e109cd137c37c86de97b82f6a3154b648c5c1a1e30e007e01ff183e5f38be31243153254dcbdf16162f725ed80478df0⟩,
⟨415,0x19d107883801820b805b02a014008003c8168080005,4,0xf0e1f904ab819f⟩,
⟨384,0xe006d03041700a8050026012008003c8168080005,14,0xcf818001ce082062e0d0f2c845f38be317be2f725ed80478a99⟩,
⟨415,0x34de10007f83f41e20ec074034018c0c105c02dc140040,16,0x293257909ca944527a24ec0b97972e151629fca2016162f725ed854014b3⟩,
⟨384,0xe006d03181820b8054028013009003c8168080005,39,0x4b28a0817312efc4afcab8156d2ac42e14a18019f2abe52cca8e0e161c3836186cf8d1b1a38345870f01801be036f4b0b01f01870317068781ff183e5f38be317be2f725ed80478a99⟩,
⟨415,0x24b07a03801820b6054026012008003c8168070005,46,0xbc914db2ef4327cab8155f099657a84d000f703b635343c38d501a6e07f8409951c2a6e27084e689be01ce37c86f80dbd2f705ed4b0b0c552f8a5b241040c5c1a1e590861c00fc03fe307cbe717c62f7c5ee4bdb008f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨384,0x70036818c0c1054028013009003c8168080005,51,0x491094692ab295829f4bc914102e625bf4bbd177e24bc55c0a43156d2abe5588a8e0e16170a38706c30d9f1a36347068b0e1e033e50c0a19948a290827780c00df01b7a58580f80c3818b8343c0ff8c1f2f9c5f18bdf17b92f6c023c9218a99⟩,
⟨384,0x3801b40c6054028013009003c8168080005,26,0x20804510a34154c169011700ca1f90bd4079115261c540c012430b7e2a641040c5c1a1e5908be717c62f7c5ee4bdb008f⟩,
⟨215,0x38018208703c8168082020,17,0xd703fc003060f89cd137e2b0c62e0d0f13ac359455a8dbd2f7c5ee4bdb008f⟩,
⟨429,0xce883c41ce0c005b82a012c08704001e40ee04101d00c0050020,22,0x7e28e1c2e4c219449d077612d4291042086910cf437c0b3b17ce2f8c5ef8bdc97b6011e27586e40fcd⟩,
⟨429,0x66e81fa0f1074039c1b80da06b83341800b7054028013009004382000f207702c013008203a0140080038014,45,0xb922a883f1cba49743212a42f03bf08410d50140024c12870aa6183c2e217b1082027c023208d711ea06b47e68f5516e059d810416422f9c5f18bdf17b92f6c023c00609d62f503720a8e0df02abe16fc92194cd⟩,
⟨384,0x7003681500a0048021c0f205a,87,0x430885088f520de43849cb86912e785d287688eb524b84c90522177b2ef25df898a94b72ace55c0ab115f82c1e2e144b9096b0f0e50c00d68144248616fca6680d7193e557c26580f703b607f40b686ed1aa034dca8e0dc82f50204c6bb09c2137e273463b8154156a2b0c4eb01802018561c6f90df01b7a585862a97c52cec5b24104164201ac30e807e01f01870317068781ff183e0030be717c62f7c5ee4bdb008f⟩,
⟨429,0xf003c81840b4038,10,0x68b09bf1b425edcbe217be2f725ed862e008f⟩,
⟨432,0x19ba12584601b60980480160070005,4,0x14010402a915bf⟩,
⟨233,0x1b60cd05402601200790308168080005,28,0x27e8385870f141118ec31dc0d8151c2a6e06b493612700bf6276c92185bf01d22a646f816162c845f38be317be2f725ed862e008f⟩,
⟨384,0x3801500a0048021c0f205a,23,0x35ca6686ed03605ea063b8ac313ac03a40c001ff183e3170b2117ce2f8c5ef8bdc97b61a1e023c00600d6⟩,
⟨433,0x2a013609804801e407401e00e006c030005,13,0x452018e10403db05180a325994be717c62f7c5ee4bdb008f⟩,
⟨435,0x24b07002a013009004001e40b6005,26,0x2382f30ebe204c3db07170bba36f4b3296aa2f9c5f18bdf17b92f6c01c02c485ac036217942ea8627248616fc687808f⟩,
⟨445,0x19ba1258260120079030816c032005,12,0x13a104038b8c8f2c845f38be317be2f725ed804785ac⟩,
⟨446,0x7002a013009003c816c080005,54,0xbbf0d9512204e703ba094a13e0213842695f0008e00f046b88f50a2c209042902f3064003f809488130f6c06f470b0e1c1b3e346c68e0d161c3c06cc2d60589036217942ea8627248616fc0b20a9916e037c0b2116652f9c5f18bdf17b92f6c343c0478070⟩,
⟨447,0x13383c01820a80500260120079030816c082005,60,0x86e4ac0bcb063929482f58326128d1a7e0ddc33c0ba010900200420819c0eec02e844f08a70912104033381080aa61bb4bd407b629665100a7385260fd0254c4c185861b4235e06f917b82f6a5f2cbdb97c42c6a59d8b5e89d615865e9c56216422f9c5f18bdf17b92f6c023c4a81430⟩,
⟨558,0x7902080a4022005,9,0xcd10265994be717c62f7c5ee4bdb008f⟩,
⟨607,0x33a224a07883801780a805001e40b60410140080036011,40,0x247e0508bbf12bf2ae055b4aaf8bd6174053902430484180e38584c085db0bd817d02f905fc1be45ee0bda96d22f9c5f185618d0f12a050cca1815d5299a54dcbdf16162f725ed80478df0⟩,
⟨665,0x19bacd189281f80f107003401500a004e826c0f205b02080a0040011,40,0x257e0508ab6924a17ac18e4243064c0d8c1a4ca720c801af8119070e0a1a157427f464c0ab61b8a288470b16aa2da45f38be317be2f725ed85618d0f011e5e9c4a814332860575494314cd⟩,
⟨669,0x6f5f3759a307883041620a804e826c10006102d81040700370140080034011,15,0x1dd842083bb0cf00e9c326065a0c724928333814211ea5950b3b17a7⟩,
⟨665,0xcdd668c4940f107003341500a004e826c10e07902d8104040011,41,0xffc289640343d9177b1850579092f140427d64a109f413f4251a557ca7182992a3830c8a1815372c2c37c014e825f250c5e9c117000c12a05754a668ac313ac343cbe717c62f7c5ee4bdb008f⟩,
⟨722,0xcdd668c4940f107003601500a004e826c10e07902d8104040011,37,0x12c02e6238707ff151e0d421b105eb04840d702e8014c829d2d545b60be717c613ac2b0c6878950286650c0aea95372f7c5858bdc97b6011e37c012f822e00184a18a6697a7⟩,
⟨778,0x19d112503f01c00be05d82b01500a004e826812007902080c0040005,32,0x21f6137c91c84b61c0e05a450d0861120832606e28a210d263858b6909d6250c533433396762f9c5f18bdf17b92f6c25405618d0f011e5090a1815d5⟩,
⟨854,0x12504001fc0f1076034017c0bc05d82c8134079030816c082037,25,0x177c247855c07038d80130025e863f89a01c3837c8bdc17b52f8a5b60be717c6158654dcbdf16162f725ed80478df0⟩,
⟨854,0x24a08003f41e20cd05f02ec16e0ae0560274134079030816c082037,12,0x2f2c571091c149f06ac4a34aaf951c1be04a18a669424⟩,
⟨778,0xce889281e20e005882a014009d04d02400f205b0208080022005,33,0xdc00ce2dd813886c6010212105d88ba006ac0c280a113d127602ba4a0e08f52c6a5a38b5517ce2f8c5ef8bdc97b61586343c04794cd12a050c0aea822e⟩,
⟨1032,0x7883801a00c105e02e01600a003e81e40b6041,23,0x5df0b979403258053906be0e1c1574326055b0dc52da45f38be30ac31a1e54dcbdf16162f725ed80478df0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1100,0x3c41c00cd06082dc1600a004e81e40b6041,22,0x95f13a02e625de8bbf14042508557ca718e1608105470be314332a6e5ef8b0b17b92f6c023c6f81286⟩,
⟨722,0xcdd03801500a0048021c0f2059,49,0x12c02e6238707ff151e0d421b105eb04840d702e80226030a05a44a1820801080aa6163863996aa2db05e9c56216422f9c5f184a81433286054dc0df95d5299a06cc56197be2c2c5ee4bdb0df00dda5ea00df018001ac0030687808f⟩,
⟨665,0xcdd668c4940f107002a014009b04c021c0f205b02c0104040011,22,0x360048417622e8014c851d013602b0b21164f2d545f38be317be2f725ed800609d61586343c04797a8⟩,
⟨1187,0x24a078838014007902d8160082031,31,0x501cb978c0712dc236047a96aa286650c0a9b8df018b425bc4ba8ac32d925f38be316162f705ed4bdf14b312e2343c4a815d52f725ed804794cd⟩,
⟨282,0x66e81c00a8050024010e079,51,0x1ae46540ba0246e11301850299082018e408405530b6c0468251944012de31684ba85dd05a41bb4bd417b82f6a5858b2a16762d545b24bd38ac42c845f38be317be2f725ed84a81433286006fcaea94cd03662b0c0df018001ac0030687808f⟩,
⟨282,0x1c00a8050024010e079,54,0xb988e9e180e4b00a59830b0d8c387070b02c511f223ec4ad090312aa34dc45b06e0118423d40c681670ffc204c43c87b603a00468a9b81bf286650c04a815d5299a06cc56189d6037c32380c00df02c2c5994b5517ce2f8c5ef8bdc97b61a1e023c00600d6⟩,
⟨384,0xd64e6e84cc24b070026012008003881840b005502600f0030005,20,0x17b02e1432b0c980cb6146436006bb0154122420805530e2e5ea0b5517ce2f8c5ef82df9243⟩,
⟨447,0x3376266125830416208003e01e40ee07102f8140098028,11,0x32984f288a70f1823d4bdb97c62f7c5ee4bdb008f⟩,
⟨447,0x337626612583801820a9050021c0f207703881680a0020,32,0x17042f606538bdf1c384b1074201bf1c2c326036006bb2d54207c75b13742c2c37c00f817ce2f8c5ef80060c38183e5ee4bdb0c5c26c03458687808f⟩,
⟨665,0x19bb07b03c01c00c1050024010e07902a8144080036,53,0x12812ba60ffc9d014bf1cc824cc49d17a014ac5c5cb8b0f5520c64cfc7420fe32b0e1eec5eb041024e049785ed048917fa37c8be58d0f103e3ad89ba16161be030e80ff800c2f9c5f189218a9926c03684be217be2f725ed8bdb808f12a03f244a5011a⟩,
⟨722,0x4960bb04c0078038018,6,0x31d051d0bf217dc2df9243⟩,
⟨778,0x66ec1ec0f0070036819a0c105d02a414009604381e4080036,35,0x4a0492215d327404aa4a5f89332df024e8bd00a562e2e5c58831933f1d083f8c3dd8df22f965edc40f8eb626e85858bdf17b92f6c023c6f8124315324d807e4894a⟩,
⟨447,0xf0070030414009004381e40b4040,50,0x5ec09e71744229c92f08d714140c287aa95870e2c06fc14c894a030025406e4095713aa315868b05b0035a36846bc0df216e037c0bdb96162f885b2406b011a187407c061c0c5c1a1e07fc60f800c2f9c5f18bdf17b92f6c023c9218a99⟩,
⟨447,0x70030414009004381e40b4040,43,0x2c18266906f1c2c4030a7191e21d384f8cbac973f257a5c5899f8e841fc64d3ca8e01bf26c037c8be597b701ac3ad89ba011a2c2c37c062e0d0f187403f00ff8c1f00185f38be317be2f725ed80478a99⟩,
⟨384,0x19ba12583c01c009804801e40b4005,22,0x4a8018012ae275468b05b0035a3684bdb96162f8807c0be717c62f7c30e060f97b92f6c3170687808f⟩,
⟨665,0x1a40cfee6e81e20e006d03001740b0054826c13008704001e40b4036010006c030011,43,0x43c894d020521ee08c8b93841a12745c58b9f97372b3a3a0082f130f1faa3d5483193531f9225306f9000f1d6c4dd0b0b0c5c1a1e54700ff800c2f9c5f18bdf0c7b2018561c61d0c1f2f725ed80478df0⟩,
⟨665,0x1c00c0054824010e08003c8168080018,52,0x26924c3c07b8fca1aa026804e109cd12ae0a649a8841013c4154c297054f0aa437c86de97b82f6a3154be296c926e8585861c00fc2f5a082062e16420b7e490c38a8d0f2f5054700c00a93153203580ff8c1f00185f38be317be2f725ed80478df0⟩,
⟨665,0xe006002a412008704001e40b4040,62,0x87313dd2dcc3920b8b0fc726364d1c4a6105e261e4d4427d065d1f9440304f105c4152235406e415870288104028b09c2139a06c018d809d09c004302c482992d9201c075b13742c2c37c061d0c38183e5eb41040c5c2c845f38be317be2f725ed82df92430e2a343c047818015262a6406b000c⟩,
⟨778,0x10007f83f41e20cd05802a410e079,13,0xfca261e57909a4934226e85858bdf17b92f6c023ca8e0df0⟩,
⟨1050,0x1a410600260080018,5,0x9e20a5c153c54c8a93⟩,
⟨447,0x38014009004381e40b4040,38,0x4f10a910288104018d809d0b1210689a8830a1c2c387068d8d1c1c3c0a640c00a930e2a06fc2df8a9900e004681040c5c1a1e590806b01ff183e0030be717c62f7c5ee4bdb008f⟩,
⟨1187,0xcdd092c15c0ac04c010407e03a016007003000a,6,0x32203350a32153c2df9243⟩,
⟨1187,0x66e84960b105482601200790308168082005,37,0x5c40820140004e84e009462104348867a266a4cdc47a96422cec01c00aa01ad248605102df816d1a6e27084eb0c5c18702b0cb648c1f2f9c5f18bdf17b92f6c023c38a8aef⟩,
⟨1192,0x12583f41e20ec07003401600a904381e40ee0690330160098041,33,0xd4617042e884a8156212e438706c88fc726364d24bbd930f268e5ee0bda97c626e858585618d0f1aca36f4bdf0dc81a6e40346f80fca1aa05ee4bdb008f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1187,0x125838015209004381e40b4041,54,0x4e841005a4170832209f010a24e7034884a3266a4cdc47a84a80e2a051057792430b7e5908b3b00d603e02ad40aa09cd2a3837c00b68d372abe03dc6a809c218702b0cb648c5c1be436f407e0c5503fe307c00617ce2f8c5ef8bdc97b6035a2758687808f⟩,
⟨447,0x1c00a0048021c0f205a,15,0x4c8372143012a0035caea94cd09462b0c4eb01bf1a1e023c006011a⟩,
⟨445,0xcdd092c13009003c81840b6005,2,0xde853e⟩,
⟨1193,0x12583c01820a904c024010e08003c81840b6059,40,0x13cc2e0444f08a708d612582448fd808201eec28c053d0b5831cc6f816162d7a5f38be3081f191c324031385f40baa179492185bf037a00309b00d781be43684be217be2f725ed8bdb808f⟩,
⟨1198,0x24b07803801820a0048021c100079,22,0x4a80bfa132a17b82548da11be45edcbe216aa2f9c5f18bdf17b92f6c343c04780d6023417d02df81bf⟩,
⟨1198,0x70030414009004382000f2040,51,0x3f187e48d501b9036004a50a33147028dc4b28a4414ee28982f58dc51c383858a7214e314ec4af4b8c0e841d044d3c9ae84ae2da45b60be717c61d6c4dd0b0b17be2f725ed86f80c8e0be417d02df81bd153206fc06b000c1a1e023c9b0011a⟩,
⟨1198,0x3801820a0048021c0f2040,27,0x4b107420e161c381e7468d8d1c1a2c12b89b017c6103e3ad89ba011a2c2c5ef8bdc97b61be006f454c81bf01ac0030687808f⟩,
⟨1198,0x1c00a0048021c0f2040,9,0xa93095c06f454c8d0f011e003006b01bf⟩,
⟨1205,0x4960e0050024010e079,48,0x1faa20c0420934c0d2219e86cf846509121040b9d05180a7a3a7c2c70c73180e177436287150bca17540de862715de490c2df96762d545f38be3000c01ac3ad89ba011a2c2c5ef8bdc97b61be032380df89d6158612b8687808f⟩,
⟨413,0x66901e00e0050024010e079,68,0x2bc840089ac97942f2c52c0a4f8335033a35f06bf0d800174199c44f0884266c4cd023784891f7a3f1020814e7296631cc2a98953130626542d98da11af037c8bdc17b52f965edcbe216352cec5af4be717c600e000309ba16162f7c5ee4bdb0df0037e27585619360299a25407e494302baa12d408d06ed01ac12b8687808f⟩,
⟨1212,0x66901c00a0048021c0f2059,38,0x70e0fbd0d421b109430c0702103f0c2c70c732d545b60be717c600184dd0b0b17be2f725ed86f80c8e037e2b0c4a80fc92860575437680d6095c343c047934f033a0468a6684b5⟩,
⟨413,0x33740e0050024010e079,29,0x96f12ea2aa425e019d2f505ee0bda96422d925f38be300d626e80468b0b17be2f725ed86f801bf158612b8687808f299a2540aea84b5⟩,
⟨1213,0x1fe0da06c02dc15208703c81c40c2051,21,0x156c26345154af2100b26b25cf85eb0ffa17f82f686038eb626e85858bdf17b92f6c023c6f80fc9⟩,
⟨1213,0xcdd83c01c00c105b82a414008703c816c082037,50,0xb9e179320e452c05d00bd61af835f84f309e7113c221025e949f0f761e3047a8fbd1f88539ca598c7312a6260c4ca8da11af037c8bdc17b52f965edcbe216bd2f9c5f1840f8eb626e85858bdf17b92f6c37c064709d61586343c0478fc9⟩,
⟨1212,0x1c00a0048021c0f2059,43,0x4ab0395863a12c018fc37286e40d702f585d0151e2a383f0c25e0c732d545f38be30c8e1586343c7e48e84269e12f40ce943012a0575425701bf26c0533425a93742c2c5ef8bdc97b6011e3ad86f8011a⟩,
⟨282,0xe0050024010e079,34,0xa59896e12e225d44cb04bc1d084d3c25e819d286025409b015d5299a12d456184ae037e4dd075b011a1be05ee0bda96162d925f38be317be2f725ed8687808f⟩,
⟨413,0x337424b05d82601200790308168040005,18,0x208060f013a04302c485f70a9e5908be717c62f7c5ee4bdb05bf2486317004797a8⟩,
⟨447,0x8003c81840b4029,3,0x1fe4409808f⟩,
⟨1198,0xcd204001e20e006d02dc16009b048021c10007f03c8168070018,45,0x10b617265df428e93152808189064f955f09963f3407b81db1aa034f46e409c2139a37c86de8c552d92035808d00fc03e030e062e0d0f2018561c61d15372c2c54700ff8c1f00185f38be317be2f725ed80478df0⟩,
⟨1198,0x66e81e20e006d030416e0b0048021c10007f03c8168080018,43,0x2a28b9893a02ef45df8942048b1c2c1aec64c065b01d64a1828c851d0154275425716aa01ac1ca42df92432f5054dcb0b151c03fe307c00617ce2f8c5ef86f8143309240f8408d17b92f6c2a64687808f⟩,
⟨1198,0x33740f107003681820b7058024010e08003c8168080018,36,0x2e622a28bbf13e927dc5574af200f71516510070e04ae09240f846f90dbd18aa046854c8c5c1a1e03f0a9b96162a3807fc60f800c2f9c5f18bdf17b92f6c023c6f81433⟩,
⟨1198,0x19ba07883801b40c105b82c012008704001e40b4040,57,0x139f262c4a10bbc977e1f9a353430786ca2966354069b81fe1b90104028083e71c2c27084e6809d09c004300928589095c50cc6f90dbd2f965edcb2116c90e5204682df8a9918b8343c61c100c2b0e30e8bd415372c2c54700ff8c1f00185f38be317be2f725ed80478df0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨231,0xe006082a012008704001e40b4040,62,0x9fa12462df64a8864f8fb1280e2a2c26580f703b652286a80d37134037200cf89c2139a26584ab8787095c05086f90dbd2f705ed462a97c52d92490c1040c5c2c8430e007e158701d230e8a9b96162a38039c0ff8c1f2f9c5f18bdf17b92f6c37c00ce8c7715321ca408d00d6001806fc687808f⟩,
⟨231,0x7002a012008704001e40b4040,15,0x1e4407381bf0410317068796422f9c5f18bdf17b92f6c023c00600d6⟩,
⟨415,0xce8e6904960f106082e81620a804c02400f2005,13,0x2d000ca1f90409814211ea5994be717c62f7c5ee4bdb008f⟩,
⟨1198,0x19ba08003fc1fa0f107403341820a8050826012008703c81840b4040,45,0x10b0a3a1974312124409963ec40ed95a31a7e5790546972f2df65decbbc94072812067c0ce97a82f965edcb0b072924862a641040c5c2c845f38be317be01f8561c074800c1874307cbdc97b6011e54706f8155f⟩,
⟨283,0x4960e006082c412008703c81dc0e0029,15,0x1dcc396011b11ea5994be717c62f7c5ee4bdb0813011e1f900b3800c⟩,
⟨1205,0x8003fc1fa0f607883a01b40d706683041740b0050821c0f2040,25,0x14ba24aa4950af51244151a3ec49218a992abe5de4bbd94092f7c5edcb7d979a2e5e501ca8e0df02c2c5ee4bdb008f⟩,
⟨231,0x70030415009004381e40b4040,47,0x44002fc85f7096a5c34a03811b1b9027103f208130f6c12b8b64811a0b7e490c54c8c5c1870561c07480d6187438786c316161b7a387068e0e161a3654706cf8d1601ce343c0ff8c1f00185f38be317be2f725ed80478df0⟩,
⟨231,0x38015009004381e40b4040,28,0x19410400a20553022e059c3f217a80f222a4c0738729023416fc54c8c1f0410317068796422f9c5f18bdf17b92f6c023c00600d6⟩,
⟨233,0x19ba12583801820a9048021c0f205a,37,0x12507c2385824914e327c45c587400e7a269e06740c00df21b7a5f2cbdb87290234082062e0d0f2c8403580ff8c1f00185f38be30eb626e85858bdf17b92f6c023c6f81360⟩,
⟨283,0x19bb12583d81c00c105c02c4142098048021c06c028,10,0xb871725220024a82fb87b10f7616fc921894a⟩,
⟨283,0x24b07803801820a9048021c0f205a,55,0x28706ae12811c384e80a20093312743d54ac3929522005c38494971a2e2e418c741811b1f9225286e4095713aa315868b01ad1b4235e06f917b72f885b2406b011a248631706878c3a03fe307c00617ce2f8c207c75b13742c2c5ef8bdc97b6011e37c09b000e9⟩,
⟨233,0x12583801820a9048021c0f205a,39,0x4f8c9f014e31c2c133c583106f2018478874e17162eb25cfc7420e8326ba4d3ca8e011b01d24d806f90d0f01ac30e807e01ff183e0030be717c61d6c4dd0b0b17be2f725ed80478df0⟩,
⟨231,0x1c009004381e40b4040,28,0x26984f8cb87970a1c3c06740c0110105322a4c07480e703fe307c6f816162f9c5f18bdf17b92f6c343c047800c01ac1ca408d0a99⟩,
⟨233,0x1e00e0048021c0f2040,24,0x952177068b0da12f6e5f10b5517ce2f8c5ef8bdc97b60e5204682df81be152606f40738a9901ac0030687808f⟩,
⟨283,0x4960b805802a410e079030816c0b2020,15,0x301c3628fdd18cc31cc6f816162d545f38be317be2f725ed80478c8e⟩,
⟨231,0xe0048021c0f2040,43,0x525470e140528084f806038d1c1c3c1afc2ee811b2e305df87420e8326ba4d3c074936015264dd075b05f10be406f40df00e70b7e2a646f816162d545f38be317be2f725ed8687808f00180358394811a⟩,
⟨233,0xdd587303940fd07b03c41d00dc06d035c1a00cd06002c415a0a1040013008202f,13,0x14b71c3855104328b920d22221885f88f52cec5f38394955f⟩,
⟨233,0xe0048021c0f205a,81,0xd4617042e884a8156212e43870a0113f127c4501c0748856193e561c4f813962abe132c0d8019d1ff803dc80681db2ef85d14ba007b718ee17606a80d372e1c5c34b85970c2e14128c2df951c1aac37206bb1101299a07fc0f800fc187030e80df89cd035a2ad406b8c1f18b837c86f80dbd2c2c3154b3b000c0e5204684eb0ac32f4e2b1007380d62c845f38be317be2f725ed8687808f⟩,
⟨384,0x1e00e0054028413009003c816c082005,40,0xd8c1398326065a091218e4208127d0aa60420bd405040f6c14983f409950b6636846bc0df22f6e5f10b2a16762d545b243948ac42c845f38be317be2f725ed84a815d503662b0c687808f⟩,
⟨413,0x67444940fc07002a00f205b02080f8040011,11,0x11904fe86931c2c5f18bdf17b92f6c2b0c687808f⟩,
⟨446,0xce884001fa0f106683041780ba05b82c015009d04381e40a8028,21,0xffc28964030af2177b18504fa0a0207b227d64a34aaf92842a3854dcbdf16162f725ed80478df0⟩,
⟨665,0xd64838010006102f0134040011,7,0x1b182420bb12d545f38be317be⟩,
⟨413,0x66e81c00a8048021c0f2018,51,0xd5892f13d627e806f894692842a382e8014c819d0c9819681170639082049f42a981080e525e9c56216422f9c5f186190ae415c22b8857194cd12a050c0aea81b31586343ca9b818001d2039c08d00d600185ef8b0b17b92f6c023c6f817a8⟩,
⟨271,0x33740e0054024010e079,25,0x4f4021e03e02c7019d2c845f38be317be2f725ed8394811a13ac53344a815d503662b0c0738d0f011e03a406b000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨271,0xe0054024010e079,56,0x2efa5cf8a020e9f180e57c018586c61c2c0b1447c88fb1206255469f8d37116c23080c68167102621e43db01d0021e54dc0c0143012a02b8457215d5299a06cc6f817cb2f6e5858b3296aa2f9c5f18bdf17b92f6c003006b07290234275856180e71a1e023c64700e9⟩,
⟨384,0x33740f0070024010e079,53,0x9990d201930108046f0c723f70208127d18e6154c0840953132a16cc6d08d781be45f10b3b16c90e5227585618ac42c845f38be30c8e26e85858bdf17b92f6c5ea04a815d5267e2b84073811a1be05f2cbdb9360299a06f407480d60018343c047810f⟩,
⟨384,0x19ba070024010e079,43,0x1ae05d00bd62a383ffc7ee8c7315500600bbf173f2e2c4cfc7f18ae115c84d80aea94cd037a5f2cbdb96422d545f38be3000c01ac1ca408d0ac301ce343c64700e926e8043cb0b17be2f725ed80478df0⟩,
⟨214,0x24b070024010e079,26,0x7fd170f18e6301c88085dd0d8a2bbc2df8df02d545f38be317be2f725ed806b072902342b0c0738d0f011e3238074810f⟩,
⟨384,0xf0070024010e079,55,0x22cc47d8678105c1b184850a2403382ec44cc8ba004202ff07ee0c7312a626546d08d781be45f10b3b16aa2d925f38be3000c0e5227585618d0f191c03a475b13742c2c5ef8bdc97b603002540aea973f267e2b84073811a1be05f2cbdb808f26c0533406b010f⟩,
⟨413,0xe006c024010e079,37,0x6b817402f58a8e0fff1fba5aa8be717c60e522b0c6878c8e01d24dd0b0b0ae42e2c3f8cbdf17b92f6c5cfcbbf133f15c2039c08d0df02f965edc0479360299a03580878180⟩,
⟨214,0x70024010e079,42,0x3600c7c180e1b289a4896f12e225d4639819d03005df899f895015c22b909b015d5299a03589ba010f01d22b0c0738729023437c0bdc17b52f965edcb0b16aa2d925f38be317be2f725ed8687808f⟩,
⟨231,0xe006d81ec0c105f02e016e0b0050021c080036,3,0x50984960a77⟩,
⟨233,0x78038015008704001e40b4040,68,0x1d7246b0946854d08144ef485915d325524e80a2014b101ce29c8bcf96f82dd65ba4b7417231c9e3be872907aa07c21e1c3c897a71b90154c2a7855413b6277868c8c580b6226540d68da11af037c8bdb97b82f6a5f10b6484971d6031708b301ff183e0030be717c62f7c5ee4bdb00d61be0490c54c81bf2f5031dc687808f⟩,
⟨271,0xf1070030414009904381e40b4040,38,0xb768f1c2e9255885ce8ba22bc8254007b899429c649b0938126802bc055c6f90df01b7a315407e01f01870317068781ff183e0030be717c62f7c5ee4bdb008f24862a648af80d6⟩,
⟨282,0xcdd092c1d00e0058028013008703e81e40b4020,32,0x20de5cf08060e522b0e2c182a78552099a04946f90dbd2f965edc7580c5c1a1e30e807e116603fe307c00617ce2f8c5ef8bdc97b6011e03586f81243⟩,
⟨350,0x4960fd07883a019a0c90608280122087,19,0x491876514b01e0040b4a4517922dfa5bb472c977a2efc455caaf94b329c63ac0921915f⟩,
⟨271,0x19ba07883801820a004381e40b4040,35,0x41bcb9e100c1ca4561c38f871d160c04682668e1602bc043c8af8eb018b8343c61d00fc22cc07fc60f800c2f9c5f1806b1243153254dcbdf16162f725ed80478df0⟩,
⟨271,0x7002a014008704001e40b4040,65,0x93a25343f347fe05f61aa018404e1159d040a5c9c08605891eaa3a5c9f1977e2dd05c8c2aa01c10e42071c72e900c1df439480ab89e20f165668ae08a0d29425e8cbd38791021e37c8b648eb018b830e08b301ff183e0030be717c601ac16fc9218a9918ee1ee40df8d0f2a6e03a4bdf16162f725ed80478df0⟩,
⟨267,0x337424b07883801820a104382000f205a,46,0x92313f42dfa327cbbf06c80d9407f8280810b1c2c2734270010c024a162489a913122be0f846f90dbd2f965edcb2116aa092e3170687916603fe307c00617ce2f8c03582df92432a6e5ef8b0b17b92f6c023c6f80729⟩,
⟨384,0x10007e83c41d00d006682e816009d0488230110087,7,0x3b2c9c91779203244d08ab955f⟩,
⟨413,0x26612587c02020fd078839c1c00d006682c00fe07903b81a40ca04c,14,0x6a30b8217445588a0113f12a6e5ef8b0b17b92f6c023c6f8155f⟩,
⟨233,0x38015008704001e40b4040,74,0x5c9823d2efa06740c00e1c1f9a49348570fb12abe354069b8dc80c2038584e109cd1eaa16c408601250b1225400e38554038227883c5959a0828570450694a12f465e9c3c8810b0e52043ca9b80e90f7231dc0df8df21b7a5ee0bda97cb2f6e5858b64800f092e3ac00f80c3818b8343c8b301ff183e0030be717c62f7c5ee4bdb008f01ac37c09218a99⟩,
⟨271,0x3a01c00c005702b014009904381e40b4040,18,0x9ce8a921f46055cb0b116603fe307c00617ce2f8c5ef8bdc97b6011e03586f80a99⟩,
⟨435,0x8003fc1e20ec074033418c0ba0588244110079,15,0x57a8a79957020de5df8b9e115c22b65ef8b0b17b92f6c023c8b30df0⟩,
⟨445,0x11806002ec1500980308160080005,5,0x791032c528454c8a93⟩,
⟨271,0x7002c41500a004381e40b4040,43,0x478874e100c2eac5cf00d9915b037a043c8aa11561be459087580c5c1874459870f0e1c1a38557c0af0e161a363618b0b0dbd1b3e34580748d0f153207fc60f800c2f9c5f18bdf17b92f6c023c06b0df0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨271,0x3801500a004381e40b4040,48,0x32c2cb477d126f2e785bb4bca177b2efc1e44a0394091c14043c549815e16e05edcb210eb018b8459806b1243153238786c316161b7a37c070e0d1c2abe385868d81ff183e0030be717c61b3e34580748d0f2f7c5ee4bdb008f⟩,
⟨446,0x7883a01a80d005882a0142099048821c0f2040,35,0x8dc7a8900c0ee83ea8ac3872c02ce1f9040985fb0f22278020a03f72c2c5994be717c62f7c5ee4bdb008f001e003024b8eb01be016fc9218a9911ea43a8549915f⟩,
⟨435,0x3801620a804381e40b4040,41,0x11e21d384030bab173c0366456c0de81be22be37c8b210eb018b830e88b300d61c3c3618b0b0dbd1be0387068e155f1c2c346c0ff8c1f00185f38be30d9f1a2c03a468797be2f725ed8047810f⟩,
⟨233,0x1c00a804381e40b4040,67,0x4e48940924624b8495098315cb2974393464f95ea2bc8132ca798b0620de5674acd900c23aa561c74e126f2e785e68b7d97942ef45decbbc977e280e50240d9810f2abe385870e0d861b3e346c68e0d161c3c03a49218a991b7a5edcb0b0eb018b8343c61d00fc22cc07fc60f800c2f9c5f18bdf17b92f6c023c06b0df0⟩,
⟨271,0x1e20e807002c414009904381e40b4028,23,0x1eb02fd8fa302ae58588b301ff183e0030be717c62f7c5ee4bdb008f1be045588aa05bf248653348af80d6⟩,
⟨435,0x66e81e20b104c0244050018,6,0x3d617a70a9e1550a66915f⟩,
⟨271,0x1c00b1054021c0f205a,50,0x3bb064410821a4433d03e60e52043c7d181b3028816fca66915422ac457c47a96162cec125c8b301ff1be016546f900d602a806b40df8c771aec2ad40b68d371384275861c0c1f158603a462e0d0f2d925f38be317be2f725ed8047800c⟩,
⟨343,0x12583801500a004c821c0f205a,57,0x23d2efa55887e68f50033a2e883c3895012e43870b0793f424e0055c2029616001e125c0f8116603fe03586f801ad139a06fc6bb0ab501ee35406f90dbd18aa327c26581db1a6e27084eb0c38158603a4b6497ce2f8c5ef807e000c18b8343c60f97b92f6c023c0879243⟩,
⟨343,0x92c1c00a8050021c0f205a,61,0x40a23581ec875c8ffc21604a1c72917a70a3a154c2a785520aa8055c92184971d6045982ca80d602a806fc6bb0ab51b902734bd40c77201a37c0aaf80f71aa037c86de8c5503fe06b464f84cb03b634dc4e109d618702b0c07496c92f9c5f18bdf00fc001831706878c1f2f725ed8047810f⟩,
⟨215,0x4940e004381e40b4041,12,0x2641b90a18095001ae5754a66800c13ac2b0c687808f⟩,
⟨306,0x10007e83c41d00dc066831816009b04c8244110079,10,0x938105727e8455cb0b17b92f6c023c8b30df0⟩,
⟨306,0x1c00a804c821c0f205a,75,0x4e5c46b8930214c393472417792efc28987e68f50033a1a44354078712a0194c4b90e1c2c1e04c81f3040716e05858b3b04971d6007c08b300d602a806fc63b8d76156a37204e6900d1be0557c07b8d501be436f462a81ff035a327c26581db1a6e27084eb0c3815865b24be717c62f7c03f00060c5c1a1e307cbdc97b6011e043c9218aef0e52055c06b80e9⟩,
⟨233,0xe0054021c0f205a,78,0x498077e2efc21047e68f55033a1aa03c389500ca625c870e01802f623ec4857128713e0561cbd3851d0a32153c2a9055402641ca40a2015715de490c2df80d7021e557c07b816d2f50354069b8dc81aec31dc0df89c2139a06b40aa0ab5158616544eb00e922cc07fc0f800fc187030e860f8c5c1be436f462a96762d925f38be317be2f725ed8687808f00183ac006b0df0⟩,
⟨271,0x92c1820b104c02440b6018,7,0x27c08b1853d0a7c179492185bf⟩,
⟨306,0x1a6f12583c01820b1054026012205b,18,0x30107aa0b1a15e40878627192017542f292430b7e3684be217be2f725ed8bdb88f5⟩,
⟨306,0xd3783c01620a804c02440b6040,8,0xaf214f83c88a93026423d46480a99⟩,
⟨343,0x1e00e003c816c036019,18,0x5fd09500ab216186f916aa2f9c5f182fa0d161b425f10bdf17b92f6c5edc687808f⟩,
⟨413,0x92c1e00e005401e40b6005,34,0x4f289e61c3a386844f08a7035621fc5fd07ce0fc822ec3db053e02ae345868c8da11af037c8bdb97c42d7a5f38be317be2f725ed8687808f0be8179492185bf⟩,
⟨445,0x19d107882c413209102b015008003a,3,0x29144f0115f⟩,
⟨445,0x3c413209104381e40b6040,25,0x3fb15263ba877681bd166a3ea85b80c55092e32386190c900bca490c2df8a992a6e5ef8b0b17b92f6c023c8b48df0⟩,
⟨446,0xce883c416209102b015008003a,6,0x4f1139d148a45508ab115f⟩,
⟨517,0x7e02000f407903481700b0038,13,0xd371384350c6e28c941c2c5b24be717c62f7c5ee4bdb008f⟩,
⟨517,0x33a21f00e003c41a00c105d02c01500a004001e80f206102e0160080038,17,0x7b2278829c4a0214e3040a204c4e097b72f8c54dcbdf16162f725ed80478df0⟩,
⟨517,0x33740f106082a012208703c81840b6040,43,0x57a8af80e161c385014a020d1b1a383878102977e190c16b02c48e4f07ce14f830117c6092e3ac064706270be817c42ea95372f7c58588b48df0037a06f82f292430b7e324054c8c3218aa5ee4bdb008f⟩,
⟨709,0xcdd84001d00da06803041740b0050024410e08003c81a0080038,20,0x2880252870e0990138e31cc74f973c14fa394872797c62f7c5ee4bdb008f1d6037c09218a99⟩,
⟨854,0x92c17609803c816c05200a,7,0xc8029e88d716e037c0409808f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨350,0xcdd84001e20da06082e81600a0048821c0f40790340184080038,26,0x6fc156228603b340af14402054385870e0d1b1a3829f41628e4f2f8c3ac09218a992a6e5ef8b0b17b92f6c023c8b48df0⟩,
⟨350,0xf106082a012208703c81840b6040,32,0xa78046089a91310e5205781ab07fe0fc8204c3db02052c845f38be317be00e0003064705f4037a06f82f292430b7e324054c8c3218aa5ee4bdb008f⟩,
⟨280,0xe0054021c0f2040,48,0x20543b2c70e0e1610aa1ca44e005b2025204602d607e41026278829f0791148a2a4c0af01be037a45a4a9b819d2f5a179464812430b7e2a64b0b0c552c845994b6497ce2f8c5ef8bdc97b61a1e023c0060eb001ac37c061900e9⟩,
⟨350,0x334626705d82a013609803c81a00c205b02c81040600280100068030005,23,0x1384326065a0c72492828e81490a08593cb2a16762d925f38be317be2f725ed80478ac312a05e9cbd407b6⟩,
⟨350,0x13389281760a804d82600f2068030816c0b204101800a0030005,10,0x92506390de018fc0af05fc1a3a023cbd407b6⟩,
⟨517,0x19bacd1867817c0bb05b82801300910438184082021,6,0x7a90ed70c721bc031f97a8⟩,
⟨329,0x99c4940f005882a012208703c81840b6041,63,0x4f2cab394bd28744004a268c28252214740a482052e465c20bce17962ef048ec91e923802bc527ca1207aa22aa454c47a967618645e9c68e8995158650cca73944013065f2c6bc17b82f6a50c0a59898212a05ea008487b60fd016546f9164f2f9c5f1868c8da12f885ef8bdc97b62f6e023ca66800c⟩,
⟨350,0x6b241c00c104001c40d006102d813c09a041,8,0xdc0223c35c16aa2f9c5f18bdf0bda⟩,
⟨118,0xf007002a010e079,54,0x1d080760de03af881b9166174005785eb0f1c2dd85cc095f014902125ea0a59944029ce1ed8a19898213061fa0a1809502baa533468c819d1b4235e0bdc17b52f965edcbe2164f2f9c5f18bdf17b92f6c00307580df001d216546f900d615860460687808f⟩,
⟨329,0x11888a01fa0da06802b014009c04c824410e079,11,0x4858ac38edf1f0a5ee4bdb0b3516e037c004796f7⟩,
⟨329,0x92c1fa0f106d02c4150099048821c10007902080e803c01c,37,0x82410821d9033d06910e520524396016710261ed830105f72e7a45705968faa16e05994b3b17ce2f8c00304eb15372f7c5858bdc97b6011e45a46f805bf24862bbc47a9154⟩,
⟨329,0x4960f105882a012208704001e40b6041,24,0x13e04e7029e853e029245508ab0c8e0b2a37c831385d50bca490c70b05ec0b7e5b48be717c62f7c5ee4bdb008f⟩,
⟨413,0x12583f41e20da058026412208704001e408201c,34,0x4190e1c10825024308067a0d22235cbbe911c22341ca4890173e1dd45bf459a8b2d1f542dc0bdb96762f9c5f184eb15372f7c5858bdc97b6011e45a46f80aef⟩,
⟨329,0x24b07882a012208703c81840b6041,48,0x104821043b2067a0d221ca4819173a2dda1cb00b388131d3e3cd845b07b603a014f429f019d029238582f285ec0c4e2bbc92185bf2cca59d8b6917ce2f8c00307580c8e13ac16546f90ac32a6e5ef8b0b17b92f6c023c8b48df0⟩,
⟨413,0x3c41b40c104c824410e079,11,0x3bb459a8b702a6e5ef8b0b17b92f6c023c6f8115f⟩,
⟨517,0xcdd09282380bd05d02dc1600a004c0244110087030816c082018,4,0xa762bb494314cd⟩,
⟨517,0x66e81c00ba054028010e079,46,0x78d8bd618e61ae035c8ba00cb418fc22606390a7612e0a718e1608100814b2796aa2f9c5f1875805951be42b0ca9b97be2c2c5ee4bdb11691be0457ca1994302baa34740ce94cd191c052403b011801d20358687808f⟩,
⟨397,0x19bb07002a010e079,33,0xe161e60255469f818d10261ed80e817cb2f6e5f38be3000c191c275856195372f7c5858bdc97b61be0457ca6689502baa052403b011801d20358687808f⟩,
⟨464,0xe0054028010e079,41,0x6ca18e65df032d063f22745cbc31c92be0970538c70b0408286e526810297c6158654dcbdf16162f725ed88b48df022be50cca1815d51a3a0674a668c8e029201d808c00e901ac343c047818d⟩,
⟨118,0x7002a010e079,22,0x8481d0031a0674a66814900ec165408c0c8e01d237c8b2797ce2f8c5ef8bdc97b61a1e023c00600d6⟩,
⟨233,0x67441620a904c0244080018,3,0x10688a6914a⟩,
⟨280,0x1e00e004381e40b4040,67,0x2e8c9e695621d9608f411b13171f943858af204cf29e62c1883791d52018478874e171a2e2c5de0bac973f1d044cfc07491661b90254029789de03fe07c007e0c38187431584ca85b0035a307c62e17cb2d925f38be3000f00183ac006b137400ec58586f80a991af037c868c8d161b425f10bdf17b92f6c5edc687808f⟩,
⟨280,0xf0070021c0f2040,53,0xe1c29ce2ecc6508a7a1740084089611662df040d4b8c17161fc03cac9b00a9305a4146407481570baa17d02f90c900c4e323808c0d161a3236846bc0df22f6e5f10b6c17ce2f8c343c0060eb001ac4dd003b16162f7c5ee4bdb008f1be016fc9218a99⟩,
⟨329,0x1c009904381e40b4040,47,0x5008aaf93dd01ee4e48af20b98173a49b093405fb1f565decba2971b2e305c5cb8b0f971be436f462a93742c2c16fc9218a9922d237c08a6011801ac01d807e01f01870317068781ff183e0030be717c62f7c5ee4bdb008f⟩,
⟨267,0x1c00c104381e40b4040,44,0x1294042c495159d13283878b9091e21d3e29b095e85fb2e2c4cf8bac973f18b23cac6f7136022a237c8be30eb026e85858bdf05bf24862a648b48df02298046006b007618b8343c61d0c1f2f725ed80478149⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨282,0x7002e814008703e81e40b4040,29,0xef50e3e2c1808d04cd2f9c5f189ba16162f7c490c54c91691be0453008c00d600ec317068780fc183e5ee4bdb008f00180524549810b⟩,
⟨397,0x3681a00cd05d02c01520a004d824410e079,12,0x2bc853cc9a38ef51dee4dd0b0b17be2f725ed80478df0⟩,
⟨282,0x3801740a004381e40b4040,43,0x38784e597551e5016248f10def0aa456780c68f142abe385808d0f131be45f2cbdb93742c2c490c54c91691be0453008c00d600ec31706878c3a03fe307c00617ce2f8c5ef8bdc97b6011e0524549810b⟩,
⟨235,0x3f01c008703c8168080020,46,0x70e140301d64d00aae8519160c57900a68125099a326068d80f71c2c37c86de97cb2f6e31549ba16160b7e490c54c91691be0453008c00d600ec317068780fc03fe307c00617ce2f8c5ef8bdc97b6011e0524549810b⟩,
⟨293,0x34819d106d03341600a9048821c10007903081600aa038,22,0x4dc97161ff63ca06a68d501a6e2708b6497ce2f8c4dd0b0b17be18704030ac397b92f6c023c61d0df0⟩,
⟨293,0x1fa0f106d03341800ba054828413009104382000f206102c0154080018,43,0x4a6849d13dd2e4e24a48318fc923aa5674af214022e2c4d244a60fdd267a3a00741933f12ae277809297ad2f4e10682aa17cb2f6e3ac09ba16162f7c490c54c91691be04530aaf95872f725ed80478c3a⟩,
⟨293,0x7e83c41b40cd06002e81520a104c024410e08003c81840b4040,33,0x139227ba451898b17172e2c3f287940d4d1aa034dc6e409c2139a1624092900c2b0e5b24be717c626e85858bdf0df02298317061d0c38183e5ee4bdb008f⟩,
⟨293,0x38017408704001e40b4040,34,0x6a809c21e5016246f78552024a5b249ba16161be02a648a6011801ac01d862e0d0f187007fc60f800c2f9c5f18bdf17b92f6c023c0a48a93021603ac394811a⟩,
⟨282,0x1c00ba04381e40b4040,22,0x70e030a1a38387809280eb0e520468687914c0230035803b01ff183e0030be717c62f7c5ee4bdb008f⟩,
⟨235,0xe004381e40b4040,61,0x177d046c3f289f88ecd2bc855885c40ba2193e254026584f42abe019c28b0602201803ac01d04e002181624ac3871d0a9e49782fd811a1526042c0a481ff03e003f061c0c3a183e3170b2117ce2f8c343c007800c1d604dd0b0b17be2f725ed804785bf24862a648b48df02298046006b0076⟩,
⟨267,0x1c00ba050021c0f2040,46,0x5d20bd80ab238786fc053e1e2850c054995021e523164a7b94fe2e685c605d00c731dea3bdc0c68f132d545f38be30d0f26e85858bdf17b92f6c023c92191691be0453003b0c8e192017d02df8a99037a03ac08c00d6⟩,
⟨282,0x1c00c105d021c0f2040,21,0x11b18b24d8068793742c2c5ef8bdc97b6011e37c08a6007619202a640de80eb02300358394810b⟩,
⟨267,0xe005d021c0f2040,44,0x2490563c92693432eba0c287f29409280e385870e0d1b1a3838782ee85ac0a7c2a4c08d072902165edcb5517ce2f8c343c9ba16162f7c5ee4bdb008f0b7e490c8b48df0229801d86480a99037a03ac08c00d6⟩,
⟨235,0x70021c0f2040,32,0xbba1ca470f12bd14d84cf89b005ac148a14f408581bd186403ac8a60118248616fc54c8df02c2c3154b5517ce2f8c5ef8bdc97b61a1e023c06b0076⟩,
⟨215,0x70021c0f205a,34,0xaaf84a801ee35406ab114c22d207fc0f800fc1870273406b8ab5035a307c62e0df21be036f462a97ce2f8c5ef8bdc97b60018035803b09d6158603ac687808f⟩,
⟨247,0x2800b1054826012208002d8104070018,11,0x27c09ce05e00a7a14f82df94cd228e45148a508f5⟩,
⟨267,0xcdd82000f2071030813c074030,8,0x114e279c5ed17b72f7c5ee4bdb008f⟩,
⟨280,0x92c1b40cf05d02c01520a0048821c10007a03c81c40d0030,14,0xa1801ae20c4063478e16162f725ed8047800c1d60490c8b38df0⟩,
⟨267,0x24b078038010e079,39,0x1b5034b072902302f5808588b30bca17d029e853e15de490c2df97cb2d5432386bc00f71a323684be217b701ae2b0c68785951be42758075807601ac59d8be717c62f7c5ee4bdb008f⟩,
⟨267,0x78038010e079,41,0x15e17402f587ee0f3518e626084ca973f12a04d808a895d5299a042c07b8d191b4235e0bdb97c42cec5f38be3137400ec5858bdf17b92f6c37c04eb05951be4035856180eb1a1e023c64700d7⟩,
⟨280,0x3681a00b0054826410e079,10,0xb8d8faa1f2e4dd0b0b17be2f725ed80478df0⟩,
⟨282,0x24b070028010e079,39,0x37e05ec143017483ca42f70ba02e3031cc0c68ef71e265aa8be717c626e85858bdf17b92f6c2b0c68792430a7a04608a61169021637c064700760b2a03ac0478df201ac17d02df80d7⟩,
⟨282,0x125838010e079,42,0x4c0940912944d0c7ea8c730bba1ca408d0e160be817c82f6053e0b7e5edcbdc17b52d545b48be717c626e85858bdf17b92f6c16546f90ac301d6343c0478118229845a40858df001ac323806b8076⟩,
⟨118,0x38010e079,39,0xd8c4b896e018e65c5cb8b0fe01e6c5df88988ae315c850c04a80f2b26c0454414c15d5299a046808c114c22d2042c64700d701d64dd003b0eb001ac37c0bdf16162f725ed8687808f⟩,
⟨214,0x197712582ec130018,5,0x54c0bee17e42df9243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨215,0x7803800f205a,55,0x9d823583c70ba4146031206c00d7612241ef030b20c84d2806b1374129431dc54997a8248616fc2a98a9912ae16c068b0d19156a06b46d08d781be437c0bdb96162f8858d4b5517ce2f8c5ef871f0e410e1a5e94721171a1c8001d862e0d0f183e5ee4bdb008f⟩,
⟨235,0x65241800a804801e4080030,21,0x2f1081e0b403f208132f501e4454996652f9c5f18bdf17b92f6c023cbd397a62f4a0d182df8a99⟩,
⟨267,0x3c41620a804802180f2040,23,0xbc43db040e1c6e0ba82fb85f927a24ec0a0780eb16e037c0bdc97b6011e390872008f524860d182df8a99⟩,
⟨280,0xf1058824410c040,6,0x548915b22be38f8bd28e42⟩,
⟨267,0xf105882180f2040,6,0x549934f1c6c042c08c0a99⟩,
⟨282,0xcdd092c1c00a803c8104060028,27,0x1dd832208410b881a4433d0a0c0c362bbc92185bf2cec5f38be317be2f725ed838697a72f4c5e94721007613ac2b0c687808f⟩,
⟨283,0x24a07002c40f205a,39,0x52f4a4f95f80cd425c44a80ae9281e5070aea94cd2f705ed4b0b17c50e1a5e6c72008f51b9027346a809c213ac30e060f8ac30216035c03b0c5c1a1e5b24be717c62f7c5ee4bdb008f⟩,
⟨293,0xe005882a00f205a,11,0x46863b88f5037e2b0c08580d700ec343c047811b⟩,
⟨283,0x7002c40f205a,36,0xc881708428934d1c6c049434885d80c362bbc92185bf0236270856189d6021623d4b3b16c92f9c5f18bdf0e400e1a5e94721007618b8343c61c0c1f2f725ed804780d7⟩,
⟨293,0x19ba070030417408003c8168080011,38,0x178028e0b1213682a986c014cc122c24916422d545f38be30e3e0e1a5df47200c5c1a1e307ca9b80d72f7c5858bdc97b6011e37c008d9243068c16fcbd415bf2f4a390803b0a99⟩,
⟨329,0xcd203c41b40c104c82180f2010,8,0x8042cd45b80df02c2c5ee4bdb008f⟩,
⟨293,0x19ba07003041740a804001e40b4040,37,0xe3803fc07fc00009cd049c13482c48553029245a41f78125037e37c0b0b16422f9c5f18bdf070d18b8343c60f97b92f6c023c06b811b068c16fcbd415bf2f4a390803b0a99⟩,
⟨293,0xcdd03801820ba05401e40b4040,44,0x3fe0000a8e024e09a41624a0485531c2c38705330d1b1a38387809297b72c845f38be30e3e0e1a5df47200c5c1a1e307ca9b80d72f7c5858bdc97b6011e37c008d9243068c16fcbd415bf2f4a390803b0a99⟩,
⟨293,0x66e81c00c105401e40b4040,6,0x71b93b627ac049403b0a99⟩,
⟨293,0x1c00c105401e40b4040,31,0x2a28a20143328605494a5994091c38385868e0e1e18ec31dc09297b72f8c343cb98177d1c8001d8a9b80d72f7c5858bdc97b6011e37c008d8a99⟩,
⟨293,0xe005401e40b4040,38,0x228840f01d645a4a048e161c38346c4de87f90fc8204c50617a80f222a4c09297b72f8c5df472017a72f4c5e94721007618b8343ca9b80d72f7c5858bdc97b6011e37c008d8a99⟩,
⟨350,0x337424b07883a01920c105802a4122086,15,0x38dc97b10f420b840b4830114021005e94721171a1c805ba071e1360⟩,
⟨350,0x33740e006081e40b4040,36,0x51c0bc026905890aac29e8249040f02bc56fcbd416422f9c5f1871f070d2f4a390803b0c5c1a1e307ca9b80d72f7c5858bdc97b6011e37c008d83460b7e2a649b00125⟩,
⟨397,0x70030417409904001e40b4040,37,0x13d813404e5854509cd25ec4c044ab905c1294315c84212071be45ee0bda97c51c825c68b980e4000ec3170687953701ae5ef8b0b17b92f6c023c6f8011b15324d80092815e⟩,
⟨413,0x4960e7070030413009004001e40b4018,33,0x5180c4819585eb06c00d764fbc245849207c05aa8be717c60e1a5e94721177d1c8001d862e0d0f183e54dc06b97be2c2c5ee4bdb008f1be0046c2df9243⟩,
⟨429,0xe0060826012008003c8168080038,49,0x155f260c41700ff0ba0193e0c2c70b00000988132c147049d049c13480ce8b021aa034dc4e109cd138a5908b6497ce2f8c1c34bca971a1c8001d862e0d0f1870307ca9b80d72f7c5858bdc97b6011e37c008d83460b7e2a649b00125⟩,
⟨413,0x70030413009004001e40b4040,32,0x17402ec49a106c02bc8122c249019d07c016240d696aa2f9c5f18721070d2efa390003b0c5c1a1e54dc06b97be2c2c5ee4bdb008f1be0046c54c8125⟩,
⟨397,0x3801820ba04001e40b4040,32,0x26484e58545099625ec4c044a5105c20c84180840019d031a3904b8d17301c8001d862e0d0f2a6e035cbdf16162f725ed80478df002364d80092815e⟩,
⟨413,0x1c00c105d81e40b4040,31,0x41904a5040c132812489f005f70bf25f18720971a2e60390003b0c5c1a1e54dc06b97be2c2c5ee4bdb008f1be0046c2df924315324d80092815e⟩,
⟨350,0xe006081e40b4040,28,0x2812549470b0e1c1492346c68e018d033a0578bdb97c61a1e38f8bbe8e4000ec54dc06b97be2c2c5ee4bdb008f1be0046c54c8125⟩,
⟨397,0x8b01d00ba05802a4132079,12,0x263e57909cb12f825ec4170842120a240837c0047971a⟩,
⟨293,0x7001e40b4040,50,0x27d094c0b884190086030b00000a3812704d209c016242a9818d13c42830bd40a91152605780928346248616fc54c96422f9c5f18720870d2e343900bd697a72f4c5e94721007618b8343c60f953701ae5ef8b0b17b92f6c023c6f8011b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨350,0x7003040f205a,42,0x654143d0d9451004d009712860254062d15d515de37c8bdc17b52f8a1c34bbe979b1c8001d8a9b80d72c2c37c008d89cd1aa027085618c38183e27580928c5c1a1e5b24be717c62f7c5ee4bdb008f⟩,
⟨282,0x7002a00f205a,47,0x40f059a907d0aa61654a8503ef2b0e119050615bf02345ea063b8df216e05ce871e17a72f4c5e947210076187454dc06b96161be006fc6a809c2158630e060f89d6024a317068796c92f9c5f18bdf17b92f6c023ca66815e⟩,
⟨413,0x19a407002600f205a,28,0x1380000207824e09a416542a98df22c845f38be317be0e1a5e94721007618b8343c60f97b92f6c023c4eb0125068c16fca66815e⟩,
⟨215,0x7002e80f205a,52,0x2a3825845d008301294131099984d8106e198c42508512f500674bd889f0031a5c68bbe8e402a6e035cb0b0df0023635405810d3713842b0c61c0c1f13ac3170b648ab5023417602df94cd024a1c3403b0d0f02bc59d8be717c62f7c5ee4bdb008f⟩,
⟨215,0x3800f205a,37,0x5c20c88214430d86911c6e235c9db13d601ae176092185bf299a05784e10ac313ac049461c0c1f18b82dc06f816762d925f38be317be2f725ed83868d0f011e5e947210076⟩,
⟨282,0x7002c40f2040,17,0x7fb22c61e645498c8f13e017082ea86272f4a390803b05e5248616fc54c80d7⟩,
⟨283,0x12583c01c0079,19,0x146068c81571b425edcbe217be2f725ed8687808f2f4a390803b06270baa490c06b85bf⟩,
⟨293,0x7001e4080029,40,0x4b8252817985ac14e414608960a660ff61ff8b2117ce2f8c5ef8bdc97b61c7c1c34687808f2e603900b7d8e3f191c0d185498c8f0b8417542df92430c4e035cbd28e4200ec046808d8a99⟩,
⟨282,0x3800f2040,46,0x89603e51c60122c70f06bf0bba16b028c018d26c01ed80929537023604682e10a930baa17c42f90c8f0c4e490c2df8a991be05858b5517ce2f8c5ef8bdc97b60e1a343c04797a51c845df472016fb1c7e01d864700d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x10001fc03f007d00f801ec03d007900f001dc03a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047008d0118022c04500890110021c04300850108020c0410081 else (if page<4 then 0x210041c08301b1020a041008181020202040007f80fe01fa03f007d80fa01f203e007b00f501e803cc07900f101e003bc07700ed01d803a807400e601ca039007180e201c2038006f80de01ba037006d80da01b2036006a00d301a4034411700cf019c033406600cb0194032406400c7018c031006180c2 else 0x2a205400a7814e029a05300a5814a0290051c0a301450288050c0a08140027e04f809e813c027604e809c8138026e04d809a8134026604c4098012f025c04b4096012b025404a40940127024c049009181220242048008f811e023a047008c8117022c045408a011302240444088010e021a04300850109))) else (if page<8 then (if page<6 then 0x330065c0cb01950328064c0c901910320063c0c7018c031606280c48188030e06180c28184030606080c0817f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b5816a02d205a00b3816602ca058c0b1016102c0057c0ae815c02b405640ac015602aa05500a98152 else (if page<7 then 0x3c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d1039e07380e681cc039607280e481c8038e05900e301c50388070c0d801c2038207000de01bb037406e40dc01b7036c06d40da01b2035e06b80d601ab035406a40d401a7034c06940d201a3034406840d0019e0338066c0cd0199 else 0x4440884110021f043c087410e021b0434086410c0217042c085410a0213033e08481088210041e0838106820c041608281048208040e081810202030404080410001fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e1)) else (if page<9 then 0x4c8098c131026104c0097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b4116022b045408a41140227044c08941120223 else (if page<10 then 0x54e0a9815282a405460a8815082a0053e0a7814e029b05340a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c1330265 else 0x5d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d105a00b3c16702cd05980b2c16502c905900b1c16302c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8)))) else (if page<16 then (if page<13 then (if page<12 then 0x6560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb else 0x6da0db01b5836a06d20da01b3836606ca0d901b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c) else (if page<14 then 0x75a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e else (if page<15 then 0x7da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae else 0x85c10b4216042b085410a4214042704be0a7421304250848108c21104210840107c20f041d0838106c20c8418082e105820a8414082610482088410081e1038206840b0814102420384060808100c2010401029210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee))) else (if page<19 then (if page<17 then 0x8dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134225844a089211202238446088a111022184420882110021f843e087a10f014c843b087410e421c0437086c10d421a0433086410c4218042f else (if page<18 then 0x96412c425804af095a12b025584aa094e129825284a409441284250049f093c127424e049b093413d024c8498092e125824a849409261244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f else 0x9f613e827c84f809ee13d827a84f309e413c427804ef09dc13b427604eb09d413a427404e609c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133826684cc0994132426404c7098c131426204c30984130426004bf097c12ec25d04b9096e12d825a04b3)) else (if page<20 then 0xa7414e429c05370a6c14d429a05330a64106829880e90a6014bc297052d0a5803dc295852a0a5214a029385250a48148c29101b30a42148028f051d0a380b4828d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a061408280850009fe13f827e84fc else (if page<21 then 0xaf215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a780d60a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e010f else 0xb8417042e005bf0b7c16f42de05bb0b7416e42dc05b50b6816c42d785ae0b5a16b02d585aa0b52169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c6858c0b1616282c485880b0e16142c205830b0416042c0057f0afc15f42bd857a))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xc06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c3 else 0xc8c191432206430c84190431f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d06190c30185c30a86140c26184830886100c1e1838306860c0c16182830486080c0e18183028604) else (if page<25 then 0xd181a2c34506890d101a1c34306850d081a0c34106810d0019fc33e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd219a033386650cc8198c33106600cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c9419243240647 else (if page<26 then 0xdb21b5836a86d40da21b3c36706cd0d941b2436406c60d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a84350069f0d3c1a7434e069b0d321a6034b86960d2a1a5034986920d221a3c347068d else 0xe3a1c7038d871a0e321c6038b87150e261c4838887100e1e05b0387070d0e161c2838487080e0e1c1838287040e061c0838006ff0dfc031437e86fc0df61be837b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da))) else (if page<30 then (if page<28 then 0xec01d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c07370e6c1cd439907310e601cbc397072d0e581cac395072901a01ca039387260e4a1c9039187220e421c8038f871e else (if page<29 then 0xf441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b10761 else 0xfd41fa43f407e70fcc1f943f207e30fbc1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787cc0f961f283e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c05083da87b40f661ec83d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a3)) else (if page<31 then 0x107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c204c407080d101820284048808100e2018402080310021ffc3fe87fb0fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb else (if page<32 then 0x10f821ec43d087910ee21d843a887410e621c8438887010dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b else 0x117822ec45d08b9117022dc45b08b5116822cc45908b1115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622080758881110021fc43f087d)))) else (if page<39 then (if page<36 then (if page<34 then 0x11fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011bc237046d88da11b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd else (if page<35 then 0x127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e243848680e71218242c48509091210241c4830904120624084808900 else 0x1348268c4d089a0133e26784ce099b133426644cc0997132c26444c6098a130a260c4c1098012fc25f44bd897a12f225d84b9097112de25a44b4096412c625884b0095f12bc25744ae095a12b225604ab895612aa25504a98950129e25384a6894c129625284a48948128e25184a28944128625084a08940)) else (if page<37 then 0x13de27b84f689ec13d627a84f489e813ce27944f209e313c427844f001be13be27784ee89dc13b627684ec89d813ae27584ea89d413a427444e809cc139427204e389c6138a27104e189c2137e26f44de09bb137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5 else (if page<38 then 0x146828cc5190a31145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009fe13f827ec4fd09f913f027dc4fb09f513e827cc4f889f0 else 0x14e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c293408c0a4c0234042c5258a4a1490291c5230132148a29105218a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35))) else (if page<42 then (if page<40 then 0x15762ae855c8ab80898102055b8ab415642ac45580aad15562a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8c15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a73 else (if page<41 then 0x16082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115be2b7856d8ada15b22b6056b8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac315822b0055f8abd else 0x168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b05)) else (if page<43 then 0x17122e1c5c30b8517082e0c5c10b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48 else (if page<44 then 0x17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a else 0x181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb)))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x189c31346258c4a189231206238c46188a310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c else 0x1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c831904320063f8c7e18fa31f063d8c7a18f2035c63a8c7418e631c86388c7018de31b46360c6a18d231a06338c6518c8318c6310c6118c0317862e8c5a18b0315462a0c5318a431446280c4f) else (if page<48 then 0x19be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a0cb3196432c46580cac195632a86548ca8194e32946520ca3194432846500c9f193c327464e0c9b else (if page<49 then 0x1a4434846900d1f1a3c347468d0d191a30345c68a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce0 else 0x1ad435a06b38d661aca358c6b10d611ac035786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9c35346a60d4b1a9435246a40d471a8a350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6988d301a5e34b86968d2c1a5634a86948d281a4c34946920d23))) else (if page<53 then (if page<51 then 0x1b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d941b2636486c88d901b1c36346c60d8b1b1436246c40d871b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb0d751ae835cc6b90d711ae035bc6b68d6c else (if page<52 then 0x23637c46f8018d00ec37b46f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db1 else 0x1c6a38d07198e321c6238c07178e2e1c5a38b07158e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c1c38347060e0b1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d00478df2)) else (if page<54 then 0x1cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e5706c6395472a0e531ca439447280e4f1c9c39347260e4b1c9239207238e461c8a06007220e431c8439047200e3f1c7c38f471e0e3b1c7438e471b8e36 else (if page<55 then 0x1d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e77 else 0x1df23be077b8ef61de83bcc7790ef11de03bbc7770eed1dd8056c7758eea1dd23ba07738ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b047600ebf1d7c3af475e0ebb1d743ae475c0eb7)))) else (if page<62 then (if page<59 then (if page<57 then 0x1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c547898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa else (if page<58 then 0x1efc3df47bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d147a20f431e843d047a00f3f1e7c3cf479e0f3b else 0x1f883f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d80faf1f5c3eb47d60fab1f543ea47d40fa71f4a3e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f)) else (if page<60 then 0x201240208039006200a40108019002200240007fe8ffc1ff63fe87fc8ff81fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f907f18fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc5 else (if page<61 then 0x209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a else 0x2118422c84510892110421c843108421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830905f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4130825904a))) else (if page<65 then (if page<63 then 0x219c433486610cb2194432486410c7218c431486210c32184430486010bf217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d else (if page<64 then 0x221c4434886110b221444248841107220c441088180d52204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf else 0x22a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d48999132226244bc897112d225844ac8951129224e44988929124224644888909120223e447888e111b2234446488c1117222c445488a111322244444888110f)) else (if page<66 then 0x232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa1153 else (if page<67 then 0x23a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193 else 0x2428484c90912112420483c907120d2418482c90512092410481c903120524064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d3))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491d923a247248e091b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b1215 else 0x252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c1257) else (if page<71 then 0x25ae4b5896a92d425a64b4896892d0259e4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297 else (if page<72 then 0x262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d8 else 0x26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7898e931c26364c6898c9318))) else (if page<76 then (if page<74 then 0x27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d709ad935a else (if page<75 then 0x27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c else 0x2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e827ce4f989f293e427c64f889f093e027be4f789ee93dc)) else (if page<77 then 0x28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f0a1d9439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d else (if page<78 then 0x2940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d29165228a449488290e5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f else 0x29c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a1)))) else (if page<85 then (if page<82 then (if page<80 then 0x2a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e2 else (if page<81 then 0x2ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a919522 else 0x2b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab19562)) else (if page<83 then 0x2bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a2 else (if page<84 then 0x2c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e2 else 0x2cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b119622))) else (if page<88 then (if page<86 then 0x2d445a84b50169f2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b319662 else (if page<87 then 0x2dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a3 else 0x2e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e8)) else (if page<89 then 0x2ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb951729 else (if page<90 then 0x2f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb51769 else 0xbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a9))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 38, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5798) : wantedMask i=outRhs i := by
  by_cases hh45 : i<2880
  · by_cases hh22 : i<1408
    · by_cases hh11 : i<704
      · by_cases hh5 : i<320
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
            · by_cases hh4 : i<256
              · have h := outPg192 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases hh8 : i<512
          · by_cases hh6 : i<384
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
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases hh16 : i<1024
        · by_cases hh13 : i<832
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases hh19 : i<1216
          · by_cases hh17 : i<1088
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
            · by_cases hh21 : i<1344
              · have h := outPg1280 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
    · by_cases hh33 : i<2112
      · by_cases hh27 : i<1728
        · by_cases hh24 : i<1536
          · by_cases hh23 : i<1472
            · have h := outPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hh25 : i<1600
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
      · by_cases hh39 : i<2496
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
          · by_cases hh37 : i<2368
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · by_cases hh38 : i<2432
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
        · by_cases hh42 : i<2688
          · by_cases hh40 : i<2560
            · have h := outPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · by_cases hh41 : i<2624
              · have h := outPg2560 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := outPg2624 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
  · by_cases hh68 : i<4352
    · by_cases hh56 : i<3584
      · by_cases hh50 : i<3200
        · by_cases hh47 : i<3008
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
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
      · by_cases hh62 : i<3968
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
    · by_cases hh79 : i<5056
      · by_cases hh73 : i<4672
        · by_cases hh70 : i<4480
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases hh76 : i<4864
          · by_cases hh74 : i<4736
            · have h := outPg4672 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases hh75 : i<4800
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
      · by_cases hh85 : i<5440
        · by_cases hh82 : i<5248
          · by_cases hh80 : i<5120
            · have h := outPg5056 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases hh81 : i<5184
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases hh83 : i<5312
            · have h := outPg5248 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases hh84 : i<5376
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
        · by_cases hh88 : i<5632
          · by_cases hh86 : i<5504
            · have h := outPg5440 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases hh87 : i<5568
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases hh89 : i<5696
            · have h := outPg5632 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6095, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305) j)) : ∀ i<5798, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
