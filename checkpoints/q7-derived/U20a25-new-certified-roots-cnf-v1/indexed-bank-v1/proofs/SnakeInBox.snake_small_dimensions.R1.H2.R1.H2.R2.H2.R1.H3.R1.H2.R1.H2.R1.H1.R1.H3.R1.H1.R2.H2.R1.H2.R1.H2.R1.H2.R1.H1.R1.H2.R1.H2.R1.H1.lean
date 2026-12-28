import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<77 then (if page<38 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x28d432eac02eb064238080f111f0b0304862f8602d3019012011b0908100a0301c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c0311270202110802019d31c178082f11201404100a022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c1021d030501c3041910040402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e51620090707080903048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010101e301f632a9500f45060103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,581) else (0x1b433fb01b629120e150808022ed41b02bb557208111f08031b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d42018030301ca31fc10080187050233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c0702048732b8084f09010728080236d7032404282506023484671040392f0603049d2ebc03ee100f210719080401c027110721050201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a03091303050f00,555)) else (if page<3 then (0x1c0011f010f050302bb01af14030602bb01c0031d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201c116020403ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b04032d2d59019e31d910102f64240a0433b101b70719040501c30c0821040401c020020501c11f18030436977309030908010f07090301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080203db2fb103a310542018070233815001901c03110602110e050c140b0d070230a40482120e150807050800,519) else (0x2c0102d032b9082f0c0c20110a0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050233fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c0271803035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090401c12611030402e8019e3291060476060a080401c03008030401c1300707040336f22d0b0418050201b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b032f8502bb01c106040501c00304190404019c2f8503a340180f11100f0c050b00,619))) else (if page<6 then (if page<5 then (0x19d5b30e672020c2f180f0a100b025b028d432eac02b30180370b2d0903318a018040200f091b070133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060133d160100309062f16080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e0602019d31a93f20019905032d35b0090718081117080201b532f40801883f05032d33fb01b7030533fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f12030431a27a060838200117080302bc01cb31a10818190866190908100c0302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d20070401a5130c11040a06070e090337820c2c020214060102a5328804082f2029070201b401b501b42eef03950e10270927111813050e00,574) else (0x36da301d0328050101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070232a2082f0603082707022f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b02019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef1a0807120e060201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b024330df7a0640210603028f4331df4f1217060231e628100b0419060331e643040c0d101b050800,585)) else (if page<7 then (0x31d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f05035b01f632a940030d020d083c0a01432d32900a1e37213b0801019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a3206012e32d650121e37200b310901038c0c090329050436f2010603a4101904062d060101f730cf018010313706022f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c1428050600,552) else (if page<8 then (0x300103101002030133fe1903050741060231a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e0193060101cb31d930081818060259019d31d0050c0f21181008018b0b012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d540450c0f5c06015b02d02ed202cf3e385b070132d47010370953060102b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b33806064f050900,563) else (0x31b84140104628060333e759271f2105042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e601804020100503019d31a901b602280703040307070504140e0202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06010801020e0208070400,534))))) else (if page<14 then (if page<11 then (if page<10 then (0x1f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e380504019d31e110018026030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f29070509060301a70e2311040401c030020501c12f0205019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f1107090802192603020c0505019d319118680a373e070a070504180d0102eb33ac0a75070a07050401170b01019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0301f72eac02b301c02018060332f004aa0d070907060201c01724041105012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c0602318a01804020190503318a0180570a180b0c080800,616) else (0x1b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020536ef380709040301c03305070402028e34e8020635af019b091724040f07014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a0700018001012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e0301380802014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b0203ab30df5828420d060201e332ff4f021101851008080233bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c080700,473)) else (if page<12 then (0x1c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb010603a50106039d300c030918060130e6018040071910140701348401bb0b152411060133fd60130903320f070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090130df03d1040807150305080102e9019d3291430c370a0c0411030b0101c020100f03020c07000b01002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a02039b37090804020187339f3801a70811060336ef1008071108060333a7019107071f0a0600,520) else (if page<13 then (0x1a0619030204081008000180010104a05002016020400301018001032008020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23060501c7081107170111070101c01d0a18060b060101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301043c0202202002023001031010040301240c0f03120c030d0800,390) else (0x2bc019d31c11701980506019d31c1019f1012151a0703049d31ff5f071e17060302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a180719171208022eea1b01bb01961931280177090131b20117020f082807032eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b05015b01f61731c9405d06025b01f731d729285444070101e01f0302043806012eef03aa085e2b050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c03f03020418060131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06012eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b09080201c0201f05040301c03f03020408100700,565)))) else (if page<16 then (if page<15 then (0x32c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea020332a2374003022f850104432eac048a030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c0201018601cb2fef01f907090f211047310c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060302a5328604480f090810080233fe210f18040302e9019d32e009181611070303996e2eea1b02eb700f2a0707090f0c0140010320020e030132d05c643e0d050130df03d10408070c060236eb3c030907050220040c030101e00718032d05022f8502bb019f241d17060233af01034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21161a0708110b00,572) else (0x39c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100c0b0136e3390314040303953804021209070701028e34cc1c07162b060231a7697720100502402817050518060301c0200117010605070101c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310100202018730b5039a7602034007012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080102bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b400502339867020330100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920110600,494)) else (if page<17 then (0x1c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f090810090801201808030140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e101060397180601113006014331c7018040380606070201804d022f0404018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070136f02907050207050e080101bd12110f0f0109070134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a03804060e10140700,408) else (if page<18 then (0x200206030108781f230505010180403f1113050240010320040403010180601f060b35021908002f850104432eac038a03032eef02ea202001890501328a01022d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d906610402380820030104c010170300,502) else (0x2f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030134c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e11070210010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070232e76818601f1101022d090203f02eef02db0f111f094e01180a0301c10e0821040202e933b32b4f0404338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b070334a807092001990709070801028b01ff03020c110602028b01ff050c01100602081801c00303400206190400,518)))))) else (if page<28 then (if page<23 then (if page<21 then (if page<20 then (0x328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc030918210502402002020420020101fe0111072c041c0701081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e02020180601f030608330702601e02023c01031c0402027c020203014331dc020431bc207d030301c0201c0303200c020e02011b07001a010033ac01a702010180010134af13018740190500,442) else (0x1c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb030402ed30c0020282040203313f400a042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f0908080809010a760a3709152009011106200c000180010135d81e384704031e0240030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c1107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e02012001030408380301200103041002020808300301038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300,466)) else (if page<22 then (0x2eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f07012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c0701318a018708022f2006020180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060431cf01ff060b07090197070435aa1010217f050430a1028b01c0030535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b2003060810200900,638) else (0x8040321019b05022d34a107111020018f07023c0102040425030036da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b102032eef039023086f0501270414180a66060133ac5f0202400848030232b80103432eac03b3030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204052b02032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b0225400201040c30030131d702f21e7a04022f8503b302032eef0390230303329c0204570402712dfe03bb030332860104329c020c03032eef03b302040204084f04022f850104432eac03ea030330a3039a084804032eef03bb2f030320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c0202080810210400,429))) else (if page<25 then (if page<24 then (0x20703023c05015a33a026182f1029070101cb30a901c0032e303f070201f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e02022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e250200,435) else (0x1b432ee1010018711060236d30c20030101e334d70703021c1f070108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010403cb010433de4f070908050130bb02b9174908600602029033cd07021048111628190a022d34a30711101a070529024f08070d01100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa073119215f060133c6225e030101f80703023c280600,448)) else (if page<26 then (0x19d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f5010402010320010231d8010502160a01ae040101e301f62fd901f818070722018f09010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c0301019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c20290400,423) else (if page<27 then (0x2f85028b01a818013e060231a9301010012f08071221250b0201ff030607110f060230e601802f14040811070101f730e1019f0838110f092e0a0a0101f72f9748585f03060f092a0550090d0235ad023c7f030606020180403f03020408070135aa080801b0040335ad023c7f0403018041023c04030e0901090e0f0a07300900018001010e02400301020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe01091820050134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420020231d504781a0514200701400102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e2c0600,416) else (0x30a303a32245040201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb1f04031030020230a303a34d1a1005010e161a020e05014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f11300600,518))))) else (if page<33 then (if page<30 then (if page<29 then (0x19d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c0707090712060201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101ff11102004010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a0101780804030103d6010303d3010303cb040333040001804f20030501805f1009060105320800018001012fa002ba3505050e096f080131d70390130f68050133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e1486710310600,503) else (0x3f17130cd3c1818103f09380a00018733c82020018a050103af010238080180030140010308047c030140100202040c70030108200202041c60030102bd338d04100d052b590801071a210707234f0701081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f5120904046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f110502041451360900,505)) else (if page<31 then (0x1fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb0180040231d702f240392505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070130a102b30180083820060131b8018008391f380600,504) else (if page<32 then (0x1c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418203e0700,580) else (0x32d36710402910010e05090101e01008070302440700038a01800201028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677200402021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f39060310482810180741070033ac0102338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909010d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07021860400900,496)))) else (if page<35 then (if page<34 then (0x1b530bd02c7030332f41002032f34b0084061050131c601b31b270960060132f91b3203021b10225e040134c6010401b501053393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060131a701e00e0a371206022f32fc090e22081007080a3f0b0102db160140272a060140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f090a01018060100c030306440800,417) else (0x181b02d1018d22050101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090101e301f6328029040301e301f6329019500f060108020e030132c6681810300f06030804020233e9630c19030c060101e32c339b1f070a37133509021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c14061480400,425)) else (if page<36 then (0x18633a320080711080722090201e0100e014602390701020c090a0f0247384e090003b20102039a01021c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030101db0c090f03017d070102bd010802b510020a02010978080132ad1802e5083875060101eb0509010b0c0201070c1d510c0101e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c050001804b0200,509) else (if page<37 then (0xc020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f39050231bc0385020b192b06020280010501f010093f09050232f3180930040407180917091010070302b1070810091e02100808083f0c0110021e030102021c030110080202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301046810010e160a07012008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030120010310047c0301100878030120404003010e0220030110010302081803011e021003012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070231f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438060202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503404e0900,430) else (0x1800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b040756070001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c0408030102bc30870386091d2308340709010601011c01020404020102550200349e01022d33f502022d33f301800301070c0312040101e134e411030103940104038d071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b0104039701040393010418040262180402540800,400))))))) else (if page<57 then (if page<47 then (if page<42 then (if page<40 then (if page<39 then (0x5b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f0030130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b06002d31a803f10301349d01022d349b02022d349901800301349501042f3493067a065a060001800101381850030130a4038330370805012002060301200404030101b533a567070159060034f2570200,509) else (0x3011107030204087009011802e702316c05015b33ed0110040202e7021c10086906010810170960050134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08015b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f040307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e0a0803011e0a0737050428080a27600500,594)) else (if page<41 then (0xe0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e181037070132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f0302040870600800,355) else (0x2e01b42eef02bb170719490a150a0135ad027b10040131a802a50302050e640f080102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8202004025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f084028080901100404690400018001010c010133d901800903010801020e0208670400,430))) else (if page<44 then (if page<43 then (0x1e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d261140060133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180710200,431) else (0x3020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008031b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221080606020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f09050101c020100f040201c02018030301c03008070301860600,545)) else (if page<45 then (0x101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e01009020441060231a701e010030602be0a0e020b04033e080201990711100f11300702010e0a0f08071928080201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072128040407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050630a901b7020801a8280f0208072107022f8501b301c0172805030199070729111f06035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a0404030703021a021e1a0502110101870c00,460) else (if page<46 then (0x18d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d90820030509100f11081006045b34b01702200f060502e120070305019101a41b041d030409070903100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b0201a71a090633050a070102f5090808010e0905031f0a030a080602080709081a020309090d0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e0116050230100201870400,488) else (0x180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e06030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e03042d34c0020807090f1904050a072003040a07090f090201bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071910030c0a01870d00,513))))) else (if page<52 then (if page<49 then (if page<48 then (0x110c070804300602029e1e0a0e121e06022f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d92102050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e290303019708043d04040a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f1217040301b0071831040402bd01061001b010030501b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e5010630120206380702060607070907050201b7182a030312061a10060502030e10010e0f060402b81f1108071f060307180a070f1a05021209013001022020020210010238081001870400,418) else (0x2af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f0f06024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e2808031f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005032d32f901df030501af3002050a0e0208071907031f090101c0300807051d060102ba1509011127060201c0350a050c07060201c00f110717011807010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e0071206301201870700,503)) else (if page<50 then (0x32b101be022117050302c9102f090711060102c9102f030502c42807030d050334ff0d1241040401c0380204180708042907030e08012e309902b13311070510080201c020180705050201c0201f030401e0180703020c060101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001002a705090106090108480a0101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a173a04012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b605090121172801870800,534) else (if page<51 then (0x2b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f302909032f850107028f432eac01b301c00505432eac2302b61a2018071101880a00,479) else (0x20200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070130cf02c60e200310060201c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c0202201c0202300103100c020202bf0409131112050504090101c0201c030201c0300c030401400103200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd300c030918018c0700,401)))) else (if page<54 then (if page<53 then (0x20200202201010030101d009100305029107090f19100f070140010320020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060101f0100908181f060201f11818170907090701308702cf5d0303308703a60623040201e0019d2ff001e30602040109070904040205031e10120201c0201f030301e0051a09040231965101e00707010a06090810060207090808110201c03f020501e01f03020408019007001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408018f0400,477) else (0x1bb14200d0309060102d90f121e040207052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a030330100202019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a201001910600,396)) else (if page<55 then (0x2b2010602af010602aa010602a71806011105020703040a0a0402040e300a0102a41b0601110f210701050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c841020302dd010402d9010402d4010402d1010402cd3804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b0901940a00,424) else (if page<56 then (0x30fe02cb0304110c2122080101e301f631d1200619072108014001020820020102b007070a0e23060201f807051d2005020201023801f807111f11011e080101e333c7200619111707012d319602c9010f2f060210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef400202083802022f85038a2008040102bc1d38030202bd10080729050202cd1b1d030207031e031d18060202d90f12170402018b01c02602171110070202b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201e01f020501f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f0302040198070020010208010202400201103002012001030204040301201e020238080202180602030101a33d1806040201c020150603010197070002ba010602b7180601113001960700,461) else (0x1e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e0511040101b907190719060601202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101f807050c10050201ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e18020231f302b00707181106022d33ee020320010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b0601202801990300,398)))))) else (if page<67 then (if page<62 then (if page<59 then (if page<58 then (0x2b1211e070208060201c11e2005050710070101e11827030321171803024e01fd3f051305021a02b118270404018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e0220030103901c02014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160019b0500,437) else (0x1b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b445020202cd010402c8010402bd380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c030102c01020180801a106006b46019a01021c09081609025b31e746019a1f090803040f1a0b01018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f0305010e03020c100f05040903018b01ff0603081001a00700,417)) else (if page<60 then (0x2b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b06032d31fc02cd030502bd0106028910080704030f0c180419050201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a8070008010202400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102a3030e1028050302c91f19030302b30a022e0807060201cf2e02080205060201b709300b040301a60700,431) else (if page<61 then (0x33b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010840040110010308023e030110010308043c030102bf010501e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e0208050301f91001070720060102a80c0c030302bc080403211b0601083002021820020221170202030c18090318060130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c03030804031804120e01a90800,389) else (0x2d01f00f090117031308020802a90e0109180106080313029d0e0124050432862d01f00e01091b040f0a0a0107030509031804110801b00a000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101a90315031028060101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d100901019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a3020201f72eac039d03022f851a03830201ac0500,411)))) else (if page<64 then (if page<63 then (0x1f806011130050101ff081029040101f8060121040201f80711102001b606004201014001012501f8070315072707010a010102f7010302f2010302ee010302eb010302e3040301b3040010023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb300709040101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301ff05040118050301f00f090316050301e331d701f00f091801021d090101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010c091305030c11070101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091803130a01b00a00,469) else (0x31d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050201f807062a040202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d0a0601083802023e010302a607031502190208080101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e3301b60600,485)) else (if page<65 then (0x1fe01090810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac0390030102f520080e040101fc0102110729060201fc01022107190101bb08002d2ff40391030101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e0217060201e10f090117030c0708014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101f8010611050301f80705030401ff03020c040301e10106070a102001b80800,493) else (if page<66 then (0x2fe0703040a0709010701090b0101b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c0501100802021c0408030101e00711030201e010080704012002060301100c0202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f90611050401f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c01c1060001ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f00102020802020404380301040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c102001be0700,404) else (0x181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c030301101002030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a40718030330fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100e0202080602030101e01002043201c607210208060101c70900,347))))) else (if page<72 then (if page<69 then (if page<68 then (0x18080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e02200301100103020818030101fe010c02101206011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400,342) else (0x2ba010302b7010302b3010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c0301020802020404180301039001020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e030108041c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e0101101002011c040803011c0401d50300,366)) else (if page<70 then (0x3ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be0c0201e40400,313) else (if page<71 then (0x1ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf01f80400,287) else (0x1a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f202a70200,290)))) else (if page<74 then (if page<73 then (0x1870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d01010199010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab02e10200,288) else (0x5603c702006b01016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c0101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c03990200,247)) else (if page<75 then (0x3f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015501014e03cf02006301016001015c01015701015401014f03cd02006501015901015203cb02006701016401016001015c01015701015303c902006903c70200,220) else (if page<76 then (0x18701012b36a102002b35f70200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f70200,261) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200,45)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4874 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4874, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨794,0x1a6e13382ec130090,62,0x4b0911909f80700504092706080c6810b832b0cec1a3c3d784830a4a13d429d8031008447448ca91fa2366468c8d111a0233e34444c5118126024c2424587011020344014984a208e616a4690879e25ea4bc497590280ec626542788e6f06da409c0040acd25d03dc87ab112425bc0b5c2618e27⟩,
⟨2401,0x3755a6e06082ec16e09904800e0040008,61,0xc9f127a221060d0b42006204fc6da82611fa828d84b7114724dc25f87fc8bb91bf637dc0a3915f20be1c5c3090e2514103c28700079e1c7038d81b69027001037e45de8acd1ee43d5897c8a9222e226284ca92e809e239bc70e11811a424bd497892eb20504bd897d930125bc44902618e27⟩,
⟨805,0x6eab4dc26708003a017609001c00a4040008,60,0x14ea0c9419590360cec2ac434787af0a7a149427a8042239e4b408e191c1238e4b1413080cb1ffc28d851c1147177234883cf0e371c7038d871d076306da409c6fc8bbd25f22a4870e13012302348497a92f125d61c04408096106343f04814014700102b349740f721eac4b788920e27⟩,
⟨3344,0x3755a6e07482ec12004101c00a4040008,30,0x18919607b247144420a7504e603508b00a5206da409c0040acd25d03dc87ab11811a424c1497c92f525e24bac81412f625f64c0438092de⟩,
⟨805,0x1baad37099c17609001c00a4040008,48,0x16be24f44420031057c46548e191d0239e151c1290abd064a344073784f10ec60db48138008159a4ba07b90f561bf245c470e11811a424c1497c92f525e24bac97b12fb26021c04408096106343f04814112425bc0b5c2618e27⟩,
⟨805,0xdd569b84ce0bb04800e0040008,51,0x44d853a8a0807b205104420c02127a00c48ca91d00a8e2af47108c7d1e68305459f8616064a1c0440809610f3c39bc278836d204e00205de8acd25d03dc87ab0fc122e2387018d11811a424bd497892eb20504bd897d930122484b782618e27⟩,
⟨2401,0x1b008083e41c20d106483001760b70548264120087,6,0x5e58d1b1d2644d87b90f56⟩,
⟨2401,0x6eab4dc0bb05b8264120009,41,0xbcb1f5e345071289611c42499492b8c0217f42fe478508841100185814e82941cde13c456692e81ee43d581b6902722e238708c08d2125ea4bc4975902825ec4bec980912405ae4b782618e27⟩,
⟨3019,0x3645a6e05d8264120021,15,0x38004080a080b20167c73784f125ea4bc4975902825d04b782618e27⟩,
⟨805,0x1baad37099c176090,21,0xf0a102018583b2063b064a2f2c4b08e1c23024c0469092f525e24bac81407631f820c6889212de⟩,
⟨2401,0x3757b22d3703601820bb05b8264120028,63,0x300884a039719f014bc0fa851921162ac80e78bed20c048c49348aba24c44b0c4048c7c17de32305f88b181e601870712117f1e14348471b8e381c6c26542788e6f06da409c00580081bf22ef490213090b3e273870012f525e24bac59f8c15159a4ba07b90f56100c1858814083d22484b782618e27⟩,
⟨2401,0x1babd9169b81820bb05b8264120028,49,0x5190a5e073c55d056f20c0418455e880916303cc030e117f07b0385070e0878130c25846908e371cde38e0278836d204e00206fc92042612167c4e70e0025ea4bc49758b3f159a4ba07b90f56100c1858814083d25bc44902618e27⟩,
⟨2401,0xdd5e9b81820bb05b8264120028,17,0xf0c14ec46084b08616141c273870012f525e24bac8140acd25d03dc87ab12de⟩,
⟨3057,0x1a6e1338304176090,42,0x5488c1c10d22884511813f019009c01d70294075219a84b0859f141c2738700079e1cde13c497a92f125d640a03b18fc106da409c0040acd25d03dc87ab031a2330471c984832505ae4b782618e27⟩,
⟨3344,0x1a6e13385002500c005d80a4040011,21,0x53d0d1e176c33b02a6054e051c3cf0fc100102b349740f721eac1c043b2081020501d8c16b92de⟩,
⟨1823,0x6c8b4dc26705d8240078024,55,0x25f85f7895110f0051414e82de008403c804384f515741c7c33f85250f8614f471c12f525e24bac0040acd1ee43d586fc831a1f8246608d907640a761c043b186161a2016404080bf123a6471c984832506da409c814098a132a4ba02788e6f25bc44902618e27⟩,
⟨2168,0xd9167441a00b7054826410e048,12,0x17f4300878d088410f045c497a92f125d64bd897d9124⟩,
⟨324,0x3645a6e13382ec120024,66,0x21c096e063243604d610df12761dd448589da1410008c0598295028822ec43c093d01240cac33b04f50f5c1a3c282841b0e3e1e7897a92f125d63f040040acd1ee43d5818d1198236c2af429d87010ec61858688059010202fc48e991c726120c941b6902720504bec4c5099525d013c473792de22480b5c2618e27⟩,
⟨1823,0x1a6ece885001800370180094040005,6,0x33f853d029017083b20810⟩,
⟨1909,0x6eaf647a6e13383001760b804b00fc040011,47,0x4b40178054524d4269853b0db505bc03c855e0fdf0d3a021c27a8aba0d4e19fc29287c31c7038d871d12f023641d9055e853b182a185868811c71f821c7c380881023a64c240040acd25d03dc87ab07632050460896f0e27⟩,
⟨3056,0x46210007c83001760b70548264120087,11,0x346c5f80c3524d0498c93712431ee43d5871c0e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨324,0xd37099c176090,69,0xfd914d027641ef83de11c043348848e39206e37e896a12c917e00248195917b0cec2ac827a868f0f5e141429e87752304051038f86161a202af429d87640e0216404080bf123a6471c8cc1309064a2ef46fc831a0010262c1b68acd132a409c974079e1ee43d5871b8e6f09e238e897a92f125d640a03b18fc12248389c96f04c3⟩,
⟨794,0xd6486a03300e805b82a4132087,5,0xbf81c3a460897d9124⟩,
⟨805,0x19ba13382ec130090,27,0x25781be8110094411cc2d48763234a4c2498092fb06da40984aa899509e239bc97b12f3028800205668f721eac4b782618e27⟩,
⟨794,0x1b50d6483d81760b7054826412c087,14,0x18d124224c249b49360db51e6c305471c0e361f88460897d8e27⟩,
⟨1909,0x19ba13386dc3401980740300176090,36,0x1b823a5468a0c5017ca45008008e121bf64b10937126922e63f105e10acd1ee43d587ea1109131626542788e6f1f823874192918225f64bd8979814422484b782618e27⟩,
⟨1909,0xcdd099c45a1980740300176090,58,0x2aa85f91564058855d0dff10dc443474a0e951d2434502d60dc018fe28ec60d0b4218842fb43ba928524b040a071c0e360ec63f108e391d326124c040040e1d06340c947ea118225f62f08884898b132a13c47378acd1ee43d5898312f425ec4bcc0a20fc125bc44902618e27⟩,
⟨3056,0xd3788b01d00d705d82dc132087,16,0x2288384862112c824da38e071b0fc41fa838748c112fb25ec4bcc8920e27⟩,
⟨1909,0x33742670740300176090,20,0xeea49085f80fc1159a3dc87ab1109131626542788e6f25ec4bcc0a2032522484b782618e27⟩,
⟨794,0x19ba1338300176090,56,0x65613d4049002700841d902c803d9033e0a542fc888505540f1885a0a5e0eea1e788140763151e45cc8cc11d326124c041b6902601ea2554004031a064a3f508c112fb178444244c5899509e239bc5668f721eac4c1897a12f625e605107e092de05ae44902618e27⟩,
⟨794,0xcdd099c176090,15,0x312018d0e1d064a2b347b90f5622e6460897d92f625e6051089212de⟩,
⟨805,0x1338304176090,33,0xd1824ce45743ea0ad613ee31243bf0f0b107a3dc87ab12f525e24bac8140763260c4bd08b98fc41f82285488d11350634460897d92f625e6051089212de⟩,
⟨1909,0xdd584041f20e1060010406e030,3,0x1ad889d1139⟩,
⟨1574,0x69bf37610007402ec16e0a803e80e006e030,28,0x212e2cb4313007905a0185071c0e36260c4bd07fc800815a0446889a8fc423044bec97b12f325ea4bc4975902822480b5c96f0e27⟩,
⟨1574,0x13383f0176090,41,0xd1b1dca30d43130fdf0d6c2ac87b90f561c704c1897a076415a04bd497892eb205049a07f987750e02203c9808763223444d47e20fc10f2c0c943cf031a23044bec97b12f30288449096f0e27⟩,
⟨324,0x99c176090,55,0x326c168107b183430545a111441b6a31087ea0bc221e040b481b917b0c4c4b44962126e15a03fd07fc8fd61fe61dd43808796101e0c9488d113506343f108c1130122e64bec97b12f302883f043b1879e1c6e38e071b0e3a25ea4bc4975902805ae449096f0e27⟩,
⟨794,0x337610007e83e41ec0e80680324176087,22,0x83d907218944334942127b205a38e481b92c7258a448c88a8e371c7444d45010a1525d045ec7139124⟩,
⟨794,0xcdd84001fa0f907403001760a8048021c06e030,25,0x12591a1a4b504f6102d21ee19b818d10981c180b4030a0e371c74051089a8a02142a4bd897992e822484b7816b8e27⟩,
⟨805,0xcdd87f02000fd07c83a01cc0c005d82a4120087,24,0x1a3840d861911441c6e38e88bd900d24d03c105010a1525d045c897492f525e24bac81411351e0c449096f0e27⟩,
⟨794,0xd91e6ec2000fd07c83a01800bb048021c06e030,40,0x1e9a3150888114c064a435085f10f0219a40b471c903725a24ad096412c41fe83c74783031a22f63d5871b8e3a028844d48b912e925ea4bc497590281404285497b12f325d04b788920e27⟩,
⟨805,0x6f5f3762210ff07202000ff07c83d81d00bb048021c0fa030,47,0xca419683d706da19d4442899409ce05fc628898b11c642f848611092260296886d10fc221a26b0821103e0f3c39bc71c04f11c7405108f80008226a45c897492f525e24bac8140a02142a4bd897992e825bc130c8920e27⟩,
⟨805,0x1b23cdd84001fe0f907403001760a9048021c0fa030,48,0x13e434288740dab1b4434706c48c2e228843dc8ad1113064a4b58962926824b23fe47fa100d1ff43c747820f061c6e39bc71b04f11c7405109849301226a45c897492f525e24bac8140a02142a4bd897992e825bc449071384c3⟩,
⟨720,0x6c8f37610007c83a01800bb048021c082037,33,0x5d801d8053407b01550a34149429e858e1c18051c1680614064a1ebc35b0ab2063444d49740e6f09e2471c8e9930926020020380876405ae4b782618e27⟩,
⟨794,0x1babcdd03f01800bb048010406e005,36,0x25e64bd833b095505d814304d2006d05bc010804300f209ea1a9c292853d0f5e1524559079e205046608d911d326121c043b209950b2039bc278836d204c4b782618e27⟩,
⟨805,0xdebeb2737410007e83e41d00bb048010403c005,21,0xdff1046269805602de010c146427a91a5236416401b6902601ea25544ca84f11cde4b782618e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨805,0xd91e9bf37410007e83e41d00bb048010406e005,40,0x110a38302a90e2a11c2433481b92d125403fd06fe8dff1c3a11cc04d832512d425548bb12f625e84bcc71b8e3a2330469498493010e0226542c80e6f09e20db4813117b1c4e449096f04c3⟩,
⟨1574,0xd91e9b84cc10007e83e41d00c005d826410e04101b808003e011,54,0x470888401660f7464c9073121c49ec5fe10361c7242f896292c9200a3f807fc8e1314ec276459f83ec07d224f430b0092054e0cac33b068f0a7a14943cf0e371c744bd497892eb2330471c3b2117b0e3e1c048e99309260200208140dfd1c4e4b7889202d7⟩,
⟨720,0x364610007c83a01800bb048021c082037,36,0x258c4b447098e3910ee269803f02de010c03c827a862608e6122c192917b06340db42c8102605a039bc27892eb205005108cc11b226124c0400407011c4e449096f04c3⟩,
⟨720,0x1b2307c83a01800bb048021c082037,20,0x15741da88c385500634164089a8775157a0b403808e6f09e2474c984930100104b782618e27⟩,
⟨805,0x1b23d37e6e82020fd07c82ec06e011,20,0x8e60a945070a0714ec44e48b491a526124c044aa92f625e626542788e6f25bc0b5c2618e27⟩,
⟨1163,0x1bd7070030017609004001f4080005,31,0xccc04904f50e0415a01f480b2036616785038e3a028846608d9120406da20384c5895525ec4bcc4081028132a203c2788e6f09864b787139124⟩,
⟨805,0x1b2308083e41d00c005d824010e037,41,0xd1c24d030a0596109816863c1844285f90d900aa81e30aba14ec44e889b111a09162ac81928abd0f3c38e80a2130926020020407836d101c4bd8979917625e82040168102822484b7816b8e27⟩,
⟨272,0x1bd7cdd02ec13009002a80dc022005,9,0x95e06fa044025104730b5239bc8d292de⟩,
⟨893,0x1b2313304001f20e807083001760b604c821c080011,44,0x16613d4487008611c601f401785ac0e320a545ed8bf70bf222147f8900d0762383088d0a141c744660984930100104c188bb12f422124bd897988102050262c4ca880f09e239bc6fe92de05ae44902618e27⟩,
⟨720,0xd9183e41d00c005d824010e037,38,0x5ed85f91a28490c7fb83b41c3a0df492c8e211bfa0440192910912aa45d897b098b06da4bd09798995101c204040782d00efa40a073784f102884c24980800822484b782618e27⟩,
⟨805,0xd2102ec16c036,8,0xd101a243b006981ee44ba881412de⟩,
⟨893,0xd6488c03f019807c83c81d00d705b8280132087,6,0x7e88be51bf638747e21124⟩,
⟨893,0xdebe9bf3742300fc06803300f907903a01c00c005d82dc120087,44,0x3602af438104d8045208d048704f511c602bc0198783056000f425a029308e60df468a03e90b3c281c71d0144233046941b690262212262c07a895525ec4bcc4ca84f11cde00207e212de09860b5c7139124⟩,
⟨945,0x1b23cdd03e41d00c005d824010e040,55,0x184c3290c0c077e0f1868d8a761d7a44e889c91361fa23f5850a111806fa4b1092c124224cc4984937126924da49b03a08fd41f880c94884917625ec4bd0979881010261e787b90f56205038e80a2130926020b401b69026131626542788e6f25bc449071384c3⟩,
⟨1163,0x6eaf5edac9d2103e41d00e106002ec16e090043810406c020,27,0x184c606063c1a363af42a711361fa23f5c962126624c249b8934926c0e823f5088d11091ee43d5881407011f88449071392de⟩,
⟨1438,0x3757a6ecdd04041f20e807083001760b7043810406c020,16,0xe7c1e8c2bd8783157444742a7113a157a40a071c11d326121c0496f0e27⟩,
⟨1438,0x3647a6ecdd03e41d00e106c03001760b7043810406c020,31,0x1cf83d1855c10701ebc559102d157443c07ef8fd422dc4b403a092c5258849b87ec8fd71c6e40a071c0e3a23a64c247e2059e26024b788920e27⟩,
⟨1163,0x6c8f4859ba07c83a01c20c005d82dc120087,26,0x25280a408e638784c3059e25e64bd824591a526124c0400402d006da40984c589950b200ec473784f125bc130c7139124⟩,
⟨1574,0x34dd9ba08c03001760980480160082005,6,0x25280a408e60db481312de⟩,
⟨195,0x37afa6ecdd03e41b20c005d8240082005,21,0xc310ee2764313079e25ea4bc49759028233046941b690260b2039bc27889862248130c71392de⟩,
⟨195,0x1bd7cdd03e41b20c005d8240082005,18,0x2398e1d01404bd850112f3018646944ca836d204c164073784f125bc44902618e27⟩,
⟨931,0x6f5f4dfa42cdd03e41d00e006c02ec16e08702080d8040011,24,0xc260e8c39f04732212028097b0a0725e63dc87ab10281c704694004098b132a13c4737870125bc44902618e27⟩,
⟨1918,0x37afa6e07c83a01b00c005d82dc13208702080d8040011,26,0x9370fd70e962af42f20547054c051c31e0612177a1cf87b90f56205038e071b11c723a600203808fc422484b7816b8e27⟩,
⟨931,0x3647a42cdd03e41d00c005d82dc120087,28,0x7d200c4255029308e61df81d1848b205038e80a2119805a00db481307010b2039bc27880c307620020984930125bc0b5c2618e27⟩,
⟨893,0x1b23cdd03e41d00c005d82dc120087,47,0x383044287a303701e0c53b054e226c2af47e8837d1fae4b1092c124224dc49a493687411fa844248bb130625ec4bd054792f325e00e8c7e211d305a0262c4ca87010b2039bc27880c307620020984930125bc449071384c3⟩,
⟨126,0x66e82200bb0480124082005,18,0x59890e09ea238c043055200fc38e80a2036d204c1c042c80e6f09e24b782618e27⟩,
⟨931,0x1b23cdd03e41d00c005d8264120087,30,0x5070a76140e2d807060dfd0288030c88492f625e6262c4ca84f11cde221403f03b10010466098493010ebc0df481402d025bc44902618e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨195,0xd91e6e81f20e806002ec120087,52,0x14ec0fb078880920be40cbc1d1054e09ea11205038042045e028014984a508e60e8c442807e01ea44244aa92f625e61d781be80c30b201c041d8898b06da265481310281cde13c471d0144233046948e993092602002016812de2248130c16b8e27⟩,
⟨893,0x6eaf37623007c83a01a00c906002dc10e020,13,0x4db22722af461e8fd7226a280850a92f625e64ba02619124⟩,
⟨893,0x37579bb07c83a01920c005d824010e036,33,0x4db22722af478089ca228843dc7ee0fd41a141d0492c926e06fa163884c0e0c1cde13c471d0144226a28544078fc40eba4bd897992e80986449071392de⟩,
⟨930,0x364610107c83841760900390180092030,15,0x22c01df835f14ec44e889c91361cde13c471d014426024b7871384c3⟩,
⟨195,0x6c8c1f20e806002ec120087,30,0x59f074b0e6249b87eb83a2182a0614442837d25ec1c047e20a02151e4bcc407875d142a44d497400c305a038e071b13010010449096f0e27⟩,
⟨720,0x1bd7cdd03e41d20c805d8240082005,13,0x616110a21f8069007e25d640a08cc11c714a40db481312de⟩,
⟨206,0x6c8c1f20c806002ec120087,54,0x9648dfa07441f3806a926e0e8237f433700ce058011cc30981b8056e0fb01e311091e6a45845369176260c4bd844292f4151e4bcc408081305a03dc87ab10281c7405109849301001029481b69026131626543cb00c30f3c13c47378e2725bc0b5c89204c3⟩,
⟨195,0x36460f906002ec120087,22,0x6a06121020451085590a91e3403381b690260f2c030c0040d210f3c3dc87ab12f525e24bac81412de⟩,
⟨206,0x36460f90648300176090,41,0x54e13e0129468504720b1c42607060e3a02884c049640ad624ac4a9c5691135142a1e581e0836b0f3c203c88492f625e64ba05668f721eac262c4ca12e215b0030c2788e6f25bc44902618e27⟩,
⟨195,0x1b2307c8300176090,33,0x3a21fe4221437300ce223045c854783c10f2c203c50a913525d24ba01b58acd15ae2b60061879e1ee43d5873784f125ea4bc4975902822484b782618e27⟩,
⟨206,0x22210107c83841900bb04801c8060011,19,0x1b601f60ab91562294453a913a227244d86910d211c744bac81401442612466096f0e27⟩,
⟨720,0x1b2211886a01e00e806c03001760b804801a00c0049,50,0x15b01c008e606806fb0a2a228230b81f60d1b14ea348471d014422e20db4813898a132a13c473791dc260a4be4984919825ea4bc497581932386465003f0008159a4ba07b90f5610201e7897992f625f640a093402d725bc44902618e27⟩,
⟨875,0x1b2208c02ec1300600248104040011,23,0x27c0e0047325ea4bc49759028131426542788e6f00102b3497412f325ec4bec7b90f5625bc44902618e27⟩,
⟨720,0x10007c83a01c20c005d82400d0049,77,0x103f21bc444c88690d41572238c35a809421e04b545588da208444b1081b0d891e403c848a38df60e3e1d7861a82d01fe43fdc78301931a4434843cf0e371c7038d871d014422e21c044c509952326470c8e8919625f24c248cc111925ea4bc4975836b142846848ca007e00102b347b90f560b2039bc97404f106da409c40812f325ec4bec81400c325bc44902618e27⟩,
⟨206,0x3e41d00e10640300176090,79,0x40fc86f1113221a435055c88e30d6a025087812d51562368821112c4206c36247900f21228e1c7c6fb073d0c2c49b845d06491c4237f4168036b019c446450a0d221a4238dc71c0e361c7405108b88a9106da409c3808590131426542788e6f232646848ca11d1232c4be4984919800fc22104080008159a4ba097992f625f6030c7b90f5625ea4bc4975902825bc44902618e27⟩,
⟨206,0x1f20e80640300176090,53,0xd1418fc49647108abd0a762cfc39f8e1c0c2c18980ab08a607d228200670e381c7405108b892f525e226541b690270e02164073784f1261246608d0919423a2465803f088425d620408140008159a4ba097992f625f6030c7b90f5622484b782618e27⟩,
⟨206,0xf90640300176090,28,0x3263cd052900ce23864c248ca119800fc2210690879e22e24bd497892eb102040a00040acd25d04bcc97b12fb01863dc87ab12de⟩,
⟨720,0x6c874dc0e906482ec082011,13,0x61201a83c6897a92f125d640a00040acd25d03dc87ab12de⟩,
⟨875,0x37ae0f906002ec120029,59,0x75c622877e064a0eb80170a08157a21a41f603e90a8e0348065803123a6471c8d291980f3c38e80a20a9125e01c042c8098a132a13c473788bb21464bd497892eb05a00338690863c102040a00a38008159a4ba07b90f5605280db481392f325ec4bec06192de05ae44902618e27⟩,
⟨893,0x7c839c1800bb04c02400a2029,48,0x1b764440333893921ec25a80e011711314265400410a305a034841290a0807d238e80a2070105280db4813930906d64bd497892eb0b2020408140e6f09e2313456692e825e64bd897d80c31ee43d58067112425bc130c71382d7⟩,
⟨893,0x7c839c1a00c005d82400a2029,42,0x64f8ff9168037f41be8c4d159a3dc87ab10a305a00338690825214100fa471d01440e020a501b6902726120dac97a92f125d6164040810281cde4ba097992f625f6030c27891240986389c96f02d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨930,0x1b4ed9089982000fa07c83a01ca0e106c0324132087,8,0x21a8300085f0ff9188e37f496f1124⟩,
⟨893,0x3e41a00c005d82400a2029,57,0xdbb127219b8626066712d4075c0e003a204c828d88a3837d04a428201f48e3a028845c454887010b2026284ca84f11cde428c16800ce102034840a38008159a4ba07b90f5605280db481392f325ec4bec061930525f24c241b592f525e24bac814112425bc0b5c2618e27⟩,
⟨875,0x1f20c005d82400d2029,83,0x434476390d41fb823804718760054e02203440676156201ec34787af083614f40f384f5189a2af42f200ad2282151c153084c145c28d88e891c3237809848cb119423264648018837d204a1980691079e1c7405108b88a9125e01c042c80e6f09e2002c16800ce1a4218f0408014700102b349740f721eac0a501b6902725e64bd897d80c3260a4be4984836b25ea4bc4975902825bc0b5c2618e27⟩,
⟨875,0xf906002ec120029,29,0x37d127a00c48cb11c5009a0dac14a036d204e1c042c80810205039bc2788008159a4ba097992f625f6030c7b90f5625bc0b5c2618e27⟩,
⟨893,0xf906002ec120051,46,0x7fc8c9f226c313068e096e24d025f85040c3b18620fa449e8e3a028826284ca84f11cde428c97a92f125d60b401b69027102034847830b430c2c0dac81400ce159a4ba097992f625f6030c7b90f5622484b782618e27⟩,
⟨930,0x364414007c83a01a00c906002ec152020,38,0x39783250a762af47fc9281193e31304b7126312fc30ec61892f00e0220404c5099509e239bc85192f525e24bac8140f0616862b3497412f325ec4bec7b90f561c4e449096f04c3⟩,
⟨930,0x11107c8300176090,47,0x12d031301c308e628207129098204a0e888e891a1261246588ca11981c744bd497892eb028816404c5099509e239bc0040acd25d03dc87ab02d0019c0db481388101a4218581b592f325ec4bec061902825bc44902618e27⟩,
⟨931,0xf90688300176090,58,0x68a125917ce3fd455e853b23a629e09848a0e1c4a282084c10251c7405105420a9122e23c1839f8473052600c41d107010010164073784f106fa2b349740f721eac0b401b690271020348430b036b25e64bd897d90a3019c4bd497892eb018640a071c112425bc389c16b84c3⟩,
⟨195,0x7c8300176090,49,0xff9226c327c68e0bfc24d02d7c61d8c31074611cc149803107440df45a18f060c2c0dac16810a3019c00202c8070106da2b34408102725d04bcc97b117125f6030c6908f721eac39bc27892f525e24bac814112425bc0b5c2618e27⟩,
⟨206,0x10007883601a00c005d82a4132090,47,0x4b4081b12822286327c18d0df617f81cfc71b8e381c7426284ca84f11cde2d00601117125ea4bc4168088400fc00205668f721eac4ba08cc130923024bac1b69027102040a097992f625f646080618d2125bc44902618e27⟩,
⟨46,0x8003c41c20d006002ec132090,56,0x190c3e286258a3a005c032c14a01471a3218480670e3a02884c148bf91c7132a1c042c80e6f09e2285084f8b4024d030088b892f525e20b40442007e00102b347b90f5625d04660984918125d60db4813881020504bcc97b12fb2304030c690912405ae4b782618e27⟩,
⟨46,0x3c41c20d006002ec132090,42,0x2ae073f0f0614ec2a58abd005c38e08e987010b2039bc27882d006da409c84f888400fc00205668f721eac4ba040812f323304c248c08d2125ec4bec8c100c325ea4bc4975902825bc44902618e27⟩,
⟨46,0x1e20e10680300176090,70,0x33705eb187636f0347925924ac14f4686843613e613d449d893908900108018854b189825a81178293094a075c07b01c008e600b884f8a1425ea4bc40a211a523a64bb897812e506da409c3808590131426542788e6f110801f80040acd1ee43d58974081025e6466098491811a424bd897d918201864bac814112409864b7816b8e27⟩,
⟨206,0xe00680300176090,46,0x5af88771bea11cc30b0293052800c41f48a081c7405108b892f525e21c042c80e6f09e20b40442007e00102b347b90f5625d04660984918125d60db4813881020504bcc97b12fb2304030c690912425bc0b5c2618e27⟩,
⟨46,0x680300176090,52,0x1a3837cc934047318760a4c30b003101a60fb0538802e213e033871d12f525e20510982917f238e1c042c80e6f09e20b40442007e00102b347b90f5625d04660984918125d60db4813881020504bcc97b12fb2304030c69092de22480b5c2618e27⟩,
⟨46,0x300176090,41,0x473052638900189098204a24f4017088400fc00202c8070106da2b34408102725d04bcc8cc12f626124bec8c09182018634847b90f561cde13c471d12f525e24bac814014425bc0b5c71384c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨126,0xd3703c01760900308140060019,41,0x10a31e14221030b021325ec047c25c12fb14ea4be48c0930123864c248ca11980062348497a92f125d640a0017099509e239bc0040acd1ee43d582cf92e805260db4813912405ae4b782618e27⟩,
⟨126,0x69b81e00bb04c02400c2050,50,0x8310ab20e4e0c940d702a500b829a098481c313142a4430b0a7114ea29d825803a90e1e1c0838c807e052611cc690879e1c6e38e097a92f125d640a041e802e25e026542788e6f06da409c0040acd25d03dc87ab02d725bc44902618e27⟩,
⟨126,0x34dc0f007002ec120050,31,0xc414a11980e2e18489848c481e1438947120e231c2801f82cf89ce1a424bd497892eb205000b81b6902700102b349740f721eac4b7816b9124⟩,
⟨195,0xdd56c8758e0f00708320182087,6,0x4e6117123024c0450a12de⟩,
⟨206,0x1a6e0780344176090,35,0x3c2c30b0a7107521c3c01891982612030c14984730b52380084c007e1a421e7871d12f525e24bac8140144005c0db48138008159a4ba07b90f56127a4b7816b8e27⟩,
⟨720,0x1a6e07c8344176090,40,0x261222848cc08a20062221014a12f60c24307878603ca0f3c26542788e6f06da409c004093d204a167c4e710e8019c051071d12f525e24bac8140acd1ee43d5801712e825bc0b5c71384c3⟩,
⟨794,0x6b2353626607d03c41a204c,5,0x10c121a8238047192de⟩,
⟨206,0xd370344176090,67,0x1a6038d096106640cd814000f6083410644a484f50430067804b00330088022018d03a9027e0a540a5888423c0472c8cc12f6260a4c244c092fb22fe46048c102d00b3e27388741025019c24f4690879e1c744ba897a92f125d640a00a2002e25e04b944ca84f11cde0db48138008159a4ba07b90f5609864b7816b8e27⟩,
⟨720,0xdebec8b4dc0f105d8240092015,53,0x75e0e340cc84b09181050008601d483ca13020fa409f89ce1796380027a894901ec03c807a80f40114106820c8d210f3c38e897a92f125d640a00a2002e25ca26542788e6f00102b349740f721eac46608e591e011760a541b6902709864b7816b8e27⟩,
⟨875,0x1babd916b1c4cc10107d03c41c00c10308160040011,4,0x15740e5883092de⟩,
⟨319,0x1bd7d916b234dc0f107002ec120049,51,0x49e47c787f006d6435047008e3012c052c7980f05260a18588bf918107520f2838c813f13020fa42cf89ce1a421e7871d0144107a00b84ca84f11cde0db48138008159a4ba07b90f562330478045d917125ea4bc4975902805a0389c96f04c3⟩,
⟨319,0xdebec8b591a6e07882ec120049,52,0x24d649d839207f0182a11203c3861c0c2c0c94118003d021a044025601c008e616a4700105b142804fc168098a0f3c38e071b12ea25ea4bc49759028107a00b8978099509e239bc0040acd25d03dc87ab11a5052a0db481392de1c4e449016b84c3⟩,
⟨720,0xd91e9b82500f106082ec092011,46,0x6d008011b023fb093a0ea824dc49a493504730e8204741928644019e45b88b6915122242a388818c1c0c243c301e5105f202846083cf0e371c7038d897a92f125d640a041e92f000102b349740f721eac449096f0e27⟩,
⟨319,0x37afa6e07882ec120049,8,0x27e4bec168002e06da409c8e392de⟩,
⟨720,0x1bd7d9169b838010007882ec170090,57,0x126e1b821d045e10110076a24d449c8e0013fa28201f48c4c0cdc25a8018829412dc25242d605fa1df225f840088091c6e38e071d12f525e2051041e802e06da409c0040acd1ee43d588cc07021314265497404f11cde221097b12fb027e4bac8140e2722484b7816b84c3⟩,
⟨720,0xdebec8b4dc10007882ec170090,45,0x6120cdc30d83a08325022004a80eb847318064980934927924ec49d0168083d005c4bc01b6902700102b347b90f56019c46948b892f525e226284ca92e809e239bc44212f625f604fc975902825bc389c89204c3⟩,
⟨272,0x37afb22d3702ec172090,25,0x11012a61d786fe0f051f864bd497892eb205000b84ca84f11cde0db48138008159a4ba07b90f5625bc44902618e27⟩,
⟨272,0x37afb22d3703c4176090,54,0x47f8616130c0a501b580b4006214642cf83e5039e2ac84e70aba20c0416c0ea0fad20c2417c168011011084bd88b892fb26044bf86908e6f09e238e897a92f125d640a00a2002e06da409c0040acd25d03dc87ab00ce15004660381013f05ae4b7871384c3⟩,
⟨272,0x1bd7d3703c4176090,34,0x937074125920c947f500cf110845b88b68a8e25ec30703090c1e1e18417c80a1182022004fc3cf12eb205000b8978036d204e002056692e81ee43d5871392de⟩,
⟨206,0x1a6e0788324176090,72,0x1100040471919321a800c486c09351b76342c59f0b40193e19b862600f512d425b84a4885012fc312892c8801101216207fc8ff51ff0428c71b8e381c74051041e80ce22be45c497a92f125d62628980899509e239bc80a105f07941e78814014700102b3497402940c243c308c09309022034840170f561ee40db481392de22480b5c2618e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨206,0xd3703c4176090,39,0x12b04a984771c0020045040ff8114c26184500884019c4bd8786105f20284bec8af918126024c240880d211c6e38e097a92f125d640a041e802e132a4ba02788e6f25bc44902618e27⟩,
⟨126,0xd370380176090,19,0xfa403f09ce1c744bd497892eb205005100170acd25d03dc87ab036d204e033896f0e27⟩,
⟨272,0xd90ea734da0f0070832018208701800a4040019,8,0x5624c2432300c311084bd497882d7⟩,
⟨272,0x6c8b4dc10005d82e0150090,45,0x7e024f249a07f4016d1176044033703a90c2434843cf083d06da409c2d4847322e24bd897d895d21ec25a80e18e0000fc00b84c5099509e239bc0670008159a4ba07b90f5625ea4bc4975902825bc44902618e27⟩,
⟨49,0xd3703e0176090,29,0x3123300fb01e3930914e24604690879e205038e80a20008159a3dc87ab00ce0b520a4c2398e0000fc00b8974036d204e4b7816b8e27⟩,
⟨49,0x69b8176090,29,0x38e07d84c2432b8a7626020440309105c1e16405001885a91c0001f8067036d159a409c974079e1ee43d588140e3a028800b896f0e27⟩,
⟨126,0x7802ec150090,22,0x4040d18226a49e09338acd15ac30787b90f561c6e38e041e901423044bec97b12f3006200b896f0e27⟩,
⟨126,0x3c0176090,32,0x4280a5426c88880b3e28544c28f0a1e1627e403f03ec06be29d873784f11c740510017118224084c2498092fb25ec4bcc01882d70986449096f0e27⟩,
⟨49,0x176090,25,0xa6b15a02b3460f0f0c20be4584540007e2028460897d92f625e84bcc018802e25ea4bc497590281eac3dc889212de⟩,
⟨126,0x19bb07c83c41820ba,12,0x18924bd83ea12f31f5044d4974083d2028417c89212de⟩,
⟨206,0x34de0f90788304150090,52,0x51228ac103915200003fc00d81109046010544aa898b052a0f9823a89980b482220501098623c046947108fa6257c4b201b612e215a04c2456b8ad615b045849808c1e22e64bec98312f525ec4bd097912f32028417c972807e00620b5c89212de⟩,
⟨272,0x1ac9d3765dc1c005a01c0080032008,8,0x234a4c2412413010972282497d92de⟩,
⟨319,0x6f5f4dc10007c82e010c0300148080032008,15,0x2b404c30a5204900ac48d292e215b04bd49788ada093a449096f02d7⟩,
⟨324,0x1f20f106082a0120086,43,0x221045010a309702b40504115f26024c2409f92f6022012741d492e425ea11e02d607d413301e7c971829425e21ff07d3036c25c4180456d0ad415ac2b6041e901420be4b9403f0031019c449096f02d7⟩,
⟨365,0xdd56b1f3a220509404401f20f106c03241820a804c02400740380148080022008,28,0x456242c4e70f8a126a28e005d8155074e4b9403f00ce001030780a210551f4e3fd48af905f22e24c0480a003125e24bac96f1124⟩,
⟨365,0x6f5b58f9d107c83c41b00c105402400b00290100064022008,41,0x1054145443d8558896712d425a44a9840009c013743cb816d110822809758d221a42417c97b0c1e260213040788147093a467c8d191c4232a4688086800802884c1497c930925bc44902618e27⟩,
⟨519,0x37adba9d646b1f5362090fe07202000f107403941b80d806482f010e06102c01580aa014,9,0xf012d223805588c52206200209809309⟩,
⟨519,0x1bd6d646b1f4da20910287f03e01c80a404001e20e806e03601780b0048021c0c205a02c01580aa048014807c028011,25,0x327065814ac1f000f0121607b84b38f8a148828a88a0820701ae4bc46910d21001600208ea917126024c1497c9309⟩,
⟨124,0xd63e9b334412807002a01200870390184074029010007c032011,11,0x21c33b807c054e032038b063a0982051c00402d7⟩,
⟨365,0x37adac707c83c41b00c105402400b00290100064022008,56,0x1176081c06b807c1c58146c7140e6c03a027383f8880325a04b18962911512fe254c3348dd00f402664972016d1f4e492482a8ff91ff03fd4982917122be2a4897c8d21006220f480a105f183c4c0498484c101e2467c8d011c423ba468808680080288389c89212de⟩,
⟨720,0xdd56b1841210007c83c41de0ed06c02e014c09003481980aa02900a0044010005,22,0x7ad88e21e7a02207bc001022823fd40d20a3610f621a432189681a4200c4540014725e24bd45291124⟩,
⟨365,0x1bd607c83c41b00c105402400b00290100064022008,50,0x51b114110f621a886e0553125c06fc1680f9d1f3c41542f20a52127a26640a68155023a203049b025325d60eb497892f502da3484540083d2028417c972807e00624c0498484c101e212748d011c4232a48188d1010d0010051096f1124⟩,
⟨445,0x6eab58c16807c83c41b20c104c02400d206602a0144090005,30,0x8a090dc1d2c3e7849707fc257806f47f08a36214a427084f086a110c3484540101420be4c04406083d13324bac97892f5127a294889212de⟩,
⟨445,0x3755ac60b404a01f20f106c830413009003481500a20380148044010005,24,0x222e20280df825f07b006f480a1301260c4c200a3880c107a05541d692e500fc00c44cc92eb25e24bd489212de⟩,
⟨259,0x3755ac608c83e41e20d9060824005202000c8044010005,45,0x2a7020619dc4c3808721f40040852909e12ce069044308690c8625a04b501bd0f4026640aa811d04a64bac1d692f125ea2a0041e92e500fc00c498084c101e2051c24e91a02388465490311a205ae130c89212de⟩,
⟨124,0xd63e9b0250110087038015009004381c80c20290100064022008,16,0x10e076833b807c054e1e80972063a0e2c4bac00584c1028e002016b92de⟩,
⟨124,0xdeb03e41e20c105402400b00290100064022008,32,0x2ee017c1ec0649110801f04e69305214644648b88a9225f2040c0b6919523ba47108c611a2233e043403f003100104bd860f014426024c242609124⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨230,0xdeb6b234dc11908003c41d00b005402400c205802a812408002800a0044010005,61,0x10c11c9a0ca455886b00f9e268020685ec0bce14ac1f1096709fe13d817e008703de17fc015801011c022f41400285029602600c49200245247748f091d523d603988d091a3234446808cf8d221a422a0000592e413321e8097692df0c2c2a484ae930525f24bd4978861826120f600cf92de⟩,
⟨259,0xdd56b234dc21108804001ec0f1074031816e0a804381840b005602481100500240100050022008,37,0x3291d8e3d6c353032c0a56030860c88e0117a13d82f605e703de28e00440086010e0a00142801223c847748f691d8001600204cc87a025ea4bc430c12ed25be18581ec12de⟩,
⟨365,0x1bd6dd4eb235379a207c83d81e20c105b81840ba055,19,0x4b189688fcc20664344727896d156213fc4b1096b0a16269882f930122be4bd4984895d⟩,
⟨259,0xdeb03e41e20d906082a01200580100064022008,44,0x2064654207816d0f0a17cc158023b041e03980cf8884139c443084290a32232348841e905f25ec3078078800802881870972115f1ba025744a989990c2c033897a92f10c3001f0980930909820b5c89212de⟩,
⟨375,0x6eab591a6e10887c02000f107402c015009003a01840b805802200d805002000c8044010005,31,0x3e2c2ff093d11c015b004401e5002408c015811a024004664206840e0818002c07889531332185897a92f10c304c042608a1409860b5c96f1124⟩,
⟨375,0x6f584220f9078830415009003081600880360100064022008,44,0xbd833100438316145400484b385c302ee4b1488a816d1fa817cc6910d2120be3078078800802881870972095313324bb496f8dd02602185806704c1260a4be482a810322be4bd4978861800f84c2489212de⟩,
⟨230,0x37ac0f907883601820a804801840b00370140064022008,48,0x20f645046250f8a1f284250485837908621f2028d8884101239b08d980e603a0467c1528d21107a4bd860f00f10010051030e12e412a6266430b00ce098245c49808ff81ff2417c80a105522be4bd4978861826124b7816b9124⟩,
⟨445,0x6d3b643ac8d3687201e20e806c021c0aa045,10,0x62908e0145422100d081a4033e002097b12f1⟩,
⟨230,0xdeb03e41e20c105402400c20580100064022008,38,0x3c2823b081e46880bb816d1fa817cc0730d2201e200209720dd0037a3fe482f901402064c1497c915f12a6266430b00ce25ea4bc498093090982186003e0c1e0288348489212de⟩,
⟨124,0x6f581f20f106082a01200580100064022008,25,0x103c20041fe89630e90101428200730ff80206457c97a92f10c38185830c007c107a405082f80ce26024c2496f1124⟩,
⟨230,0xdd569b82000f106082a0050018,11,0x37dc700047625ea4b90978861c0c2c186089212de⟩,
⟨259,0x3755ac70800304160099,3,0x37dc7001124⟩,
⟨365,0x6f5b753a6ece8830417a06102c015408803a0120044010005,9,0x19c002825884b4808715621a0081d00f5⟩,
⟨375,0x3591a9bd37674446222908804001e40f107403241740b003080e806002000f8044010005,4,0x12163df811580b5⟩,
⟨365,0x1bd6d4de9b41f20f106082c015009002c0080022008,63,0x47701039194232646480bb8e2c1c501464736016d139c4b4071a12c7258a49240de8471222a3fd482a8ff91ff019b885190f6110803d44ae896a11400e9c4a992e408b411a023b01031a44348480a007e00624bd860f014701cc01f0067105f001005108af917126024c1497c92f52612389c89212de⟩,
⟨375,0x1a6e07c83c81e20e806082e8162018,7,0x11d871092e41f4e3ea482f9124⟩,
⟨259,0x6f5b5360f9078830415009002c0080022008,15,0x4b90975847602da040c0bb917122be4bd4018905f019c4c04984807c⟩,
⟨365,0x11284001f20e805c0280132087,6,0x70d100f17d849009631124⟩,
⟨124,0x37ac0f9078830415009002c0080022008,40,0xbc81cf00a702ba23860624502914122aa4538529016d110c2fa093592401c001ff023b047925c8203097583ad25e2040c073007c26024c24690883d2028417c067000802880b5c96f1124⟩,
⟨230,0x34d81b609403cc150099048021c0d0008,6,0x2f2073c04dc09c038b0618⟩,
⟨259,0xd7b089429012807303901900c105402641200870340160022008,17,0x94f033e016014303d8139c45c497a888425e2039889e926b00104bd860f0e00⟩,
⟨375,0x4480f907883041740a0,9,0xf3a1ea63db83fe083d2028417c89212de⟩,
⟨464,0x19d00a404a01f20f106082a013209002c0060022008,16,0x20645548a70a5217d005b4920017708f24b80018901420be051070012de⟩,
⟨519,0xd3767472ec2250a404a022010007c83981c80c1054026412008702c0080022008,23,0x18cc4c582e70206024432203d8151c387043b8e09227a3ff480a00080c2c273897a92f125d6380096f1124⟩,
⟨720,0x8941f20f10738304174099,11,0x36b46bb0e131c4238688aa915920be4b188920e27⟩,
⟨464,0x66881f20f106082a01200580100060022008,25,0xe1a1ffc45388a8820705a04b183f50fa903a011d89718031107a405082f80ce028846608e391e000f8449071392de⟩,
⟨807,0x8942000f90788394170099,6,0x70d0ffe229c45449631124⟩,
⟨519,0x67441f20f106082a013209002c0080022008,31,0x8b01ec03a710ee1e7c7fe8207064e0b404e707ea1c0020f480a105f00fc05108cc11c723c001f07d480310c2c033897a92f125d64b788920e27⟩,
⟨321,0x1a9cd3767472ec2250a404402000f9079836417009804801600740300148080022005,23,0xf5c048890e00fa23103b18141019e2850529088422e237548078fe922de2a3897a92f125d64a6896312de⟩,
⟨321,0x6f5f3a222507c83c41c80d906082a013009002c0080030011,40,0x156445ec45001ac1fe022108aa895308ca261c88b90a1227a30700a0901420be002097b0c1e233046948f012f725ea4bc4975847525ca11a01d3845a00fc00c430b00ce02884b1896f1124⟩,
⟨321,0x37af9d111283e41e20e406082a013009002c0080030011,22,0x337111508ca455460e0ffd200e050480a105f0288469430b00ce25ea4bc4975846800fc00c496312de⟩,
⟨321,0x1bd7ce888941f20f106082a013009002c0080030011,20,0x8ca3fc060e1152229c45440a092c62028417c0670144234a4bd497892eb08d001f801892de⟩,
⟨893,0xf804001f20f1072833c19a0b0,2,0x7c6114e⟩,
⟨930,0x11204001e20e806783341740b0,6,0x79d0f761eb63e4c7ca12bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨321,0x1f20f106082a01200580100060022008,42,0x10f009107b022108568a520744238048580be045627383f89276248c05041d3845a040e4bd497886161f524bac97201d0107a405082f807e0062033800412f6183c05108cc11e000f84b788920e27⟩,
⟨464,0x3539a6dce8070029011007c83c41d20c105801840b002000b8044010005,17,0x32f0430146c0488e6c07b00fc0442115f215a294880a105f25ea4bc426192de⟩,
⟨519,0x37af9fece809984480f907883a01820ba05b82c015008703a01600920280120064022008,42,0x7200fc920b420247ad8e4f0bd813fc4d30087020e06ac00d8953183845bc47190d40744238004b0c1e098203c400412e413324b2c96889ce0fe220f480a105f24ec491897a92f10c30389c96f1124⟩,
⟨931,0x1ac8cff07c02000f107403241600a8014004401a005,9,0xf9d21243d6c47005ec0110021c9788618⟩,
⟨945,0x6b2353626611204001e20e806482e816004c,16,0x1ef4390079d08e321a23d6c86a0f9d1f260e8884908e025784b2c71392de⟩,
⟨464,0x1bd7cff67404480f907883041740b705802a010e0580100064022008,42,0x19784f604300de01ef03b10746221010381d0139c1fc495e1276248c20f480a105f25ec30788cc11b223c00ac011800f10ec6083c3c18785013c4bd49788618021a00208d284c325bc449071382d7⟩,
⟨519,0xd63e74044a10007c83a01820b7054026010e036,12,0x227a454860c8ff00e84374060e100f202849ac96312de⟩,
⟨124,0xf9078830415009002c0080022008,43,0x24381eb88e3007045bc04b113d110845548a710ad14a4081c0e812ed25ea4b7c97012f10be61d8c30e06160c3008c0158020f021a03c4260814123c0469403e003120be033800412f6183c051096f02d7⟩,
⟨321,0x8942000f907883a41b00b8,3,0x3ff48aa914e⟩,
⟨321,0x44a10007c83c41b00b8,11,0x43c88881104227a44547ff1002201e05049631124⟩,
⟨464,0x1f807c83c41d00e707203601820ba,27,0x3d2c7a70fa41f2639784048e6c22b03f708ad103c222a415c801083d24e049d895a12bc02823e9c7fa915920be405096f1124⟩,
⟨961,0x8c44480f907a83c41d00e406603041600ac,10,0x7d20f441e96405082f92b4257840f08bd92de⟩,
⟨961,0x7c83d41e20e807383901b00cc06082d8120087,44,0x1a3a2eec59a0bc1168a32f08ab8f961cbc3d381e09270252838d07fc92c724f64b1475e8809107a444062810f022084b100e80cd11c5039b081e12761f4e3fd48ac924602ee050482f90140062389c89212de⟩,
⟨994,0x118888443a1f007c83d81e20e8073833418c0c105e02e814808c,10,0x65e0f441db23dfc7c9901420be45647d392de⟩,
⟨961,0x1f20f507883a01ce0e406c0304120087,32,0x1b642f0860c83c107c4334462811101c5043c073611041d7a40f093b12bc1c6805dc92301411f4e3fd48ac905f20284b1096281d00062389c89212de⟩,
⟨994,0x21d08003e41ec0f1074039c1c00d806b82dc142087,10,0x7190db21b762f0862810fd22b230647139124⟩,
⟨998,0xf907b03c41d00e707203601980c606082dc150090,52,0x1f3a3aac6590d8603ec1de83bb8763217c41a87e40d8d1b4638b067c0e28101239b07ab8f3d21a83de086e0ec6107a002c004123324ec4af07d38ff524f64b141e08c1921e00f8871a124602ee050480a014420be4b100e8003122b24b788920e27⟩,
⟨1163,0xf807402000f1074039c1c00cc06382c0120087,5,0xf9e1a3a42246278c4d⟩,
⟨1416,0x23111087b038019a08003d01da0e406603041740b805902c01500a1,9,0xda31c5036187360eab2072389c89212de⟩,
⟨1424,0x7c83d01e20e807383901b00cc06082e816c0a8,34,0x72f0e6c10163d5c7200f3d217c3de08778fa31f483e742c40fb71f8220f4923127024ec4ad095e12cb02ee05047d38ff522b2417c80a12c503a04b787139124⟩,
⟨998,0x1f20f1074039c1c80d80660304150090,20,0x7cc3f702c8048b25284af071a0177248c05047d38ff522b2417c80a0031078205108920e27⟩,
⟨464,0xf907883a01ce0e406c0304150090,56,0x20ec36343b190f00eee3f201f101f61b4638b072f0cf81c5020247360f57194a3cf4849108922ae3b647bc115821a83dfc7c983a207cc0f0496292c403a03e9c9160ff522b220f40058008028848cc9381276257838d06ed0177248c050482f901400624b788920e27⟩,
⟨961,0x1fe0f7077838019a08003e41e60ef073038019c0c105d02dc16009e,14,0x7b80f6910123f2c7278e621c5020f480a111222de449071392de⟩,
⟨961,0x89043a1b608003e41de0e6072038019c0c105d02dc160087,16,0x1e74305c7ab8c0a1cd80f047dd0fdb227840509231276254a4adc96b12de⟩,
⟨998,0xfc04001f20e807203601700b7,5,0xfd0220844548011124⟩,
⟨1424,0x44821d0db03e41e20e8073039019a0c105d02dc160087,10,0x1e08f930744417c95e0e3402ee49188920e27⟩,
⟨961,0x3e41e20e807303901b00c105d02dc150087,25,0x3c11f483e502c405901f7445b489e12c525880f987d3926e1fae49d895a12bc1c6805dc923014120be40508920e27⟩,
⟨1416,0x99846222411083e81f20f407883a01c80cc06082e81640a8,13,0x10d41f2842f82c4101420be491893b12b4257805dc7d392de⟩,
⟨1424,0x34c0ef07302d81500a7,2,0x76b0ece⟩,
⟨1439,0x7c039010007883a01b00cd06482c010e04d,4,0x11f031287ce9092⟩,
⟨1416,0x21d07c83c41d00e406c0304150090,48,0x19f034040fb0afc210232942cf859011c643507c983a20b103e9c91612c8258a37087f5900f22de45b488911031f6644f093f925a2476002c0041233257837680bb924602823fe482f90141f820f040e801440062389c96f1124⟩,
⟨464,0x7c83c41d00e406c0304150090,36,0x32017cc30b066e234a39b087993091f4e441081e113e2282450088a9002201e4b102c403c103a034840670008028849d86ed0177248c050482f901400624b788920e27⟩,
⟨961,0x11888843e00f907883a01ca0c105902c014209d,13,0xfa41e883af06620d8619a2368c727901420be454896f0e27⟩,
⟨1416,0x69b81f20f107703a01ca0e006f03501820be05802bc1500a104b023810e059,30,0x25684b008f2221030b06180cdc36ec64d8c1a168441ec6768fa425ec307895e01411ff230704bf90f025883ff882f89862028454496f1124⟩,
⟨1439,0x26611208842000fc07a03c41de0e807282c015e0a4,13,0x10761d3c3e7486790be1c8043507bd0f7625784b2c96f0e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨961,0x69b81f20f107403941820ba05b02a010e059,40,0x1b1a41ec72385881f483e4c6d4859f1e743d5c81d0eb51a0239987190e6c1b8e38a01e08fb71f8249d895012bc1c6805dc923014122a44b147ff0fa71fea45444c3105f2028449071392de⟩,
⟨1416,0x8c444821d0e404001e20ee07403941c00d806082dc120087,17,0xc9b16742d7868b0cf1182e3d1879d107b1ebe3e907c98f9825284af07d38031⟩,
⟨1439,0x23111088741f20f107783b41ca0d806082e816e087,29,0xfd41b2c30287238e281c9e36a47dc0c171e883ce87af9150219e4a8071a0177248c050482f9014229845448a9126e1f4e449071392de⟩,
⟨1449,0x8c444822110e84001f20ef07603a01ca0e006883381820b705802b0120087,24,0x1a3a41c083a90f01fa830287140e9e1c9e3ad47dc0c171e883ce80189014248c4a508a8915224dc449071392de⟩,
⟨961,0x3e41e20e806082a0120059,33,0xe9e19aa3ac066205a91f283e742cf858807823e9c96292c41fea3ff88a9115103a03fe40670144245c4af071a0177248c05044c3105f202800c47139124⟩,
⟨1416,0xd916a734db9ba06402600c2059,5,0x4680960260444212de⟩,
⟨1439,0xd3604a01820a805082400d0005,6,0x8e84790e2c186097592de⟩,
⟨1449,0x66e81f20f207303901c00c806082a0142098048021c0d0059,13,0xa0825ea1620978859f238e4c248a08c1c1a42002097b0c1e⟩,
⟨961,0x1f20f106082a0120059,31,0x22a897a888425e2167c8e393091d2c16a48aa914e215a29481e08dda1c6805dc9230141130c405082f807e0062002097b0c1e02884b787139124⟩,
⟨1449,0x3e41e20c10540240022009,21,0x1410fd421dc30e061800e60a7414a083d2028417c972807e0062033800401442248389c96f02d7⟩,
⟨259,0xd3683e41e20c10540264120011,39,0x17781370a1e0c6606804c5828a050c040c8f011c70c2c4c242d083d822be29484ec88771c120c9c168016d019c00200a2014102ee16b003e05a9078200c482f901425ea4bc489212de⟩,
⟨720,0xd3767473742300db04a01f20f607883901c20d406683201820b204c021c0d004c01800a4022008,19,0x235466b8e541eb611c03c88c0a0e86179022d03a504e009b808e90140010449096f0e27⟩,
⟨259,0x69b41f20f106082a0120011,53,0x94f1316006c02c063306020e6416808e001c647808e3864426123ee88b71151151c221098081470b0e445c87f909f223218587d489ce0b560e7408192f525e220f403f00ce00104bd860f014424d605040bb85ac00f816a41e0803120be405089212de⟩,
⟨124,0x1f20f106082a0120011,28,0x2612471c98080e614a4261c70d0e1f02da38002d5839e13324bac081814124d605dc2d6007c0b5200c480a105f02880f0489212de⟩,
⟨259,0x69bb3a21b609403d81700b204c821c0d004901d00c0052008,7,0x1d345de85e404e80ae813702d7⟩,
⟨720,0x1bd7d91ebdb4dda40ce886d81f40f606b03501820b204c821c0e006802c01240620270120084020008,22,0x7b80bed1f82225802c094d00360c2834e03420ba8179041e800825d413044e70e0025ea4bc497592de⟩,
⟨720,0x1bd7d91e9bb4819bacbb86d83300fa07b03581a80c105c02c813208703801a00b00490148084020008,25,0xe421cda2c043a1875e0c760964168059b131626600a38008139c380097a92f125d6040c8e392e425c61e7c96f1124⟩,
⟨807,0xd7b69bb4819bacd186d829011e07b03cc1820b804381a00c205802480d8040008,23,0x109034e0519007024387b80e6d0f90225847187430ebc1d8c97512f525e24bac972116f1f74015800412de⟩,
⟨259,0x1f20f106082a0132090,64,0xcec012c2ea01a004b2287831d8162064e0b400818fba22de01d088f8a521c3821dc70d0e111c122fa88f011c7236c05b40a0926b24804c244e707ea1bfc0dbc7000a80107a405082f92f6183c0f043ca079f1316266003f0fa90062051c30b00ce0010051097a92f125d64b90971836d00f8449071392de⟩,
⟨720,0x1bd7d4e69bb37597711284001f20d906082c01300900438160052008,44,0xbc81d303af025900fe29487dd116e110810208059117213e446426489ce098e11202ce85870076008807b810d238e469441e9014028e4bd497892eb25c84b8c0788008093a11d4972926b22484b782618e27⟩,
⟨720,0x44a0f90788304150090,30,0x44210a311404c0498482d00282405082f92f6183c0f047d4861625ea4bc497592e425c60db403e007302064b9403f0031019c00200a21124⟩,
⟨124,0xf90788304150090,59,0x25a40780ab111c041507bd866e03a043d8851895d12d422104a988a022be4c0498491a0234a09204e705ac0fe205dc93b124605a01274078847500e6040c97a92f10c2c3ea497592e413304b8c1b6807c07824bd860f000802880338972807e20be40506910031107a4b788920e27⟩,
⟨206,0x1a9bce8e5dc1e20d80648304150098048021c0b0008,28,0x2a127c01100f112a611d44cc11a52612460469092e525d04c148c012f51f5200c40a3861625e64bd897d918200f8002096f1124⟩,
⟨259,0x358e22407c03c41820b80580260120021,13,0x105b140c1ff02ce85ac107a4ba097992f625f6460896f1124⟩,
⟨324,0xdd5eb1f3a21fa08083e01e20c105d01600aa0300148080022005,17,0xc814461d8c0e203961564281855d106020b640708309182238e4c2496f1124⟩,
⟨206,0x35379d111203c41b00c906082e0150098048021c0b0008,41,0x22b121628181d107f10288238001983a912a61168234010d06da033841e9198234a4c248c08d2125d0491893b12cb028e185800401031f524bcc97b12fb230400c497a807c215c4b788920e27⟩,
⟨464,0xdebea6f3a222408003e01e20e805d02c01500a104c01840b40590100044010005,20,0x12160e8811588e008b0116801984b712a6466097412f5028e185897992f625f6460896f1124⟩,
⟨464,0x35379d111204001f00f106482c01500a104c02400c20590100044010005,20,0x76202f815904680c66074001891982612460469092e80c2c4bcc97b12fb230442b896f02d7⟩,
⟨464,0x35379d111204001e20c906082e01500980480164010005,24,0x97026601a4036d03a028183f887fc107a4ba0923127602063ea497992f625f6460801892f500f84b788920e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨720,0x358f97707c02600c2059,10,0x25b847513304b9497412f325ec4bec8c112de⟩,
⟨807,0x6f5f58f9d107d03e015009804001f40c205a02c8044010005,27,0x1d8c1f482a7016c0ea433b044b08b4014025b89532330471c97401470c2c4bcc97b12fb230402c88d912de05ae130c7139124⟩,
⟨206,0x1a9bce888901e20d806483041700a804c024010e008,39,0xfa4159057108d018cc27584ec064e0db41680ab2140c418082d901c157a074006712042612460469092e82596002030b01031f524bcc97b12fb230400c497a807c25bc0b5c2619124⟩,
⟨464,0x4480f107083041700b0,8,0xfe2416c41e924624ec449071392de⟩,
⟨206,0xd36e7444480f106c03041700a804c024010e008,30,0x4a980ff08d004342c40a0603a0221006701030c2c3ea401891a52612460469092e825e64bd897d930523004bd4978918200f8002096f1124⟩,
⟨807,0x3757b22d36e7f84480f106403041780a803a01840bc05a02c01540500240100044010005,25,0xcbf0bd83ae88689060134c021c18b0ab20356006c1cb888424084b4450a061c25e64bd8470003326124bc497d92de⟩,
⟨807,0x69b73a022407883041500980480184010005,44,0x6d640701d890af064e03f401987630f0a08c0158061c054a09f825b83f002f8285001891a52612460469092cb0b56254c4cc92f525e24bb496f92f325ec4bec8c1007c06da4b8c078847625c8449096f02d7⟩,
⟨834,0x22407883041740b1,3,0x3ce87a98f6e⟩,
⟨807,0x34db9d011203c41820a804c02400c2008,6,0x56c12e200104b8c19392e4⟩,
⟨918,0x1ac708c03e013008603080a4040008,11,0x920168049d25c411a456c12f325ec4bec8c112de⟩,
⟨206,0x1a6d11203c41820b80540260120008,47,0xe8848588e00456051085700330752035c4a9836d08b411a009f010d12f226180a380ce00100e5830b0327140c07400819198234a478098491811a424ba097992f625f64c148c012f525e2460803e12cb068400c496f1124⟩,
⟨324,0x1b22d6382a0130057,5,0x95312ba25cc96f1124⟩,
⟨807,0x1ac7cbb83e01300900308158052005,12,0x27c16748d293092302348497412f325ec4bec8c112de⟩,
⟨918,0x1b22d36e68c3c011808003c41c20a003001540700370148080032005,17,0x109713d4221028c84ac130c0aac08692e825e64bd897d92f525e203c44b502d7⟩,
⟨933,0x6c8b4db9d111203c41c20d706082e816c0a003001640aa019,24,0x1cbc44343fa09f313d4425c85708840958261897b12fb25ea4bc493812a9257825a83ff883d20b649d81a112de⟩,
⟨834,0x34db9d111203c41820a804c0240010005,46,0x4fe849f1108005400b0022074a3a3c503032703ae03c44a9898a15b011d44cc036c06da02a80a391a52612460469092e525d04c148c0014425ea4bc41a100311f86033830b12f325ec4bec8c1007c22484b7871384c3⟩,
⟨834,0x1a6dce888901e20c10540260120008,29,0x3a904101e7c2d5036c25c411a456c000000100d083af0616234a471c98491811a424b9497412f325ec4bec8c1007c1f86033896f02d7⟩,
⟨206,0xd3688901e20c10540260120008,40,0x17417cc27b03b5004a211c4c30008047a090856c041506da4b884a9898a08ec4b8c6e805ab13324b901a10fc30f0e03388d293092302348497412f325ec4bec8c1007c25ea4bc496f1124⟩,
⟨115,0x34dd9a40540260120009,7,0x7f823486010000002003982d7⟩,
⟨382,0x1a6dce803c41820a804c0240052019,51,0x40688a189e420fa13fc4701097189842bc01280a211080db4748105b12bc211c256098612a64b8c0bf017c02f437402d5899925c800c48d293092302348497a92f12506051c078800815a8033803992e525d04bcc97b12fb230401f096f1124⟩,
⟨510,0x69b41e20c1054026012005a0148080032011,73,0x12bb197c3e747598f5b0e9a1a181538b4225da19d83400c9f07521e500438316189842bc863105b07f0005444208e00cdc28184af8847095800cc0eb84b812a626288e3926b2506051c7d480311f8602a80a212f525e205f84c3010d089008bc24e91a52612460469080f100102b50067007325ca4ba097992f625f6460803e02d709864b788920e27⟩,
⟨510,0x34da0f106082a01300900148080032011,62,0x2e704f7242e0fdc55d0676233a46687e68c4d1460031c0f30a3a14461df45260a52029a055415901650c66134c27004ec0a1a07f8117883d234a471c91313052300002c0a3849d01e202a80a212f525e205f80040ad4019c01cc97292e825e64bd897d918226124604690807c09860b5c96f0e27⟩,
⟨834,0xd63e74446010007c03c41600a8050021c0d2060,11,0x27f44e48a4c14a44bcc97b12fb2304281889212de⟩,
⟨510,0x1a6d078830415009804800a4032011,46,0x42483f8002a254c1d4830102ca04741a1058720b628182ce85ac03fc3f0c055083d238e4c248c08d2102884bd49788147093a03c40040ad4019c01cc97292e81f5205f897992f625f6460803e003109864b788920e27⟩,
⟨62,0x6f5f3a20f803401580aa03a0148064010005,4,0x7c04748e392de⟩,
⟨769,0x1babcd265dc4fc23108003841820b005001fc04200d,18,0x55b0e54156432d465b04fe060a36a08098587249e3f043fb083d062c4b782619124⟩,
⟨62,0xd3683c41820a804c0240052019,65,0x3960602343c86a0aba21b044346df0b3e002a1d7864f849f0fec313084b89fd06842930529003e0cdc3a3c82d896a039428184a9832713301e7c971836d03fc3ea40bf00f1093a00c441e91a5261246046909171260a46000a212f525e24a0c0a3800815a8033803992e525d04bcc97b12fb230401f096f1124⟩,
⟨382,0xd63e7441f00f1070830416e0b0054021c0d2018,13,0x3420fec11dc82d8a14107a4ba097992f625f6460889212de⟩,
⟨458,0x1a6ecff09f83f41c009404001e20e806803341820b7058026009802900c004401a005,25,0x8e31c801d8c7e48e4d054e202422706860cec1a000430087107a4b940a383a908b44ba097204761f864b7871382d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨458,0x3757a6e08003c81e20e806783341920c105d02dc13006102600a404001800a0044010005,32,0xd380cac7b80519101239b010b82db03944b3093c8f7e1f1e20f48e392e525d43ea497687941f864248487022b07524b9023b11982612116897412de⟩,
⟨458,0xd4d83e01e20e807003241820b704c02400aa0290100060010005,50,0x33b02a700a01d8c2b983e50a5e00e422580b212c42ac855d106020c22af40e5090b045600c48cc11b2238e48108b883a908b44b9023b00f511c000cc98491811a42051c1b6847525ca4ba097992f625f6460850312f505ae4b782618e27⟩,
⟨382,0x35360f106082a013009004381a4052018,33,0x59d039428180bf0a4c14a401cc4a984681f5200c4055036d08ea051097a92e408ec4b9497412f325ec4bec8c1000826124604690807c25bc130c7139124⟩,
⟨458,0x1b22d63899846021d0fd03d81e20e706683241820b0053024010e04c,11,0x238c86a101c18263df48578d21006245c496f1124⟩,
⟨62,0x69b41e20c10540260120029,78,0x72a0a0611aa035c0e50a36259828e85118746197a33002e88cd71eb61a702380f471ee039b47598fb80e9c1d343b185e404e009b80bf08e017843f0c01980aa1f524ba833710fd07521e504a9836d25c8119422d046808ea11d801f0147006246948e391e02612460469093052300051097a92f124d6002056a00ce00e64b9497412f325ec4bec8c1007c25bc449071384c3⟩,
⟨215,0x6c8758e23007c03c41d80dc06a03341900c105802300b004c0248110022008,22,0x82d8a061f3a0f6049e8285144c41e851b08d311aa4afc947928923c04c248c093052300460896f1124⟩,
⟨161,0x3643a6d07c03c41900c105b82a01300870140080022008,52,0xe8c306405091431d60330806b8f5b0bd8021c18b08e0134c006c0198e4f0822083c15804ff00a412b0081019f1108469498491810c3826284a9899925da4b7c87e80f108ec4b900040bc21ba0185897992f625f6460897a92f105ae4b782619124⟩,
⟨382,0x6b1f3a02310db03e01d80d706082dc1600ad04c0240118087,16,0x3201d186050fd31832450c7580eb31984469498491811a4200205e10f57⟩,
⟨382,0x69b73a02310e406d81f00f106b83241820b705802b41300900438154048008,29,0x9fd020e06f427f801519ae0c580bf0f5b260a46000788476215e4bd4470003300104c248c08d2106da4b8c97212f125f6460889212de⟩,
⟨382,0x1a6d11883c41820b70540260120024,57,0x7332218083c64d01bd108e214000a80871ee017b07a0017e234a4c148c0126b2506187097692df01e211d88578c4c1ba04248470003300104c248c0895313324bd497880a106da4b8c97205ab0c2c00f856a00ce00e64b9497412f325ec4bec8c1007c1a420b5c96f1124⟩,
⟨458,0x6f5f69db21d6469b43901b607883a01ae0c906082dc1580a804381540500240100064022008,27,0x1ccc886020f193406f44238850002a021c7b805ec0c24469497692df0c2c4bcc97b00f118984248470003300104bc416b92de⟩,
⟨382,0xd3683c41820b70540260120024,50,0x1130ab2140c418082d8abd1f383e747ad81ca257e05f884908e000664c248c09305230049ac94180080c38374023b0953133242bc050836d25c64b902d58616007c2b50067007325ca4ba097992f625f6348497a92f1230401f096f1124⟩,
⟨161,0x69b41e20c105b82a0130090,48,0xfec310484b8e9020b628184c30a2a04fc0ac00a605c102fc42bc050883d234a4c248c08d21260a46000040ad4019c01cc97292e80c3816ac23b095313324bd4978836d25c64b9030b003e25e64bd897d918200f8449096f02d7⟩,
⟨62,0x34da0f106082a0130090,40,0x2a211c0840085007a1d7c25300a101e20db44a9898a08ec4b8c96f85ab13324b9030b0617007c002056a00ce00e6469498491811a424b9497412f325ec4bec8c1007c25ea4bc496f1124⟩,
⟨161,0x1b22d90e9b41e20d706682e014009904381840b4059,6,0x5f190af1302261897a92f1⟩,
⟨206,0xd916c875e9ac7078835c19a0c905c0280132087,3,0x2f8c8578e0a⟩,
⟨161,0x1b21d36e6881f00f106082f014009904381680aa0280120044010005,44,0x11aa49e472a8a360ff413fc2ff90d120c0021818b028501222ac800d83d80358067c44200ce014223800198a80107a47809849181152237f05030e000c384bcc97b12fb131443d84b512f525e2460889212de⟩,
⟨382,0x3645a6d0a403200ce06102d0110022008,6,0x14283d81302221097b12fb⟩,
⟨206,0x34da0f106082d815009002a80a0010005,62,0x6648de10fd232f8916926f248048fc91f0b07019c2f985a00e0a02fc3d7c7a70a26145417b00a5014c0290171005090f612d400c441e91e0261245c498291801bf8180430e0ded03a22818700003e25ea4bc48c08d211314266497692df06da4b8c972061625e64bd897d918200f84b788920e27⟩,
⟨458,0x1b22d7a6b1c4cc0f106483041600a004c8250120087,20,0x217c435080e10942124379c9670b2c1af035d88578b401c14348401891711bf84b788920e27⟩,
⟨510,0x37af9d005b01600ae050026812406e0240100044010005,16,0xe340cc827b02800834106410c0044033c025804411982396478026192de⟩,
⟨550,0x1babd9169b41e20e8070035419a0c806082c00c205a02b811c040011,13,0xf86156443041cb890b10b82150902130925e2221097b12fb⟩,
⟨769,0x6eac1e20ec07403801aa0d006683041780b805802bc14006102c015c0a0020,5,0xe811ef441842b50f86⟩,
⟨206,0x1a6d078830416c0a804800a0010005,74,0x81589a6156420082b6039715442448464090b21a8430418d03010d380cd88678218043c28a804802890500089847001fe14a4052c02d83d8130222100e50da212b42524067083d233047809021309260a46006fe06010c3816846f681d1140c380001f12f525e24604690898a13320db497192e41f821d7c96f861625e64bd897d918200f8185c96f1124⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨206,0xd3683c41820b60540240050005,35,0x41800e78de71b3e2c1c0e5087700e801c815200ce1f82460469091711bf8281870012f525e2180430e12e41bda00f84c509990c2c4bcc97b12fb230401f089212de⟩,
⟨458,0x1a9bcfee7401f00f1064830416e0b004c824010e005,54,0x35087630ad202d085f069c0a362ae848590d41ee039b480e1061157a4250849093d259c1fe46f38be41bd02f7c8578e0a006220f48cc1204244c4c248b88dfc0b424b7c97992f625f637b40e88a061c004bd48c08d21131426648c1036d25c64b9096f1124⟩,
⟨510,0x3756101078838018206102c015c0a0020,3,0x15a88301061⟩,
⟨550,0x1ac708003f41f00f106c83541820bc05d02e016e0a8053028011c028,22,0x67606121f90450c7b110341000414c401127524ee1fe830e12f325ec4bec8c1083d220043f896f1124⟩,
⟨161,0x69b41e20c10540240050005,60,0x9ec14b40590397156408985a10b3a18ea35f092007fc03fc36884ad09490142052c1ec0981110801a00e50bbd019c0db44c501d125c637b42d0899925c8187030b06010c2e00c441e91b223c0481098491811a424bcc97b12fb260a46008c10dfc140c380001f12f525e201f096f1124⟩,
⟨206,0x6d3b643a6d0a4036413205a02800a4010005,7,0x192802d8877130c4bd49789124⟩,
⟨458,0x8003c41b00c105d0280132094,7,0x3e986f38d791af037f089212de⟩,
⟨550,0x69b73a010007c03c41820990480140052005,41,0x8470e0a005410f066e076602184ad10f609fe36886cf842203940338018919823c04c249829180028e16846f681d1140c380097a92f1230234844c5099923040a501b692e325c8449016b92de⟩,
⟨550,0x34db9d008003e01e20c104c8240052005,25,0xbe4215e21dc44203d8127a089856c036d25c44b8c6f692e41a424bd897d9171230437f05030e0025ea4bc489212de⟩,
⟨458,0x1b22d3684001e20d806082e81600a004c81840a2029,33,0x90b1ce422346e008841c5019b85a20b3e1806491087b0b0724f249e093a0da21b3e379c0e512f625f645c497a92f11bf82b503f5083d127a449071392de⟩,
⟨769,0x6c8b58fa3fcbb84001e20d9068033c19a0c105d02c01500a004c825409c006,36,0x1cda164076c0cea120c07d47c0129024a042147390b5b24f249e093a10f61c841fec6cc0cac1b44367c6d492e825e64bd897d91711bf8496c56a07ea107a449096f0e27⟩,
⟨834,0x3757af4d4de8fc2000f807883641a80d006683041740b0050026412804e0248090010005,43,0x331079c11431eec3e6848392bd252049dc93a92740ff6434481d0b3a15640c5863a81ac003644288428bbe12b443d898492f325ec37f05030e0025ea490056a07ea107a261848592fb2304449096f0e27⟩,
⟨918,0x1babda76c841e20ef074833c0fa0610288124052005,10,0x3b1889302c42ae851d10de22a8471c98492de⟩,
⟨918,0x1ac70e084001f00f106a833c19a0c105802400c20580288124052005,24,0x146805c451511431f300e585591050257a4b407c0127924ee49d493a0031261246046909171260a46008c1093d⟩,
⟨458,0x1a6d08003c41820a805002400a2005,48,0x1c8439a07278f570ffe1fe81cb0342060226284cc08e012160db4445888d07b001d043b8e08130c072841e91811a424ba06fe0a061c004bd4978800b028e3ea497992f625f6460801892ec25d40898050803e00f824f496f1124⟩,
⟨458,0xd3684001e20c105402400a2005,30,0x4420c0307b049241b78dda039424f49741171140c380097a92f115a81fa87d4822601424bcc97b12fb230401f041e8031007c449096f0e27⟩,
⟨769,0x1e40f107403601a00c906082e8132087,7,0x37689248be4180637f07139124⟩,
⟨834,0x69bb3a211006082a01420990308134052005,7,0x2f822c036f0b584ba026092de⟩,
⟨834,0xd3684001e20c10540240090005,36,0x160e379c1a108e021240c048578b4010ee22108cc1309230234848b88dfc140c380097a92f115a81fa87d4822601424bcc97b12fb230401f041e8031007c449096f0e27⟩,
⟨357,0x69b42000f106082a0120005,69,0x7281c5036a46d38b0115f4166c115890e1190491004b05e4177a1d8c93a041a06da053813a02be09e605944cc06331324134c27004ee0a1a017c45b80720684072856a12400fd43ea41130031107a46608e391e02612460469092e825e64bd897d9305230046086fe0a061c0000f897a92f100f8051c05091241c4e4b7816b84c3⟩,
⟨458,0xd63e7441f00a804802000fe07d0308124052005,32,0x96068033b0a230f3e05400b102be06da1d8c1ec089300be09b045b8072238e478091013092302348497412f325ec4bec98291802304051c96f02d7⟩,
⟨355,0x67441f00f207883601920c104c824010c07f03e8184052005,22,0x5118163075c1e7c3b192e20c960d9056c1198238e4c248c08d2125ca4ba097992f625f6460896f1124⟩,
⟨169,0x6f5f3a20f804001fc0fa05c01b80a4022005,13,0x4e114680eb851180a9238e488091312f325ec4bec8c104c3⟩,
⟨550,0x35e9ac7ce8872033217e07e03e01d00d8064822010e08003f81940c20590278134074037,11,0x1aa433b096e0d222cdc5170a3625e64bd897d9182⟩,
⟨169,0xd36e7441e20c10540280120005,76,0x19de2d6860b869c0a321aa026787c80f6e1dcc511822613141e504cc079f25c60db4054924117bc15c448f0fc10ec6245055b08ee250c242c86a08e015fa43b884a1092127a2d005f20163215e21dc44201ca25d400c4902122626124ba097992f625f645c48c10dfc140c380001f12f525e2028455e8fad15744184559106002ca460403e0d210986449096f0e27⟩,
⟨169,0x69b41e20c10540280120005,44,0x11dc23802b89092127a2f908578e0a072e14bc27b0ad80a220db4971098a039e4b8c2d0899925c802a497d9204261245c48c10dfc140c380001f12f525e22af455d1061156441800b2918100f8348489212de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨161,0x34da0f106082a0120005,51,0x300c49e888415a800b414a05190f3a07289249246039c11e022c036f1bc6377c23c8dda0b5802a45590aba20c0418455e8165014200c48cc11b22612460469092e825e64bd897d9171230413045030e00007c4bd4978807c22480b5c96f0e27⟩,
⟨62,0x1a6d0788304150090,74,0x87a9102210416fc83e906f219e0a9851510af04160eb831d88e010ee22103b1890b07bc0f60325822b044e2ac855d03a920c0418497207ea05281e7c97192811f4c0db097105980c022b5c56a0ad215ac2b60000000801422818700003e260a45c48c012f525e200c441e9198238e4c248c08d2125ca4ba097992f625f6460803e112405ae4b782618e27⟩,
⟨161,0x37afa3e05b81fc0fa0700308144090030014807c022005,22,0x54488690f80031c2ee067c054c149815380c804e018ec3b1852f07ca28408e39226028e0a5016b92de⟩,
⟨169,0x99c1f80f106082a0120061,54,0x3ef0b4216741a7c5808479054e06400850763234a471c56d01471c92073c9201276101241847e48aba014213d805911b21564154c12985a105284660811003103a20028406083d1f860e9038b0a8006da4b8c97212eb2612460403e0d210c3000f896f02d7⟩,
⟨161,0x1f80f106082a0120061,61,0xcc419ae230879c10de1ef43e6039c077d01524af4934927924ee49d493a08091f92418455d00a109ec02c80e78ab225f646088d9080c107a408801881d1008c00282a98fc307640e905400ada234a24f41f002530b421c5814a061823304c248c0807c1a420db497192e425d600f896f02d7⟩,
⟨169,0x1b4ed9087c025010007883b01a00b001800bc052008,6,0x2e8826e147429487cd0f9d⟩,
⟨355,0xda703c41820ae0540274120061,47,0x3af471692d019841fd895d92bf01520c5810b832b1ec41a7c79f91c7101820f4811003107482a000e8800a127a094c2d0871605280db497192e40c304660984918100f8348483000a109ec1444975803e1c4e449096f02d7⟩,
⟨357,0x68f822010007f03e01e20c105e02dc1600af04b021c06c0300148080022005,22,0x337110719d81d3819f1269042e4b0c93b9274010e1ca8404867c182e3dc0359883d05283f0c16b92de⟩,
⟨355,0x4cc0f106082a0120061,56,0x1cd849e428d92bf0a0002a427f8f6202c61a7c79f8165260a2a08544916f07d423201f4877d238e203041e902200620744023000a1f860ec81d20a8015b4469449e890e07c0094c2d08716052818608cc1309230201f0690836d25c64b90975803e20c0028496f02d7⟩,
⟨161,0xf106082a0120061,58,0x1f38f761f00300c7cf0db7257e49d07b805e40fec1fe834f8a52054c11e423b02a704e018ec085076302c64180050893d07643f0c12981d1074816845401198234a471c984918100f8348456d0716101820f48110031028e002814a036d25c64b909758618007c449016b92de⟩,
⟨355,0x347c23008803f41f00f106082e816e0b0057825810e0300148080022005,31,0x40803be903522a0059489e8f7a19d833b419f02170528021c33e06b3259c4b5093b12771b6e49d0404883d20c040e87e18f70182e449096f02d7⟩,
⟨355,0x11803f41e20c105b82bc150090,61,0x8e20030414020d095c04c6006c3251305110c2a0897a89b3130e28187000bdf0b5616b00b18db724e8202460b8f7007643f0c8c11198234a471c984918100f8348456d0716101820f44cc81470528186005090602074021c33e06b3204400c41b692e325c84bac005003e25a8449096f02d7⟩,
⟨357,0x1a6c07c030412006001b80c005a029,29,0x37c08ec16ac70009b312ee2a089828a261444031c064063b260c46148e393092302348497992f625f64608005036d25c64b9097592de⟩,
⟨355,0x1fa0f106082bc150090,29,0x72a02c6305c7b803b20ec4059433e06b3234a4c248c0807c1a422b6830c0716101820f4811003106da4b8c97212eb007c028483012de⟩,
⟨357,0x4620fd0788304150090,45,0xcc319a238b0529093d1c50167c1298e6c0fec161c93c92492330203041e829420c040e879f8fc30ec40a9c34f8163204400c438b11c72612460403e0d21028e00281b692e325c84bac30c003e1c4e449096f02d7⟩,
⟨458,0x1fa0f106082a0120020,51,0x2a084d980e61c0049ac23b07fc0562167c52913051f3a02a449e82532304466056d080c107a0a5005090601ec43cfc7e18762054e1a7c0b1902200621c588e39309230201f0690814700140db497192e425d6186001f12bf02ca449016b92de⟩,
⟨355,0xfd0788304150090,61,0x46a09fe26180160171144c28e82e8878504dc098c3250886260a2f7c54112f5140a26cc50312401c001ff03fb83840b5616b00e512bf02ca3f0c3b102a70d3e058c8301182238e4c248c0807c1a422b6838b080c107a4088018814700140a501b692e325c84bac30c003e0142449096f02d7⟩,
⟨357,0xda76c873f81fa0f806d82000fc07883341820b7058025810e04c01b00bc052027,14,0x47190d41c80430439c8f9a1eb628e834385d10d121d8c96f0e27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨357,0x6c874d9a3e0fd07d83e01b608003f01f00f1060828013206803000c0052011,52,0x220e1f785220b3a144c2c1033706950e9c0bb00438f700cf81a7c0b288e2012c22182f2041a17be1fdc1d9026e04c609c006c11a5238e4c249758ada101820f40a3800a25d80a5055911811bf84bd45031305150428144d98e002304449096f02d7⟩,
⟨369,0x2000f106082a0120021,43,0x1f645a009d8110c19280b29305259c4afc54112f5258249ac9200587140a26cc50307ea1bf838002d585ac1a42460803e0ada0c301c58406083d204400c41b692e325c84bac01f00a102c6449096f0e27⟩,
⟨458,0x3c41a00c10540264120069,22,0x18089d8110c19289828a8225ea28144d98a061c003484018918200f82b6830c003e0142294889212de⟩,
⟨462,0xdd5ed3b643a6ccfe04001e20c103e81a40cc06002c81580a203e01c00d8052027010005c028011,61,0x12ba1f3c3b2486e0c4f064c218c45e81ee23e447908ec1216153217383de8aba086e1ca427b0f57066a175c01286870cee2578019896a1098031c4330a2614742a5854011f0244c4c2456d080c107a26643d012eb0016051c0050294127a2948224076210f6179044809860986449096f02d7⟩,
⟨462,0x2000f106082a0120069,62,0x4e486281d2022184d992f51504460098281ce10f61790119037c054c098811780f102181274448098608ec05e80e50a52234a471c97992f625f6460856d080c107a051c00512ec204400c40508ab202c624f412981710e2c0a501b692e325c84bac30c003e23304c248c0807c1a424b7826182d7⟩,
⟨357,0x1000788304150090,38,0xb292ce257e4b0493587f60fd41d8823b02700562167c0e70171238e4c248c0807c1a42002838b080c107a4088018829406da4b8c97212eb0c3000f805081632248389c16b92de⟩,
⟨369,0x19d013304401f409002480c0040005,8,0x11c624382a900c206da4b8c97212de⟩,
⟨462,0x3c41a00c906082a0132090,17,0x30121622760690803115b42a084d9905b230426c00b28a80007c028403e1124⟩,
⟨550,0x1bab13304041e20c10288130092011,6,0x471890e15440f5c1ed12de⟩,
⟨769,0xd7908c41b00cf06082e81700b7050026412c087,12,0x181239b473910fa1c5036bc6ef124924aa490c8920e27⟩,
⟨834,0x3643af2d3608c01f00f207883a01a80cf02480a404e011,12,0x182619b806310f512b8002856d07a025d6179089212de⟩,
⟨834,0x27f07883a01b00c105402400d0049,72,0xe923a8834f90cf22040cb4515021903400240428028124da21506bc89521b4425a81a10301233047808110031130e266452e09b0150026cc8c1059f08ec04743c385e404dc0ec83b10ada234a2388503105b0142089804b041a04c6051c005076304e0471c98482940c301c580b2836d25c64b90975803e230201f0690890e21a80b5c96f1124⟩,
⟨650,0x29007203401680b00500278124010005,5,0x8530340067c1450286⟩,
⟨868,0x35e59d00fb05202200fe07c03a41b00c105c02dc1600a004c821c0d0054028013c0920360180044010005,19,0x146c736821c0e4c024093682811af235e088408541b4443f44a9095c107a4b8c97212de⟩,
⟨198,0x13f83c41a00c105402400d0049,75,0x24684688dc120d8313c8ab114c062c43d4063001b12d40d908ad92c3251e49f81a10301130c0a2886a090e006246608f0080c107a1e8083089b01500261c4cc89b32304167c1370476023a1e1c1d9076215b4469445d88e2140c416c0508226012c1068131814700141d8c13811c726120a5030c071602ca0db497192e425d600f88c0807c1a42449016b92de⟩,
⟨769,0x6eac4fc26608083c418204c,4,0x1544238c46412de⟩,
⟨198,0x1e20c105402400d0049,31,0x430406310d40602238804b0a0620b60594050876304e0106813191c72612460403e0d21028e002814a036d25c64b9097586180e2c00f816b92de⟩,
⟨198,0xf106082a0120068,36,0x21a82ad884a1092039c2218063076308ec09c008e91c72612002838b029406da4b8c97212eb0c3000f85590163157441848c08d2125ea281882d8165014201f096f02d7⟩,
⟨462,0x27f0788304150090,76,0xe8c304c7ad8f570cdc179051d07620d0e11204b782a604c4021418b08e200a008bc078810c093a087401801bf08ec05e82d581ce212843504871198234a471c9848ada0e2c203041e814700144bb0811003105280db497192e41564058c8c08abd130e26649758a52110c19280630d2114b826c054009b32304186001f12f5140c416c0b280a100f80b5c96f1124⟩,
⟨834,0xf106082a0130090,29,0x301006604280df84760b564608984918100f8348438b0999028e002814a036d25c64b909758618007c028482d8165039c449096f02d7⟩,
⟨62,0x788304150090,44,0x54e19dc3b1817f156c238884901ca06840738443064a018c4bd452e09b3140c2ae84d8105b20c20594559016301420db497181470f404b9038b061800144bac01f11c7261246048c1007c1a422a0016b92de⟩,
⟨124,0x9f81e20d10648304132090,28,0x24c02c3c92304791bb42f3c55f0807212432b85330d2100622a0041e8f051df2461497992f625f64608786003e09824b787139124⟩,
⟨198,0x1a6ece884401e40e805c02c015209004301840a0030,12,0x4581e7c152036c25c42af82cc0ad800624b9497412de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨355,0x33a227e07883201820990480140060005,51,0x2be86d10fc112b40c044c501ac035213a04c30bda1bb42ac855d124420c0418455e925e17e62c4c5888b3f018c281897a8f3022f02210978917f25d600c47828ef92330481098491811a424bcc97b12fb23043c3001f0e002248130c71392de⟩,
⟨357,0x37af9d007002400fe07d03081600a0005,11,0x14bc27b056e016416848d9120406da4b8c97212de⟩,
⟨458,0x4fc0f107403201820990480140060005,54,0x27b021c008802201808fc102960a543f7088625e2297097a89b3140c05945590aba211c26188301061161a4a743f50b1117ac2f540188a80107a3c1477c91822330478098491811e1834847000ded06da2cfc56c12e225c64b900b1803e25bc0b5c8920e27⟩,
⟨355,0x13f03c41a20c104c8240060005,24,0x1e4e2f4c94d113d0ff83ca479590eb03942b6097112e31bda4b900b1883d1e0a3be401f093d1c0001f089212de⟩,
⟨458,0x1b21ce809f81e20e9068830415209902c00c4022005,27,0x45bc471913d0e2a1ff0071887d1e523cac8758a52107a3c1477c9306230a478098491811e1837b456c12e225c64b9096f1124⟩,
⟨355,0x19d013f03c41b20d10608264120005,57,0x4ff196e011047c8ce106022ad87e0814b052a1fb844312f114b84bd44d98a0602ca2ac855d108e20c0418480e129d0fd44b2c9260bd617aa07284c30031150020f477c918223c04c248c08f0c007c348449e8e0000f8058c6f6836d15b04b8897192e425bc0b5c8920e27⟩,
⟨355,0xce809f81e20d10608264120005,21,0x10eb0fd42c445e9846b02c62cfc56c12e225c637b49720031107a3c1477c803e0982449071392de⟩,
⟨458,0x33a20f207403601820ba05802a4132087,9,0xdda24882f6892f0b13167e3c147139124⟩,
⟨462,0x1babd9169b41e20c806082e816009904301840a0005,25,0x949035807f8559098120c026603f512e20b302b5056c083d26124ba09798e0011084bd897d92f525e24b788920e27⟩,
⟨124,0x9f81e20d10608264120005,52,0x15f436887e0895a060226280d60dda035213a05590aba248826188301061157a49780e50bf316462c4c59f81ce140c4bd4798117811084bc48bf92eb02c601f070000311e0a3be497b12fb2304481098491811e1800f8690893d2248389c26192de⟩,
⟨355,0xd6384041e20d90608260120050,25,0x962129215b427409750b3a2ac8503106020b62af490213092302348497412f325ec4bec8c10f0c007c261826192de⟩,
⟨834,0xdebec8b4da0f107003440fa06102c0158040005,16,0x11c042480dc888412d206b04a484ec0adc4bd897d9204127a4bd497884c3⟩,
⟨868,0x37579d113f04001e20e006883241820a903e01600ac020,30,0x7e08fc915582ae848a056c121625ac4021094212420f477c920426124bcc97b12fb230424f48bc117f140c4bd497892eb1e1840e855912de⟩,
⟨918,0x6d3b643ac711603e01e20e806c82bc10e0550280124010005,14,0x6200a3a050a067c886108521ec25a88c111e0261246044c31124⟩,
⟨918,0x33a227e07883801b20d1060824010e005,50,0x26b8f93072c3d1079d0c1f257a498c14d929a25384a6c94e88841bac0d9081d0ab2068425d42ce8a0600623c1477c92042612460497292e825e64bd897d9182260a3cc08bf8f0c007c34844c3016325ea4bc4975807c127a130c96f02d7⟩,
⟨918,0x19d113f03c41b20d1060824010e005,45,0x6760f3e023c359836d002a3cf804b019e02960a6c60f842111c0221093010c6212e07401cb00311e0a3be48f0130923024b9497412f325ec4bec8c1093d00f84bc497593051e6045fc786003e1a42261896f02d7⟩,
⟨918,0xce889f81e20d90688304120005,25,0xcb3157c1f4c1cb0163006220f47828ef925e64bd897d9182127a01f08bc0f3022fe3c3001f0d2125ea4bc497592de⟩,
⟨946,0x358e0f807903a01700b005482601200860308134080005,27,0xcc09502b013140b404cc02a406d84b8855f046915b000c48d2930923023484972859d25d04bcc97b12fb23040b5c89212de⟩,
⟨947,0xdebec8b58f97704c01840b004d0200080010005,15,0x6e43c2812a007a262823a8998234a4b9497412f325ec4bec89212de⟩,
⟨868,0xdd5e7444fc0f106883241820a902c0158040005,20,0x6840d905030abd0ac224f497a890b2128425c902130911c0424897892eb25f6460878612de⟩,
⟨961,0x3645ac708c02600ae005,7,0x25684c501c812ba25cc89212de⟩,
⟨763,0x33a397607c0330130090030816c0a0005,34,0x33b03360d180860023029305f611a027004e7233047a82ce92e825e64bd84b583c125ea469498491811a4202201b688e025e24bac97d918205ae4b782618e27⟩,
⟨816,0xd20674737421d06b8318130090044021c09e02800c004401e006,6,0xf88bc00bdc0cc0196833e⟩,
⟨868,0xce889f81e20d10648304120005,79,0x2ae82b49061157a1ff066a8cc40d0c1a3016c033025da326c17c079416683130423845a03ae252425b898a05f602201b682d006c825ac942927b245a4980931125f24bc2c3c5a183b20b3a242c4700a062128424884b8031107a19a87828ef9233047a890212e825e64bd897d800b127a45e0798117f072c0f0497a92f125d601f08d29309230234848c10f0c007c449071392de⟩,
⟨918,0x19d107883841a20c10480124010005,40,0xcec1e7c047836d0d66005404b0f3e0b88067860f84211818238093007d4218c074082d8031107a3c1477c930923024ba097992f625f6460897892eb260a3cc08bf8f0c007c348496f1124⟩,
⟨999,0x37afb22d63838013009003081600a004d0200090010005,17,0x949006613b01b6856c076623b090203c1234a167497412f325ec4bec26192de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1183,0x36439d107e83c41d80c806082a410e06102d01600ac0500260044010005,42,0x95e8f9325a43d1075d0c1f1818498c06b89a6082228c05118316050a006c0cf80f512d4252402f8f051df23cc097a814b11084bd88f0130923024c148bf90602074238097892eb25f6460878612de⟩,
⟨1439,0x5801c006102d81600a0020,4,0xad813ac27604c3⟩,
⟨834,0x67444fc0f10688304120005,72,0x11aa1d2872a8fd3089013f83af0c16146c08c008102b31474288c23a8316050a0db400d819f01ea25a80eb849f129226282cf90c711c00f9c3e990601564052c1a105880b3a28181cb029b11080d901e092f51e6045e098292f122fe4bac41e8ef9234a478090213092302348497292e825e64bd897d91821e1800f849e807c2248130c16b92de⟩,
⟨215,0x6c8758fa6dce803c41b80d406883201820a903701780b004c02200900400140088038010005,40,0xd660b3c7a011e5183e22f493183291216035c86390c1004622109788f051df24bd897d91f013321e8056c12e225c64b90982918023040c2804903160430466098491811e1824f416b92de⟩,
⟨868,0x69b01fa0f207883041780ba054823006c02c,10,0x65f8f621d5a1a1c97605f4204419a877c92de⟩,
⟨215,0xd6389f81e20d106082400c2005,63,0x424847000d725e20d9052c8316061421204d308ca15640860049056c0adc15bc464032f01fa0f9c27b07630460170408382a5097009f80e88a1400624bec8cc1204127a16ac078829306da4b8c8b8812a08ec4b9041e90fd03ae26284cc8342230401f08d2930923023c3001f0d2125bc130c16b9124⟩,
⟨215,0x6b1c4fc0f10688304120005,60,0xe9202149788f38002a238093a01a400661fe859f0a2a195e171060f8c2f162c30b8606126024d639e8863080a1d20416c50300d71e604c140951171230000c441e8f051df24bec8d29309230234844c5099923043c3001f00f1052611d803e036d15b04b8897192e406844b7816b9124⟩,
⟨918,0x3643ac6ce803e01e20d105802a41300600260080010005,55,0x1d2846a83161fa6305451d0a36134c006c3b1044821f44c142ff8a5208220ac0107823000a425a85410285050c12b00cf81bf140a26cc4c38886218e431884908e2150019a88c111a523c04c248c0893d133203c423b0ad825c44b8c97212f125ea449016b92de⟩,
⟨918,0x6c8758da3ece803e01e20d105802a41300600188080022005,25,0x1097110c06fc04b0033029019f019b021801100e588c111982612460449e899901e20a4c23b12e425ea449096f02d7⟩,
⟨1449,0x37afac6d1f67401e20d1030813406202000a0044010005,18,0x486832c212813d84430378012c1a280a4067c066c08600441198236424f497a92de⟩,
⟨124,0x4fc0f10688304120005,54,0x65f8ead19a23d1871408091cd81ff093b12460be8201818087620ec60acc44310c7212423882d481d1072c094c81112f125ea035c14980f106da11d897185ab25c80d0803e093d006220f43350f051df246608d2930923023c3001f0d211c4e449096f02d7⟩,
⟨215,0x34d827e078834019a0c105e0240098036,25,0xf5b1e8c3e744048f30257849d854105f41512201818088c80ec41d8c018883d0cd43c1477c91811e1800f869092de⟩,
⟨834,0x1babd3609f81e20c105d02a4098018,17,0xbd70fd445bc18088e31f821fb823c8476107a3be456d12e425d6449071392de⟩,
⟨918,0xd6309f81e20c10480184098005,39,0x41800e78e6c1c923ba8443019012a00a9415984c102280d0806b88e200623c1477c91a5261201f04c5099923040db497185a103a24b9097592f125ea4604786003e1a424b7816b9124⟩,
⟨1449,0xdebeb183900e806803241200880308134032005,32,0x121a312c1960c9a09ec21401bc00a20d14052033e03360430011814980f1233046c856d1022006216841ef008806da4b8c97212eb25e24bd496f02d7⟩,
⟨1449,0x1ac607883401820900308134090005,44,0x2ca2ac855d1060130c1fa43f5046b08f211d82d4928624c02c387798f121686221843e883d1e0a3be4983118526122b688110031142807448c08f0c007c34841ef036d25c64b9097592f125ea449071392de⟩,
⟨918,0x6b184fc0f106082400c2005,62,0x8e0094603d01dc83b98a88084e10a855d0332065e1f783f7072b09ec106820c847908ec011004b00a2006605202f7867c0d3e0cd819f0218052a06782a985a901100f781cb05a1107a19a877c919823964c248c08f0c007c3484005807c204400c44cc836d25c64b9097592f125ea130c96f02d7⟩,
⟨1500,0x1a6c07883041200600268124030005,52,0xa4c1c6827b041a08322548022009600662ae80a5906105004c143f5098615042f5c6ec0a051366261c3f7072b1c0011e423b0031107a3be48c111cb23c04c248c08f0c007c348456d099925c4067814a83d606da4b8c97212eb25bc449071382d7⟩,
⟨1500,0xd3603c41820900300134092005,26,0x33b83360290086036100a2070813042ee03d6052a06788cc130923023c3001f0d210f4002201b692e325c84bac16b92de⟩,
⟨1555,0xd4d03c41a00c1048018009a005,41,0x2b000660a4c4c301bf08ec16ac5960c02140a07409300c971de62d0c443087d0bb83c1477c9182260c46148d2930923023c3001f0d2115b44088018899906da4b8c97212eb25e20b5c89212de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1574,0x353427e078834019a0c10480180098048,40,0xec6083c18089861efa2cb050281d024c0497864b8ef31686221843e8f051df246089831185234a4c2456d102207080a4c1a111811e18348401f003106da4b8c97212eb25e20b5c89212de⟩,
⟨215,0x6b184fc0f106082400aa005,29,0xd71c9e083c27f84ac02044694984838405260d088c08f0c1a4200f8018836d25c64b9097592f10c4c2388309839625ea01f016b84c3⟩,
⟨1576,0xd3608942300f106082e81520580100064028008,11,0x2edc2fa07620ec6112010782300cd42b6893582d7⟩,
⟨215,0x358c27e0788304120005,49,0x113d1e523cac73e894b032017d025904ae130c18a04050e9020b606fc06b862605260e1007884c106842388309839606da2628971899925c84bac97892f5006220f43350f051df246088d2930923023c3001f0d2100f84b7889202d7⟩,
⟨918,0xd3609f81e20e10608240032005,41,0x9e9032026182fa06281cf42028748105b142800c441e866a1e0a3be403e11711e60460007885ab12d425244cc83c10982035c8d29309230234848c10f0c007c0a4c1b692e325c84bac96f02d7⟩,
⟨918,0xd3609f81e20c10480130032005,55,0x3d887a30e401f3a20243948c150602238c96592bc24ec11203b107630c5008c015284b803a228181cb029312d40db44a492e30b5626649720ada25d600c441e8f051df201f08b88f30230003c41e084c101ae469498491811a424608786003e1c4e449096f02d7⟩,
⟨1574,0x1babd9169b44cc22408003c41d00d005d02c013006102d0154098005,12,0x156406b886888841f3a0ec495e130925ec238097892fb⟩,
⟨1632,0x9f81e20c104801840b004c0100064010005,54,0x7cd08d421a226985590316035606b800b1143110830b86160ad424c018984b50949131413b818088c80f0a1d8c01e82b0041e00c47828ef925ec01f09828f30230003c41e084c101ae469498491811a422380978839625f64608786003e2248130c96f02d7⟩,
⟨1632,0x4fc0f106082400c204c0100064010005,30,0x6108fc115b0232097104ee05a012dc2c409860cc03be497412f325ec4bec03e11711e60460006b91821e1800f869084c1072c449096f04c3⟩,
⟨1672,0x3500f207883a01c20d006082e815205b,17,0xe7a184826584cc92e825e64bd897d91821e181f5082d8ef9107a3c1496f1124⟩,
⟨1672,0x1a6d13f03c419a0c10480180032005,46,0x6120e901d1627bc4d301ab12ce12b00eb894913141a2080d0a2a228622106170c2c1f061f5082d8a06006220f47828ef925e64bd897d807c22e24c1479811800782130406b91a52612460469091821e1800f896f1124⟩,
⟨918,0x9f81e20c10480130032005,49,0xab220c0104c7c0094924c64978168099818580db44420abe052601c414d82a40cc0167434408e025e20e581e080f1098200c47828ef9234a4c248c092e525d04bcc97b12fb00f845c49828f302300035c8c10f0c007c348496f02d7⟩,
⟨1632,0x6f5f645ac7d3683a01a00b705802a413009004382000fe07d0308168030005,28,0xae626182978c210896221005901ae12c40db44a4859d08ea0f048d291b224084b9497412f325ec4bec8b88a142248130c71392de⟩,
⟨1672,0xd483041740b705802a4132087,18,0x7368e280ff22c045e48dda24ee4908922126124c4497841e8f05167e449071392de⟩,
⟨1632,0x4fc10107883041200870308168098005,24,0x17e41a203300fc115642ae8180906020c22af477c930900f83cc08c000d723040d081cb11811e18348401f0031⟩,
⟨1681,0x2000f207883a01820ba054826410e018,9,0xbd708f21fa85f9883d1df24b788920e27⟩,
⟨1807,0x67442000f207883a01a00c105d02a4140087,14,0x61212601cf41ff041e8f051df24bcc97b12fb23043c3096f1124⟩,
⟨1815,0x35e9ac7d36e7fb3a21a8078830412008702b0050022005,22,0x4380160548171034308841626303060f8c2c00623c1477c92f625f64c14798118023043c3001f0d21⟩,
⟨1632,0x27e07883041200870308168098005,42,0x7c0126324bc1c5c97680f50f280db44a492e408b411d41e084760d22198077c91a526124b9497412f325ec01f08b88f302300035c47012f106840e588c08d2100624bec4c511821e1800f896f1124⟩,
⟨1834,0x1ac7d3683c41820900430184030005,24,0x7b007384420cae06d82af82348ad800623c1477c918125ca4ba097992f625f645c4798118023043c3001f0d21⟩,
⟨834,0x9f81e20c10480184098005,38,0x1ec091e157a21dc4c3036d17e60728234099809d613b04cc86600e54285077c920426124ba097992f625f645c4798118001ae46081a1039623023c30690803e0062449096f04c3⟩,
⟨834,0x4fc0f10608240098005,29,0x12e40e1e11d83ea04771c00416c5030342072c00c441e8f051df24ba097992f625f601f08b88f302300035c8c10f0c007c348489212de⟩,
⟨918,0x11808743e014c08003c81e20e806802e816005c028013408800c,4,0x14ac0be07ce8f80⟩,
⟨1632,0x13f03c4182098048021c030005,56,0xb1030ec2b68163157a0e581ef08ec140c040c0e812bc24c6498092f071725da02200d080f525d61e504c5036d12924b9022d046808ea0f0423b00311e0a3be48d291ea24084c248c092e525d04bcc97b12fb00f845c4798118001ae4608786003e1a420d0889212de⟩,
⟨357,0x27e0d483c41820900438140030005,38,0x975888402ca06a44c30bda1bb4300c922126324bc4c2497b12fb00f80d085030e00157a2ae88308ab220c01a443300f30230045c406b918200624604786003e1a42449071392de⟩,
⟨1815,0x1a807403041740b0054826410e018,7,0x11e45898bd416222cfc78292de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨357,0x9f81e20c1048021c030005,30,0x97212eb25c622101b6888b07bc300c0b292630e2e2818700066000623be497b12fb00f845c4798118001ae4608786003e1a420d0889212de⟩,
⟨1632,0x13f08901e20c10480144032005,44,0x22a03e5051510601216259c20592f103720684975894925c80b404cc12e306da23941ef0a0603a04af07828ef925d04bcc97b12fb260a3cc08c0034201e20f0426080d7234a4c248c08d2123043c3001f12de⟩,
⟨1848,0x9f83500f1060824010e005,40,0xcec1acc972008f1e821e7c971801506da0a900510c8c0346305851511430b8830b86060c1f1e0a3be4984918125d04bcc97b12fb260a3cc08c000d723043c3001f0d21068403c40b292de⟩,
⟨1865,0x6f5f58f97711808743e00f807883a01c00d005d02c01300500268100040005,22,0x1cb0064157a06841d9856d12920b404cc11ea24084ba097992f625f645c44760a06078246948c112de⟩,
⟨918,0x6f5f58e23010e87c01f00f107403801a00ba058014009a0440100064022005,19,0x11e825b8abd05600e5805111ea240845c44760a06078213048d291820110130c16b92de⟩,
⟨1918,0xd9169b44600d806802a410e048,5,0xc3b11084bd897d9124⟩,
⟨124,0x4fc0f1060824010e005,43,0x4bac4cc877e130c25241f3819e034205281cb029306da1d2450306600206074095e126324c0497839c03c109820594018883d1e0a3be48d29309230201f0798118001ae4608786003e1a420d0896f02d7⟩,
⟨124,0x27e0788304120005,21,0x4c107641ca850301d015b42b5003e03421e6045c48c000d71a4220f47828ef923043c3001f12de⟩,
⟨215,0x1e20c1048021809a005,32,0x7660a4c25c04c10b301ca897a89ba13304bc40e8036c25c42b6856a0ad8107a3c1477c93092302348497292e825e64bd897d91821e1800f816b92de⟩,
⟨357,0x6f5f645a9b070033012006c03081600a004d0200080032005,15,0xbe003201a107ce135c15811ea240823b01e084c125ea469426182d7⟩,
⟨259,0xd3688901e20c10480134032005,44,0x189632546160b43212816204c3016514ac3e5055e848e11ca281808181d0257820f47828ef924084c248c092e825e64bd897d890e21a823f003e00d722e24c14798118025ea4bc48c10f0c007c348426092de⟩,
⟨259,0x69b41e20c10480134032005,42,0x33d86b31c923d04971808f09fc0db400a8044052e02580cf05c41108303060f8c2c24c0040c0788f051df24c248c092e525d04bcc97b12fb01ae4c14798118025ea4bc48c10f0c007c348496f02d7⟩,
⟨357,0x37afb4ed4e69b43500e806082c01520900438134030005,17,0x9608420db4972047508ec17104420717181830b069080311e0a4b9497412f3⟩,
⟨795,0x3645ac708f01840a804f01f00dc03e011,7,0xc6c4a4838c0658134c71384c3⟩,
⟨834,0x8801840a004f00f8044018008,3,0x8601c6032c⟩,
⟨908,0xdd5eb1c1e20e807003041740a9043813c09a0490120060022005,32,0x130c07280d48ab2157441808308abd0d2213d8225834201e40a5404b00881df2466098492e825e64bd897d9171230423945030f0c25bc130c71382d7⟩,
⟨425,0xd3683c41900c10480134020005,38,0xd48ab2157441808308abd13021ff04cc034806da20f497412f3140c0740930016502063cc0982918001ae4c248c08d211df23c1497a92f111084bd897d91821e1800f889212de⟩,
⟨425,0x69b41e20c8060824009a005,47,0x72827b0588130c0de00a585c208300d081c60295011006a44420031233046c88f012e825e645c44728a0603a049800b281031e604c148c000d725ec4bec8c113092302348477c8f0525ea4bc4786003e121c01f096f02d7⟩,
⟨259,0x34da0f1060824009a005,52,0x20f641c887e8f941934119423401631896300861d8b43212806a44728a0603a04af0942927b24c64980931125f02ca040c798130522e2460097a92f11e0a3be48d293092302348497412f325ec4bec8c10f0c007c243886a08fc00f8035c96f1124⟩,
⟨357,0x358f9d00b003c41d00c105d02a410e0610278080030011,18,0x1ca0986157a3794348847608f23be44c5099925c44b8c972117123043c3096f1124⟩,
⟨215,0x6b1c1e20c1048018409a005,32,0x660ac0149812a097005942d08031107a469490213092302243803e00d7131426641b692e325c84bac0818f3023004608786003e1a420b5c96f1124⟩,
⟨215,0x358e0f1060824009a005,32,0x66042014985f4038016ac23b01d01c00281806b9171006219a87828ef926124604690898a13324608786003e06da4b8c97212eb02064b7816b9124⟩,
⟨425,0x1e20c1048018009a005,9,0x1094110c184c2ee10d400f8040c97a80d7⟩,
⟨908,0x1e20c9060824009a005,7,0x16a484a08bb21a801f006b81a9⟩,
⟨215,0xf1060824009a005,30,0x12850901e413d81a10295033c22181c605a103524bd406b83dd01100db497192e425d6040c8cc130923023c3001f0d21121c01f096f02d7⟩,
⟨259,0xd1f67401e20c1048021c0c20500188078010005,33,0xcef1cd43dd893b85ef0d3e39b019b10600430073c5ad80860a22146c27b066a1e0a3be48cc130921a801f02d081d123023c3001f0d2106da4b8c97212de⟩,
⟨425,0x6b181e20c10480184092005,55,0x253844e889f2224440c0488a6714a430309300cbf19843d6c7568687010e0c581a10103052a0db42a9898a03a24b8c97605a113324b908110ada25d64bc447112f500622a007828ef9230a46088cc11e026124604786003e1a42035c446890e00f80b5c96f1124⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨259,0x69b01e20c10480184092005,44,0x6c82ac80438316035c0d08159812a0982040c0b2829506da154c4c501d125c616844cc92e420442b689758031107a46608d2920426124604446890e00f845c4798118003524608786003e1a420b5c96f1124⟩,
⟨868,0x19d007883201820900308124022005,62,0x4670f931caa3d1018b04ff1564307c00d8102035c25a8931812a09823e3c0b28abd15b00e500a592e2114c262897183f00b4226649720031107a3c1477c91a523c048109849181111a24388b893051e6046000d48d2121822380978810301ae4bec8c10f0c007c435003e029525bc130c89202d7⟩,
⟨908,0x3643ac7d36e7444fe0f1064030415208703081680980490220080022005,23,0x127c8688ab2072e215042f0280114c4780902130923022850446890e11c04bc497d91821e180a5416b92de⟩,
⟨918,0x1b22d36e7441e40e806403041740b0054821c0c2059,7,0x7282c4098625d04bcc97b12fb⟩,
⟨908,0x1e20c8060824010e0610248080022005,41,0x691078207f80950016033e03d0048038c1314052c2cf8396006220f477c91a523c04810984918101ae2850446890e00f845c49828f30230006a48c10f0c007c3484081829506c8449016b92de⟩,
⟨462,0x7883201820900430184092005,24,0x158048a855f01ce15a400c47828ef923024bcc97b12fb111a243803e11711e6046000d491821e1800f86908103⟩,
⟨458,0x7883201820900308124022005,56,0x14543c24144910020ee21504ad09490358262855904e820c02af40e5070f0b3a16b01c6039606c80a540188ef923c04810984918125d04bcc97b0a14111a24388b893051e6046000d48d2121822380978810301ae4bec8c10f0c007c435003e01ce2248130c96f02d7⟩,
⟨868,0x197707883041200870308124042005,56,0x85c1dc821c0854098e252426601ac12281d785590aba0d1041808308abd16261c3c2cd859d0b5800c47828ef924084c248c08a14111a24388b88f302300348486088e025e2040c06b90d400f84b9097188a613304ba097992f625f64608786003e0352130c71392de⟩,
⟨908,0x1bab08083c418206102c014009e020,9,0x914157415bc8308abd24084c2450a12de⟩,
⟨259,0x3c41900c10480184092005,52,0x1e8e1d784048c2f183e0acc93c926308ea3e3c5f9838c06c82298972099825c60db40e501ce11c04bc40818f30260a45c48c001a9111a00c441e8f051df2469498491811a424b9497412f325ec4bec8c10f0c007c243886a007c01ae0b5c96f1124⟩,
⟨259,0x1e20c806082400c2005,41,0x3a20c500e3025c029301e205941f0036d25c616844cc92e411c04bd456d12eb110c221043e810300623be4983118525ec4bec8c111a524084c248c08f0c007c348448710d400f8035c16b92de⟩,
⟨357,0x358f9d007883041200870308140040005,47,0x3d7c79f91470c4c3e507b60f8a24c00e3061604b8025413049828165230020f48d292042612460448712e101ae425086a007c16282d0c53301031a422a008c280311e0a3be44c5099923043c3001f036d25c64b9089212de⟩,
⟨425,0x6eaf58c0f1074033c1920c105d02a410e061028013c098020,17,0x986071832741d1128624c03bcc789102225e2238897a8ef914282d0c62592de⟩,
⟨355,0x7883041200870308140040005,34,0xb18c0207623254931926025e22c4c975816522e206a46258b4300623c1477c918125f6460848712e101ae29986908a80230a3c3001f10940206435003e1124⟩,
⟨355,0x3c41820900308140040005,32,0x9700e3039503b125ea266097892e215b42b5056c016300623be48c092e825e64bd897d9182121c4b8403e00d714cc040c6908a80230a3c3001f12de⟩,
⟨355,0x1e20c10480184040005,59,0x25884a48ab20ae60f048300abd130c30081d892f5192a498c930117825e22c4c8bf92eb18962d0c9720ad813304b8c1b6036d07c024a00b180311e0a3be48d292042612460497292e825e64bd897d9182121c4b8406b8a1414cc348454011851e1800f884a010321a801f089212de⟩,
⟨259,0xf106082400c2005,27,0x45e08bf8c0317ac16842ce85980b58058c84a0a66020634845400ef9230a4ba097992f625f64608786003e21a801f089212de⟩,
⟨355,0x19d107883a01820a9044021c0c0021,15,0x281897a905b25e21618975883d1df24bcc97b12fb23043c3096f1124⟩,
⟨355,0x7883a01920c1048021c0c0021,14,0x58689d80b56058c5888b4300623c1477c91821e1800f896f1124⟩,
⟨357,0xda76c875e42300a403c41d00d906782a410e0550280124010005,9,0xc13182c28e8886028521f4067c4b50986⟩,
⟨355,0xce803c41d00c1048021c042005,61,0x448085c31d43b9091310a836884a9095c02ca0a54113072b15742218978898620c24bd452e0bda0ff82c444c38a06140a26cc38b836d17aa2f5859f8e0009824b8c2d5899925c800c4540083d1e0a3be48c111e026124604786003e1a42243886a12e100f8035c2d6016302060b5c89212de⟩,
⟨355,0x3c41d00c1048021c042005,22,0x387905b2182281847012f522f04bc48bf92eb02c600c497d91821e1800f886a007c01ae040c2d612de⟩,
⟨357,0x6c881e20c105c02c010c060,3,0x7404dd0ad4⟩,
⟨425,0xf307883a01c20cf06082e81580a9,17,0xf9e1eec4afc79f8e7a25e23a4097a917f22e245e077c91821e18416c86b12de⟩,
⟨425,0x7883a01c20cf06082e8152087,17,0xe7a1d164afc7cf10dc227a06a47568c2e1818498086b01d020b63c1477c92de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨458,0x2000f10740304120005,37,0x1901bb439b06178e7a24f249242fa12601f1e0e8833511a5261246046908a0511c4035c97592f125ea28180d4816523043be478290d400f800c40818f0c007c389c89212de⟩,
⟨462,0xdebed3b643a9ad1f08c41e20e805c02c015208702a8044010005,11,0x21c00d86870b88221860f8c0c1de6498c97892ec⟩,
⟨868,0xdebed3b643a9acfe06a01e20e805c02c015208702a8044010005,8,0x10e006c34388860b88307c6160c0c⟩,
⟨908,0x34d821d078833c17c0ba05802b0152087,5,0xced1eec2d747678f3f⟩,
⟨462,0x1e20e80608284120005,73,0x88611be089872402181236451c66b8316065a3e6c7c68cbf0cee3d6c75686970718498092f0364257e4a8894781ce12d406fc1498e8d1d1837b423c919826124604690890e25c2058c9828a821366281486088e201ae26643d012ec20440db497192e425d64bc497a8a06035205948c10ef91e0a435003e003102063c3001f10600394449096f02d7⟩,
⟨550,0x6bcb4d81a90bf04701e20cd06082e815a0a905002000fe07d0278080022005,33,0x9520a181d9c05587620a0c39b427f8e2819ae1f203580cbf0ff219dc7ad8f571d5a1a5c41e8f051df24b903d012eb24c0491092f127724c2449071392de⟩,
⟨215,0x3520f10740304120005,62,0x63a8448167e367c18c852c06580640714051b0ec439a83e40f7007183cfc11312422488498892f11a5236446d89131309121c058c47100d7130e26641b692e325c84bac97892f5140c06a40b291821df23c1486a007c0062040c55e8aba20c22ac883001ca23023c3001f0d21039c449071392de⟩,
⟨215,0xf10740304120005,43,0x5404381a0083e0a903438886145417106490c1f185830b860600d706da4b8c97612e420444bac978930525ea2a085030a05136606a401893092302348486a007c02ca040c8c10f0c1df23c1401f12de⟩,
⟨124,0x788304120005,36,0x9640a2823b029507ae38001b68a0513144b8c541099925c82a348bf887d1e523cac7980a5201ae040c487007c23044c188c291e026124604786003e1a420b5c89212de⟩,
⟨215,0x788304120049,50,0x4b10949156415b40ff1060157a1fa856008a607b022ec41e9204261246041b612e50b4005949150ad203a02b504cc12e215b04ba055f117100623c1477c80081e60460097a92f1001401f069092f325ec4bec8c10f0c007c449071392de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x840104020003f007a00f001d803a007200e001b8036006a00d00198032006000bc016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x102020003f807d00f601e803c807800ee01d803a807400e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c00570514015802a805400a601480288050009e0338027004d00980f9c02583b3009401240240047008c01140220043) else (if page<3 then 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a005380a6014a029005180a20140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c1d18086010a02100418082 else 0x210041c083010502080408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039407200e301c4038407000df01bc037406e00db01b4036406c00d601aa035006980d201a2034006780cd0198032c06500c90190031c06280c4)) else (if page<6 then (if page<5 then 0x29405240a40147028c05140a1814202e2050009f013d0e3e04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a045008981120222043c087010d0218042c0850109 else 0x31e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f40be017b02f405e40bc032702ec05d40ba017302e405c00b7816e02d805ac0b5016902d0059c0b3016402c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b) else (if page<7 then 0x3a407440e781cd0398072c0e483c10390071c0e301c50388070c0e101c1038006fc0df02fb037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190 else (if page<8 then 0x4240844108020f041c0834106020b041408241040206040a08101018202040208000ff81fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c19801de03ba07700ed81da03b207600eb807c03ac07540ea01d3 else 0x49e0938126824c049609281248110049004fc1238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117817e045c08b4116022b045408a41140227044a089011182220442088010f821e043a0d0810e021b0434086410c0217042c085410a0213)))) else (if page<13 then (if page<11 then (if page<10 then 0x51e0a38146828c05160a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c413800a904de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250 else 0x59a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a01cc15202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029301cc0a481488290) else (if page<12 then 0x6200c3c187030d06180c2c185030906100c1c183030506080c0c181030005fe0bf817e82fc05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416782ce else 0x6ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cbc197032d06580cac195032906500c98192032306440c84190031f063c0c7418e031906300c5c18b031506280c4c1890311)) else (if page<15 then (if page<14 then 0x7320e601cb836b072a0e501c9839207220e401c7838e071a0c6c1c5838a07120e201c38386070a0e101c1838207020e001bf837e06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80da81b4836806ce0d981b2836306c40d841b0035f06bc0d741ae035b06b40d641ac0357 else 0x7c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407600ebc1d703ad07580eac1d503a907500e9c1d303a407420e801cf839e073a0e701cd839a) else (if page<16 then 0x84a109021184220840107c20f041d0838106c20d0419082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ca0f901f183e1 else (if page<17 then 0x8ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426 else 0x94e129825284a40946128825084a0093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a02338466))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x9ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a03a5096612c825884b0095e12b825684ac095612a825484a8 else 0xa4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e8) else (if page<21 then 0xacc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa059e0aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a82948528 else 0xb5416a02d385a60b4a16902d185a20b4216802ce859c0b3616682cc85980b2e16582ca85940b2616482c8858f0b1c16342c6058b0b1416242c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02cf856b0ad415a42b40567)) else (if page<24 then (if page<23 then 0xbd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab else 0xc5c18b4316062b0c5418a431386250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec) else (if page<25 then 0xcde19b8336866c0cd619a833486680cce199833286640cc61988330865f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f else (if page<26 then 0xd621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d201a3c347068d0d181a2c34506890d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c83388670 else 0xdde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da6031836906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b07750d6a1ad035986b2)))) else (if page<32 then (if page<29 then (if page<28 then 0xe681ccc39907310e601cbc397072d0e581ca439407270e4c1c9439207230e441c84390071e0e3a1c7038d871a0e321c6038b07150e281c4c38907110e201c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f0 else 0xee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d064a1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d02070e721cdc39b0735) else (if page<30 then 0xf6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efa1df03bd877a0ef21de03bb8776 else (if page<31 then 0xff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843ef87de0fba1f703ed87da0fb01f5c3eb07d50fa81f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b8 else 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d101420244040807100c201440088000ffe1ff83fe87fc))) else (if page<34 then (if page<33 then 0x10fc21f443e087b10f421e443b887610ea21d0439887210e221c0437877e10dc21e0436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109606f442508491090211c42308451088210c4210841 else 0x117c22f445e08bb01ae22e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a411462284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f) else (if page<35 then 0x11fa23ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c18d08e211c2238046f08dd11b80c041d888db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf else (if page<36 then 0x1282250049f893e127a24f049d893a127024dc49a8934126624c84988930125e24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe else 0x130426044c0097f12fc25f44be097b12f405104bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094a129225204a38946128a25104a18942)))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then 0x138227004df89be137a26f04dd89ba137205944dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d189a2134226804cf899e133a26704cd899a133226604cb8996132a264c4c909911320263c4c7098d1318262c4c509891310261c4c3098505a016204c20983 else 0x140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2) else (if page<40 then 0x148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c0508a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02 else 0x15022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41)) else (if page<43 then (if page<42 then 0x15842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a82 else 0x16062c085800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac3) else (if page<44 then 0x168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0d16182c2c5850b0916102c1c5830b05 else (if page<45 then 0x170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c2122c5af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46 else 0x178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86)))) else (if page<51 then (if page<48 then (if page<47 then 0x181430246040c07180c30146020c03180430046000bff17fc2fc05fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e42fbc5f70bed17d82fac5f50be917d02f9c5f30be502da2f905f10be117c02f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17942f205e38bc6 else 0x189631286248c48018631186228c44188631086208c3f187c30f461e0c3b187430e461c0c37186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30301f10c0b) else (if page<49 then 0x191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c else (if page<50 then 0x19a233406678cce199a33306658cca199233206638cc6198a330c6610cc1198032fc65f0cbd197632e865c8cb8196e32d865a8cb4196432c46580cae195a32ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c else 0x1a2c345468a0d131a2434386860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c4338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd2))) else (if page<53 then (if page<52 then 0x1aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347401700311a3600f868d0d17 else 0x1b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d57) else (if page<54 then 0x1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60daa1b5236a06d38da61b4a36906d18da21b42367c6cf0d9d1b38366c6cd0d99 else (if page<55 then 0x1c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dfd1bf837e86fc8df81bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de21bc037786ee8ddc else 0x1cc8398c7308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e23))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then 0x1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d223a407478e8e1d1a3a2874481771d103a1c7430e851d083a0c7410e801cfe39f873e0e7b1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e65 else 0x1dd63ba87748ee81dce3b987720ee31dc43b847700edf1dbc3b7476e0edb1db43b6076b8ed61daa3b507698ed21da23b4076785901d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab) else (if page<59 then 0x1e5c3cb47960f2b1e543ca47940f261e4a3c907918f221e423c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec else 0x1ee23dc07b78f6d1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f)) else (if page<62 then (if page<61 then 0x1f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d60fab1f543e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e341be8f8b1f143e247c40f871f0a3e107c18f821f023e007bf83a21efa3df00e80f7a1ef23de07bb8f761eea3dd07b98f72 else 0x1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd23f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f287e48fc71f8c3f147e20fc307cc3f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb8) else (if page<63 then 0x207840ec81d1038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e409881210232044408480f901e203a01f880e101b2032406080b9016202a4050809901220224040807900e201a4030805900a201240208038141200c40148021003200440048000fff1ffc3ff47fe0ffb else (if page<64 then 0x210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105220a2413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d else 0x218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081)))) else (if page<70 then (if page<67 then (if page<66 then 0x2202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1 else 0x228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a44108819102) else (if page<68 then 0x230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143 else (if page<69 then 0x238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184 else 0x24064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4))) else (if page<72 then (if page<71 then 0x248c4914922124324844904920123f247c48f491e123a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090a9214242648489089210241e4838906920c241648289049208240e48189029204 else 0x250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247) else (if page<73 then 0x258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287 else (if page<74 then 0x260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8 else 0x9849308))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 2, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4738) : wantedMask i=outRhs i := by
  by_cases hh37 : i<2368
  · by_cases hh18 : i<1152
    · by_cases hh9 : i<576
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
            · by_cases hh8 : i<512
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases hh13 : i<832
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
        · by_cases hh15 : i<960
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
    · by_cases hh27 : i<1728
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · by_cases hh19 : i<1216
            · have h := outPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
      · by_cases hh32 : i<2048
        · by_cases hh29 : i<1856
          · by_cases hh28 : i<1792
            · have h := outPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := outPg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
          · by_cases hh30 : i<1920
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · by_cases hh31 : i<1984
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases hh34 : i<2176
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
  · by_cases hh56 : i<3584
    · by_cases hh46 : i<2944
      · by_cases hh41 : i<2624
        · by_cases hh39 : i<2496
          · by_cases hh38 : i<2432
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := outPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases hh40 : i<2560
            · have h := outPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hh43 : i<2752
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
      · by_cases hh51 : i<3264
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
            · by_cases hh50 : i<3200
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
        · by_cases hh53 : i<3392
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
    · by_cases hh65 : i<4160
      · by_cases hh60 : i<3840
        · by_cases hh58 : i<3712
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
        · by_cases hh62 : i<3968
          · by_cases hh61 : i<3904
            · have h := outPg3840 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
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
      · by_cases hh70 : i<4480
        · by_cases hh67 : i<4288
          · by_cases hh66 : i<4224
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
            · by_cases hh74 : i<4736
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4874, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172) j)) : ∀ i<4738, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
