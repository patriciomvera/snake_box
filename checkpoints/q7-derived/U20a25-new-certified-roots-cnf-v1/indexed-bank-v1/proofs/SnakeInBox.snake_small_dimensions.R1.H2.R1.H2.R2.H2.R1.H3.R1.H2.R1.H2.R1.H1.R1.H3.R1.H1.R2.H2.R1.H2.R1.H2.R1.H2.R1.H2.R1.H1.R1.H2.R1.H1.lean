import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<64 then (if page<32 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x1bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f0603049d2ebc03ee100f210719080401c027110721050201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d10180702378a042503041404081d0705032eab028b3001804f09081003150a0231a2018008381728060301c30c0821040401c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c8041c09100c060203c008241804033782082913040301c1021d030501c30419030531c001c0110f100f0603019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050337930b2d030336ee04350305040321140321060336f22d0803041d060337820c2518040303b00451030401d50a0c1a04042d33cf01a20d2505053793010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d01020502002eef02cb261909081f018d0801018301015c010132c601c0300807210602427e010707130e0408010402040300,545) else (0x378a09200b040301c0201807040301e1180608040231881f1c0445572907080201b4712d31fd2b041e730803063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019f210f21040401c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070233815001901c0311060230a40482020601b433fb01b629120e150808021b02bb1601b119100f0703039b3a080715030507080133d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d420180187040233c618474004023c0102328c08670303202002021c010234e8251c03140502300103101002020c0102380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a070433a35b190305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301d60a0e02080106070301e007090b044103050800,468)) else (if page<3 then (0x318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e100f080131936818405705022d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050233fa482a1d310837070334e807112004035a33de200188040401c0271803035b019d329b7c040431f12a562611050301892d01b3019d3397050501b5019d32df38030e060301c12611030402e8019e3291060476060a080401c03008030401892d01b534b50707060336f22d0b041805022d02a5318601830434202108032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af141d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f1111080301c0011f030501c1061910010e0602019f1c44030334e82024030334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050203ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10b080c050a00,557) else (0x2eea02d6166a4719060331e643040c0d100602318a018040200f090602019d319101800189070b051b080132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060133d160100309062f160801028e019d31a90180181f5807025b32ff50018710071130080201e0130c032d050232fd28580f20050301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e0602019d31a93f20019917060201b532f4087e490503018902d131d0043c292748080333fb420273301806035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050201b502d131d809081116110722260705350e03029033de4011271018070436ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a200304048731b801b70c0405049d43329609031e060401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c020214060132de78081f28081118080231884f350704311b2108130a01019d31a901eb030307071002120a012eef02b35d234f08092211050a00,581))) else (if page<6 then (if page<5 then (0x34a2200840381f0602318a0180083817050201f92f8502b301804f083c07015b30e1029e585827091f0e360a012d018732f26008186e07022d01b532c468185f0f0702019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a3206012e32d650121e37200b31090136f2101904062d06012f853f02fc03053192740c2f180503030c0c150719060231f3206711040231f32070082b050101805b150c030917070236e6240c14040236da301d0328050133d7330b1a060e060232b80106332b0c0227050101b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070231b8018037030401b52eef03da101805032f8502a20191430c050334e8070a0304018732ff01ee0208072007025b02e72eef02a3383523501f09021f0140283005032f8502b301804017050301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f030401d6030710080719070332c7600187030432fd28580827050401c01f02052d34e942020c306b0c08110a0330fc019008292f050435823801a7080908060302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f0080724060232a96e0c0904020801020420020136da28020636fa081904060e1f0701028f4331df4f12171b050800,576) else (0x1c0380601110501338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af0180030302db1b3d4104022602b31842040402f63d380952050136da180409035006015b33af018003042e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f080136da15020436e303090318050236e6090310040336e31309030848060136da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c4406011b02834902018c09100f080301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060102d231b85030570502029134a90c041c30060233d23037203c050600,530)) else (if page<7 then (0x5a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f21050302e9019d32a9580f110604019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a090b010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060133fe100711040333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c02117070f020807000e0220030101c0032c09071206011e0210030101c0201807050d0601301002030101892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050102b2150901070a06060311060f09015130100102bd2e6f31d302061f11062f09014f082a0f0101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c0201807040201b7291b0411060600,564) else (0x32ff018f0711040261480c0305073507420f0a0302bd32a558286707020f080203ab30df5828420d060233bf01f90e02080741070101e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c06012c35911958670502028f33e77a1d040336f00105018a05180839050101f92f8503b33729050231b80180370c1d30060136d70f0a0f08071928080101e1170106051b060201b5019d31e17e38030e0702019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721050101c03807031e0501019d172eef01cf5401981003150d320b035b33ae270201af18060301c001300e040336a14f29070509060301c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a767073108190601318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602192603020c07050418090132d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0301f72eac02b301c02018060332f004aa0d070907060201c017240411050101b5019d32a9072f290829100901318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111007050c080a00,584)))) else (if page<12 then (if page<10 then (if page<9 then (0x48931e1045c4105032d30db1f1c04019c210c0802019f1c41030401c01b21030433ad01bb25030501c0201c030908060102e9019d3291430c370a0c0411030b0101c020100f03020c07000b010032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a260a0103da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050201c11e020f0f0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f060133fe170a0730050201e0130507052b060230a403e33807100502338f18019117040332f004b7020536ef380709040301c0330507040235af019b091724040f070101c12e0907040301e0010e090106050a080101b70930010e18060201f107010605050301f00807030213070a080001ca31fc100801870501018001015b2f8101e007090f0301ad08021030020220200202380810030140020e03014002060301328c01051008473f0402201f0202300103100f0202380701090400442eac038b18370960070101f81731fa181012250950090132dc78081f28050230a403cb0f101841080700,486) else (0x220020108180201201010030140010320010302040c030104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23071701110a0101c0201e010908060130b801c020100906030e08000180010110104003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010320010304020e0301202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400027e6010020d0603018060100c04045b32fb01804f0c1b06030909022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb0106039d300c030918060130e601804007191014070133fd60130903320f0c0800,440)) else (if page<11 then (0x6e2f8502bb685820060302a5328604480f090810080233fe210f1804030102d031d908018f2711090f090120020e030130df03d10408070c060220040c03012f8502bb019f241d17060233af01032008020230e36e01986a040a106850090332ee01a719210403019d5a2eac02bb019f21161a07080a0101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b90180030131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022eea1b01bb0196193128017709012eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012f8902c0405604022eef02ea40464b05015b01f61731c9405d44070101e01f0302043806012eef03aa085e2b050132ae01a808100f300928080132ae01801f08194808200801019e2f85038a100189050202be32f3180741710602180a5e030201c03f03020418060101c0102f0304020a0608100a0131c320200185040231ad0c74030231f920018303032eef03aa087b020c06012eef02ea4003032eef038a200189040231db40026f040201c0201f05040301c03f02051a06190302040810080001800101602040030101f00f0438040140010210200f0300,542) else (0x2eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03031b03cc021c1040060120010310023e030120010310043c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d129030320010310080202020638030134b1612f081137060132c51b02ce7c1020100702338a48780f30050102bf019c2fd2020282040203317f0a260c0133cd010333ae4f020318370203019d32b3022b40050230100202019d31d80801b7040333ae06126e040301f8329118214d050333fb010432914f37030334ab0104019d3390020432a967070904022e338a4537040520070132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325191f070110021e030110041c0301049d31c2200121018d0602049d31e201211d700602019c2fc701e101b60228070a080302e9019d32ec2b030e060231b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c2f850395460f310718090136d830020636f018110e01091507012f8503ea4003022f850104432eac048a0303202002021010100301019d319101800a3660060201b5328d0180184b1c03043a09022d01f72f8501eb01e01f09092f090230a1028b01c03f0702180f110900,508))) else (if page<14 then (if page<13 then (0x40010308101003012f85028b01c03f09081009080140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070101bd12110f0f0109070134e807221807031607000180010131d21603071007080a0802041c02720401600101084002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c010603990106039518040311050235af01a4020536e3130903080930070101b502d15b31bc0a1008110a0c100702200f15100136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c010603953804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0136e3390314040303953804021209070701028e34cc1c07160503339e08381d1f112b070231a769772010050201c0200117010605070101c020180703021407000180010109100f2019092650110900,458) else (0x81801c0030320020603010180403f1113050240010320040403010180601f060b350219080002d22eff0297091f11019007012f850104432eac038a2001890501328a01022d31df02022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d601030233e609181810126e080101b231b908514805025a34a023264805012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080101f80703023c050101b533ae18102629060232c6681810301f31070101f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a7383128040131df5d230301019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d01339f3848104f081807021731fa28085f0811070131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a0201031807000180010103f06002010801020240020104a82802014331d906610402380820030104c0010201c038070190040201801010170400,497)) else (if page<15 then (0x1c0201c0303200c020e02011b07001a010033ac01a702010180010102d2329029271048060132ed0851480402592f32df592747060132f62068100741060134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a5670701400501028e02a530af582867093f080108023e030108043c03015b30fc02f1423e01053b080132c4018037280402348101042f33d4019a03030810020232d667081107390603018832ec2a021c100838100f0a02020e020203ab30df582842050334c2018007030d0502040c3003010851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a0602021e020102bd2f6f2f8502ca081801b117090110010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef010331e82829030532901811271040060208380202432eac048a03032eef03bb4f0303202008030130fe01eb01e00304055b30fc01eb01806001021c11300a0201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703019d3191018022021c3f0908100a0234a807092001990709070801028b01ff050c0110060232ae019867070a0b0606190900,487) else (0x180010135af7c0606084f060134e801031c0440030103f03e0201200103040838030120010304103003014001020420020133cd7c010b08301f0701018040013e0a07130701101002012020041d0400328601022d31db018003012ef102d92018077d060101fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01111023050201fc0309182105024020020204200201081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318050701403c020220200202601c02023e01031e02040301403e0202601e02023c01031c0402027c020203014331dc7d02011b0600,409))))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then (0x180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060435af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb03042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c08010180403f140409060130a3028b0198283f0908080809010a760a3709152009011106200c000180010135d81e384704031e02400301200103020838030120010302103003013e0220030134e8437e0a080d23070201fe01090522111f070140010302081803011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040134b1100f1e0400,515) else (0x1c030080703022407000180010132b801037131b1086f040133ac5f020232b80103432eac03b3030333ae2802032eef0390233704022f8503bb2f03021028020240031518030726070225400201040c3003012f8503b30203329c0204570402712dfe03bb030332860c02032eef03b302040204084f04022f850104432eac03ea030332fc49103804032eef03bb2f0303202020030102b126190908701f07014004020202021c030140100202020e0202040c020208081021040002e9019d3291181018600701019d319101801828015f070102860180600f10063b07015a2d32bb01800f08381128090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101e01f03021305025b02d0309701e01f090907030180601f0a080629070130e302ec018910031d060231d501d808100f491f030a13210b010180400b34031e0601019d319101801828441c0701318a018708022f20060232ae01853b3f0918200700,521)) else (if page<19 then (0x2e70329f200403019e2faf02b53f09070c51080201f832a9214718050102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a20650402339801047132a97a030333c6010532a96e0c02042806000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030140010308040c03014001021001023008020202080201300e020238010302083604440436070308060227040036e1050a180623060136e10106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d080403210502039d0403101120060136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605240900,441) else (0x41c020234a9018609051b050236d30c20030108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230bd02d93f58040330a303bb4f030333eb40020330100202019d32e0020432914f37030303cb010433de4f0709080501029033cd07021048111628190a0201b733d75738180811070801100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a1038a10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a1003030709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c050233840e0a161a050a0703019c31e8183708096007013488010434aa073119215f060133c6225e030101f80105020703023c05010e206003020903021c20050131d84079030232fd40710302329118680302019e329f205118280600,428))) else (if page<22 then (if page<21 then (0x3c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f0918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad700402338f081863040234b20103019d339702033381010332910180060c040271329b018003032e2ff503957c0408022c080032f5010402010320010231d8010502160a03023801f80708190101ae07010180010131d7010502203f6f040120172f680401203e125e04012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e03012d35b8020301e334de02033486010333d7018702030101b5019c2f8502db10064a27090335b1010403970104039309020308200202021e20290400,380) else (0x35ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060201ff030607110f060201b532f20c580847060302bc32ee0818214f28070330e601802f14040811070101f730e1019f0838110f092e09022d01b3019d30e101f00f091801150a0b010180403f03020408070135ad023c030435aa0818217f0503018041023c04030e0901090e0f0a07300900018001010e0240030102083803011001030220020208182003013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070135ad023c7f0908012f08003390010232d301024332d102024332cf0180030134ab0103019d3390040f0401338a01044532c70878082e0600018001010c0440030110010304083803011001030420200301400102041002010e010132c90180092d0400,456)) else (if page<23 then (0x2ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303a3020418181f030233c6221540040110043c03011008020202060202040438030131b7184d030230a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e1486704024a01033392023b0303019d2f8603ad022b050333de0104019d2f8603bb1f04031030020230a303a34d1a1005014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e200602329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f0918031d300800,468) else (0x4b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a071063070101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310306028011270a0707031060090102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b060243308402801206090117060c270b024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c0707090712060201b718260a21050331f202bf0a30010707130f0902019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0102f33b010701090601090f2714160d01010d1806130505070a100a0305040105020a060109560a020a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010103d3010303cb040333040001804f2009060105320800018001012fa002ba3505050e096f080133c4185f310400,545)))) else (if page<28 then (if page<26 then (if page<25 then (0x1fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb01802505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030101807c03030301807e020401fc02012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f38060003af010238080180030140010308047c030140100202040c70030108200202041c600301081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe0118090f050301fe011117081107070135a4020b013604060130a303a317085005020802370300,466) else (0x2b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133cb01032f6f32af08040202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a51090133ae181008500501221d030e100109084e090131df1020090813114c0801019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0201b40101f62ecf02df290711480901019d31d1180e200a07091801470b011f071909082a060240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f061211070134c901021f02011a033e0900018001015a329104104005013801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc03030608303c0700,562)) else (if page<27 then (0x2b60906043e550601019c31d0183f09070850080102aa17013826480601019801a31d201f11470701450101028f33c90e6f4005015b34b60864023e060102023c030102bd019e32a810081f060235ab027b030335b2050c101d031d0713100a02020e0202040c30030102bf32ee5647040235ab027b030332ad18039a4b040301895b33d50b0f2f1018200902021e0202041c020202e933c6102704031010020232f330660520050101b630a102db180f30060332ed0206510f391f070101fc03030618050201fc0309081005020389030b06060a1b070101ff0c0c0a1a0501318a0180083817050134cc0319030301ff110b0c14050103880c11030d130601019e31b808681008400f080101ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0101b5019d31a901802d32060232dc01802f1804022f8502b30180400f08060134b21001800303018830cf02db183f39180741090033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df20030204087007013302d8272304023c0e020232fd400869040101c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f0a071060400800,512) else (0x32f41002032f34b0084004023384211f61040131c601b31b270960060132f91b3203021b10225e04013393010432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e400601338704102b040301b530bd02d8082722060231a701e00e0a37123f070140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301100e02022d328402a70806425707031801030801030e0a06050602470700018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c041104012001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f090a01018060100c030306070132d101805b0c0a1205070101e0100807030244070001b7010102920f0301940401038a01800201181028071058410700,425))) else (if page<30 then (if page<29 then (0x2d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e03022c33a327384b024c07000180010101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f04022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010434da3037070110060101e301f6328029040301e301f6329019500f060108020e03010804020233e9630c19030c06012f03d731b5313f05021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b05031010020210010308080803012001031002060301200103100404490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c74061480600,424) else (0x180601f0302040850080003af01021010018003010e0220030110010302081803011e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070131f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501f00e01050438060202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090201e0100e014602394e08001c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e801031c0410030133cd019f030d04015b34e60407090501200103040808030110100403012001031002024d0400181b02cc0201b10501181b02d101ae04012d30b502ec09200185060133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060130e002ec2940040201e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607053c080201f00c03030638060201f1030c15080403050c30400b013201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d10302180386662e4c0500,459)) else (if page<31 then (0x1e333cf01a20301349c01022d33f101800301028f33d2792604015a2d33cf6b040756070001800101082002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f30180030101e134e411030103940104038d071110040134ef01025b33e64903035b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a0235c601035b34ed020333d710473f040331c202c419212d050303a30104039e0104039b01040397010403930104180402621805030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f39050201f010093f093f060102021c030110080202040418030133a3046703021b02d10189030331d501e0100f41170603100103038666091010050104a00e02012004020202020c0301046810010e160a070120080851040001f00f03020418500700,385) else (0x34c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d0402020e10030131a101fc0318295b060234cc0103041c0403012002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003012eef02ea20204605012eef03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b0600349d01022d349b02022d349901800301349501042f3493067a0605015b02d031f81e0202035a08000180010138185003015b01f732b8030302d030ff60030301862f01b331f2040430a403833037080501200206030101b533a5670701590600028e01cb31e828195058070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b4207015b30fc02f101103106025b349f0203180731030302f62d104104011c0101180741370a05011e020803010401011e01020602570300,451)))))) else (if page<48 then (if page<40 then (if page<36 then (if page<34 then (if page<33 then (0x3497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd120180040179010101e01f030204087007011802e702316c050102e7021c1008690601381849030132ed083803035832f6110e021719070232ed0830090403018901b532c44818081848080101e01f03020438060201e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d01019d31d008510f050201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e71f020307020f19073a06020711070c05071118080302b00f0907090f19101909025b33ca2304120c18071209025b319702c80e113806035b33d6280f29050301a001901f090f19100f080302d131e017110f1f0a0703011e0a0737080a070201b430bf02bf170a074107031f05020307160a10050a0901270d0134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a600b00,586) else (0x35b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030231d602d30828071040080801100404690400018001010c01010801020e020803010e0102060267030001e333d4018d03012d34bd02022d34bb020233e3010201e333e101806604000180010101e333de40440401081002010e01010801020c040803010c0102040402010265020034e801022d34bf02022d34bd0180030135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e18103707013019180302082f020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c00180600300,357)) else (if page<35 then (0x33fc0101018001012f34bb02710401349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010135ad027b10040131a802a50302050e640f080102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018833d502018004015b34ba79030134af020a0274050131c21f016904015a33d7072059050135c1010335b1010433ce1002035d31f102be0904035a33d7074004025c31d701f00e061c200739090131bb1b02ca0927103021080135ba60020235bb3120030102be339c27090f0918070101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f690600,398) else (0x31c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e02203207012eef039d0226040107212f03022eef02da4008040202ee071a2804033386270406070723070102cb26190908101a07011c110807090f0b070101c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e020807210702019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d261140060133af01fc0d124421060135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a027c0b0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605017c02027b0400181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b34d4730300,446))) else (if page<38 then (if page<37 then (0xf01a007420404019107113804040199072128040407050c0e021e0a0704019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e0208072106022f8501b301c0172805030199070729111f06035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b707231707070301c038010604030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a15060402ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f070713080609020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b801860200,508) else (0x2d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080a0c0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0208030101bd031d0a18050301c02007170111060201af1819100f0503200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1020702b7070a040c010e070301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e0100902044106020291040c010e050431a701e010030602be0a0e020b04033e080201990711100f1130070201a701092e020f06037501af020f31050401c0032e0e210101870700,451)) else (if page<39 then (0x185019f07183a050401c02018030401e10e0907040301d007021e021d02050d09012d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201d70910030501e007090f0335060201e01906053305020705030a0f020d191f090202aa0e3a081e0502081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d911181905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e030407090f1904050a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d100404018d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b707110711050431df091008073006033290010438010428010331cf030e1008021e011e090301af121f17040302ac2237030402d90820030509100f1108100604572c02019e090b1005090e110b0508160a0709070603100f39030412200703040b1d100106080a01870800,515) else (0x1e00712060403110c0708043006022d32af01c00f020f1f0702029e1e0a0e12050330c302c4111c041e06025b02d12f9f02c048050331c401b7093f04032f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050432a101df19030401c031070710050201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f1917290503019708043d040402a507113004040a0e0208071106041c0c110c180503019f301217040301b007183104041001b0100305019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502ee010602e507070907050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f01090602060204111f050302d3061a1e0106030f080107070a1f121e050d01870900,454)))) else (if page<44 then (if page<42 then (if page<41 then (0x1d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102af05090121172807010008319902d602080720060208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b8081021090e060201a80705020a020e2808031f0208071905035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020534b11804020b050531f302b30b0a0e020b0411090402d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707027c01b709012f0a0507022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba050901182906022d32f901df030501af3002050a0e0208071907031f090101c0300807051d060102ba15090111271807010c10030503042c160801040d110e040302be0117030502be0a0e0a040431a701e00e020807301201870900,480) else (0x1c02010080705012004040189040001cf14100c040301e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c060130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a310404019f2912070721060101c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d90801060509130701432ecf02b611091e021f08022f8501a201b0075205032f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f090711060102c9102f030d050334ff0d1241040401c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f0335060202801116111805022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109050908010801d80808080a050336080a01019f1031030501c020020501c31d100f040301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b06030401af2d040c050a0306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a0001eb0e0a060107074201870900,545)) else (if page<43 then (0x1e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101c0031d030d0f03018e080010104003012001031008020202063803014001021001020420020108180201201010030101c020100f040140010320010302b13c060510050304020e03010206080301043c0202201c0202300103100c020202bf0409131112050504090101c0300c030401400103200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030102b30806011f20180701890900,388) else (0x103002022f850104432eac038a030320200202201010030101d009100305029107090f19100f070140010320020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090133cf27043404021018020232fa0a0806020f2007032f8502f3270810050240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f0208070101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f030204380601303102012b010101c0300f03021c060101c0300f09040201f00f03020418060102ea32f91b3711050101c0201f03020c060101f1181817090709070101c0201f09040201c03f020501e01f030204080190070010043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c030120200202201e0202319601f0080718050230010310100202300e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f00e01050438018e0800,416))) else (if page<46 then (if page<45 then (0x2b4010602b1010602ad180403113006010402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602ad3804060e10060101bb14200d0309060107052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c03011b02cc022c04031b02d1290303200103100802020206020204043803015b31e746019a031c09040b0f290b0132cd4002022020020230a1010401f72eac038a03033010020233ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b060131c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196401001910500,398) else (0x1b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f03020401980700200102080102024002012001030204040301201e02023808020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a0402040e300a0102a41b0601110f2107014201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e3308020404020102c841020302dd010402d9010402d4010402d1010402cd380403019505000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c080435060102bc010602b9180403113001940700,437)) else (if page<47 then (0x1fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010002b007114f040101f80703021348060101895a33d7030332ff010333cf08020333d4031047040131d101f807050c050302b007070a0e41060133f920020202b007110f04021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030333e607020333d710060140050101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d0308340601338e18020231f302b00707181106022010020202cb09070c040202af010602a81d07080430060102ad180403112b0601202802014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af281904060e0b070131ef4002022f85038a2008040102bc1d38030202cd1b1d030207031e031d180602018b01c02602171110070202b4100f19040430d60a0e021e0a0709070901400206030134a604184404024004020202d9010501e920180304050131d708100c1b1f0201990800,433) else (0x21171803024e01fd3f05130502018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e022003014001030208180301401002020808100301019d329002130d0501202002019f040001e01e01050438060101e01e01050c050201e01f050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c180502200103041002020808300301400102042002011010020102a4301d0309070601202004019d040001e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e05110401202002023e01031e02040301202002019b0400,419))))) else (if page<56 then (if page<52 then (if page<50 then (if page<49 then (0x2b6010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102a3030e1028050302b30a022e0807060201b709300b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b445020202cd010402c8010402bd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202040c3003012f850104432eac02ea030320202001a104006b46019a01021c090816090202ab0830071a0501018b01c31c2003060602018b01c03f0603180601018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f05040503018b01ff0603040302b1211e070208060201c11e200505071001a00800,422) else (0x31d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020333de010331e8010310010302ba010402ab0902030820020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102bc080403211b06010830020218200202211718030133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c12040202b1070831090502020e020132cd01036f31e0020330bd01042f851a02c0400402019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040307240c03032d31fc02cd030502bd10080719050201e130be02e8030401cf29110303080403210404150318090c0807070140020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a80700024002013808100301400102100102020802013808020202e30e0302040101b709300e040201c03008060101a70600,418)) else (if page<51 then (0x1f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c04400301100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b05020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a0334100601019d3290020402e002080b0401339001026f32a302022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c03012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e2f01a90600,378) else (0x4201014001012501f8070315072707010a010102f7010302f2010302ee010302e3040301b3040010023e030102023c03011008380301041c20030140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301f007080c16050301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e01020e0201af030001f00e01093801ae0600,456))) else (if page<54 then (if page<53 then (0x2d2f2d31cf01f807060431d101f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060101f807031e031d0601319702b026030502b0071f0202021c070101f807062a040201f107070c05050301f807140418050202b70302021811060202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f80711102001b60600,484) else (0x1ff0302040830060101ff03020c102001c0070002043c030102f001020404380301080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a01be090004023e0301380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1101bc0700338301012f85010201f70103432eac0390030101fc01021107290101bb080001f903031e23050101fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a17190701ba07003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101f107050c040401a907020601ac04070a070722070101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c03192001b80700,461)) else (if page<55 then (0x2be010820040110021e030110041c030101ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a407180110050120020e030120040c03011b02d1190303101008030120010310020603012001031004020202020401c9040001f0080703021c060101e0100f03020401c807001001020220020120010208010202100201100e0202080602030101e01002043201c607210208060101c7090002fe0703040a0709010701090b0101d709030d0b040301c608000801020420020108010204100201181b02d1290c0501100808030101e00711030201e01008070401100c0202180103040404030101db1d020301e018020301f0080403040108020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110e021701c10900,366) else (0x2b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c03010206020204041803011b02d1091010050103a0010220020e03012004020202020c01d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e02100301200103020808030110100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c03030101f00e0101cb040033e0010201895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308082001c90400,366)))) else (if page<60 then (if page<58 then (if page<57 then (0x2d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302ab0c0201e40400020602020404020201f90602180401020e020208081001e1040031db010101ff030204081001e0070002041c030104041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e0301020e10030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e0301081010030133d001045b33ce18030302a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101021010030101f8071101060a06011801021e020803011e0102060201d703002d33f3020101f806011110050102b7041b0401d60500080102042002011e01011c04080301040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb18040201d40500,378) else (0x28c010101fc028d020002020401f9040035b00101358701012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f504003589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b707010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b34bb0201e40400,317)) else (if page<59 then (0x1be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020035a0010101ce02b7020001d702b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e1010101de02a7020001f4010101ef010101e302a1020035b8010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a01010286010101fd010101f9010101f6028f0200,286) else (0x1870381020034d8010101910101018d010101890101018602ff020034da010101930101018c02fd02000195010101910101018a02fb020034e6010101a7010101a3010101a00101019b010101970101019302f10200019c0101019702ed020001af010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c6010101c2010101bd010101b602cf0200358a010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001ca010101c6010101c102c70200,290))) else (if page<62 then (if page<61 then (0x6901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018301017b03a1020001920101018e010101890101018501017e039f02000194010101870101018401017f039d020001960101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a40101019303890200018f03810200,265) else (0x3501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c01014703d902005f01015c01015801015303d102006101015501014e03cf02006301015c01015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d03bf0200,224)) else (if page<63 then (0x590101018b2d02012b35c702002b359d02002b359b0200029001012d34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c9020002a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d03ef0200,253) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02002d36cd0200018701012b36a30200018701012b36a102002b35f702005901012b35c902002d01b635c70300,71))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4047 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4047, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨227,0x1babce884041820980388184042019,39,0x7743c584ee0fd80f6c1ea03de07c20c5c46e80e311d011f823c838d162611dc717884a108e02dc10283940206136c1c70fb91f783f081dd000408e63acc7740fce077a2ee011b8fa6⟩,
⟨1931,0x1babd9167472ec0ba058028013008703e81c40c205801c00a4028008,23,0x7743c584ee0fd80f6c1ea03de07c20c5c42088e210943ee47de0fc2020600107598ee81f9c0ef45dc0fa6⟩,
⟨4047,0x1b22ce884a02000e806082e812207101800a4032005,17,0x66c1b7039d838280e101bc3efc7dd8fb81f6422c43608fbc1f842ee07110fa6⟩,
⟨4048,0x1b22d6384001f20e80648304174091,6,0x3360db80d822ee07110fa6⟩,
⟨227,0xdd5e7441820980388184042019,70,0x4660b1f1f2c24542e7067f1a0c172c0ef88591fa00a90382813c0f740d0825607b702c600dc18403d807a813d02770fcf1ada23743c580e3069202f07648eb31d303f3818088b10d8239a47dd8fb81f643edc23f0479071a2c4c23b8e2f1094211c05b82050728040c26d838e1f723ef07e103ba000811cc1c78e221f4c0ef45dc0237⟩,
⟨257,0x6f5f6f9b22ce8e5d81fc0fc05d02c014009804382000e206102c013c052019,31,0x1de43bf88d902020f48316831702c613b81bd00e11dd03acc4250fc51f7e3eec7dc0fb211623ee47de0fc2016e0e5008180040eee0ef47d30e22⟩,
⟨316,0x3645ac7078026010007f03e81b80bc03b01c0090028005,12,0x6161ee477d816307ac0f501e9062d1f4c38881de8bb8⟩,
⟨227,0x67441820980388184042019,53,0x58c01c213b809e077c0ef2239046e01010eee1dc84d28d8d1b1823a06dc0fd00e0a3f2828c071e1f8039e0071838f02060e5026d838e016e0010589838d08f211cc23b847e1c5e21284238fc51f7e22c47348fbb1f703ec87dc8fbc1f840ee87110fa6⟩,
⟨257,0x6df358e0fe07e02000fe07d03881a00c20300148080032005,27,0x1e343fb07eb08ba0f781ef83e11dcc3bdc77d058c03863ac47570ead01c221287df88b11f9402dc1028394077a388811b8fa6⟩,
⟨257,0x1bd6ce884041820980388184032005,44,0x6163a4c3dc80cd02c60eb81ea03d20c5a13b8080851802060e5026d8c6d1b701c140ab80b7116239a47dc8fbc1f840ee807188e81f8023706c608e41b1a39e07e70fc51f7e3eec7dc0fb21f4c38881de8bb8⟩,
⟨2,0x3755b22ce881c40b003a0148080032004,21,0xeb01d2a00080e584ee0a300e5010288b11cd23eec7dc0fb21f723ef07e10fa911fe00107d30237⟩,
⟨2,0xdeb67442020c104c01c40c2019,48,0x1dca0e20763071107561c143388c9009b600081d707e70c68356c78d0f461e603ea447e08fd11fe001008088e411b836346c60e781f9c38bc42508471f8a3efc45886c11cd23eec7dc0fb21f723ef07e103ba01c623a07d30e22⟩,
⟨257,0x3755b22d63e5dc2900f006082a40c2019,13,0xdb818da0eac73c0fbf1f783f081d707e71c5e21287110fa6⟩,
⟨316,0xdd5ec8b4da16008083e41820a90388184040019,17,0x7110e0a0e206dc08e511ba31b46c68d8c10943eec7dc0fbc1f8423a07d30e22⟩,
⟨405,0x1b22ce885201f00c80388184032004,23,0x67438881950e0a22004588fbc1f8400001d707e71f5223fc0020e2f10943eec7dc0fb21f9439d811b8fa6⟩,
⟨405,0x1b22ce8858029010106082a41220710308080032004,26,0x3388c79032a04f00808fbb1f703ec845886c11f723ef07e10f301e8c23f478d08fc1ab63ea447f80041c5e21287110fa6⟩,
⟨405,0xce884041820980388184032004,28,0x3301e9826d8195075c1f9c7d488ff00000010717884a108e3eec7dc0fb21f723ef07e103ba01c63a607648ee800043e987110237⟩,
⟨408,0x37afb22ce882000e20610148080032005,19,0x868277045d07a80eb8066884a1f763ee07d90fb91f783f0874c0ee8046e0ef45dc0fa6⟩,
⟨791,0xce8840418209803881840b2019,38,0x3b488ea0eee1e481f40a8418f20de81e503fb0fac1f4c1d707d71c5e21287df8e691f763ee07d90ee809a4211c63504db0330065400108e801c63ee47de0fc207743e981de8bb8⟩,
⟨403,0x1ac8d4d88b41f40c9054825812208703881840a2006,7,0x28300c98d040ee41e243bb8fa6⟩,
⟨403,0xdebec8b3a210107c035c18209104381c40c205802a8080032005,57,0x28c08320fe422a8453032623946c708dd06401b5453c8c0217922dbc7a90a5514ea3cc07960a1f143c28e462a845c18f21c147e500ed1cec39e071783011f7e39a47dd8fb81f643b2400300b709a431a81e70ee81094256c26d819811d03ee47de0fc21f4c2ee071103bd⟩,
⟨217,0x6f5f6459d1080835c18209104381c40c205802a8080032005,17,0xe1f01b231b40c988b109b613480cc08e81f723ef07e103ce1dd021287d303bd⟩,
⟨2,0x67442020c104c01c40c2019,47,0x2a1053887000e0a3f280768e76027817e808080d21e603ea447f08fd11fe03640ba81630fb80f3818b84d209b606600ca8ee81d923a6000108e81c5e21284238fbf1f763ee07d908b11f723ef07e103ba01c63e9871103bd⟩,
⟨210,0x337410006082a4122086,8,0x15fa3ea447888ff18d42c207d30e22⟩,
⟨5,0xce883a41820a904c01c40c2019,21,0xd81f9c1bf46480c791f7e39a41dd0fbb1f703ec80718005161038bc4250c6a0004211c7d30e22⟩,
⟨5,0x67441820a904c01c40c2019,28,0x1e303cb457889ac0cc819e449c000512b603485840c6a1c5e212842386c11cd23eec7dc0fb21f723ef07e103ba000438885dc0fa6⟩,
⟨216,0xd9167442000f006082a013006102c0080032005,24,0x1fa01c1408f07cf0e3c3f0073c0eb01f9c3a5474c00cd1c5e21284238fbf1f763ee07d904db1f723ef07e10fa6⟩,
⟨217,0x6b1c2320f001800a4032005,7,0x3847e00eb01f9c3a5474c0fbf⟩,
⟨237,0x1b22ce884a02000c906082e812207101800a4032005,5,0xfcf01ca3ee47de0fc2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨216,0x67441820980388184032005,36,0xcd8372473c0fce1d6603b41f404ee07940f501fd87d3075c1f5c06c0e2f1094211c7df8fbb1f703ec845886c101c6000826d80051f723ef07e103ba177038887d303bd⟩,
⟨1,0x33a20c104c01c40c2019,36,0x2065c6a805fa0d02188858b0afd0c68356c7a30fa90b6e23ec47e88ff0000001006c0394040a136c00280021f723ef07e103ba0d8238bc42508471c442ee07d30237⟩,
⟨2,0x33a20c005402180e2019,9,0x3920b7613043498fa90d7623fc4588fa6⟩,
⟨5,0xd37e7441500980388184052019,62,0x4a28f51119a3e3c6f30d11134a07341a1047e10b4231c01b81b9005628e409983081d663a607088fce076e0ebc3ee8e791f8e18bc1ec03d407a418b44ae0dca0f9c3f0827784ed0b841c187de050f0724048845f8fb91c5e212842388b1073602dc1028103000800080008fa61c440ef45dc0237⟩,
⟨5,0x67441500980388184052019,37,0x42303023ae474603ca1d5e3ab41d700e1036e00ac0b50fc01f8e03647e706ab0b7821103498478000a08147df8fbb1f703ec8458839b000c02dc002000200022ee01de8237⟩,
⟨5,0x33a20a804c01c40c2019,46,0x69a094c1cfa2c8068388e5097217fc2ae8559095a150821a8426085a25706e5059e0e121c181e600ea1d7a3a607e70fc71f843ef0355838a0d863ee426084db000a0010001039b1c5e212842380011c443e981de8bb8⟩,
⟨216,0x69bc1fa0a904382000e206102d0120040019,21,0xde218d01bc43a807ba08981ea01d7884a191e39ac6358e720e0c1c2473c8fc21f783ee47110fa6⟩,
⟨217,0x1a6f06002a41220710308104060019,38,0x5860f5307d011101e503df0f640360384870601d410b4002037d0d560e281cc06bb1c5e21284588fcb1f74323c7358c6b1cf23a6075e8fce1f8e3f087de0fb91f4c2ee01de8e22⟩,
⟨227,0x69bc1920c0054824410e080030816c080019,22,0x5160b0c0f2419681bd07b210943f2c7dd07ce18d63ba07e70fc71b7239e47e10fbc1f7238881de8fa6⟩,
⟨216,0x34de0c906002a412208704001c40c204001c0080032005,16,0x640016046e802b01b01ea01d780e30e683a607e70fc71f843ef07dc80b7⟩,
⟨237,0xd37832013006101c0080032005,12,0x40c00ac38307d21d303f387e38fc21f783ee411b8fa6⟩,
⟨197,0x1a6f064830015209104001c40c204001c0080032005,30,0x19e03c008aa031419583af0f101f9c7a70fa911f223fc06c0e2f1094323c7358ee81f9c3f1c5420db91cf23f087de0fb9077a2ee07d30e22⟩,
⟨197,0x69bc1800a904c01c40c204001c0080032005,39,0x2eec3dd0bc8163619681f20e7212982c307cc8f6811ba23d469a0d301a5e210447400c51b722a10076884a108e3f2c7dd07ce1f8e323c7358c6b1cf23f087de0fb917700ef47110fa6⟩,
⟨216,0x69bc2000f406482e8152091,12,0x1a442c306dc8fcb1f7439ac6358e791f843ef07dc8e22⟩,
⟨71,0x1a6fce883001740a904882040e206102c0100032005,34,0x6298b0a10c0188c0a386d507a807dc023872e043c081838300d81ce42374420878711d03f2c7dd0c8f1cd631ac73c8ec91f9c3f1c7e10fbc1f720ef45dc0237⟩,
⟨216,0x34de0800388184092019,4,0x40008187d30237⟩,
⟨71,0x1a6fce882600e20610200084032005,46,0x47287791cfa1dfc18c875802901d403b98b1b13721e203d40d3014563d4c0718b0c0e121c1806c004712b60e3423984771c5e212842380011f963ee86478e6b18d639e40028ee81f9c3f1c7e10fbc1f7202dc7110fa6⟩,
⟨216,0x3c81ac0d403901680ac054,2,0x3ca8e22⟩,
⟨227,0x11403c81ac0d4,2,0x6ff8e22⟩,
⟨237,0x11803c81ac0d4,2,0x7008e22⟩,
⟨257,0x1fa07f03ec17407a,2,0x4660e22⟩,
⟨286,0x1fa07e03ec17407a,2,0x4658e22⟩,
⟨316,0x10600e805c02c,2,0x1178237⟩,
⟨403,0x10a00e805c02c,2,0x1188237⟩,
⟨405,0x1740ae05600e805c02c,2,0x1160237⟩,
⟨407,0x7601d,3,0xf101de8bb8⟩,
⟨408,0x7601f,3,0xf201de8bb8⟩,
⟨441,0xb603b,3,0xf505dc03bd⟩,
⟨461,0xf603b,2,0x1ec03bd⟩,
⟨556,0x7e03b,2,0x1e983bd⟩,
⟨559,0x76033,2,0x1e903bd⟩,
⟨561,0x11a02d00e803c01c,2,0x1df83bd⟩,
⟨791,0xbe05b,2,0x1ef83bd⟩,
⟨904,0xba05b,2,0x1ef03bd⟩,
⟨910,0xb601f,3,0xf281de8bb8⟩,
⟨911,0x17609f,3,0xf945dc03bd⟩,
⟨939,0xb601d,3,0xf145dc03bd⟩,
⟨954,0x17609d,3,0xf901de8bb8⟩,
⟨959,0x17a0bb,2,0x5e30bb8⟩,
⟨964,0x17e0bb,2,0x5e38bb8⟩,
⟨965,0xcd02e813c09c,3,0x2ee45dc0e22⟩,
⟨966,0xfc04201f,2,0x1e303bd⟩,
⟨962,0xf404201d,2,0x1e103bd⟩,
⟨967,0x17c04201f,2,0x1e383bd⟩,
⟨826,0x8403e017,2,0x19d03bd⟩,
⟨634,0x8403e00f,2,0x13d03bd⟩,
⟨963,0x17404201d,2,0x1e183bd⟩,
⟨602,0x8403a00d,2,0x12d03bd⟩,
⟨968,0x1c2061,2,0x4250fa6⟩,
⟨0,0xc004,2,0x237⟩,
⟨970,0x13f09980f404c,2,0x3a08fa6⟩,
⟨978,0x13f09981f404c,2,0x3a98fa6⟩,
⟨979,0xf004001c20de06c034013a060,2,0x40d8bb8⟩,
⟨980,0x3c019a08003841b00cf06682e8140060,2,0x40e0bb8⟩,
⟨982,0x3bc0fe070037c19c09e,2,0x5f60e22⟩,
⟨984,0x3bc0fe070037c1ac09e,2,0x5f68e22⟩,
⟨990,0x1fa07f03f01f60ba,2,0x6ac0e22⟩,
⟨986,0xb604b,2,0x1ed03bd⟩,
⟨991,0xf605b,2,0x1f083bd⟩,
⟨993,0x1760b3,2,0x5e28bb8⟩,
⟨996,0x1f60bb,2,0x5e48bb8⟩,
⟨961,0x3e01d,3,0xf045dc03bd⟩,
⟨969,0x17c07e01f,2,0x1e483bd⟩,
⟨827,0xfc03e017,2,0x19d83bd⟩,
⟨635,0xfc03e00f,2,0x13d83bd⟩,
⟨995,0x13e09d,3,0xf8c5dc03bd⟩,
⟨603,0xf403a00d,2,0x12d83bd⟩,
⟨997,0x2fc14209f,2,0x5e08bb8⟩,
⟨1019,0x2fc13e08f,2,0x5658bb8⟩,
⟨1092,0x37c17e09f,2,0x5e18bb8⟩,
⟨1117,0x2fc13e097,2,0x5b70bb8⟩,
⟨828,0x17c03e017,2,0x19e03bd⟩,
⟨636,0x17c03e00f,2,0x13e03bd⟩,
⟨1143,0x13f099819807a,2,0x4668fa6⟩,
⟨1234,0x13f09981f40cc,2,0x6e80fa6⟩,
⟨1649,0x3bc0fe070037c1ac0ce,2,0x6f20e22⟩,
⟨1792,0x72819c0cb,2,0x6e60e22⟩,
⟨1857,0x3bc0fe06f835819c09e,2,0x5f58e22⟩,
⟨1875,0x28413e08f,2,0x5650bb8⟩,
⟨1927,0x2f414209d,2,0x5de0bb8⟩,
⟨1931,0x28413a095,2,0x5a78bb8⟩,
⟨1933,0x28413a08d,2,0x5520bb8⟩,
⟨1941,0x37c14209f,2,0x5e10bb8⟩,
⟨2075,0x28413e097,2,0x5b68bb8⟩,
⟨2076,0x37414209d,2,0x5de8bb8⟩,
⟨633,0x7c02e00f,2,0x13c83bd⟩,
⟨604,0x17403a00d,2,0x12e03bd⟩,
⟨2116,0x3b80e006e835019809c,2,0x5ea0e22⟩,
⟨2122,0x3b80fc070037419809c,2,0x5eb0e22⟩,
⟨2251,0x3b80fc07003741a80cc,2,0x6e70e22⟩,
⟨2252,0x7281980cb,2,0x6e58e22⟩,
⟨2253,0x3b80fc06e835019809c,2,0x5ea8e22⟩,
⟨2325,0x37413a095,2,0x5a80bb8⟩,
⟨2469,0x37413a08d,2,0x5538bb8⟩,
⟨2603,0x37417a09d,2,0x5e00bb8⟩,
⟨2673,0x2f413a08d,2,0x5530bb8⟩,
⟨2723,0x27412a08d,2,0x5518bb8⟩,
⟨1729,0x182041,2,0x3608fa6⟩,
⟨880,0xcd1035c12e018,2,0x1b80fa6⟩,
⟨992,0x2fc08003f81d80dc05b,2,0x1f003bd⟩,
⟨1665,0x11204001820ba05c02c0140040,2,0x3408e22⟩,
⟨2724,0x33a00bb,2,0x6ae8fa6⟩,
⟨843,0x19ba04c0078038018,3,0xd2c5dc03bd⟩,
⟨2329,0x19d00c8034019a0b00500244110087,2,0x48c8fa6⟩,
⟨2726,0xce80304142091,2,0x57f0fa6⟩,
⟨675,0x67403200e106682c0110010,2,0x1518fa6⟩,
⟨659,0x34dd9d006082c4050010,2,0x1498fa6⟩,
⟨2727,0x10e83c81ac0d4,2,0x6fe0e22⟩,
⟨2762,0x11083c81ac0d4,2,0x6fe8e22⟩,
⟨2763,0x11283c81ac0d4,2,0x6ff0e22⟩,
⟨2814,0x11683c81ac0d4,2,0x7000e22⟩,
⟨2895,0x4001b00c105f0274132096,2,0x5ac8fa6⟩,
⟨2010,0xd7a83800c005a,2,0x3ed0e22⟩,
⟨378,0x19807403601700b004e006,2,0xbd0237⟩,
⟨28,0x4cc12902800c005e02000e0044010005,2,0xe0fa6⟩,
⟨2009,0x1b22d7983800c005a,2,0x3ec8e22⟩,
⟨2013,0x35ee05a,2,0x3ee8e22⟩,
⟨2012,0x6c8b5ea05a,2,0x3ee0e22⟩,
⟨558,0x10480e805c02c,2,0x1170237⟩,
⟨557,0x10280e805c02c,2,0x1168237⟩,
⟨2011,0x6c835e605a,2,0x3ed8e22⟩,
⟨960,0xcdd65dc03c01c,3,0xf005dc03bd⟩,
⟨560,0x10880e805c02c,2,0x1180237⟩,
⟨2107,0xd6383e01c0060,2,0x41d8fa6⟩,
⟨907,0x19ba0480104042019,2,0x1c58fa6⟩,
⟨2896,0x8843fc1de08003fc1f40e006b035017c09e,2,0x5f50e22⟩,
⟨2045,0xda803800e6060,2,0x3fe8e22⟩,
⟨842,0x197704c0078038018,3,0xd285dc03bd⟩,
⟨1584,0x1af5cdd03800c003b,2,0x3180fa6⟩,
⟨1585,0x19ba070828412203b,2,0x3188fa6⟩,
⟨1328,0x1a6ecd1827805c02c,2,0x2980fa6⟩,
⟨2905,0xd916b1c1ac0d4,2,0x7010e22⟩,
⟨687,0x19d011882c4152010,2,0x1578fa6⟩,
⟨2316,0x19a0c803401600ad0500244110087,3,0x24307110bb8⟩,
⟨2567,0xf207403601a00c905802a414c087,2,0x5038e22⟩,
⟨748,0xdd589981fa0810388144082011,2,0x1760fa6⟩,
⟨1486,0x8003fc1e40d406082f016e0b00530258080036,2,0x2e70e22⟩,
⟨1653,0x8902000c105d02c0132040,3,0x19d45dc0e22⟩,
⟨101,0xdebe7f01500980220090018005,2,0x328fa6⟩,
⟨442,0x23006602b00fc07002700c805c028008,2,0xdd03bd⟩,
⟨981,0x2f808003e81d00b803b,2,0x1ea83bd⟩,
⟨2925,0x7001fa0e106082f81700a0,2,0x6040fa6⟩,
⟨2857,0x4cc0ff07e83c41a2091,2,0x5948fa6⟩,
⟨776,0x37ae07401d80e0048014,2,0x18403bd⟩,
⟨199,0x6f5f3a006102a8074032005,2,0x638fa6⟩,
⟨2644,0x68f84620d00580280122088,3,0x29507110bb8⟩,
⟨1767,0x6b2347c23107082c01400910470220098048,3,0x1b9c7110bb8⟩,
⟨2725,0x8941e80b805902b413a08d,2,0x5528bb8⟩,
⟨2926,0x6b241ac0d4,2,0x7018e22⟩,
⟨765,0x26607d01c40a2011,2,0x17e8fa6⟩,
⟨987,0x5801c0080030816c0b0050,2,0x1ed83bd⟩,
⟨2344,0x1b22d6386601c20b70500264110087,2,0x4940e22⟩,
⟨650,0x19ba0708284030010,2,0x1450fa6⟩,
⟨985,0x2f808003e81d00b603c,2,0x1ec83bd⟩,
⟨2718,0x10e83781a20be056825812208d,3,0x2a787110bb8⟩,
⟨3001,0x27e13303e81a20c5,2,0x6cd0fa6⟩,
⟨2342,0x2000f907b03d01b00ba0500264110087,3,0x24987110bb8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3004,0x23007c83c81b20c9,2,0x6db8e22⟩,
⟨1080,0x69b02200900308124060020,2,0x21c0fa6⟩,
⟨672,0x19d013306401f40e1058022010e010,2,0x1500fa6⟩,
⟨306,0x67404180900308124060005,2,0x990fa6⟩,
⟨2341,0x1f20f607a03a01b00ba0500264110087,3,0x24947110bb8⟩,
⟨3005,0xce803841820a1,2,0x6068fa6⟩,
⟨1645,0xd3607e42000ba05c0280122040,2,0x3368e22⟩,
⟨3007,0x3f810007e83cc14209d,2,0x5df8bb8⟩,
⟨2339,0x11883601740b80500264110087,3,0x248c7110bb8⟩,
⟨232,0x6b273a006102c00dc032005,2,0x740fa6⟩,
⟨445,0x4600b003800f8064028008,2,0xde8fa6⟩,
⟨535,0x6eac1f806102c010403a019,2,0x10b8237⟩,
⟨2495,0x10e86601f20f20500264128087,2,0x4df8e22⟩,
⟨2800,0x7041c20c905d02c0140091,3,0x2bc07110bb8⟩,
⟨2540,0x10e86601f20f206b0280132087,2,0x4f60e22⟩,
⟨3008,0x8743f010007c83d81c20b3,2,0x67e8e22⟩,
⟨3009,0x8c01f20f607a03c81920b8,2,0x6918e22⟩,
⟨167,0x674023009802c00e0022005,2,0x538fa6⟩,
⟨3010,0x21d07c83c81c20d9,2,0x70e0e22⟩,
⟨847,0x34dc0a80488224050018,2,0x1a78fa6⟩,
⟨1437,0x6ea81f00f00540168074031,2,0x2ce8e22⟩,
⟨845,0xcdd0260076018,3,0xd345dc03bd⟩,
⟨3011,0x13387e81f80fb,2,0x5e80bb8⟩,
⟨1504,0x6d81ec0bb05c02dc10e036,2,0x2f00bb8⟩,
⟨2943,0x19a07082e8142099,3,0x2dfc7110bb8⟩,
⟨2335,0x33a02660fd06402020f10608244110087,2,0x48f8fa6⟩,
⟨3013,0xce808c415c0ac,2,0x64e0fa6⟩,
⟨3014,0x69bc3fa10007c83d81d00e1,2,0x7108e22⟩,
⟨3015,0xd6483e41c20d9,2,0x70f0e22⟩,
⟨2986,0x23007c83c81b2099,2,0x5d50e22⟩,
⟨1816,0x26607d01c40a2049,2,0x38c0fa6⟩,
⟨99,0x69bc0920370148050018005,2,0x318fa6⟩,
⟨610,0x33a011804c016007000d,2,0x1310fa6⟩,
⟨41,0x4600b003800f8064010005,2,0x148fa6⟩,
⟨550,0xdeb81a00b005002480e0060029,2,0x1130237⟩,
⟨536,0x11802c0094040019,2,0x10c0237⟩,
⟨829,0xce8050010004101c00c0040017,2,0x19e8fa6⟩,
⟨3017,0x7002000c105e02e01600a0,2,0x6018fa6⟩,
⟨519,0x124052009,2,0x1038237⟩,
⟨2630,0xd005b82c014009904a0244118088,2,0x5230bb8⟩,
⟨870,0xcdd02600b6018,2,0x1b30fa6⟩,
⟨3024,0xd6483e41b20c9,2,0x6dc8e22⟩,
⟨2024,0x33a005b,2,0x3f40fa6⟩,
⟨2665,0x6441700b005782a4148088,2,0x5348bb8⟩,
⟨517,0xa4032009,2,0x1028237⟩,
⟨518,0x124032009,2,0x1030237⟩,
⟨530,0x4a00700300148098048011,2,0x1090237⟩,
⟨1622,0x1a6c054829c08203f,2,0x32b0fa6⟩,
⟨2993,0x6b243f010007c83d01d0099,2,0x5d88e22⟩,
⟨762,0x26607d01840a2011,2,0x17d0fa6⟩,
⟨2856,0x26607d03c41a2091,2,0x5940fa6⟩,
⟨1813,0x26607d01840a2049,2,0x38a8fa6⟩,
⟨3028,0x6b243f010007c83a01b00b7,2,0x68b0e22⟩,
⟨2956,0xce80304142099,2,0x5c60fa6⟩,
⟨317,0x6b273a011804c0124082005,2,0x9e8fa6⟩,
⟨97,0x26608803e80920300100044018005,2,0x308fa6⟩,
⟨309,0x35939d004c018406e005,2,0x9a8fa6⟩,
⟨213,0x37afb22d63e7401c005801b8080032005,2,0x6a8fa6⟩,
⟨1240,0x1a6e05702b0150028,2,0x26c0fa6⟩,
⟨485,0x69bc25006801c00c0052008,2,0xf28fa6⟩,
⟨1000,0xcdd02ec03c01c,2,0x1f40fa6⟩,
⟨1001,0x674003c01c,2,0x1f48fa6⟩,
⟨999,0x34dc0ac048823c03c01c,2,0x1f38fa6⟩,
⟨2468,0xce8064019a0c90580280122087,2,0x4d20fa6⟩,
⟨214,0x3645a6dcd1046019005a0208080032005,2,0x6b0e22⟩,
⟨2529,0x11806601e40d80548280132087,2,0x4f08e22⟩,
⟨2516,0x8c41f20c906082e8132087,3,0x27507110bb8⟩,
⟨2942,0x19a06082e8142099,3,0x2df87110bb8⟩,
⟨50,0x33a026608803e81200500180080010005,2,0x190fa6⟩,
⟨2023,0x66eb2ee05b,2,0x3f38fa6⟩,
⟨1662,0x1c00cd04001820ba05b82c0140040,2,0x33f0e22⟩,
⟨1589,0x33a003b,2,0x31a8fa6⟩,
⟨2059,0x3645ac707e83581880b8050026410e060,2,0x4058e22⟩,
⟨420,0x4400a003000f8044018008,2,0xd203bd⟩,
⟨3025,0xcdd65dc13c09c,2,0x5e88fa6⟩,
⟨3029,0x11403dc1be0d4,2,0x7038e22⟩,
⟨1130,0x19bacbb8184082021,2,0x2350fa6⟩,
⟨1145,0x19bacbb82600c2021,2,0x23c8fa6⟩,
⟨764,0x26603d01c40a2011,2,0x17e0fa6⟩,
⟨1638,0x7002000c105d02dc1600a90530280110040,2,0x3330e22⟩,
⟨680,0x19ba0608284132010,2,0x1540fa6⟩,
⟨881,0x19ba04f0270130018,2,0x1b88fa6⟩,
⟨2531,0x6a41f20f20548280132087,2,0x4f18e22⟩,
⟨2661,0x1ac9cdd65dc3300d805c0280132088,2,0x5328fa6⟩,
⟨2988,0xd6483e41b2099,2,0x5d60e22⟩,
⟨1929,0x26607d01c40c2051,2,0x3c48fa6⟩,
⟨3030,0x1b22d6387e02000ff07c83a01b00b8,2,0x6988e22⟩,
⟨451,0x1ac709483800b40380100064028008,2,0xe18e22⟩,
⟨712,0xce80184042011,2,0x1640fa6⟩,
⟨2987,0x1b22d6383e41b2099,2,0x5d58e22⟩,
⟨3050,0x7001fe0fd06082e01600a0,2,0x6030fa6⟩,
⟨1785,0xd368364132048,2,0x37c8e22⟩,
⟨1131,0xce80184082021,2,0x2358fa6⟩,
⟨3051,0x7001fa0c105f02e01600a0,2,0x6020fa6⟩,
⟨2913,0x10e83581a80be05c02dc14c096,2,0x5b08e22⟩,
⟨3052,0x3800c105d82e01600a0,2,0x6010fa6⟩,
⟨1689,0x33a011804c0160092041,2,0x34c8fa6⟩,
⟨1057,0x674028008002080dc060020,2,0x2108fa6⟩,
⟨1784,0x1a6d07c8364132048,2,0x37c0e22⟩,
⟨144,0x81425011002800e80700300148080022005,2,0x480fa6⟩,
⟨972,0xcdd05001800980400104076020,3,0xf305dc03bd⟩,
⟨2352,0x67403300d80608264110087,2,0x4980fa6⟩,
⟨3053,0x6b243f010007c83a01b00a9,2,0x63e8e22⟩,
⟨3018,0x3bc0fe070037c19c0bf,2,0x5e50bb8⟩,
⟨662,0x19ba0508264076010,2,0x14b0fa6⟩,
⟨651,0x33740a104c8078038010,2,0x1458fa6⟩,
⟨192,0x19ba08c02ec13004902080e002c005,2,0x600fa6⟩,
⟨516,0x124022009,2,0x1020237⟩,
⟨1859,0xe606681d80e106683281740b1048823c10e04c,3,0x1d0c7110bb8⟩,
⟨2077,0x8c033410007903841b00d006682e8140060,3,0x20747110bb8⟩,
⟨703,0xd1f67402200a802800c0040011,2,0x15f8fa6⟩,
⟨465,0x69b022009002800c0040008,2,0xe88fa6⟩,
⟨2917,0x2000f907b03c81d00de06c035018c096,2,0x5b28e22⟩,
⟨2521,0xcc03c81b00b00548280132087,2,0x4ec8e22⟩,
⟨1652,0x22407f83041780ba0580280132040,3,0x19d05dc0e22⟩,
⟨2660,0x19bacbb88a01e40d805c0280132088,2,0x5320fa6⟩,
⟨3074,0x27e13303fc1fa0cc,2,0x6e88fa6⟩,
⟨3075,0x26607d03841a20c9,2,0x6d90fa6⟩,
⟨2662,0x67403300d805c0280132088,2,0x5330fa6⟩,
⟨1039,0x9982fc07f039813005e01f,2,0x2078fa6⟩,
⟨3076,0xcc84001f20f207403841b00b8,2,0x6960e22⟩,
⟨3078,0x7c42000f907a03a01c20b8,2,0x6a48e22⟩,
⟨958,0xb403a01700b003c01c,2,0x1df03bd⟩,
⟨2132,0x358e0f906c82640cc064,2,0x42a0e22⟩,
⟨1633,0xd3767443f81fa0fc07002000fd07c83601740b805882800f4040,2,0x3308e22⟩,
⟨1446,0x34dd9d104801c4082031,2,0x2d30fa6⟩,
⟨2448,0x11203401740b00548280122087,3,0x26407110bb8⟩,
⟨3077,0x7001fa0e106082e01600a0,2,0x6028fa6⟩,
⟨671,0x19ba050826410c010,2,0x14f8fa6⟩,
⟨2078,0x8c033410007903841ba0d806682e8140060,2,0x40f0bb8⟩,
⟨2346,0xe083c81b00b80500264110087,2,0x4950e22⟩,
⟨1876,0x27e13303fc1fa04c,2,0x3aa0fa6⟩,
⟨3080,0xd916b1c3f00ff07c83a01b00c1,2,0x6c00e22⟩,
⟨1899,0x8901fc0ee070035819e0ca063027811c04e,2,0x3b58e22⟩,
⟨2345,0xc883c81b00b80500264110087,2,0x4948e22⟩,
⟨2350,0xd916b1c3300f90500264110087,2,0x4970e22⟩,
⟨2263,0x3645ac70fc04001f20e806c02e00fc07c,2,0x46b8e22⟩,
⟨2838,0x1a6ecbb8304162091,2,0x58b0fa6⟩,
⟨1586,0xd37027813803b,2,0x3190fa6⟩,
⟨1457,0x1a6e04801c40b6031,2,0x2d88fa6⟩,
⟨3085,0xf907b83901a80b7,2,0x6880e22⟩,
⟨431,0x34dd9d1cbb84400a003a0180080022008,3,0x6bc5dc03bd⟩,
⟨2034,0x27e13303e80da05d,2,0x3f90fa6⟩,
⟨540,0x1a6f03400c0052019,3,0x87011b8fa6⟩,
⟨382,0x37ae04101f80c00520240100064028006,2,0xbf0fa6⟩,
⟨92,0xd9184a00e407101800a4032005,2,0x2e0237⟩,
⟨437,0x69b02200500208080022008,2,0xda8fa6⟩,
⟨2021,0xcdd027813805b,2,0x3f28fa6⟩,
⟨988,0x1b22d6381740b2056,2,0x1ee03bd⟩,
⟨1657,0x7002000c105d82e0160040,2,0x33c8bb8⟩,
⟨553,0x250067024811c070029,2,0x1148237⟩,
⟨555,0x3a01b00cc05c02c,2,0x1158237⟩,
⟨2349,0x11283e41e40d80500264110087,2,0x4968e22⟩,
⟨3197,0x11088743f010007c83a01b00b8,2,0x69b0e22⟩,
⟨3069,0x7001fa0e106082c01520a0,2,0x5fe8fa6⟩,
⟨3095,0x46021d07c83dc1e80ec074032416e0a4,2,0x60b8e22⟩,
⟨200,0x1bd7d7a6b1f3a00370128080032005,2,0x640fa6⟩,
⟨917,0x1babd3768ff3a010107c8384060019,2,0x1ca8fa6⟩,
⟨2855,0x26607d03841a2091,2,0x5938fa6⟩,
⟨2074,0x7f83e41ec0f207403841b00d406802e013a060,3,0x20685dc0e22⟩,
⟨3228,0x26607d03c41c20d1,2,0x6fa8fa6⟩,
⟨1646,0x22410e84001f20c105d0280122040,2,0x3370e22⟩,
⟨2379,0x11803c81d00d80680324110087,2,0x4a58e22⟩,
⟨2950,0x194807903a01b00ba05802a4140099,2,0x5c30e22⟩,
⟨1133,0x19ba04c0240082021,2,0x2368fa6⟩,
⟨3084,0x19bacbb83841820a1,2,0x6060fa6⟩,
⟨686,0x1a6e07882c4152010,2,0x1570fa6⟩,
⟨2273,0x27e13303300fe07d,2,0x4708fa6⟩,
⟨3012,0x10e82fc1620ac,2,0x5e20bb8⟩,
⟨2764,0x1be06002fc16c08f,2,0x5660bb8⟩,
⟨2384,0xd3786441f20e80680324110087,2,0x4a80e22⟩,
⟨888,0xce80304142018,2,0x1bc0fa6⟩,
⟨1830,0x358e0f307002600b2049,2,0x3930fa6⟩,
⟨2058,0xd916b1c4600e8064824410e060,2,0x4050e22⟩,
⟨3325,0x6c801ac0d4,2,0x7020e22⟩,
⟨2560,0xd3787201d00d80680324132087,2,0x5000e22⟩,
⟨2380,0xd3787201d00d80680324110087,2,0x4a60e22⟩,
⟨897,0x50008203c01800bc03e019,2,0x1c08fa6⟩,
⟨975,0x5801c0080030816c0b0020,2,0x1e783bd⟩,
⟨2534,0xf207403601a00c905c0280132087,2,0x4f30e22⟩,
⟨1482,0x34dd9fd0db030417c0b20530258074036,2,0x2e50fa6⟩,
⟨2865,0x6741e40e105c0280132094,2,0x5988e22⟩,
⟨2847,0x26607d0344192091,2,0x58f8fa6⟩,
⟨868,0x9e04e02600b6018,2,0x1b20fa6⟩,
⟨546,0x6b1c2500f002480dc060029,2,0x1110237⟩,
⟨285,0x3e41b20990388104052005,2,0x8e8e22⟩,
⟨649,0x19ba0608284030010,2,0x1448fa6⟩,
⟨887,0x19bacbb8304142018,2,0x1bb8fa6⟩,
⟨551,0xda76b1c2500f00248104060029,2,0x1138237⟩,
⟨543,0x25006802480dc060029,2,0x10f8237⟩,
⟨2984,0x1ac707c83c01b2099,2,0x5d40e22⟩,
⟨1453,0x2ec090031,2,0x2d68fa6⟩,
⟨1452,0x2ec082031,2,0x2d60fa6⟩,
⟨3079,0x38010006082ec1700a0,2,0x6038fa6⟩,
⟨2596,0x3e41b00d006482c0152087,2,0x5120e22⟩,
⟨3344,0x6a42000f907903a01c20b8,2,0x6a40e22⟩,
⟨563,0x19bb06402d8150030,2,0x1198237⟩,
⟨3186,0x6b274de10007c83c41920a9,3,0x31c87110fa6⟩,
⟨549,0x1a6f06400dc060029,2,0x1128237⟩,
⟨1591,0x66e82800bb04c020008203c,2,0x31b8fa6⟩,
⟨412,0xd9183c00e403801b80c0052008,2,0xce0237⟩,
⟨1537,0x34dc0a80488224072037,2,0x3008fa6⟩,
⟨879,0x19ba0608284122018,2,0x1b78fa6⟩,
⟨856,0x34dd9d10540284062018,2,0x1ac0fa6⟩,
⟨1644,0x8003e41d00d806082e8122040,3,0x19b07110bb8⟩,
⟨632,0xce803fc1fa0cc04c825c02200f,2,0x13c0fa6⟩,
⟨876,0x33a019806c0304110018,2,0x1b60fa6⟩,
⟨851,0x19d00a003f41b00cd04b022010004101f00e0060018,2,0x1a98fa6⟩,
⟨711,0xce80104042011,2,0x1638fa6⟩,
⟨760,0x4cc07f03e81840a2011,2,0x17c0fa6⟩,
⟨1448,0x69bb3a209e04e01c4082031,2,0x2d40fa6⟩,
⟨2294,0xcdd02b8158086,2,0x47b0fa6⟩,
⟨1865,0x221076037019a0c4056027012004c,2,0x3a48e22⟩,
⟨976,0x6eaf3760fc06002a0100020,2,0x1e803bd⟩,
⟨3006,0x7f02000fd07a03b014209d,2,0x5df0bb8⟩,
⟨1669,0x8902000c105c02c0140040,2,0x3428e22⟩,
⟨1137,0xce80260082021,2,0x2388fa6⟩,
⟨1142,0xce802400c2021,2,0x23b0fa6⟩,
⟨1466,0x32920e106082840e2031,2,0x2dd0fa6⟩,
⟨854,0x32ee0a804c01c4062018,2,0x1ab0fa6⟩,
⟨971,0x50018008002080ec070020,2,0x1e583bd⟩,
⟨983,0x2fc08003f81d80dc03b,2,0x1eb83bd⟩,
⟨1321,0x69bb4800b601d00d805c02c,2,0x2948fa6⟩,
⟨1811,0x4cc07f03e81840a2049,2,0x3898fa6⟩,
⟨3070,0x3fa10006082f01520a0,2,0x5ff0fa6⟩,
⟨3016,0x3f810007e83d01b80bb,2,0x5e40bb8⟩,
⟨2802,0x19a07082e8142091,3,0x2bc87110bb8⟩,
⟨2801,0x19a06082e8142091,3,0x2bc45dc0e22⟩,
⟨2643,0x10e86401a00ba0580280122088,3,0x294c5dc0e22⟩,
⟨1775,0x69bc3900e8068026410e048,2,0x3778e22⟩,
⟨2490,0x8c01e40f106c0324122087,2,0x4dd0e22⟩,
⟨534,0x2300570148080032014,2,0x10b0237⟩,
⟨710,0x19bacbb8104042011,2,0x1630fa6⟩,
⟨1135,0x19baca48240082021,2,0x2378fa6⟩,
⟨2944,0x67401f20f10708354174099,2,0x5c00bb8⟩,
⟨2848,0x4cc0ff07e8344192091,2,0x5900fa6⟩,
⟨466,0x19d013304401f409003880c0040008,2,0xe90fa6⟩,
⟨1636,0x69bb3a210007402e81600a9050022010e040,2,0x3320e22⟩,
⟨2941,0x4620d805d02a4140099,3,0x2df47110bb8⟩,
⟨2679,0x34d81a807883a0152088,2,0x53b8fa6⟩,
⟨2859,0x8c41c20d805d02e0132094,3,0x2cac7110bb8⟩,
⟨2492,0xd883841b00ba05c0264128087,3,0x26f07110bb8⟩,
⟨1570,0x1a6ece887002000b7058028008003a,2,0x3110bb8⟩,
⟨1663,0x8c42000c105b82c0140040,2,0x33f8e22⟩,
⟨1488,0x43a1a807c83a016e0b1054822010e036,2,0x2e80bb8⟩,
⟨1817,0x4cc0ff07e81c40a2049,2,0x38c8fa6⟩,
⟨1717,0x6eac1f20f407403601760b804a02040e2041,2,0x35a8bb8⟩,
⟨1815,0x4cc07f03e81c40a2049,2,0x38b8fa6⟩,
⟨753,0x26603d0144092011,2,0x1788fa6⟩,
⟨3350,0x6b1c46010006c03581a80b8,2,0x6940e22⟩,
⟨696,0x674022007102680c0032011,2,0x15c0fa6⟩,
⟨1783,0xf90780364132048,2,0x37b8e22⟩,
⟨2318,0xe083401740b00500244110087,3,0x24387110bb8⟩,
⟨2332,0xce808c41a00b00500244110087,2,0x48e0fa6⟩,
⟨2319,0xec83401740b00500244110087,3,0x243c5dc0e22⟩,
⟨3021,0x1b22d6383741b20d6,2,0x5e68bb8⟩,
⟨2860,0x4620d806082e8132094,3,0x2cb05dc0e22⟩,
⟨2320,0xf083401740b00500244110087,3,0x24405dc0e22⟩,
⟨538,0x37ae26701800a4040019,2,0x10d0237⟩,
⟨1692,0xdeb6ea44fc1f807c83d01c20d804081c4098041,2,0x34e0fa6⟩,
⟨1858,0x375627e13301f80f804c,2,0x3a10fa6⟩,
⟨1523,0x8741ec0b7058829814a036,2,0x2f98bb8⟩,
⟨902,0x6f5c0b005702080dc040019,2,0x1c30fa6⟩,
⟨146,0x88018409a0300148080022005,2,0x490fa6⟩,
⟨486,0xda76c8425006801c00c0052008,2,0xf30fa6⟩,
⟨1994,0x358e0f00700350132057,3,0x1f287110fa6⟩,
⟨3362,0x3f410107d83c41820ba,2,0x6aa8e22⟩,
⟨1993,0x3645ac706c8324130057,3,0x1f247d30e22⟩,
⟨1503,0xdb03d816e0a6050827c10e036,2,0x2ef8bb8⟩,
⟨3360,0x8942000f906b03501920b8,2,0x6900e22⟩,
⟨1996,0x162057,2,0x3e60fa6⟩,
⟨2795,0x33a00d805882a4132091,2,0x5758fa6⟩,
⟨353,0xd916bd358e09803001680a8005,2,0xb08fa6⟩,
⟨284,0x674023009802c0104052005,2,0x8e0fa6⟩,
⟨1126,0x8c42000c105c02c0080021,2,0x2330e22⟩,
⟨1995,0x6eab643af30780380132057,2,0x3e58e22⟩,
⟨1110,0x37539d008c83f81f808003081600a0020,2,0x22b0fa6⟩,
⟨2270,0x4cc19006482e81600a0048821c0fe07d,3,0x23787d30e22⟩,
⟨541,0x5200d00550280124088019,2,0x10e8237⟩,
⟨102,0x674023003700c804401a005,2,0x330fa6⟩,
⟨537,0x37ae06801800a4040019,2,0x10c8237⟩,
⟨974,0x5801c0071030816c0b0020,2,0x1e703bd⟩,
⟨361,0xf006a82600ae005,2,0xb48fa6⟩,
⟨359,0xd504c01800ae005,2,0xb38fa6⟩,
⟨1990,0x6a82a0130057,2,0x3e30fa6⟩,
⟨1265,0x1a6e0480104062029,2,0x2788fa6⟩,
⟨3363,0x3c210007c83a01b00b8,2,0x69a8e22⟩,
⟨2289,0x2000c105c02c0140086,3,0x23c47110fa6⟩,
⟨60,0xdebe74013007502c0110010005,2,0x1e0fa6⟩,
⟨884,0xcdd02ec130018,2,0x1ba0fa6⟩,
⟨40,0x1bd703a01600aa04400e8064010005,2,0x1403bd⟩,
⟨900,0x1a6ece8e5dc28008002080c0040019,2,0x1c20fa6⟩,
⟨3367,0x8c02000f906c03581a80b8,2,0x6938e22⟩,
⟨3198,0x8c044221d08003e41b00a9,2,0x63f0e22⟩,
⟨2793,0x19a05d0284132091,2,0x5748e22⟩,
⟨2663,0x67403520f90790280132088,2,0x5338fa6⟩,
⟨289,0x674025209802a8124052005,2,0x908fa6⟩,
⟨989,0x6b240ba059,2,0x1ee83bd⟩,
⟨2478,0xce803c81c20c905802a4122087,2,0x4d70fa6⟩,
⟨2585,0xf207403601a00c905b82c0152087,2,0x50c8e22⟩,
⟨1898,0x10e83b81bc0cf063024411c04e,2,0x3b50e22⟩,
⟨3351,0x46010007c83a01b00b7,2,0x68b8e22⟩,
⟨3368,0x38210007c83a01b00b8,2,0x6998e22⟩,
⟨2451,0xc803341920ba0580280122087,3,0x264c7110bb8⟩,
⟨2340,0x6b1c1fa0f907083581a80ba0500264110087,3,0x24905dc0e22⟩,
⟨2940,0x194807903c41b00ba05802a4140099,3,0x2df07110bb8⟩,
⟨196,0x37ae0550248074032005,2,0x6203bd⟩,
⟨1588,0x66eb2ee03b,2,0x31a0fa6⟩,
⟨384,0x11602f80d802e006,2,0xc003bd⟩,
⟨443,0x4600be05800f8064028008,2,0xdd83bd⟩,
⟨2321,0x11203401740b00500244110087,3,0x24445dc0e22⟩,
⟨150,0xce8044009e0490180080022005,2,0x4b0fa6⟩,
⟨532,0x4a00e206801c00dc052011,2,0x10a0237⟩,
⟨545,0x364607202480dc060029,2,0x1108237⟩,
⟨547,0x6d3b64212802480dc060029,2,0x1118237⟩,
⟨977,0x50018008002080ec070030,2,0x1e883bd⟩,
⟨462,0x6f5f3a008002080c0032008,2,0xe70fa6⟩,
⟨410,0x23005801b8080032008,2,0xcd0237⟩,
⟨2983,0xd6383841b2099,2,0x5d38e22⟩,
⟨3177,0x23008003e41e40e807083601700a9,2,0x6348e22⟩,
⟨2048,0x35922660f004001fa0d806802800f4060,2,0x4000fa6⟩,
⟨2364,0x2000f907a03a01b00ba05802a4110087,2,0x49e0e22⟩,
⟨2043,0xd6488c01e40c9048821c0e0060,2,0x3fd8e22⟩,
⟨2604,0x6b244600d80680324152087,2,0x5160e22⟩,
⟨2446,0x11803e41e40e10648264122087,2,0x4c70e22⟩,
⟨1855,0xd646a6c4cc10007083601820b704f821c0f404c,2,0x39f8fa6⟩,
⟨890,0x5801c0080030816c0a0019,2,0x1bd03bd⟩,
⟨973,0x35920e004001780a0020,2,0x1e683bd⟩,
⟨658,0x6eab4d80f90708264050010,2,0x1490e22⟩,
⟨665,0x19ba07082840b6010,2,0x14c8fa6⟩,
⟨2020,0x19ba070828413205b,2,0x3f20fa6⟩,
⟨2385,0x8c01f20f20680324110087,2,0x4a88e22⟩,
⟨2515,0x7c83c81a00c905d0280132087,3,0x274c7110bb8⟩,
⟨2788,0x4620f906c02e8132091,3,0x2b907110bb8⟩,
⟨3372,0x6a41fa0f907903a01c20b8,2,0x6a38e22⟩,
⟨3377,0x35210007c83a01b00b8,2,0x6990e22⟩,
⟨2017,0x19ba11883401600a0048822010e05b,2,0x3f08fa6⟩,
⟨2372,0x23007903a01b00cd0648318110087,2,0x4a20e22⟩,
⟨1705,0xd9169b01e00d806482640c0041,2,0x3548fa6⟩,
⟨867,0xd916b1f4dc11806b02600b4018,2,0x1b18fa6⟩,
⟨2022,0x19ba070830414205b,2,0x3f30fa6⟩,
⟨2799,0xd3603c41c00c905d02a4140091,3,0x2bbc7110bb8⟩,
⟨3185,0x69bc3c20e806c03401920a9,2,0x6388e22⟩,
⟨185,0xce80500082037018008002a005,2,0x5c8fa6⟩,
⟨2796,0x1a6c07903a01c00d806482a4132091,2,0x5760e22⟩,
⟨373,0x35e9ac708c0358130005,2,0xba8fa6⟩,
⟨566,0x34d811006002400e2049,2,0x11b0237⟩,
⟨1237,0x69b04620f906c0280132028,2,0x26a8e22⟩,
⟨1097,0xce8058010006102c013c09a020,2,0x2248fa6⟩,
⟨1228,0xd3603a01a00ba0500244110028,3,0x13307110bb8⟩,
⟨2249,0x266078834412207a,2,0x4648fa6⟩,
⟨3378,0x1fa08083e41ee0e106b83441920ba,2,0x6ab0fa6⟩,
⟨554,0x34de0c803081680a0029,2,0x1150237⟩,
⟨1076,0xd3765dc2800c004000e0060020,2,0x21a0fa6⟩,
⟨1128,0x19ba0480184082021,2,0x2340fa6⟩,
⟨95,0xd6483c00fa03801b80c0052005,2,0x2f8237⟩,
⟨2659,0x6b243300d805b8280132088,2,0x5318e22⟩,
⟨411,0xd64e6e813005802a00dc040008,3,0x66c11b8fa6⟩,
⟨3019,0xd6487f03f00fd07c83a01920c1,2,0x5e58bb8⟩,
⟨2975,0x6c8c46010007c83c8192099,2,0x5cf8e22⟩,
⟨2873,0x11283581a80bc05c02b0150094,2,0x59c8e22⟩,
⟨914,0x1a6f07800c0052019,2,0x1c90fa6⟩,
⟨924,0x19bb05401c4074019,2,0x1ce0fa6⟩,
⟨3373,0x8c02000f907403841b00b8,2,0x6968e22⟩,
⟨3376,0x8c02000f907903a01b00b8,2,0x6980e22⟩,
⟨2813,0x19bacbb8304142091,2,0x57e8fa6⟩,
⟨667,0x9e04e02400e2010,2,0x14d8fa6⟩,
⟨2885,0x44221d07a03c81da0e606e03601ac094,2,0x5a28e22⟩,
⟨669,0x197704f02700e2010,2,0x14e8fa6⟩,
⟨481,0x1a6ece8e6e82f812804802000fa06802d80a4048008,2,0xf08fa6⟩,
⟨460,0x3757b22d6383f81f40e004001f40c20580248080032008,2,0xe60fa6⟩,
⟨730,0x6c8c4cc0fe07d02000e40710340180060011,2,0x16d0fa6⟩,
⟨2992,0x46010007c83c81d0099,2,0x5d80e22⟩,
⟨2295,0x6b1c2000f90740360170086,2,0x47b8e22⟩,
⟨3023,0xfd03f81f80fb,2,0x5e78bb8⟩,
⟨2952,0x7002000d806082c0140099,3,0x2e207d30e22⟩,
⟨1207,0x33a21b607c835c1760b8054021c06c028,2,0x25b8bb8⟩,
⟨2550,0x1a6f05d02a4132087,2,0x4fb0e22⟩,
⟨2961,0xd3784001f20f007082c4152099,2,0x5c88e22⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1782,0xd3784001f20e806c0340132048,2,0x37b0e22⟩,
⟨3374,0xd3788c02000f907403841b00b8,2,0x6970e22⟩,
⟨542,0x34de07102d0140092019,2,0x10f0237⟩,
⟨415,0x69bc0e205a02c0140092008,2,0xcf8237⟩,
⟨1401,0xd3789981f808003f81c4092030,2,0x2bc8fa6⟩,
⟨416,0x34de0710308168092008,2,0xd00237⟩,
⟨94,0xd3767472ec11004801c409203a018008003e005,2,0x2f0237⟩,
⟨414,0x1b22d6384440e205a02c0140092008,2,0xcf0237⟩,
⟨413,0x369db22d6385200d005a02c0140092008,2,0xce8237⟩,
⟨3379,0x7802000e106f03701b00d0,2,0x6f78fa6⟩,
⟨351,0x6b1c1c009803001680a8005,3,0x57c7110fa6⟩,
⟨1958,0x3645ac705402600b4054,3,0x1e987110fa6⟩,
⟨352,0x6c881c009803001680a8005,3,0x5807d30e22⟩,
⟨936,0x6c8b58e09802d01640a8019,3,0xea07110fa6⟩,
⟨576,0x6b2419806c02c814009a00c,2,0x12003bd⟩,
⟨91,0x36014008202d0100064022005,2,0x2d8237⟩,
⟨775,0x8240e803c01c00d8048014,2,0x18383bd⟩,
⟨239,0xd4e83300d805c02c8140094005,2,0x7783bd⟩,
⟨3002,0xcd03ec13c09c,2,0x5dd0bb8⟩,
⟨3381,0x69bb4839d0,2,0x7d38fa6⟩,
⟨2292,0x19ba07882c4152086,2,0x47a0fa6⟩,
⟨521,0x19a404c0240092009,2,0x1048237⟩,
⟨93,0xd9185200e20550280124032005,2,0x2e8237⟩,
⟨515,0x66ef2ee0c005401c40d0008,2,0x1018fa6⟩,
⟨3382,0x69bb2ee0bb,2,0x6ae0fa6⟩,
⟨691,0x34dd9d1cbb84400e205001d0080032011,2,0x1598fa6⟩,
⟨3003,0x3b80e006e835019809c,2,0x5dd8bb8⟩,
⟨3020,0xd6483741ac0c5,2,0x5e60bb8⟩,
⟨1509,0x4001820b705802a414c0a004e8258110036,2,0x2f28fa6⟩,
⟨2206,0xcdd83e41b2070,2,0x44f0e22⟩,
⟨3399,0x35ef9d0,2,0x7d40fa6⟩,
⟨492,0x35939d004c0184070008,2,0xf60fa6⟩,
⟨1814,0x26603d01c40a2049,2,0x38b0fa6⟩,
⟨404,0x37afb4ed90e9bb3a207f034012407403701880a4010007,2,0xca0237⟩,
⟨2264,0x375627e13303300fc07c,2,0x46c0fa6⟩,
⟨1864,0x11683b01b80d0067033411804c,2,0x3a40e22⟩,
⟨905,0xd64858010007d0308140040019,2,0x1c48fa6⟩,
⟨2167,0xd9083e01e00c806082c40e2069,2,0x43b8fa6⟩,
⟨548,0xd91e9b41c00c803000dc060029,2,0x1120237⟩,
⟨2002,0x1a6f06402600c2059,2,0x3e90fa6⟩,
⟨731,0x375626607f03f01f40710340180060011,2,0x16d8fa6⟩,
⟨767,0x6eaf48026607f03f01f40a803881a00c0011,2,0x17f8fa6⟩,
⟨1267,0x34dd9d1048016c062029,2,0x2798fa6⟩,
⟨564,0x34df9d004c01c40a0049,3,0x8d07d30237⟩,
⟨533,0x8c00e006e029010007c032014,2,0x10a8237⟩,
⟨2985,0x22507c83c81b2099,2,0x5d48e22⟩,
⟨360,0x44a0f204c01800ae005,3,0x5a07d30e22⟩,
⟨3375,0xd9188942000f907903a01b00b8,2,0x6978e22⟩,
⟨3400,0x22507c83c81b20c9,2,0x6db0e22⟩,
⟨292,0xcdd04601760980308160052005,2,0x920fa6⟩,
⟨2015,0x197705402600e205b,2,0x3ef8fa6⟩,
⟨1465,0x1a6e05402400e2031,2,0x2dc8fa6⟩,
⟨290,0x69bf3740710308124052005,2,0x910fa6⟩,
⟨1249,0xd360304162028,2,0x2708fa6⟩,
⟨520,0xa804c0240092009,2,0x1040237⟩,
⟨544,0x6b1c1e007002480dc060029,2,0x1100237⟩,
⟨565,0x320150090038816c0a2049,3,0x8d411b8fa6⟩,
⟨2381,0x3755b21d6388c01e20d80680324110087,2,0x4a68e22⟩,
⟨1801,0xd3783e41b2048,2,0x3848e22⟩,
⟨1862,0x23007603901b80d4066832011804c,2,0x3a30e22⟩,
⟨295,0xd91e9bb3a2098038816c052005,2,0x938fa6⟩,
⟨230,0x67401e606102080dc032005,2,0x730fa6⟩,
⟨869,0x5d82600b6018,2,0x1b28fa6⟩,
⟨311,0x69b023010007403041600a904c0160070005,2,0x9b8fa6⟩,
⟨459,0xd3765dc23005801c0080032008,2,0xe58fa6⟩,
⟨705,0x35e9ac7ce8058010006102c013c040011,2,0x1608fa6⟩,
⟨877,0x34dc0b10548260122018,2,0x1b68fa6⟩,
⟨2383,0x23010e83c81d00e10680324110087,2,0x4a78e22⟩,
⟨2545,0xce803c81e20e105802a4132087,2,0x4f88fa6⟩,
⟨2552,0xce803c81e20e807082a4132087,2,0x4fc0fa6⟩,
⟨878,0x34dc0c10588260122018,2,0x1b70fa6⟩,
⟨2322,0xd483841a00ba0580244110087,3,0x24485dc0e22⟩,
⟨2053,0x1b23d3788c01e20d0064822010e060,2,0x4028e22⟩,
⟨994,0x8903341900c603401980b00500244110087,4,0x7c42ee01de8e22⟩,
⟨2052,0x8003841b80d706802e81600a0048822010e060,3,0x20107110bb8⟩,
⟨2645,0x10e86401a00c105d02c0122088,3,0x29547110bb8⟩,
⟨2519,0xf207403241700b00548280132087,2,0x4eb8e22⟩,
⟨1866,0x1fc0e6072831810007e83b01d20e506e033412004c,2,0x3a50e22⟩,
⟨2587,0x6c8f3a20f206c03401920ba05c02c0152087,2,0x50d8e22⟩,
⟨859,0x1b23ce803c81b00a9050021c080018,2,0x1ad8fa6⟩,
⟨2447,0x1a6ece883f41e20e807083401740b00548280122087,3,0x263c5dc0e22⟩,
⟨2450,0x36460fd07903c41c20ba0548280122087,3,0x26487110bb8⟩,
⟨2893,0x1fc0ee04001fa0f30700330132095,2,0x5a68e22⟩,
⟨354,0x6ea81e009803801680a8005,3,0x5887d30e22⟩,
⟨3401,0x1b22d6383e41c20d9,2,0x70e8e22⟩,
⟨3380,0x39210007c83a01b00b8,2,0x69a0e22⟩,
⟨2562,0x8c01e40f10680324132087,2,0x5010e22⟩,
⟨2561,0x8c01e40e80680324132087,2,0x5008e22⟩,
⟨1635,0x4001c20c105c02c010c040,2,0x3318e22⟩,
⟨882,0x1a6e0e004001820b80580280130018,2,0x1b90fa6⟩,
⟨2464,0x8003401820ba0548280122087,3,0x26807110fa6⟩,
⟨2588,0xd9188c01fa0f2074036019a0c905c02c0152087,2,0x50e0e22⟩,
⟨1658,0x2240e006682000e106082e0160040,3,0x19e85dc0e22⟩,
⟨2326,0x1e108003041700b00500244110087,2,0x48b0fa6⟩,
⟨2589,0x1b2307903581a80c905c02c0152087,2,0x50e8e22⟩,
⟨2428,0x87433419806302e816e0a90500264122087,3,0x25f07110bb8⟩,
⟨763,0x4cc0ff07e81840a2011,2,0x17d8fa6⟩,
⟨2642,0x21d0c803c41920ba0580280122088,3,0x29487110bb8⟩,
⟨1810,0x6eac4cc07e03e01840a2049,2,0x3890fa6⟩,
⟨148,0x34d99d005401a00a00410180080022005,2,0x4a0fa6⟩,
⟨562,0x40a17004001fc0e40710340140074030,2,0x1190237⟩,
⟨1677,0x27e0798330152040,2,0x3468fa6⟩,
⟨355,0x6c8b58e0f004c01680a8005,3,0x58c7110fa6⟩,
⟨1656,0x34dda3f11207003340f107082c0152040,3,0x19e05dc0e22⟩,
⟨2449,0x6c8c2000f207883841740b00548280122087,3,0x26445dc0e22⟩,
⟨2429,0x1a6c07883801a00ba0548264122087,3,0x25f45dc0e22⟩,
⟨333,0x4cc14807f83f40e206802c012408c005,2,0xa68fa6⟩,
⟨2019,0x19ba060828413205b,2,0x3f18fa6⟩,
⟨2839,0xd360304162091,2,0x58b8fa6⟩,
⟨1085,0xd36050015008002080e8070020,2,0x21e8fa6⟩,
⟨704,0xd36050010004101d00e0040011,2,0x1600fa6⟩,
⟨883,0xcbb82ec130018,2,0x1b98fa6⟩,
⟨3168,0x19d011883c41620a9,2,0x6300fa6⟩,
⟨1212,0x8901e20e105d02801220880438100074028,3,0x12f07110bb8⟩,
⟨668,0x1c20c105082400e2010,2,0x14e0fa6⟩,
⟨670,0xe106082840e2010,2,0x14f0fa6⟩,
⟨673,0x67402000d006082a410e010,2,0x1508fa6⟩,
⟨1071,0x34dd9d10a0030017608002080e0060020,2,0x2178fa6⟩,
⟨312,0xce808301200610248104074005,2,0x9c0fa6⟩,
⟨2933,0x3645ac7ce80358150098,2,0x5ba8fa6⟩,
⟨552,0x20c03880e8062029,2,0x1140237⟩,
⟨3298,0xff07e83c81e20e806b03501a00b0,2,0x6710e22⟩,
⟨356,0xd916bd358e0f004c01680a8005,2,0xb20fa6⟩,
⟨46,0x65d828011004801040700300100074010005,2,0x170fa6⟩,
⟨3199,0x1ac90fc04001b00a9,2,0x63f8e22⟩,
⟨512,0x34de0800388184092008,2,0x1000fa6⟩,
⟨684,0x19ba0708304142010,2,0x1560fa6⟩,
⟨3082,0x3c019a08003fc1fa0e106c03401740a0,2,0x6050fa6⟩,
⟨2275,0x37562660f004001fa0e106c034014007e,2,0x4718fa6⟩,
⟨1392,0x674028009804001fc082030,2,0x2b80fa6⟩,
⟨3022,0xf084001fe0fd07c83a01c20d8,2,0x5e70bb8⟩,
⟨908,0x19bacbb8104042019,2,0x1c60fa6⟩,
⟨1053,0x1a6e0a002a010004101c00c0050020,2,0x20e8fa6⟩,
⟨1687,0xd916a681e00d804c8180090041,2,0x34b8fa6⟩,
⟨1285,0x3645b21d3667401e00e004801a4092029,3,0x14147d30e22⟩,
⟨2097,0xd63e9bc1f20e806c0304150060,2,0x4188e22⟩,
⟨688,0x67401f20e106b8324160010,2,0x1580fa6⟩,
⟨844,0x33740980308104042018,3,0xd301de8bb8⟩,
⟨957,0x68f84cc22408083f81f20f105d0280122088,3,0x29607110fa6⟩,
⟨2430,0xf907883601ae0c905d0264122087,2,0x4bf0bb8⟩,
⟨2648,0x66eb2ee0bb,2,0x6ad8fa6⟩,
⟨1444,0x1a6e054016c082031,2,0x2d20fa6⟩,
⟨2055,0xd9167441e20c905d024410e060,3,0x201c5dc0e22⟩,
⟨2834,0x34dc23106082e8162091,2,0x5890fa6⟩,
⟨2334,0xce808c41a00c10580244110087,2,0x48f0fa6⟩,
⟨2317,0x23106803041740b00500244110087,3,0x24347110bb8⟩,
⟨2412,0xf107083781b00c10500244118087,2,0x4b60fa6⟩,
⟨531,0x4a006e03001780a4048011,2,0x1098237⟩,
⟨438,0x26608803e013007103480a4022008,2,0xdb0fa6⟩,
⟨715,0x1bd7d36674016c07003080c0052011,2,0x1658fa6⟩,
⟨3413,0x11803e41ea0d6,2,0x7078e22⟩,
⟨2632,0x1900c603741600ac050024411c088,2,0x5240bb8⟩,
⟨1771,0xd9169b44600a9048821c0c0048,2,0x3758e22⟩,
⟨2271,0x4cc0f106882440fe07d,2,0x46f8fa6⟩,
⟨2198,0xd9089982020f80688304122070,2,0x44b0fa6⟩,
⟨2982,0x1ac707803801b2099,2,0x5d30e22⟩,
⟨539,0x34de0e006400dc040019,2,0x10d8237⟩,
⟨567,0x21d07c83c81b20c9,2,0x6da8e22⟩,
⟨3000,0x1b22d6383e41b20c9,2,0x6dc0e22⟩,
⟨6,0xe005,1,0x6⟩,
⟨0,0xc004,1,0x0⟩,
⟨393,0x28c06602b012008e005,2,0xc48006⟩,
⟨394,0x28c06602b013808e005,2,0xc50006⟩,
⟨385,0x22c05601b007802e005,2,0xc08006⟩,
⟨383,0x22c05600f006002e005,2,0xbf8006⟩,
⟨380,0x21c04e017007801e005,2,0xbe0006⟩,
⟨379,0x21c02e00f004001e005,2,0xbd8006⟩,
⟨409,0x1b80a404e004,2,0xcc8000⟩,
⟨388,0x24c06601b00b804e005,2,0xc20006⟩,
⟨386,0x24c06601700a004e005,2,0xc10006⟩,
⟨406,0x4600b00380100064028004,2,0xcb0000⟩,
⟨396,0x10e831814c096047022010e005,2,0xc60006⟩,
⟨398,0x114831814c096047022010e005,2,0xc70006⟩,
⟨399,0x116831814c096047022010e005,2,0xc78006⟩,
⟨397,0x112831814c096047022010e005,2,0xc68006⟩,
⟨400,0x118831814c096047022010e005,2,0xc80006⟩,
⟨378,0x19807403601700b004e005,2,0xbd0006⟩,
⟨376,0x65d8280110087030012004101e00e006002000f0030010005,2,0xbc0006⟩,
⟨387,0xcc03601980b404e005,2,0xc18006⟩,
⟨395,0x34018c0b0053028012c091047022010e005,2,0xc58006⟩,
⟨375,0x22010e01800b804001e0088030010005,2,0xbb8006⟩,
⟨402,0x114831816e0a904c823810e005,2,0xc90006⟩,
⟨390,0x12603780d804e005,2,0xc30006⟩,
⟨389,0x14e0a3049819c06602f01580a004f02400d804e005,2,0xc28006⟩,
⟨401,0x3a01b00cf066832414c096047022010e005,2,0xc88006⟩,
⟨382,0x37ae04101f80c00520240100064028005,2,0xbf0006⟩,
⟨381,0x4380e206f033807801e005,2,0xbe8006⟩,
⟨377,0x11903401980b00560248110010005,2,0xbc8006⟩,
⟨384,0x11602f80d802e005,2,0xc00006⟩,
⟨0,0x37afb4ed90e9bb3a207f034012407403701880a4010004,2,0xca0000⟩,
⟨392,0x22807b03841b00d706803181800ba05b8298140091044021c06c005,2,0xc40006⟩,
⟨6,0xdd5e9bb4819d107f03f01ec0d7063030012208804380e0060005,2,0xc38006⟩,
⟨391,0x34800bb,4,0x193a2a906628cad⟩,
⟨404,0x3641af3,6,0x3ed87e81f643ee07dd8fbf⟩,
⟨1577,0x34d9a3f,5,0x629030e3ed831a8fb2⟩,
⟨2011,0x42004,3,0x11cc0018004⟩,
⟨3414,0xd6484041c20c1,3,0x3f0873c8d86⟩,
⟨3416,0x3f00fd07c83d81d00c1,4,0x1a9836307390d50⟩,
⟨3419,0x7c83c41b00c1,11,0x2bc433c86851e883c646a10b151b122b706a806c1⟩,
⟨1639,0x68f83220c105b82a4140088,4,0xcce283048006c1⟩,
⟨2837,0x3c41820b1,2,0x58a8adc⟩,
⟨3420,0x3756101078810406e030,5,0x5681cc4398436186c1⟩,
⟨3421,0x82004,2,0x206bb⟩,
⟨3456,0x34d820d0390124082029,15,0x213c27f81dc02223abc2d086351f64015808184fc0a44001035d86c1⟩,
⟨3482,0x37afa6c0400104052020,6,0x75e843d0c6a3ec827e0522⟩,
⟨925,0x700180082019,3,0xe7441b86bb⟩,
⟨3506,0x28004101d80e0060020,4,0x84a08b031686c1⟩,
⟨3509,0x6eac1fc0fc02080f8070030,8,0xad21ae032188e511ba3af47e706c1⟩,
⟨3510,0xcfee7401800b604c0184080005,9,0x1351f783ee434a05fb1f66188c31a8aa4⟩,
⟨3511,0xb002000fa06102f016009e04d,4,0xefe1d703aa83c8⟩,
⟨3512,0x58010006102f01600a001d,4,0x78611543bf83c8⟩,
⟨3513,0x3e41ee0e1064824410e031,14,0x64c8972121825b85790f1b1e202544733095c0b5a170858e8734⟩,
⟨3531,0x1c20cd058029413a091,10,0x4b288f91e382a305a90c2f15402f7457a8b22⟩,
⟨3532,0x46010007c83c81920b8,3,0x34c06e28bbc⟩,
⟨3534,0x6441f20f206c0340192088,5,0x94b1b8a23e47880f0b⟩,
⟨3536,0x6c8c1f20f503901c4092005,10,0xad08dd10c03f387e38fcb116a392c7390e65⟩,
⟨3189,0x748324152070,7,0x65046188a30ddc31d463c0734⟩,
⟨3537,0x69b01e40d606a03241600a9,5,0xc7718b42bf80768629⟩,
⟨3554,0x1e40e006c032418009e04e0264120087,18,0x1f803c1080e3eac3498fb91f783f083618e79125a2b587928f171e320f1456d895f⟩,
⟨3556,0x6b241b2099,3,0x2eb073c8fc2⟩,
⟨887,0x34dd9d1cbb8284132040,4,0xd260ddc7d783bb⟩,
⟨391,0x34d80bb,2,0xc38fb6⟩,
⟨3567,0x22108003f41e20d806a833019009d,9,0xd921aca2cf47cc0f491c1c2f845a88bdb⟩,
⟨3573,0x1ac9064831c18a087,7,0x365871d8b6e1cd63f0851d0a39⟩,
⟨3580,0x708304142018,13,0x3711f5e3ee47de0a3611f63c641e28adb17ae2fb857e0b99⟩,
⟨668,0xe106082840e2031,11,0x28d87de0fb905cc23fc2dd029c17ae2ef45f70afc⟩,
⟨742,0xcd03841820a1,5,0x3c515b62f5c5f70afc⟩,
⟨1466,0x70830414203b,9,0x6321f723ef051b08fb1e320b985eb8bee⟩,
⟨3031,0xf90798384182086,8,0x11fc349c70c0e0c1b0c354041b83c8⟩,
⟨3581,0x1c2004,2,0x183c8⟩,
⟨3582,0xfd078838419a0c1,17,0xd831aa830147cc0f471ee03dd04160de31bbc2bf05930d85162a2b7041b83c8⟩,
⟨1542,0x2020e106081c40b6037,23,0x1fd0304085c0c0c1f784728efe1f9c1efc7e50e761f7e3eec7dc0fb20fd00f7c3e103171b0c361c6c408e8⟩,
⟨1249,0x69b01c20cf06082a413e036,20,0xd0433f02f40f461e723c8c79089ce17e428304b805fe12f013844808bf717dc31a829106c1⟩,
⟨1544,0xf907403841820b0,14,0x69e8d6f1f1c2f2434282e61e3634a06968d861aa020dc1e406c1⟩,
⟨2036,0x10007083781820b7058027c11c087,5,0x66a139c2fc85f706c1⟩,
⟨721,0x6b1c2020e106081c4052011,26,0x46702fc05b616282ff81e31f94146c73b88e511ba3bcc7598fce1cf039e46c30d871b100b440278ae1060222c400183c8⟩,
⟨2254,0x1e20e807083241820be,9,0x68815f42bf06c28b1515b820dc1e406c1⟩,
⟨2416,0x10007083401820b004f8244110087,10,0x2220688105a2438488038f15f820dc1e406c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2810,0x3fc1c20cf06082e8122087,25,0xa9f19300f146630bf415161a205890f471e363c407b98f74105a37ac6c4097516483ee47de0a3615f820dc1e406c1⟩,
⟨2834,0x1f00f0070830417007002c007c032008,43,0x2f3c6000c0505403d147878f921e5e3cc079609a812b6283026e05fe0bfe0e501cb002917b40fc058a0afc1d303f3873d0fb31f56061c31489011f643ee01808fbb15c230dc7df88ad11460f0400183c8⟩,
⟨2443,0x7c83c4182099,11,0x19e433a8f4611f623f44c58d89162a2b706a806c1⟩,
⟨197,0x34de0c005481c40c204001c0080032005,2,0x628843⟩,
⟨71,0x388184042019,9,0x470d2800041c50fb31f6211e83ed8843⟩,
⟨773,0x34de230074032417008804001c40c2019,31,0x29f01828da70d9c1ed469e04530644384473903af0f501f7446e837a07121e207c88f531dd03f387e383c8008e211c1dd8bd01cf23f087de0fb9⟩,
⟨217,0x69bc1920a904001c40c2019,28,0xba417e01cb00c50d2a03641e205c200082c3062b08fe060a31b45e80a841f963ee86478e6b18d639e47e10fbc1f72011c42383bb⟩,
⟨217,0x34de0a904001c40c2019,4,0x400081838300d9⟩,
⟨773,0x1a6f06401c40c2019,15,0xf380ff82060fa41c1845883bb1dd03f387e38fc21f783ee41e40047⟩,
⟨197,0x1a6f05481c40c2019,30,0x2ff8396163e03141f2094c00082c3069a08f518da37305e80a84060a1aac47400d9108e011c1dd8fcb1f74323c7358c6b1cf23f087de0fb9⟩,
⟨217,0xce808c42200b105481c409a019,3,0xabc15c05c2⟩,
⟨2011,0x6b244620d106482c415209804081c40c005a,45,0xe08116020b86b3878b122a2d2859d8caa188433ec5358d9e1c9625006140a7a12a428e43dd0e110f501f747e38d101a4634d04b108f51f183e646978c6b191e39ac73c8fc21e923e3463f88e8106e2b6c58e883e⟩,
⟨2836,0x88013c09a0300100064022005,2,0x11804e⟩,
⟨3054,0x69bc1920a904081c4040019,47,0x1a4836107e70de238ec1530c661628341023b83df0fb61dcc6f30b1d1b5e1d402e1094c129425885100d3418fe23d46970d1011d00eec7e58fba191e39ac6358e8b1f9c3f1c41b8003107c20cc0628e791f843ef07dc8734⟩,
⟨1331,0xdebe5dc4fc0cc06002000e205b02680c0040005,9,0x533025810d42ff869208ee1f9c1ef8ebd⟩,
⟨3060,0xd37e5dc1c20d806703301920c005d02c415209804001c4040005,52,0x122a2d286b18b3b11ba32a83b08c420b0a33ec535885a1b3c2500614086a14f4254851c87ba1c221ea03ee85331e923e644a60f8d1f1825886978d3418fe23d46970d100afa1d583b98de6191e39ac6358e791de63f387e38fc21f7817083a80fb9⟩,
⟨3270,0xd3789f84620de06c03501a00cf066032418c0a9,21,0x979158023305358f5b1ea830a07a706f11298258879888fe191e39ac6358e791f843ef07dc8734⟩,
⟨1905,0x69bc4fc0f0070836019e0cc06482c415205a,31,0x33007228ace0ee2365c71a0ac01198363c6970f811eba3d587a98f4b198c1df86478e6b18d639e47e10daf0f741ea06f48da31c221f747de0fb9⟩,
⟨1918,0x34de10006c03401920a9,11,0x25304b10d3411ea323c7358c6b1cf23f087de0fb9⟩,
⟨1331,0x34df977070836019e0cc06483001620a904001c4040005,15,0x1dc429987750afa1df86d788b11cf23f387e38fc21f7817083a80fb9⟩,
⟨1331,0x1a6fcbb83301920b105481c4040019,23,0x2c5014e83ba071e2fd03b985330ea00eec7458fce1f8e20dc001883e1066031473c8fc21f783ee45f705c2⟩,
⟨669,0x65dc176071,5,0x301053a2b6c1dd038f⟩,
⟨1422,0x364608003f81c409e0300100064022005,18,0x1df03d707c0019c13000930b1a16380d381b105ee01387458ef31dfc3f387e3877c⟩,
⟨1905,0x6d436460e806c034019a0c905481f40e206d,7,0x30787258c2810c021944438e79⟩,
⟨3060,0x6b241f808003f81d00d801d,5,0x3f407ec23747e38fc2⟩,
⟨3270,0xdd584041f20e102080c0040019,2,0x2198398⟩,
⟨3583,0x34dfa40cfe83501a00c905482400e204f018008003e019,34,0x208860410b417ec4350c660de228b020b08ff054a16386478e6b1dfc3f38001873417dc239471a0fac0d2433183bf0837107c3f1c41980c51cf23f087de0fb9⟩,
⟨3584,0x3e41d00e506c034019a0c906302e81620a9,14,0x4b10a6b1e6223f86210f4e1ea632b06c78c1e1b2a392c6140c6b⟩,
⟨1331,0xd37e5dc1920b105481c4040019,56,0x14c0a942a188ff02541bc44300e001b461dcc6ff83c017e82c283dc87ba1c22188c3d407dd0c681f9c7d60692198c1dc414e88dd11ca38cc71a077e1b5a14cc7d88fab1f540eec7e58fba191e39ac7e70fc7106e000c41f0833018a39e47e10fbc1f721cd05f705c2⟩,
⟨1905,0x69bc4421f807e03901c20c9054821c100071,11,0x31d070688af0de2323c7358e791f843ef07dc8734⟩,
⟨3583,0x8c41f20e506a02ec152098,6,0x59d8b4a07c20efc1dd0c6b⟩,
⟨3585,0xd3783401920b105481c4040019,55,0x1dd458a08020ea00a987000b0c1bfe38246800a111a0832085358c661c9630a072287711f203e2046e88e51ea43d3c7a70f311c6638d04a60a2c0efc0eec7e58fba191e39ac6358e791d163f387e38fc2106e000c41f00c51f783ee45f705c212c423fc7d48533⟩,
⟨1331,0x69bc1920b105481c4040019,19,0x2c503a802a60ee636b458e8daf1c0214cc2e10e8b1f9c3f1c7e10003107c03147de0fb9⟩,
⟨3585,0x1a6f07083601a20c905802a4100071,37,0x3e011901f745368e110ee2289c7968a2012c428303be08f31a081dcc6018daf1dfc3f387c88e321f2c38cc4728e341a5c31587e58fba191e39ac6358e791f8e3f087de0fb9⟩,
⟨3586,0xd64e6eb29227e13306402020fa07083241800b005482000e204f,26,0x52b0b0015080fbc1528bf405c01d842be84d207a4239471a0fac0c683eac7d507b90f501f9c7d488dd1c6639e47e38fc2⟩,
⟨3159,0x69bc1920a9038813c040019,48,0x5c016381528a8414f8368c6f30e0200063d4c7190f9611ca38d06970c561f963ee86358fc711e63c3462b8c8f1cd63eb031a0fab1f5438443ee87e71f5223fc34906bb144838045f7083e106e14cc41980c51cf23f087de0fb9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨59,0x34de0c905481c4040019,54,0x430012a1b2a00ec1078d8f063205206d184d207a41dcc3ba8c571c221ea03ee86341f581f9c3490fa911e61aec47f8a241c0223747198e321a5c3e587a98c560a662fb81dd8fcb1f74323c7358fce1f8e31ac41b883e106639e47e10fbc1f7202dc00180c5⟩,
⟨527,0x34de0c905802a40e2019,40,0x10c018e447803fa07ec1ea023e03c00fce1a487d486bb11fe289046e8e0106fe38cc4740d2e18ac0eec7e58fba191e39ac6358ef91f9c3f1c41b883e1066031473c8fc21f783ee423f003b⟩,
⟨908,0xcdd65241800ba05882a4042019,9,0xb0a0c4611f01c6063407763eac7d50fa9⟩,
⟨653,0xca483001620a9038808403c019,11,0xf8c203028d054a0ad81bd8b060d240e3014e8fa9⟩,
⟨908,0x34de23008083841b00c9054821c0e2030,15,0x15f43b987501b5e25285160f531f8e323c7358e791f843ef07dc8962⟩,
⟨1030,0xd4e84041c20d106482000e2030,16,0xaf81df03a807731b5a36bc7798fce11ca38d046e8e331cf23f1c7e10fbc⟩,
⟨59,0x69bc2020c905482000e2019,54,0x48a88cd167632a87000cfb193237fc4158e091c2a34006220a11190429ac6330e4b185039143b88f901ece3e207a90f4f1e9c253063884061e620e304b108ff051a0dfc7198e340776323c7358c6b106e20f841980c51cf23f087de0fb908fc00ec2e1020f⟩,
⟨653,0x6d435920fc04c02000e20500278134060005,17,0x3d50eb604a043407de10ba15802c2857c02561d8446e8ef31df23f387e38fc2⟩,
⟨1331,0x1b50d4e89f84520e8066032410e07c03881bc0d204f,12,0x1a0828c046c08e510dc1df0444887011163f1c7e10fbc⟩,
⟨59,0x34de0c905482000e2019,61,0xb4a17ca2cec6558caa1884365867d8a6b1832319861408600ebe221c2c685331ce42388146857a15b61dcc6f30750163a36bc3c90f9912943e3c7c68f8c12c41df86978d3418fe23d46970d1000760eec7e58fba191e39ac6358e791de63f387e38fc2106e000c41f00c51f783ee42e1020f⟩,
⟨59,0x1a6f06482a40e2019,41,0xcc215b428c46138e3b14d631985060d0408ee0f7c6f307db163a36bc4a50f8c12c43cd83bf0d3418fe23d46970d1011d000ec10788b10776323c7358c6b106e20f841980c51cf23f087de0fb9⟩,
⟨504,0x1a6f06602a40e2019,69,0x5391f6a0f003158cab054c2b6c5e60a83183225005190f8d1a0828846400c7f11ea11dc6960e330ee61dd446e81f4185039143b0888710b4218036300ab025a1b141ef83da07560e380dc83dd043c07e038601450ea03f2c7dd0c8f1cd631ac7648ed11f9c3f1c41b883e040c1cb86e80706007622fc00180c51cf23f087de0fb9⟩,
⟨527,0x6d4359222110e87f03f41e00cd04001ac0cf06682e80e2060,23,0x21803ef08b016862f885a88101078a37ac3ca83df106c1f746ed8e11154e39ac7e38fc21ba40f5041f0837⟩,
⟨1331,0xda86b2446210007a033c19a0a904c02240e2060,38,0x59d8bd3144a38d46ef0e17169433ec41b0b6507a628c86f48e09041e2b6c4ad896312ba20cc6e90d10107c23d46918f1b1f183e3463f8f931f3234bc41b8c6b191e39ac73c8fc2⟩,
⟨1905,0x6d43592231080039419e0cd05b02c415c0a904c02400e2060,29,0xb4a07a62cec6f48e09195433ec1078ada15b622c44198dd2107c348c78d8f361f183e3463f8f931f3234bc41b8c6b191e39ac73c8fc2⟩,
⟨1905,0x6d43592231080039419e0cd05b02a413008803881a00c0049,31,0x37ac41b05831bb61c606b00dff07c80efc5828771188829ac6140fc71ba4348c7cc8d2f0b8424dc47a88371a2020f86358c8f1cd639e47e10d04⟩,
⟨527,0x6d4359222110e87f03f41e00cd04001fa0f406783340e2060,8,0x1bd2083c41b0bc81bbc20dc6e9083e⟩,
⟨527,0x1a6f080033c19a0a904c01c40c0049,34,0x3b8894010c0056046e820f0a663e647c98f8d1f183c6c6978d2318fe23d46970d101f963ee87e38c8f1cd631ac41b883e0e5c374045f80031cf23f087de0fb9⟩,
⟨1331,0x34de23108082a40e2019,49,0x3c006fe031015300d00f50256c1f009400c2034102ff869205b215e42b685c2182a3cc447f0c8f1cd63a6077f0fce106623a061408601f963ee8439085a02b0237471980030e0c00ec45f88e51c6820f80628e791f8e3f087de0fb9⟩,
⟨1331,0x1a6f08082a40e2019,36,0x1a08344438b8e11043c1f741f008c819043e44299887210b4056046e88e51c6638d04740c8f1cd63bf87e70fc7106e20f86e80706007622fc00180c51cf23f087de0fb9⟩,
⟨1905,0xa703380e206702f013c094049,4,0xdac1de836c870e⟩,
⟨2014,0xb802600e206e03401940a004d01d003c01a005,5,0x27f02501618038875f⟩,
⟨2185,0x37ae098034019408803a018803c010005,4,0x25000d813f8107⟩,
⟨2014,0x37ae21d0fe06d835010007e83e41e80e8073837019c0a904c021c0f407103701a00ca05e028013c09404401d0034010005,22,0x5e20b6012ba32c067e0a6b1828359c61988870b0c222468e0d0407941f781398c6b1dac3bcc6f30a0d⟩,
⟨59,0xd3782a40e2019,62,0x72988e5187a1df044587de0dca37780f908dd001c28340a3815a020e21a8437085d0ee20f7c1ed03170372087838707731f323e3079e020f1a5e31fc47a8d2e1a2014cc0fc0dd00e5c0818383003b016e20f80018837018a3b587648c6b1f9c323c73c8fc71cd63f087e58fbc1f7422fc7dc83bb⟩,
⟨504,0x1a40cdd09f81dc0e106302a413006502d80b801a005,27,0x184825a0ab81e16290c4b90b0412b634102ff82a605320f2803400710a9c04a025a852203720f7c7d887e811fe3ea43f38266⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1331,0x1bd7070833815207103781980ca05b0280124032005,47,0x30ec7298e3318d6239446e8a0d1ba0323c73c87ab10d839ac7e107720ac615800fc06e503e400380ad0ec90776379805b82060fc01ec831503e807560e380dc8fb81f641fa047f8fa90fce3ebc01d888b10d4041c3938147⟩,
⟨20,0x6f5819c0a903881bc0cc065030016c092019,58,0x5538a3d0d843e300fc0bd60028151871a012811c816682b0077c0d2631ac3b90869146821bc71f0e780f563f1c7e708b10776379841b8734040c18a81f403ab071c06e47e281940f4a1f083d903b81f763ee07d908ff1f521f9c7d7803b1f663ec43f4088b10d41c9c0a38003⟩,
⟨504,0x69033a397607083381740a903d01c40a2049,20,0x191e39e44998c641cd63f084890b0a12b634103b902a60e2c1c3817807921f703ec847f8fa9⟩,
⟨20,0x19c0a903881bc0cc065030016c092019,22,0x2998014000607e01dc0fbb1f703ec847f8fa91f663ec431501b907d00eac1c707e71f5e00ec3f403df⟩,
⟨1331,0x6d436420f907482a40cc064,3,0x21546430c87⟩,
⟨20,0xce05481c40de066030016c092019,66,0x34024107160a985838a181f182f582998f311988319c68203ca025838d02a7052d0b3423947e705600ef83f2c34988b41d121dc845a883318d63f28428885310b6215c42c885c0028379841b80030fc006503d287c20f6407e01dc0fbb1f703ec847f8fa91f663ec431501b907d00eac1c707e71f5e00ec3f403df⟩,
⟨1554,0x1a6ece8e5d8220090028013c09204101d00c003200f,5,0x25404820e2c1530faf⟩,
⟨1331,0xce05481c40cc064030016c092019,60,0x1c6836d46960d31050024cc0bd8b0a12b60c0430905330b340e601398fcb0d2622d07418e891daa1dc845a883318d63f28428885b10ae216442e083700061f8018b83da03281e943e107b203f00ee07dd8fb81f6423fc7d48fb31f6218a80dc83e807560e383f38faf00761fa01ef8014⟩,
⟨2014,0x34dd9fece888541c20d806703001740b0054828012208703701940bc050027812808803000f0050010005,29,0x8690b2624cc4d58c7e1e5c14e87880f0d1e183c2c29e0a4302f60a101330273001a3a0c76a8fbb1f703ec8083830112b631ac3618693⟩,
⟨2133,0x35919fece889f81c20ba05802a412208703d01c40da065,12,0x122426ac5910d040a741d3c1e505460ebe3ee07d9095b⟩,
⟨2014,0x1b21d3767fb3a20e106c03381900ba05802a414009104381c40dc06c03401940bc050027812808803000f0050010005,10,0x51a07de1f9c3bc4779858611623eec7dc0fb2⟩,
⟨2185,0x1b21d3767441c20ce064026010e07103701a00ca05e028013c09404401d00c4010005,13,0x27311123b587e70a340d2816684588fb31f623eec7dc0fb2⟩,
⟨2014,0x1ac8d3703841b00ce06402c015209103881b80d006502d814009e0440180050010005,22,0x3ef08550fc4379818b83da07be1fa00ca07a50f841ec847f8fa90fce3ed031503e807560e387d781b9⟩,
⟨2133,0xd3767442e20ce03701780a004f025011007402400a0044010005,6,0x12a027300143b487770eed⟩,
⟨2014,0x1ac8d3703841b00ce06402c015207103701a00cc06502d814009e0440180050010005,46,0x6280d2c10d221bc71f0e7811b83f3876b027318c809dc682053a0a5a0f282a308650ebe161842a82a60fbc379818b83da07be1f9c7da062a07d00eac1c70faf03723f140ca07a50f841ec87dd8fb81f641fa04350107⟩,
⟨2133,0xce8e5d819c0ba05882a40e206e03401940bc050027812808803a0180064010005,18,0x7690e8504e6024c13b852d0a8c16181c588550d260a9862e0b071f5e00ec05b8107⟩,
⟨2014,0xce05481c40cc06002d813c092019,57,0x612135e09cc6960ed61d1631ac46e8fce0d26323c0ac0e790f5621b051b0e6b1f841f7842a8889077620dc05b8734040c1f8018b83da03281e943e107b203f00ee07dd8fb81f6423fc7d48fb31f6218a80dc83e807560e383f38faf00761fa01ef80140e4e051c2998003⟩,
⟨20,0x6702a40e2066030016c092019,58,0x6ef0cab0a741ce87cc85460ebe0c8469785861a5838cc779859a1f9631ac46e8fce0d26323c45a81581cf21eac51b0e6b1f841dcc3b907de0e4e14cc00a0837016e000c3f007b21f6807e01dc0fbb1f703ec847f8fa91f663ec431501b907d00eac1c707e71f5e00ec3f403df⟩,
⟨1331,0x19c0a903881b80c005b0270124060019,57,0xcab0a743778130073a035002541c582a6160e288446e8c801a201acc47405860b103bcc7458c6b1f9c1a4c6478e3b1cf23f1c51b0e6b1f841dc841b8003040c3ed00fc03b81f763ee07d908ff1f523ecc7d8862a03720fa01d5838e0fce3ebc01d87e807be21d43940014⟩,
⟨1331,0xce05481c40dc06002d8124060019,60,0x1f1e306c34e0887028a1b543498e4b190c30a02c301f20ae828d071f0e781de23b147e70ed51da63b5836c87710a6622c46f3083700061cd0103031707b43f140ca07a50f841ec80fc03b81f763ee07d908ff1f523ecc7d8862a03720fa01d5838e0fce3ebc01d87e807be21d43940014⟩,
⟨1963,0x6c875360e1067030410e0710338178094049,9,0xed60ee23f383b90a34146c22c439a0fbb⟩,
⟨20,0x338152071030016c092019,66,0x4438243183601c836a8f8f03e4321471a0ec91f9630a04728fce191e22d471d8dd01f8e04107358fc20a9814b43b906e30ac41de843905330b341b0c34987ab0e5021d400a01f807703eec47f8fb81f6606503150fa91f643ec43d283e80fce1fa01ef83da0f841ec81d5838e062e1f800dc8faf007620dc0018206⟩,
⟨504,0xd64e9b81c20d0054821c0b00490208070032005,20,0x122424e41f403a312b606f4016839807763ebc05b8206191e39ac6358e791d303f387e38fc2⟩,
⟨504,0x38419c0c0054821c0e205a0270124032005,33,0x2a3126a13004ad82a607d81a4c0fc073a0e181e48054805d01883b246358fce028c0e78647872b1cf23f1c3d408c21cd63f083b90fb816ec14881dd803b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1004,0xe106702a410e0710300138092019,46,0x2fe84cd072c372c39d891200520fc0386079212b60fa47d58046040213800c386291f640e780620ec91d303a2c7dc0fca02c63f383b9072d1cee39e451a0a3618da07e04588522077620dc0018734040c00507df8774⟩,
⟨1004,0x7083381520710300138092019,16,0x18b6198c6ab0c6a0ee434d834a0fb81f521aec480090111f623fc1f6003b⟩,
⟨1331,0x5482180e206002d0140092019,21,0xec9043a05187e701630e5a39e073c8fbf18da3eec34a0fb80d76240048088b1077600ec41b8003⟩,
⟨1837,0x358e0e106082a40e206002d0140092019,16,0x43a051876481631f9c1cb473c8a3418da22c41dd883700061cd02998fbf⟩,
⟨1963,0x1bd7d91046822c0f2070830015208703881a40c005a02a8124082019,40,0xc801ee42d988dd0ace23a06960d310c5a0734499823107d006041d1895b037a02f4016839802843ebc01d8837016e081874c0ef90f5e0e7806200031106220839a0c6b0e6422c45bb03bb⟩,
⟨2014,0x1f20e806c035c16e0b0054829812c036,9,0xcff1a2217a47c88f370bce30e86358d14⟩,
⟨1963,0x6f5f58e0e105481c40c005a02a813c092019,46,0x45847d054c19c02e107de13a228302fe839600520fa434986940f563a7474808510e4e1cc84418e6903ec0e805ac80c4043a01740a3039e0f5e1ee03dd08b1007620dc00182060a662dd8396870e07763a2c74c0ec9⟩,
⟨2133,0x37579d008803e41e40e807083601620a9038813c09a019,5,0xd300afa036463585c2⟩,
⟨2153,0xce804401300900278124060005,5,0x9608fa0a987d50fab⟩,
⟨2159,0x1babd1f09f82200f907903a01c20c005882a40f4071030013c092019,18,0x6980567160a130043485ff079421542e10522077600ec41b800318d635787d88fb3⟩,
⟨2185,0x6eaf591a9bce804401f20f207403841740b0054826010e071030013c092030,12,0xe9e15f41518d31126a26b04ad830110d220dc0018c6b⟩,
⟨1022,0x6eaf591a9bd1f09f82fc11007c83841800a904381cc0e2069030013c092019,38,0x20886530bfe0fa44728b2707fc38c871a0f92122434b06988f2c1358256c15302e80b6816d42d9888910de3ea87d58fb11abc3ecc01d883718d6220c43c0b7607761cd045c08ba⟩,
⟨1460,0xdd5eb235379d008803e41e40e105802a410e07a03a01c40d20600278124082019,14,0x321864111ba34b04d605a70b6a16cc4448aa4077600ec6358883⟩,
⟨1459,0x3647a6ece883c81c20b0054821c0f407403881a4082031,13,0xd2c0c8226b031685a60b6a16cc2cd05aa1f8e31ac73c8883⟩,
⟨1461,0x1bab13f06a41f20e80708300170071030013c082030,9,0x5ff0e7a159c2be8e321f2434c47960837⟩,
⟨1459,0xdebec8f591a9b13f03841800b0054821c0e2069030013c092019,35,0x14e87da05420c542b6c187030812b6309c2490937140c16d42d985b4016e000c635888310f02dd81dd8734117022e82e383980d280ff83958e791f8e3bf8745803b⟩,
⟨1460,0xd3767fb3a21fc08803f41f20e105882400a004f02080f4040005,12,0x7de2f941530cab012614e82a603f50a843eb07d785c2⟩,
⟨2159,0x1b23d63e9bb3a214008e04401e40f007403841700b104801cc0c00500278124082019,27,0x32ac11f01ab0a7401c008203150b683ed07cc862a1a5e36c8719838b0adc2b6c1dd8fac1f5e20dc05b8003040c39e41cc05c2⟩,
⟨2159,0x6c8f58f9d10a004702200f207403841800b105481cc0e20600278124082019,28,0x1694358435a8f991ce434c0697842d198c10bc23803e4077e0ee81c78b0710de22c41dd8faf007620dc3870fc718d639e41cc05c2⟩,
⟨917,0x6f5f647ac8d4d89f81c20c0054821c0e2069030013c092019,27,0x34c05828869072a2a9043785c20b661a501ff072b10f0220c01d883700061cd07dd8b7607763a2c7520ebd1dfc3f1c6358e79⟩,
⟨462,0xdebe9bb3a00f907903a01620a9030013c092019,15,0x23a00e70d3009802c144348aa40a440eec41b8003040c3a2c63585c2⟩,
⟨1022,0x6c8f4dd9d10a003d01e40e807083601800bb05c01c4060019,20,0x1ac23e645a50d301a5e1ad42168cc6085e11c01f203bf07740e3c1dd8faf1f8e39e41cc0693⟩,
⟨462,0xdebeb1c4fc0e105882a40e206002d013c092019,57,0x3001f80f2811881810c4c0d1419d86b4084a10982da0fb41f3218a86978db2036e38cc471038b0adc2c1c1ff0e8d1dea3a6c6e807970f3021bc1cc0693039c323c3d107cc0b8422c47d7803b106e02dc00182060fba1cb43870e8b1d303a9075e8c6b1cf21e9c3d583bb⟩,
⟨215,0x6f5f647af6d63e7441c20b0054824010e07103401800a80500248104060019,48,0x111616184b2030a1c2a1e8029d06bf0d8421d461384921f1e3e305128a21140c34f44998fb41a58323c3150349074a36c80db80d71c6639c8016838b0adc2b6c45883bb1f5e00ec41b80b70006081874c0ebd1de631ac73c8398⟩,
⟨192,0x1b23d7b6b1f3a227e0a404601d00e106002c015208804381c40d00600278124060019,17,0x27074a030049b89330b6a0eec7d78003040c1c387e38c6b1cf20e60349803b⟩,
⟨778,0x358e14807981a00b40500278124032005,5,0x41074a22f810307dd⟩,
⟨1459,0xdd5eb23537a6ece883e41e40e807082c015208703981c4082031,17,0x74f0ec22c8846e8641122434b04ad862d135816982d2859a0b5431ac45c08ba⟩,
⟨192,0xdebec8f5edac7ce889f81d00e106002c015208703881a00c00540278124060019,8,0x12b6030006b870e1d303b24349803b⟩,
⟨192,0x6f5f647af6d646a6f3a227e07903841800b0054821c0e206002a013c092019,28,0xc0417fc4728b2711ba38c871a0f92122434b06988f2c12b626b02d985a60b3416a80600693007620dc7dd8fc718d60e546478e79⟩,
⟨192,0x6f5f53627e07082a40e206002d013c092019,43,0x1e003be076111ca1d3c46e8e3411d00a8c6960d31126a26b04ad82a605d03ea84448aa41f560300647830a039c0e546358e791f8e1e9c3d407ab1de63b2474583bb007620dc00187dd0a661cb47dd870e⟩,
⟨215,0x37ada9bce865d84120e105802a410e05802a8110028010,22,0x18d07590f721d3c46e02a31a5824d44d6895b054c3f147e00fc218d639e06480e691f8e3efc7dd8fce⟩,
⟨462,0xdeb6a6f3a011808803841800b0054821c0e20550278124032005,23,0x25817482b701ae1a500a1003b016e0e78762021d110422c439a0b76028c1c380fe0fc71f9c1ebc10303bb⟩,
⟨462,0x6f5b5360e105802a40e206002d013c092019,58,0x1eb877c0690239059383de1c6823a07c909121a5834c47960231135a256c1f401bd017a00b40e483980d2607387d7803b106e02dc2998fc51f8031ac73c0c901cd23efc02208c1033c0e781030efa1d323b0c10e88820e682dd8396814602c63f1c7e708b11f760eec001870e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨192,0x353627e07082a40e206002d013c092019,26,0x3498869005a0e8c2e101ce033c01101cf0163118222087e38fce01802dd83968fbb11620eec7d7803b00061cd0103070e⟩,
⟨462,0x19d010484600b005502480dc032005,10,0x1e1801707d209880de80cf072c0eec05b8206⟩,
⟨917,0x6f5b753a6c13f03841820a9052024410e036,22,0x46a0c00180a3d1423b8f2f05400a8c2668667133c17f42ff862909c0061c2910c6c177a3ec8180895b⟩,
⟨462,0x37ada6c13f03e01e00e1054821c0b40500278124032005,20,0xf4a073807383951d8801040e783b203282b8461b88c4110239e07e70734040c3ec81de0e7c⟩,
⟨61,0x6c8358da6c0a403e01c20a9048821c0e205a0278124032005,29,0x6d7007a0c640a28751180a2c8849c04cc0e4e22044418041076439b446208b1016e1cd0103070e09c0061c2910c6c177a3ec81de095b⟩,
⟨917,0x6c874d80f8070830415209104381c40d2049,30,0x47286201b1023a060286590d0a24e04ce08b31e5c21607e50a720e4e1ca0397888309c0061c2910c6c0c6a2ef47d906c11f9639ec4ad8e78⟩,
⟨1459,0x6b1b47d9d013f05201c20c105802a411006802d01600a004f0248040010005,10,0x3338d0405460f283a88145117407dc0208bbd⟩,
⟨1568,0x3757a6c07083401820a9048821c0e6071,21,0x6590c401a08472899f1b0e36204740912121c0a8427001870a4431b031a8bbd1f641b04180895b⟩,
⟨1717,0x3757a6c0e005c01c20c105e02dc16007103601a00a004f,9,0x77c0f0023944740c000d002ef47d906c1⟩,
⟨1231,0xdebeeaf4d80e106082dc15209104381f40e2068028013c09a005,21,0x12b0a7617044d584cf1e5c3d1c7a206b50ec213800c385221f6618a4779895b141826785de8fb2⟩,
⟨1231,0xdebeeaf58da6c13f03841820a9048821c0e6071034014009e005,38,0x6c18ca2149030d826709ab158e13347820f7d1e5c3d0c33e06730d0230146c388dd099e199c4cf0a0c1a0811dc3a88b220c4022e8458862909c0061c2910c6c177a3ec8360895b⟩,
⟨1473,0x1b4ed90eb1b47c2110e085201c20ba05c02c01520a0048821c0d004f0248050010005,16,0x20e2170006026603e805145218751158e2c887878f2e121c3d187a2095b⟩,
⟨1473,0x6f5f757b4ed90eb1b4d80f2070830415209104381c80e206802d01580a804f0248050010005,32,0x54432f064d8e4614d224d459102a30ea205140f90c280dae217c0ad08dd180a17043cc870e0c5213800c3852218d82ef47d50fab1f643b24180895b⟩,
⟨61,0x38419c0a90388180092019,40,0x73c17047e508b3099e0e981d085b3072a39e001e895b060208047648e8b039c1f7073c872d18da13801de01870c523ec87dc00c00a661c381f608b10a440eec6f30837016e000c1030014⟩,
⟨192,0x6703041520870388180092019,21,0x1f51d921ca40a3039e1f9c1ffc41d01600ee839e073c880f18da0eec41b8003040c0050420003d⟩,
⟨192,0x3381520710300140092019,15,0x3b247e7005d1f8e057c41e8fbb1f702dd806005330776000c00a003d⟩,
⟨61,0x19c0a90388180092019,13,0x16c1f701ff841e883b0ee41dd038700c0107c00f41dd8003⟩,
⟨192,0x3801a00c105c02c015209804381800b4048,20,0x14ea28e44b10a1f1f94381838388b30f743eec3ff883a02c01f644078840000639e46368837⟩,
⟨462,0xd6368fb3a00e106703041600a904381c40a2048,23,0xf486820bcf0cce3e586c38d881232295015302a10ea2258817b87560e0e1dd07dd8de60f243ea87d58bbd⟩,
⟨917,0xd63e9b01e40d806803241600a9,6,0x4a58c5a12c431e84808629⟩,
⟨462,0x69b019c0a903881800a2019,46,0x68203d20cce23807cb091911ba2394486895b1b0e362015302a10e9e0bdc3ab07720e0e0e5473c0e681f7e07385de80c00fb83f0873c8faa18da1fa07d58c6c09c00ef00c3862912023ec829103bb1bcc20dc01e8792⟩,
⟨659,0x1a6e06082c4152010,5,0xadb18b80a4c5840522⟩,
⟨659,0x34dda6d070836019c0c105481c40a2048,38,0x54202a511d423fc50c8d0407a42f3c6c406851f2630145f60c5818aa0a4c1560c7a05ee1d5838287721f783f287348fc21cee39e46368c6a0d823eb07d78de60f243efc7dd8fb8⟩,
⟨673,0x69b8180086,3,0x1a5035d8900⟩,
⟨917,0x6a6f3a00e106c03381920b0054821c0e2051,12,0x54c0bdc4d707721cd23f0873c8a240f243eec7d50fab⟩,
⟨917,0xd36e7401c20d806702e81600a904381c40a2048,18,0x4d6091212b631ac1530e7905ee39ac7e107731f781bf438283950f243ee07d50fab⟩,
⟨917,0x34dda6d070836019c0a90388144090040,44,0x197e330871a0f7e187c385c5068d341e9c390453e0fcb1c0031ac51c88b51cf2258863d0e11118439ac7e107050e741dc83b982f505ee0a9833803951f54351c7d58d5e0d261a5045887921f763ee01508293⟩,
⟨929,0xd6487201d00d80680324110087,3,0x37d451b8a7c⟩,
⟨1004,0xd64e9b81d00e106c03401920c005882a4082019,18,0x2c984710ba033182b38d341e9c0e847988fc714583f081dd8c6b0d8617084b102a1⟩,
⟨1231,0x9f839210107c83a01c20d8054822010e04c,15,0x30d86410a6b1282283068203d21c643e407c90f311ea43d387a98c6b⟩,
⟨1331,0x6b1c4fc10107403841b00d006683241800a90438130082030,16,0xbfe0f482b38e671c7c38ec5ac8d95147428e451f0a3714f8133c3618962⟩,
⟨1004,0x1a9b07403841b00ce06483001620a90388144082019,47,0x27105e20d040ad03e301e908e20bd432047338e6611b6309c6178c2d1c7c38ec6400b5914d628e84e90a3914220abc79e0a3e14f828cc6968d341a6214cc3a782f70eac1dc81f609621bcc1e487dd82a1007631ac36185c2⟩,
⟨1331,0xd6487e436c1a8074036016e0b1054822010e041,15,0x28bc5b70bc40d84309c6168e3b14d625005060c6b0d863f087358f8c⟩,
⟨1459,0xd6489f835010007403841620a9044021c0e20600260104032010,23,0x1d0835a06b3052a2c1c1f2073d1a0814cc1578f3c1a5a31fc1dd803b106e0e6063586c31d7a3f387e38fc2⟩,
⟨1473,0x375610107083001620a90388104032010,18,0x585062a07d011c41bf829507a20df466308e807763ebc01d86c30730170875e8fce⟩,
⟨1004,0x7083381620a903881800a2019,48,0x1c101ee841b07a811ca37783f386b4085a0a9814a838b12b63e342d98d2318fe170475e85b51f9c1d407e382f70eac39ac7e107731f781c141f605c207763ebc6f307921f700a84149839818d61bfc3618395106e00ec01e81ce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1459,0x359227e07403841800b005482240e20600278104032010,31,0x1af464a0f8f1f1838ec61388e518fe288450306b4198c16d414a838b0b4e2b6c4ad83bb1f5e20dc150803b073031ac3618e6b1d7a3f387e38fc2⟩,
⟨659,0x38419c0a903881800a2019,31,0x24482d305aa0b6a0a8c49c89350b661d407e382f70eac39ac7e107731f781c1451203ec0dfe31ac361839505420a4c01d8de6106e00f43c901ce⟩,
⟨462,0x19c0a903881800a2019,23,0x2544157896214481a4c15082f70e0a20cc3b90fbc107220ec41f039d05263eec7dc01ce0f2400ec41b803d⟩,
⟨659,0x69bb47d9d008802c41520500278100032005,12,0xd014c40d3804e01260a9823e86700b840eec7d50fab⟩,
⟨917,0x13f03e41c00c005482200e2060028013c090019,63,0x104820883e907fe2d2459a8d7011ca35f85dc8e19119033e42fe8d0414f434f06888c2811d03e907c78f5212ae25506988f2f1e603cb449b8a24052628e43dd01751dfc3a60745815f0fb43f3838287e81abc3f1c7de0693077020e441e883e073a22c441b8003054200ec7dd8fb818d61bfc5bb03bb⟩,
⟨1004,0x359011007c83841b00c005802a40e204f0240100032005,20,0x460ba4027074f054c11f46d68b1d14481c147de02a11f702dd81dd86941f543eac349803b⟩,
⟨1459,0xd483e41d00e106c035c1920ba05802a4110087,10,0x63a0d3212ae28906988c6b1f243cb07c78f2f⟩,
⟨1473,0x1b50d91e9bb3a022d0fc05c01f40f907b03c81d00e106f03601ae0c005802a411008003e81c40dc050,15,0xa8068202e813a216345b48865147a218071d8e4b190424d41508c6b⟩,
⟨1473,0x6d4364622d0fc05c023011008083e81f20f207403841b00d706883001600a904401f40e20500278100032005,24,0x34e0ba4027047d00cc0a8059385fd1a0834502e08df307761a503498935054200ec63588e80ef8239471a0fc7⟩,
⟨745,0x6f5c1f20e106c03001600a904401c40a004f0240100032005,42,0x2c702e9054c11f448905c111ca2f3c46e8e3411d03e3c7c90fcb1a5834c47978f301e5822d47e38e11127223087358fc207d83bcc74c0e8b054231ac37f8b760776357834a0d471f543eac349803b⟩,
⟨745,0x1f20e106c03001600a904401c40a004f0240100032005,27,0x16cc50f8b590e0a1ee87de0fca02c63f087e00fc71f9c0ba445882a11f7e3eec7dc0c6b0dfe2dd81dd8d5e0d281fa0349803b⟩,
⟨1004,0xd483e41e40e807083601ae0c905d02a4110087,11,0x31d06990f8f1f2429d44ab8d311e5e3cb06358a39⟩,
⟨619,0xce808344122050d403a01700a904c024011007102a813c09a03a0180050010005,23,0x9ac19d82770ac012b01f4822e14d602fc07801040924123c248000b00d2052023e82a61f543eac74f8e94⟩,
⟨659,0x4fc0f907083601800a904401c40a004f0240100032005,45,0x4cf1a6829f06d6874f04d60fb051c87050f7a3ef00b187dc1cd23f087e38fce009c3a1c7430e851d160a9814986700f9817081748faa0fd03eac6af06360d261a5045880b7054200ec7dd8fb818d61bfc5bb03bb⟩,
⟨619,0x67403500f9067030015208803881800aa04f01d00c0032011,40,0x4e60cf02b00736017e08b81358e941d943b482a10e871d0c3a140de027601180fa41ff82be009c0c0405b8fbb1f7031ac37f8b7607303eac3f4047105260e540e7003d000620dc6f303bb⟩,
⟨702,0x1a807903a01740b805802a4110087,7,0x2f145058c27126624d85370a06⟩,
⟨745,0x1b22ce806a01f20ce06002c4152088038818009e019,23,0x202815302af04d6058c7d506350fd03eac4588003054200ec7dd8fb80dfe1c147de0fc2007a2dd81dd85c2⟩,
⟨1422,0xd9169b44600f907083601ae0ba054822010e048,13,0xbc11c9634c84aa8dcc0de03e5863586ff1c301c147de0fc2⟩,
⟨1473,0x8c43500f0074035c1a20c606002e016e0b1054822010e005,7,0x2b34613819014d627445060f36⟩,
⟨1590,0xdd4e9bb3a210107d83e41c20c003d80dc060020,6,0x75e88d4084638cc71a08e8⟩,
⟨1717,0x6f5f3fd9d10d403a01800b8054824011007b038813c09a04101b80c0032005,28,0x4da09f425603c01dec29ac1fa8626184e10942b006b40d660a9829d05340a5a108c58a012c1d7a3a2c1cc038b1f5e00ec0e683df⟩,
⟨1590,0xd6467444fc2310d403e41d00e106b83441920c005d02a4110071030013c082019,57,0xbcf1c10359c417078b122a2d2859d8caa188429ac6cf0e4b18503e607c909461f1a3e306908fce0d6a29e87da0d341a4618a831b01cd08ee134867d85fa1a0817043a78dad116220dc0018fc51f7e3eec7dc0b760776382451c85c207162c1c15f0e1818d60a847d7803b⟩,
⟨1717,0x3dc0fe07803bc19c0b1,2,0x65f8cc2⟩,
⟨1751,0x1b7cd9087e01f20e106b83241520a5,5,0xe171c8031d06140c36⟩,
⟨1590,0x1b220d403e41ae0ce06002e8152088038818009e019,46,0x70004d21c8034105068a0c14d61b5c7e00e32198c3e407c90d341ea43d3853e06360b1c0e2c58382e90b840af87d78fbf1f763ee063586ff05260e540e70003106e379870c0a390e0a3ef07e1003d16ec0eec150803b⟩,
⟨1590,0xd9106a01f20d70670300152088038818009e019,34,0x61e86b51c2e283471a0f7e1c6a34d07a70dff144826d83758b1d15b618d851c87051f783f084588837054200ec63586ff16ec0eec1ca81ce007a37987048e18⟩,
⟨1831,0x1b230d403e41d00e106c035c1800a905302200e2019,25,0x3fe178a32586610c3d1f1c3e307c88c82147a385c71d8c27185030d853585c2126e31ac70c02a100763af47e70fc7⟩,
⟨1833,0x1b23d3703d01e40e807083601800bb05c01c4060019,5,0x3fe15483af47e70fc7⟩,
⟨1460,0x37579d107c83981c20d806002e816c0b105702a40e20500278104032005,17,0x5b4085a10941c58c800cae32e0583859319343ebc01d83980b843a2c75e8fce⟩,
⟨1460,0x6a01f20d70670300152088038818009e019,37,0x7420d681acc217085508e216d03948e4b1c7634105068c4414181c9c75e8e8b0b843f3849b8fc70c6c3860150803b18d61bfc5bb03bb07300a4c1ca81ce007a000c41b8de6⟩,
⟨619,0x37579d00d403e41e40ce06002c4152088038818009e019,34,0x13582af0f3e1c146968d340e9e3ef06630e1110aa11c46a38635054200ec7dd8fb818d61bfc5bb03bb05260e540e7003d000620dc6f305b40b841f307458fce⟩,
⟨619,0x36461a807c83c819c0c005d02c4152088038818009e019,35,0x29ac6140c421c7632ac3610e0b154e3e3069e8f991ce434bc2168cc607162c1c1358fc71f5e00ec63586ff16ec0eec1cc0293072a073801e8003106e37982da05c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1590,0x6eaf5edac8d4d83e41d00e106482e016208804381800a804f0208080032011,12,0xe9e1e7c58a0d341d1633187e7083700063eec2e107cc⟩,
⟨1839,0x36f9af6d6389f835010007c83a01c20d806a832415208804381e80ac041,12,0x1280341072004770d841e7c69e8d341f7e31ac3dd0e0d⟩,
⟨745,0xd9106a01f20ce06002c4152088038818009e019,56,0x3023a442118edf1d721ba804181b7010210c071988e80e5e3f0031b004e054c0e2c58383e80e0a1f9c1ef83ab071c1ee87de07dc05d22d647e10fc31f5e02dc150803b1f8a3efc63586ff07300a4c1ca81ce007a000c41b8de60b841ef43e60fbb1f702dd81dd85b4⟩,
⟨619,0xd403e41e40ce06002c4152088038818009e019,24,0x85a39c8238072907740e3c1358faf007631ac37f8b7607760e601498395039c00f400188371bcc17087e382e9⟩,
⟨217,0x6a01f20ce06002c4152088038818009e019,53,0x5690a68190c35985ea11b604b02be80d909a40f486820b621788309c6178a6b13a4284453b0f981e781c147c68f8c1f223ef06408e6b19fc399c733026b1d7a3a2c7e70fc705d21708150803b18d61bfc5bb03bb07300a4c1ca81ce007a000c41b8de6⟩,
⟨217,0x3500f90670300152088038818009e019,22,0x56d8b1d057c289053b07051f78284449c8a6e01b220dc150803b18d61bfc5bb03bb072a073801e8de6⟩,
⟨619,0xd483e41d00e106703241600a904401c409e019,61,0xed20dac3adc3bd06e5084621ac53e87e807b40c5c68e0d1b0fb831d00ba8fc7154e355421805b50b6634102ff838b0b4e2b6c6018b1d14483ebc150803b1f8a3efc7dd8fb816ec0eec7988f521e6023a07198e321f243cb06988c6b19023e3c797839805260738637003d1bfa20dc1e40de6⟩,
⟨619,0x6a41f20e807083381600a904401c409e019,39,0x11c42cd043a0c0417fc59389120b4e16a875e88dd11ca16d47e70fc711843f087de070504d60a4c0e7003d1bcc37f45bb03bb054231b801d8e341c6638c87c90f2c1a6220dc1e40c6b⟩,
⟨659,0xd4838419e0ba0580244110087,2,0x4890b24⟩,
⟨673,0x6b2353797606602400b804a02480c0040005,6,0x7678e86015610dc3a782a6⟩,
⟨745,0xd9106441b00b00548280110041,13,0x935191c39a47dd8fb816ec276c63586c10d861aec7868f10⟩,
⟨1460,0x6c8b58fa6e0f006601c20d006782a01400880388168092041,28,0x1d7204407578eb30236136c7d58376077238cc71a082d1bd21ef47e287c802c224b87df88b11bfa20dc1e406c30d761f702de06c1⟩,
⟨1460,0xd9169b81c20cf05802801220880388168092041,20,0x14cc2e605bb0fb21f703eec2da02e91ee43c4c7870f0d149c20dc1e406c10d862c904ba86bb⟩,
⟨1460,0x6c8b4dc0e106782c01220880388168092041,41,0x9ad1a623240635843202723f0075d8eb00e543f3874b0e951d243a600160fc502c223007348fbf1f763ee010303981f641668575028a160218c423f05b40fb837f441b83c81f5e1b0c35d8301⟩,
⟨1460,0x3645a6e070833c16009104401c4092041,56,0x17c2163055387e50e183f286f48deb17ee1d3c7e0082d10580f507e703b91d660d98283011b125c39a426d8f171f763c4c1748f0b1f7006504888910149c3ec83d283e80b340a643f407c20f640eac1c701b90b6822c46fe883707903ebc7e106c306022c904ba86bb⟩,
⟨1461,0xd646a6c32212908003c81c20d8068033c140071034016c092030,29,0xbe10b182a9c3f2870c1bd237ac5fb874f105a20b01ea0f721e2e3c387858fbf07900fa01d5838e1f5e3ee47de0fca1f803f387598fbb⟩,
⟨1461,0x3753ac807903841b00cf05802a014009804b024411c07102d8124082008,65,0x8e417e2183055a03071bbc1ea846e0bf7048c15083f2853a19342a80559074f10b805140a3800a04cc25a42da8fca1f803be87e70fb41d603abc7570ead1d661418081862a01bc0ee41cc00b709b60fa01b307e80f640eac1c7031703723ebc36186bb1aba3efc7dd8fb816ec0f2045885bc0d823ee47de0b24⟩,
⟨496,0x37ac11908002a0082008,2,0x7e701f0⟩,
⟨847,0x36440910448180082028,16,0x3e03a601dc8142069e136c7dc8fbc1f841b0c6ae821012b4256c4ae06bb⟩,
⟨1461,0xd9108243200e106782c01500a004882240e20490208090028008,22,0x5014604cc05843ee09690b6a35747e10837079025744ac8e69116e23007dd8fb816ec256835d86c1⟩,
⟨1590,0x21d06f03601ae0c60600258122029,2,0x5b3051f⟩,
⟨1833,0x7f01fa0f907083541620ad,2,0x7058cab⟩,
⟨1839,0x1bd6dd488743f8140070835417e0b10388104070030,9,0x5690c861acc46e07291788196436086c3⟩,
⟨1839,0xdeb674425211808003841bc0d005882a014009104481c4082029,58,0x2a407eb0d6614e846e0caa151a2a445a887e512c01cbc7da062a07be0e200dc87dc02ea2a9c31b0c4a1f303cd878f8f241ee03dbc7ba082d1aba3ebc41b83c81dee3ab875c8eaf09f825744b18e69116e23007dd8fb816ec256835d88b10b781b047dc8fbc1f843f1c7e70a7e⟩,
⟨1951,0xdeb04a4230100070837c1a00cf05402801300710340124082038,53,0xd2911903e38683860d1ee234102ff882c07942f801ef87750e1811c03ee0575046411781e88b5902ea239035d0de91bd62fdc3fc86c31f5e20dc1e40efa1d5a3ae47778eaf0284357439a08b711803eec7dc0b76116216f03608fb91f783f087e38fce⟩,
⟨1461,0xdeb04a4230100070833c1500a004882240e204902080a4028008,24,0x1e2016d47ba072f105a1e7c592083707903ab827e0103028435747e387340a103eec7dc0b7612b41aec3608fce⟩,
⟨38,0x36441e1070837819c09104481c4082030,64,0xac01618094075f004c213434e00b70ee215a81b303da062e06e43ee0e0d02ea3e3855386361ee23dbc7d78fb912ba258c7df88b71180352436185011d6205080f008b10420040c7348ed21d5a3bbc7578fca1f803f38759811b069e0f206ae8fbb1bcc1c383b90fb80e0a2dd84ad06c11f783f084ae06bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1692,0x369db22102878029814807083781500a004c01c40d004f0248104032008,29,0x75f0d8c21341ed01f40f4e05141cf07f30e9e012c4170827105a0ee46ae8fb91f783f087df88c0079035243618fbb1f702dd8360870e⟩,
⟨38,0x36440e106f03381500a004882240e2041,62,0x4650d460c4c1ef04138f8c0d681acc47406360a3e15a81b1834d06cc1a700130faf12ba258c7df87c81a921b0c2de0fb90a0205080f008b10420040c7348ef41d5a3b3c7570ec71d623bbc7578fca1f803f38759811b069e0f206ae8fbb1bcc1c383b90fb80e0a2dd84ad06c11f783f084ae06bb⟩,
⟨1839,0x1b22ce884601c20df04c01c409e04902080c0052018,27,0x46870a056a06c60d341b30faf1f723ef07e10fbf116e23002808eef1d5e3f287e00fce1d66046c6ae8fbb1f702dd8360870e⟩,
⟨1951,0x1b22d63852013006803001680a004f0248064010005,5,0x39e008205843ee08c0⟩,
⟨1839,0x1b22070837c19c0a804882240e2041,78,0x7b808121e3a23285488d4604cc2f6c361000a0fca2d640a38e530f7823705fe0e14109a21b4359811a0ee215a814c83df07b406e43cf83b9016e1cbc3fc8faf06023efc45b88c00f90352436185bc1f721404757014203c022c410801031cd23b487568ec71d623bbc7578fca1f803f38759811b069e0f206ae8fbb1bcc1c383b90fb80e0a2dd84ad06c11f783f084ae06bb⟩,
⟨38,0xd91038419c0a804882240e2041,28,0xf3e0a6414500260e5e1c383b90faf1f720c041080fbb1f7014047638eb102361c145bb095a0d823ef07e1095c0d760d3c1e40d5d⟩,
⟨1839,0x6c881c209104481c4082019,34,0xb087dc00580a6423f05b5077202dc3618faf1f720c04013095b03c022c410801031cd23eec7dc0eb302361c145bb095a0d823ef07e1095c0d760d3c1e40d5d⟩,
⟨38,0x36440e104882240e2041,41,0x1101c6638d02da80ba02c21f7014503660e5e3ae47578eb303c0009808d85bc11621b0c7d78fb9060208404ad87051f783f084ae0e69116e23007dd8fb816ec256835d86c102060d3c1e40d5d⟩,
⟨1461,0x6c881c20cf0488224082018,39,0x4482830e30105a3dbc31b0de90f7a16803ee0fab05140d341b303761aba3ebc7dc830112ba258c3828fbc1f8425703e4095b1a921b0c7dd8fb816ec256835d86c1069e0f200130b24⟩,
⟨1839,0x6c881c20cf04882240b4041,46,0xf80219005616b023f0af2105a220c78d8f6f16ca2da831b051f1bd20e783dd07bd02c21f706ae821012ba258c382895c1cd21f206a48fbb1f702dd84ad06c109f80d3c59203b90b6a3ee47de0fc207901b0c4ad86bb⟩,
⟨1962,0xd9107841c20cf04882240d0041,45,0xcc9193433a84d18e571f9c0a60759811202723574382895c1f763ee05bb095a0d820d3c0130b24077216d41e406c303721ec83f40299060216904ad86bb07d00eac1c7072f1f5e3ee47de0fc21e203dd07c28f72⟩,
⟨1962,0x6c883c20e10678244112041,39,0x332464d0cea13460a6028308830f543e147880f721ee81c144ae0fbb1f702dd84ad06c1069e2c901dc85b507901b0c4ad86bb0f641fa014c830107d00eac1c7072f1f5e3ee47de0fc2⟩,
⟨1461,0x36440e10678244112041,28,0x17c02d643f28de917ee20b441607aa05321cbc1dc85b516483ebc7dc8fbc1f840c044ad83c81a921b0c7dd8fb816ec256835d86c1⟩,
⟨484,0x6c883c010007083541a00a004882240b6041,45,0xaa8134625a87828f0d180c0a606a101e4044017fc23b88ca17c020487068faf06020840382895c1f7e39a41a780261bcc16d44160d490d863eec7dc0b7612b41b041e407b207be1fa02d20fb91f783f084ad86bb⟩,
⟨484,0x36441e008003841a00a004882240b6041,39,0x25a878682981a8408802ff8477119426945ee87e5104807902d207e807be1ec87d78fb90602256c3828fbc1f8425701a780261bcc16d44160d490d863eec7dc0b7612b41aec36083c8⟩,
⟨1839,0x3753ac8d4d83841ba09d02c015409e04902200a4028008,13,0x7b9063423707620ec903ea142018c874f17ca2f747dd87f3⟩,
⟨1962,0x11908002a0082008,2,0xf80e98⟩,
⟨1839,0x3753ac808c03841ba09e04c015409e04902080a4032008,13,0x4700e5e00b01cf0faf1f723ef07dc0b760d82051805d0d5d⟩,
⟨1701,0x34dc0fe07e02a013007203401700a004f026812408804101800a4030008,20,0xec01a9435c085211b8239036c8eb21d5c3acc0ec8360116e3eec7dc0b760d8213f00818d5d⟩,
⟨484,0x36441e008003841be0d00500244112041,50,0x20a0db511ca1420352874f0f222f945ee840506ae0dc41bb072f1c282fe80a307bd02c21f700f207f310583ebc7dc87051f7822dc46007c81a921b0c7dd84fc069e0f203b905b51f702dd83608fc202841ea84ad82101aba25684ae06bb⟩,
⟨1701,0x6c8b3a20e10688244112041,30,0x3cf83570b483b240890fce0a0c229c59307921aba3ee4108095b0e0a3ef04ae0fbf1f760d3c1e400260ee416d47dc0b7612b41aec3608fc2⟩,
⟨1839,0x37afb220c8034014009104481a00c0041,25,0x1204cc05843ee096a0b48170801c0eb31f7208404ad87051f783f084ae0fbb1f702dd84ad06bb0d82040c1a78d5d⟩,
⟨1963,0x3755b22ce88784230100070837c1a00980380104052010,30,0x14d07dc19d405d468085251a0e386c69b8e57114e35747d78fb91f783f087df8d490d863eec7dc0b760d823dd07c40f6f1f1c3dc47c28f72⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨484,0xd9104001c20df0500244112041,48,0x53433a83ee0d0102ea341c2928c7d1c361418441872f1f9c1eac7c28f8e1f103c407b90f701ee23dbc7ba01e41f5e3ee418087051f783f086a486c31f763ee05bb06c1069e0f2001306a502841ea84ad82101aba25684ae06bb⟩,
⟨1963,0x6b1f37427e118888443a1f80f804001f20e106c03541a006902d8124052010,11,0x39105a18cea11942d5014d0c7d1c36141844183df⟩,
⟨484,0x6c882000e10500244112041,57,0xe441686386c67508ca16a8395c14d0d371f9c044839787ab0b480f7c3ee0b5902ea3e147c706361e203dc87b80f711ede3dd041681e40d4a05083d50d5d1f5e3ee4180821012ba258c4ad87051f783f084ae0d490d863eec7dc0b7612b41aec360834f079000986f305b5⟩,
⟨1461,0x364410107083201500980380104052008,22,0x2d0014202240d340f00506077238c03618faf1f721c147de0fc21cd23eec7dc0b760d820f200818d5d⟩,
⟨38,0x1b220708244112041,28,0x2c21f700160299051411f80f207aa0b6a00981a783c81aba3ebc7dc83010420256c3828fbc1f8425707dd8fb816ec256835d86c1⟩,
⟨484,0xd3683c01900700248104060029,5,0x1120a0c35747dd8fb8⟩,
⟨847,0xd646a6f3a210007b03c81e20d706803181740b0054024411c08c03401840b00490220104074008,37,0xc94152e33246170d4f0ed435307090f821f1c339066d8cd019ba378472587720e9e217c7e501f50080218872b8fc01d8e07b87e70eb11d6604e43618d5d1f723ef07df8fbb⟩,
⟨847,0xd6467442000f207883801ae0d006403181600a804c024411c08c03901840b004402080a4028008,46,0x1a5841001ee0980212813c0a98075c09a0d071a983e3c6760e72109e00247568eb7085621240f784ff0a0414202800883069e1b0c7dd8fb808f013f0081812406ae0d3407507aa0e0a2dd86ae8faf1f723ef028f86c1⟩,
⟨1461,0x1b2206402a01300710308104052008,23,0x7f41b30ec701d43f3875881e00d58046c45887051cd23eec7dc07d31f5e3ee47de0fc216ec1b040818d5d⟩,
⟨1701,0x1ba9d3704041900a804c01c00c204902080a4030008,22,0x75c845e1d5e23900ee0e6203dc079022f85a01f560d341bb06c31f5e2dd823c06c109f8040c6ae88e8⟩,
⟨235,0xdd4e9b82020c805402600e00610248104052008,17,0x4ec079610c075d8e611d283a5807580ea0d4a23a03618d5d16ec11e036084fc⟩,
⟨1032,0x34dd9d10a0026010004101c00c0040018,6,0x1a583f5081010983608faf⟩,
⟨47,0x35919d108e04001e40f1070035c1900c6054026012208e03901840b005502080a403a008,28,0x69e2c3c591853a04cc1d3c037023c07f200bc7dc047802063ed03150124069a03a83d50faf1f7205183828b760d823ef005d0d5d⟩,
⟨1701,0x3591a9b04e824411a07203081600920440148050010005,9,0x400a043b103a7800900142a801330103⟩,
⟨1839,0x34dd9d107882e8162091,3,0x32685880b0f⟩,
⟨47,0x364420c0488224082029,54,0x22904150f761dc85918b250f240d3c352834e069600bc7720ea01f58258c4ac8e690f9011e01b1814601741e981b3072f03c80d5c07501240fa63ebc0a107aa01d616d441e8026116e23007dd8fb80e0a2dd8360895b042035744ad095c0d763ee47de0fc2⟩,
⟨47,0x1b220488224082029,32,0x109e13fc0ee00381d5e00bc1ab80ea02841ea807585b5020613f06ae8fb90420256c3828fbc1f84257045b88c0107a00987dd8fb816ec256835d86c1⟩,
⟨38,0xd910244112041,44,0xbfe1c4c21d88e411b8398873081f603fa3b180f70fce028c1ea874a8e980f4c05083f404db005e11e03e9883d004c22dc4600fbf1f761c147dc0b7612b8256c4ad02100d821b0c35d8d5d1f5e3ee47de0fc2⟩,
⟨47,0x36440a804c0124082028,39,0x17fc389843b11c823700fb0e621cc207b80fe83b91d8c07c07e70146040c0ec474a8e980f4c0dd823881420fd03eac26d86c31aba3ee47de0fc20e683efc45b88c01f763ee05bb06c1⟩,
⟨496,0x6ea76439d008c84041e206102c0124082020,12,0xbfe1c4c21d88e408ac23707310e6111d01b043618e98⟩,
⟨496,0xd9167401520980488184092041,51,0x7c40a2870b0db61d3c3de8de11a5607f80f80f8f1e5e392c58489b110be3f280fe886219203f0076301ee1f9c081874a8e980fb80dd80a107e81f561aec6ae8fbf1cd222dc4600fbb1f7031ac36187d31f5e1cd05bb04781f723ef07e106c1⟩,
⟨510,0x3753ac8d4d84642000f105482440c20580248104040008,29,0x4530eb81c2c356874f11b8378472481fe161226c435d8c6b07903b1874a8ee41d28392c42f886203dc3efc7e50fc01f9c3a607dd86c3⟩,
⟨510,0x1ba9d6469b423210005482440c20580248104040008,15,0xf380fe88a703fc3b907630fce1d283a5474c07341f7e3eec7dc03c8⟩,
⟨1701,0xd6384001e40f0073035c1740b005482200e0041,11,0x3e3c6958f2f1c960af844f88980d763efc63586c3⟩,
⟨1701,0x358fa6ece884001e40f006b82e81600a904401c80c205a02c015809204402080e8040008,26,0x1e4840308aa15d011904351dca3bc475e0ee11d8c3b1c7640ec31f9c07d80f5059a0e501c4435586a510ea07b436083c8⟩,
⟨510,0x1b2208002a41300910308124082008,60,0x8121ac42028ee80ee439404b881ef141430f84830a0d10ea38d47258d4a1a562dbc6d28e131f1e34c47988f2f1e580af864506a5028c0d8c3ce834d06cc0dd81b6837402d403a80ff06bb1aba009873488b711803eec7dc0c6b0d860f203e98faf0e682dd823c0fb91f783f0836081f0⟩,
⟨1701,0x364423008c03f81f80f105482601000660308124082008,33,0x70d089e1dc85050e17141a21ac46c88dd02a23ba00f786bb116e23001e404780f3a05a81b183661f5e3ee47de0fc201d435747dd8fb816ec1b0464506c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1604,0x6f5f64411807882a41300910308124082008,53,0x4390c8817fc3a787150e1623640fb01511d923af445b88c00fa61cd023c01f0028c1e740b503661f6818a81a68f2d179e3e4879606a51e620af86450c6b1cd23eec7dc0b760d8200981b6837401d435747d78fb91f783f0835d8e621cc21b0c47401fe⟩,
⟨1604,0x364411807882a41300910308124082008,50,0x2ff8715087407d875c831f06361ee43d988e411b819103528bcf1f243cc479602be1cc4398464506bb004c39a445b88c018d61b0c3e9873408f023a00ff037406da051805d079d02d43eec7dc0b760d820d980750faf1f723ef07e10d5d⟩,
⟨1027,0xdd569bb4db9d107802000e406102d01600ac04902080e8040008,27,0xf2420184550ad408c821a8ee51de23af07708ec61d8e3b20761859a0e223f280fe8882114e3f0036087341f7e3eec7dc03c8⟩,
⟨1027,0x1b2208c02a41300910308124082008,63,0x1e545600f5b06e22ab87960a45149829346298935057c28ec4ba874f113e22603b907750e161c44386879211ba07d80a88ec91f9c100c43a81ed0c8805181b1879d069a0d981b6837402d403a835d8d5d004c3efc73488c01f763ee063586c30fa63ebc39a0b7608f03ee47de0fc20d8207c047401fe⟩,
⟨510,0xd9102a41300910308124082008,52,0x11c21b503ba81f60088113438985ff11c810ec46e0c151cc439845848c281c9607f47200fca079e21d46480fc01dc83b180f70fce1d283a5474c040311d007f83618d5d1f7e39a445b88c01f763ee01e407d31f5e1cd05bb04781f723ef07e106c1⟩,
⟨251,0x37adba9cd208c032011c07903c41d00cf05802601220880308174082018,17,0xe6119ba237007d83fc069c1e34522891b164a25d436186bb1aba3ee05bb06c1⟩,
⟨251,0x1bd6d9108c032016008e03c41d00b004c024410006102e8124082018,25,0x3f90f3a0d2c22304090ee403ec7d600261cd222dc4600fbb1f700f203e9873416ec11e036083661f5e3ee47de0fc2⟩,
⟨251,0x37adb2211806402c011c07883a016009804882000c2049020806002800c,24,0x12ea29303a78772069c1c2c386823c08a603ec35d8fac004c3ee01e407d31f5e1cd05bb04781f723ef07e106c1⟩,
⟨1027,0x1b2208c83c41520980488184092041,63,0x335c6cd8e3e179a2ddc4648e531a5634106a50e7211ce189846e08e41a621ab435708e801f61cd045b88c0079001440268366069a3bd07490e9f1d263b9074a09351e623d907980f8f1e5e0af86480fce1d303efc63586c31cd23eec7dc0b760d8200981b6837400a607f86ae8faf1f723ef07e106bb⟩,
⟨1027,0xd9104641520980488184092041,40,0xdc606282b5056f0d88166838886ab0f5e2208453816308063f287e00ec61de03afc7e70e951d243a607df8fbb1f701f4c39a0b760d8207c002c0366069a014c0ff0d5d1f5e3ee47de0fc2⟩,
⟨1604,0xcdd05c413008003081600aa05002080c0040018,12,0x6960f241fc843508aa114c75e0ee61de43bc436083c8⟩,
⟨1701,0x10e83d81dc0e80738318152087,2,0x61f0a0d⟩,
⟨1748,0x6f5b753ac8d4de9033a221d06b824411008703881bc09c028,10,0x2b188e4096837a85b8076a147625d43b9088b⟩,
⟨1604,0x37adba9d6467441e40f006b82a413009104401840b00550248104050018,32,0xad41b502b786441e58166838886ab057c3f2844108a719203f007e706bb0e683efc7dd8fb816ec31ac36184780d820db43150374069a3ebc7dc8fbc⟩,
⟨1748,0x6f5f4dd9d104c01c40c205802a8124082018,16,0x6960f241fc843508aa114c2cd07110d560f2023c06c1069a3ebc75e8ee8⟩,
⟨1963,0x66e82c009804001fc0c205802a8140040018,6,0x1a5841907f2115422983c8⟩,
⟨496,0xd9103c01300910308124082028,62,0x40d8371031e293048e8a3b12ea1d3c3b90a530e161c343c907ab11ca39f44740d2b1f1e39c87978f301e58237449a82be114e226036a01511dd0191035d80261f7e39a445b88c018d61b0c3e9873408f007c01ba036d02ca0d8c20183661f5e3ee47de0fc200a607f80178d5d1f763ee05bb06c1⟩,
⟨1604,0x7e01fa0f907883a01ae0b8,3,0x34ac7308e72⟩,
⟨2130,0x1babd9103f013006102d0154092005,3,0x54446e8fce⟩,
⟨251,0x1b2211806401e20e8058026012207d0308154092044020806002800c,18,0x7d8ea31dc60c7418d07b90f66053c3568d5d0fa63ebc7dc8fbc1f841cd05bb06c1⟩,
⟨797,0x37af9ba04c02000c205c02c0154092041010006002800c,11,0xf241a58443089008f00a706c11aba3a9075e8ee8⟩,
⟨797,0x1bd7d9108743200f1058026012208003081580aa049020806002800c,28,0x12ea29143b9078d0812294c1a7034b16460fe43dd831d0d763eb00130fb807901f4c39a0b7608f01b041ba0faf1f723ef07e10ee8⟩,
⟨251,0x6c881300910308124082028,52,0x1ca030f85068e351c96369470c8d2b1a621ac4474031d11b803ec3220f8f1e623cbc79602be127632280f8036302ca05a8201836606da0dd00298058009a01440ff06bb1aba3ebc7dc8fbc1f84009873488b711803eec7dc0b760d8231ac01786c3⟩,
⟨496,0x10007903a01c20ba05802a4110041,5,0xd10057c1aec63586c3⟩,
⟨510,0xd6383c81c20d806b82e81600a904402040f8041,15,0x38646a30e7211ca3e3046e86b4191a324044d01f011d03efc63586c3⟩,
⟨797,0x6b1f4dd9d107903a41c20d806b82a410007c027812408203a,16,0x1c3235187198e720b043e3046e870e0b343234648089a11063efc63586c3⟩,
⟨797,0x1ba9d3769b73a20f207083601ae0ba05802a411007c027812408203a,22,0x77988dc0aea166846c8882114e237471a0e301a5807c015f031d03fc1aec39a0fbf1f763ee063586c3⟩,
⟨1027,0x4fc0fc07903a01c20d806b83501740b00548244110041,20,0x1c6a29b435f8d1413a2283068204d2179e2c886f98f921c68244879601f0057c1aec63586c3⟩,
⟨797,0x36440e106c03501520980488124082018,43,0x1d3c2c006b316442640387059a1c6c324044d0c86190e220c20188e2063a1dc86f3091a05d23eac145034d06ec0db41ba06c30d763ebc7dc8fbc1f840c040130fbf1cd222dc4600b591f763ee05bb06c1⟩,
⟨2133,0x36440e105802a41220710300124082019,6,0x1e85b41f723ef07e10026⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1027,0x7903a01c20d806b83501740b00548244110041,8,0x80637986960293057c1aec63586c3⟩,
⟨2159,0x1b2205802a41300910300154092041,39,0x344021908921d763f3874b0e98005611c02d603ba071e100c44d08550d7635747d78fb91f783f080130e69116e230063586c316b20e60103039e063a1ee841e8fbb1f702dd83608837⟩,
⟨2185,0x6f5b7539ba0a003c81ca0e106c03501760a904c0104070030,15,0x10c863484701bfe0ee81c78c6b0d8632407e70fbf1f763ee05bb06c1⟩,
⟨377,0xd9102a41300910300154092041,46,0x2190c6908e22c14583888910be21880bc8fca110432407e00ebb1f9c3a5874c03a316121708437839e040c0e6018e81460f5e1ee86ae8faf1f723ef07e107341f7e39a445b88c018d61b0c41b883d1f763ee05bb06c1⟩,
⟨251,0x36440980488124082028,62,0x2ac052d0fec159c2a28efe0bfe1fb046e8fce09a41d3c47288a7023c2c887c90e341c6023a069609121e5837980f802be123422681748855160e0fa01b302990fd00f7c1d5838e07100c5c0dc87a702f220f441b80fb18d600bc7348fbf1f763ee05bb06c10d861aec7d78fb91f783f081808026⟩,
⟨377,0xda76c874dd9d10b802000e20680278124074030,2,0x2b5070e⟩,
⟨797,0x1b4ed90eb235379d110e87b839c17007f03c01c20d705702a412c091044021c1000710340124074030,11,0x3300483076e147637a44ba877202f216447dc8fbc⟩,
⟨797,0xd916b1c1c20a90488124082028,62,0x2b30ebc11c823707790ef3063a27347e507bd1104229c7e007dc0ace1f942ee03e107740e3c3198bc41f7038cc71a08e8160e2c0858204d416122bac3e605c218fc24fc3608faf1f723ef07e107341f7e22dc4600f121e2c3d707bf892d1cd22eac79b8f111e5e3c504970aea0d76009807d86c3⟩,
⟨931,0x87437c1b00c803c01c20d806b83401740b705882b81500990488220082036,13,0xb640be825ec4bc8a4415562e3c36086c315d43cdc4e686bb⟩,
⟨931,0x1a6e10e86f836019007d03841b00d705882a0132091044010406c028,16,0xbd6330462203a31a282c9c25d05ff0d863cdc55204d31a6a136c4e686bb⟩,
⟨1349,0x37adba9d646b1f4da21d07f03f01f40f006c035c12c080024810406e030,31,0x2d9051d8d040ff21dc838c060c0aea162842e0ef002b23be875d0eb81d6e15987e50882114e3f0047208dc1f9c1b0436186bb1aba1cd07df8fb8⟩,
⟨1902,0x6f5f755ac8d63ea6f3a019e070835c14009604001f40e204902080e0060021,20,0x156c2fe84bc0772080e15d01e3065910b815a40ad06430d821aec6ae8fbf1d7a3bcc7e50fc0⟩,
⟨1902,0x1ba9d646b1c43a1fa0df06c033c19008083841b00d705882a01320910440124082028,39,0x2aac25989030a841dc82b485750c0e23643b704211104229c7798ebd0ace151430003a31c6438cc71a08e80d821b0c39a0fbf15d43ee026e8fb40b84134c69a84db1f723ef04e686bb⟩,
⟨2038,0x1b4ed90eb235362300f006682e010007903841b00d705d028012208003881a00c0030,7,0x1dc82bd8de90e9e20b440e8591⟩,
⟨2133,0x1ba908003841be0d806b82e814009904402040e2041,7,0x39c835b09261c28385436186bb⟩,
⟨2159,0x10e87e03c010007d03c81c20de06c035c1a80a004b02440c0041,8,0x1a24392c6820e35164e1afc41686c3⟩,
⟨2185,0xdd4eb2358fa9b08003c01c20df06c035c1740a004c82200f806802b0124082030,16,0x1de61ef02ba86b4114e236446e8e72124c1dc870a0e151bd21b0c35d8fbf⟩,
⟨2282,0x10e87e02000f207083781b00d706a02c415009904882200c0041,19,0x3100622018c1b4e2ed85cb0e4b1c6a2b2435f882d1aba3dc44968aea0d863ca44e686bb⟩,
⟨1902,0xd916b1c1620910300124082028,69,0xbe8198227b86820c4809a438d45718bcf1c962d606b788e2078a2f004930de6111238505fd0e151bd223a84418d300edc1ee83de879d09a61f302e106c1116e23004948b981e2c3c8478c8f1e1e663cf87c9892d1cd22eac79b8f111f203c544970aea0d76009807d86c31f7013745520d350fb81fa026d831d107a3ee47de0fc2⟩,
⟨2185,0x43a10007903a41c20df06c035c1a20ba04c8244110041,22,0xc60c48153838d45460e4b16b035bc1e289261be22fe870a8da61aba3c6478f092d15d41b0c4e686bb⟩,
⟨2185,0x46021d0fc04001e40e106c035c1a80d105d02c015009904882200c0041,30,0x620090812e224501e28be5179e369c70c8bb6172c392c71a886f0d7e20404448d3012522e607828f191ee23e4c4968aea0d863ca44e686bb⟩,
⟨2288,0x6ea7591ac7d3688741fc0fc07d03c01b00d704b020009204101f00f006e030,5,0xebd0ad215143608600⟩,
⟨1176,0x1ba9dbf6b2358fa6dcfee74043a19e0c806301fc0fc07d03c01cc0de06c035c1600a8050027c12c09104702201000680248118082037,25,0x610093021b44728fce1154229c24f05580b7823c02a703f50cb224501f48ab607c6106c36086bb1f7e34d47dc8fbc⟩,
⟨1176,0xd916b1c12206002b0124082028,78,0x30a8ab9166a13605388af616980f1424c0a431868373c441897b14221b945d20e4b16c834506f28e351a0817fc35f82a01be638c87198e3411d022244e687ba0f7a1e7445b88b511803c447890f161e423c1478c8f7c1efe3e4c4968f901e2a24b826e84dc15481f703f40988054624a457506bb17302eac7348026164c0aac3b7030109b60c747dc8fbc1f8403ec361883d⟩,
⟨2288,0x34dc22110e87e833c19a0c804041e80e106c03581aa0d106402c01500990488220082028,37,0x4d812e42f641e2818c166a26686d106140c2c35f07228925139836486c98c301a0817fc5cd02a01be437cc7190d5d17301b0c5750f4c1e922a904c406bb0546136c1808b4e⟩,
⟨797,0x6c8b58e0910300124082028,60,0x188e310055b090812e2272c48a03c517c037c45cd0e4f1b262e246d08d3011e035543d607cd0f5e1260151898805561db83ee07e81548136c18e8f901e923d307948f931e323c147908f161e2a3c48788892d125224b8575083d0d763ee47de0fc20602009839a0b981cd22eac36180fb⟩,
⟨1176,0x1b22d63866420009102b8124082028,43,0x53036d8ec910da3f383c908aa176a393c1558e54110634a426d8d301f2024f478b0f150d7635747dc8fbc1f840c040130b981f7e2eac36188b51cd223001e4084301f61f3038e831d0f581ebc3ee07c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1176,0x1b22d63887420009102b8124082028,22,0x3600c8d09b60aa84df04980d763ee47de0fc206022e607348bab0d861f305a707ac0f5e1f703e100fb⟩,
⟨1902,0x6c875919d110e86601e80e806c02a4132094048822010006102b8124082020,49,0x76f0ff22ca07220455088c229c6410c281dcc3f387c78b351d763af438a8f2f1e5a10bc30f0d0414dc16b01f083bf177427304bb09d213a02ba45738ae514ba26f836086bb1f723ef05cc06c30790210c78b8f5b0f981c747dc0fb2⟩,
⟨2288,0x3320f205802a4110041,5,0xf2f127e3c5036186bb⟩,
⟨1902,0xd90eb2043a0f4079036015209904a0244110080030815c092041,13,0x2aa0edc26f84780469191a1aec7dc8fbc06022e6036187cc⟩,
⟨1223,0x6ea7643ac8d4d86402020f7068828012208803801840ae04902080a004001f,37,0x4c70d881a7832486d800b01d3c46e077200942c8c730891b0828229c7628ee91dee3be84720fce1dc83b8c7710ee808aa105c35d8d5d07901f3038e88e80f24232073a06c3⟩,
⟨1732,0x1ac8d4de7401b00b004c824410006102c014008201e,11,0x1d3c4c000f1080e0fa435d8d5d07900aa8180846b⟩,
⟨1176,0xd916b1c43a09102b8124082028,48,0x176a3f3872b0ee81a78115426384170d883e443c9092915c80aac23582aa15483ee026d84dd0edc23a024c0b4e1c1a1eb03ee071d0f981ebc3e106bb1f723ef07e10301004c2e607df8e69116e23005d586c30790210c18e80fb⟩,
⟨1223,0xd916a6f3a01900b003441600a0048822010e08003081600ac020,7,0x1fdc3dd845508a63f081e40792⟩,
⟨1732,0x21d0fc03f81ec0f207403801b00d70670278132041,7,0x28f471a8b5e17481b0c4e686bb⟩,
⟨1902,0x6c8b58e101058028012208002b0124082028,41,0xb60f721d3c46e0b231cc2229c7e70ee31dd0131c05d079d0fa00aac23587e81f70136c26e88f0125224b835d8d5d1f723ef07e10301004c1cd05cc0fbf1cd222dc4600bab0d86210c18e80fb⟩,
⟨795,0x3645ac710e84041600910400124082028,46,0x18d87b90f66237073088a71f9c3ae475e80ba028c108c2ee079d0fa016b01f083c40fca136c7d90ae915ce2b94155047e0edc1b0436186bb1aba3ebc7dc8fbc1f840c0439a0fbf116e2300421831d01f63cdc78b8498⟩,
⟨1902,0x10e84001e40d805802a4132041,3,0x1b0064686c3⟩,
⟨795,0x1b22d6388741600910400124082028,35,0x2ed47e70e541dd034c026389290fa02b90155846b05541fa05520fb809b613743b7031b0d763ee47de0fc20602009839a0b981f7e39a45d586c301f60f2018e8498⟩,
⟨795,0xd916b1c43a0b00488124082028,35,0x24987390e1911ba23945da8e540f7a34c03ee0ae405541fa055204db0edc1ab435708e806361aec7dc8fbc1f840c040130b981f7e39a45d586c301f60f2018e8498⟩,
⟨1902,0x1b22d63e7402000e0058826412207e03e0158082028,22,0x4930e721c3223744728bb50f7a134c3ee02aa1a6a1fa055206bb1f723ef07e10301004c3efc5d586c3⟩,
⟨1711,0xd916b1c43a10005882641220810308158082028,37,0xddf10881ee86ad0bc81ce438d47cc0f670f3a237447286af1f1a1f945da88d7077e0ee81c78b09191a2c1c26d876e0d5a1ab87d78fb91f783f085cc0fbf1cd22eac36183c8⟩,
⟨1500,0xd63e9bb3a21b607902c41320910400184082028,16,0x1d7a108c7e705dc176a0f841e20b0908d22c1c26d86c10d763efc1e405c2⟩,
⟨1711,0xd916b1c43a1000488124082028,40,0x172c39c825d08dd0842053c75e8fce176a1ef47c884d30f3a1f403ee0ae415d611ac69a87e8154817703578d5d1f723ef07e107341f7e39a45d586c301f60f2018e8f370930170826a031b⟩,
⟨795,0x6c8b58e21d0488124082028,41,0x41407d2239407d0e7d0c3a237420e8435029e3af47e70bb509a61e743e80aeb08d634d43f405dc11d01abc26a05c20636126079b86c11aba3ee47de0fc20e683efc7348bab0d8603ec1e4031d⟩,
⟨1176,0x3757af4d63e9bb3a21f807402e016206102080e006e020,12,0x1a5623a073907bd084610ac3e605c20d821b0c75e8fce⟩,
⟨795,0x3645ac70488124082028,39,0x23a022006c01358126075e85fa0c3c3f384f987dc112422683f284db15ce2b94155047e125c3e307960f110636210c18e8bab1cd21b0435d8faf1f723ef07e10301004c2e6007d86c3⟩,
⟨797,0x35e9ac610e02c01520990488220092041,49,0x7580f42114836c06e10eea05302690ee81d92399c7e707920ea2227c4538cfd08f6210c5270a4d19143218643888317462eb441b87d71a082b1c4ee0a6613d627547960f111e161b0435d8d5d17301b0c31482aa1f643ee07dd8301⟩,
⟨1176,0x6b184cc16007d03300c205802a814008e020,6,0x22906e10eb013483a883c8⟩,
⟨1176,0x3757ac613304001e60bc058028012208e04401840b0055024811c040005,10,0x7cc0f0c11b6293424c014f1dd03f3838a8e67⟩,
⟨1176,0x3757af4d6309982000f305e02c014009104702200c2058024811c040005,16,0x1f303c3046d8a4d09a411503ba86df0db01e8c24c03c81dd03f3838a8e67⟩,
⟨1711,0x21d0d402f41740b805802a41400990488238110087,8,0x14862ab07870c421e2829a84ec0c2f⟩,
⟨1176,0xdd5ec8b58c26607983a41780b0054828012208e0308160092041,26,0x2690a4d0dc20ba422a8e1f11d012600a606c31aba00983ee07e81f640f2023d8fb81f761b047648ee81f9c220c38a8e67⟩,
⟨1820,0x1af407981840b2049,5,0x7a10e381c747060e18⟩,
⟨1176,0x1babd916b184cc0e905802a41320910470184092041,31,0xfc007c8a710e98290c4c80f0f1e5c3cc035784980d7635745cc01871f560aa81808ea41f9c399c38e0c8d063a009836187dc0fd03ec87dc0fbb⟩,
⟨1176,0xdd5ec8b58c0e905b02c01520990488184092041,28,0x166a2f645a60c271e5a0f1464d8ac712e225c824c0e65191a1aec5cc06c30c523c5c6820cf8030e0c743ee07e81f643ee07dd8026⟩,
⟨1176,0xdd5ec8816c0910308124082028,43,0x105c3d183e90eb003e43a6045508b4399c3eb879214ce299847404cb161a24c435f04981a081aec6ae802617301b0c0c384dd09a80aa818080fb0fb81fa07d903c808f63ee07dd831b0d823a907740fce⟩,
⟨1227,0xd1f087418c0ba05b82c01520a004c8244110041,12,0x1e5e2b1c78a018c12f835745cc06c31e2e273050606bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1176,0x6eaf6440910308124082028,42,0xa608830e3824c4478092016980fc007c8751149a25ec37284cb0f24264078689d609303b247520fce0d7635745cc06c30c52061c7d582aa06020c743ee07e81f64135026e8fb81f760c6c07d8026⟩,
⟨1176,0x36440910308124082028,35,0x26104488e6d1cce394845f0ba314ce299858689311136224c24c08430d761cd05cc06c3030e0aa81808f171e980c743ee07e81f64135026e8fb81f760c6c07d8026⟩,
⟨251,0x1b220488124082028,34,0x2658da21a082620150083a1cce394870c08f005d2299841b84981e980c743ee02aa0fd0135026e81870c523ec87dc0fbb06362e6007d87340d861aec1808026⟩,
⟨745,0x1b22ce802c01520990488180090041,15,0x341015007041074399c47802e914cc0aa835d8301004c20dc63586c3⟩,
⟨745,0xd9102c01520990488180090041,11,0x2e4037586ff0e0a3ec817486c30d763ef07e10837⟩,
⟨745,0x6c881600a90488180090041,14,0x41e8b1d14483eec3828fb816ec0ba436086c30d763ef07e10837⟩,
⟨745,0x36440b00488180082028,19,0x24704a88b01163a20f47348fbb0e0a3ee026d84dd05d21b0c35d8fb91f783f0801300fb⟩,
⟨795,0x10007403841ae0c905002440c0041,11,0x20a87b90f901ea23d484db06c3106e2c7451c86bb⟩,
⟨1176,0x36440a80488180082028,43,0x2c682168f72113a13886e2031b07301ee81bb0b7508e21e74572080916021fa05520fab1060136c3608fb9106e17083e60fbf1e36254458e883d0d8600987348fbb1f701c1426a02e91f783f0807d86bb⟩,
⟨745,0x1b220488180082028,49,0xa6b0dae28347e00e35198c34d07a7094608e00db44db0dff121628e43dd07bd0f3a1f703f283ba071e2c1437f8c6b09303cc478b0951163a20f47348fbf1f761c147dc04d40f98170817488370d861aec7d78fb91f783f0801300fb⟩,
⟨1176,0x1ac7d3708c41b00d706482ec1520980440200082020,26,0x61b0c8214d6385c5068e3e1f9c3af41c18946073037fc1ba05ac15480ee81c786c11f5e31ac63c06c31c1228e435d8f31⟩,
⟨1176,0x358fa6e11883c81b00d706482a41300910440200082020,8,0x57c2c1424c0f310d7631ac63c06c3⟩,
⟨1227,0x1b22d6383441920b605882a413009104001840b4041,20,0x1dcc3aec22e042e075c0e60583836d0b840f2023c0fb91f783f087dc0b760d820f9058f8d04⟩,
⟨1227,0x3645ac7080835c1920a904c0244082028,59,0x32504b90a9414862a8c3c58b49166a33e07970f301e5a3cb050f093609960f7c6b803e408ee2c7c6bf0d041c3234445e08d9e1bcc30a07258a7a137225104aa89ba0de03e947c88f53093023a001300fb079031ac63c0e6917701b0c5bb04781f723ef07e106c105d2382451c86bb⟩,
⟨1176,0x1b22d63835c1920a904c0244082028,37,0xd040b82236050f88a711541ab435706ab1636379824c0a7c137226dc6988dcc1a68132c51c86bb1aba00986358c781f7e2ee036188b51cd2230023c0fb91f783f0836082e9⟩,
⟨1176,0xd916b1c1920a904c0244082028,50,0x472060d1df417fc73a08c81dc43ba023b8bc106f4379879888e816362c703c902be1278289058383e806cc1fa01ef83ab071c0c5c0b189b21c1a1ee85ac84980d7635747d78fb91f783f0801303c805d231ac63c0e69116e23005dc06c3⟩,
⟨1098,0x3645ac711804041aa0c90548244082028,66,0x147861e0658105068d8f2c05160a581550b9d143e275c3f983460f98115c3ce877901f21128472874f0ee439d022e0b1b0f2426e45e086f01ea61b046ae8faf060203ec63584691f723ef07e10fb815d831e05dc07ba1c1a22a845a8e691180210c7520ea61d7a3ba07e70bb513641aec361849807900ba47df88e8⟩,
⟨1098,0x1b22d6384041aa0c90548244082028,16,0x55e17705c80f3c089423a07dc8fbc1f840c041748c781cd22ee03618498⟩,
⟨1098,0xd916b1c1aa0c90548244082028,17,0xafb111827a869a0c59089426c835d802618d631e04600bb80d86210c24c02e9⟩,
⟨1227,0x2000f206c032418c0a904c8244110041,9,0xafb14c429f06e606c01a6831ac63c06c3⟩,
⟨1500,0xd63e9b81d00e006c02c41520990488200082020,15,0x108c2ef0ebd07883f3864d0bb515d62c085820b090b841b0435d8fbf⟩,
⟨1098,0x6c8b58e0c90548244082028,33,0xb1f1774341078b8a271e582b9c5728f91126c275c5c80a240bb823a02658a3916b211282348498177039a435d8fb91f783f0801303c805d231ac63c06c3⟩,
⟨1098,0x36440c90548244082028,18,0x5330931173c0aa826a0b76030e3ec87dc0fbb089431e036086bb0602009863586c3⟩,
⟨1098,0x1b220548244082028,19,0x23c04970e6905543eec26a0b761f641c1c382844a0d821b0c35d8fbc1f840c0401300fb⟩,
⟨838,0x1b2204c8244082028,81,0xabe153834002a70a9017d22624196041417b60f8c3f983460f941f303e683e907e0115c227845c01f21de47740ea61d4823946bf0fce1ce81d3c3b90bb511d034f079f0f1e16362c703c909581e2a37144dd0dcc1f4a3e447c5892d13a624b857202aa17301b0435d8d5d060200981e404dc1f562a903f40d3508d6136c7dc82e91f7e39a45dc0fbb1f701c1426e844a1f783f0807d86c3⟩,
⟨1103,0x36440d10488200082028,28,0xb7810744528ebc1f9c3b9c774045c163c1b041e4070501f611ac3ea82e91f763ee026e839806ec0d187d584db08943ee47de0fc2⟩,
⟨1176,0x19d007903401920b00500244110041,4,0x1238254436186bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1103,0x1b220688244082028,30,0x3580b1b0bfe03547e708a70d5637982278b1c163c35741e4070501f611ac7df87d505d23eec7dc04dd06ec0d187d584db08943ee47de0fc2⟩,
⟨1500,0x6c882000f007003401920c605402200e005802080a0040019,19,0x12e868380d51a683f3853e08a7113a357426d8fb91f783f087df8bb81f763ee026e86c3⟩,
⟨1500,0xd91035c1a00c9054022010206102c0104050019,31,0x239006a8e190974386c6838f901a683d4853e0dc00bb81ab835588e81aba0f2023584db1f723ef07e108b711802ee07dd8fb809ba1b0c51c86bb⟩,
⟨1549,0x8c444821d0fc07c02000f107403601ae0d006302e816c0b00540244110041,14,0xc809731c88310470b8b711c3233a870d86c30d7635747958f7e⟩,
⟨323,0xdeb6ea764210107881840b005502080dc040019,16,0x1d78050c02c043a0f721ecc01588dc087623907308e620d821b0c6ae8398⟩,
⟨1083,0x8c439210007883a01b00d706803181740b00540244110041,9,0xd070c1a34d03618f4e1ea03e407c30f52⟩,
⟨323,0x1bd6dd4e9b83f01b608083c41d00d806b82a00c205802a8104050019,22,0x5080e3f0bd2392c67f8d1413a2344468384ba02863f287e00fce0d861aec23584db1f7e3eec7dc04dd⟩,
⟨323,0x36440f10580244082028,58,0x4bc8a450bd233fc3c68d141a22341c1a483f009740c0806380d51d30050c21d8f901ea429f06e003c8154811ac45b88c00faa0ba43d307e814722dd405b8d5d07300dd81a30fab1b9c2ee079e09510d861aec24c044f1cd23eec7dc070509ba03ec26d844a1f723ef07e10026⟩,
⟨1549,0x44221d10007e036c0f207803a01c00d806b831816e041,15,0x271c6bc8e351afc392c7390cff18fa2d904e88d111a0e1b0436186bb⟩,
⟨1726,0x1b2207802a0130080030810406e028,32,0x4780fe41f4830304c43a5074f8eb91d7010742de08a51f9c035436083c808d61f543d30fbb1f7013743f400b71aba0e601bb0fab09b63ee47de0fc2⟩,
⟨1549,0x3c81e00e807003601ae0d006482dc110041,13,0x60d1f483e407a88f521e9e3d3853e0a391e78254436186bb⟩,
⟨1500,0x36440f006803241500980440184082028,24,0xd583f3844e84e20c1a12e835f03c81f7e39a45dc06c30bb80dd87d587d516ea136c7dc8fbc1f843eec7dc04dd⟩,
⟨251,0xd910244082028,16,0x286134c2ee044f068c34d438284db09ba112817480fb1f723ef07e10026⟩,
⟨323,0x6c8b3a00f104c0184082029,26,0x2180e6111d013b03d50e9400a403f41bb07d50c6a3eac3618d5d0a4413f023c0fb91f783f0845b88c01f763ee05bb06c1⟩,
⟨745,0x6f5b753a6ece883c410005802080a4040019,12,0x8bc239075d8e621d2c1ea806680520d821b0c6ae8522⟩,
⟨745,0x36440f106482c013009104001840b0041,58,0x14b8776016c11643dc87b30f5623704720e611cc410ec53e0ee61db028e475d8eba1d7002e83de84080f4c1f701ab836606e80ba46ae8faf0602009827e08b107901cd058f0dc0116e23003e409ba1cd21aec5dc0fbb1f702dd8361845f0a4411e07dc8fbc1f841b040a180fb⟩,
⟨838,0x1b4ed90e9b825009803f81dc0da03801b80cc060029,5,0x863092621702518610⟩,
⟨775,0x36440f106482c01300910400184082018,76,0x10362d9820287f90826193c1a3088b19ce181c4438307061e18e032188dc11c839847310f8614a610ec7a90f4e14f83abc77b8efa0a3e28e475c8eb81d6e1ec405d07bd08101e983ee035706cc0dd81ba0faf09f8040c6ae8dc01f7e22dc46007c813741aec6e70bb81cd200983618b1e1f943f007e7045f0a4411e07dc8fbc1f84050c07d8fbb1f702dd836082e9⟩,
⟨838,0x1a6ece882000fe07a02f0158082030014808003c019,21,0x33f0ca406040dd01b703b8075474a0eaf1d183be875c8eb708bc1b0429104fc020602dc0290d5d⟩,
⟨745,0x1b22078832416009804882000c2041,45,0x42303023ae47460eaf1d5a07700db886b0f54338c73108e4068c16901ef838e062e0eb802900b7060e0ba47e7045f09f8040c6ae8b1e08f03ee47de0fc2116e23005dc06c30f903eec7dc0b760d8214880a180fb⟩,
⟨775,0xdeb6c8b58e100078832416009103f01f00ac041,33,0xd9c18342d646b38f840a3e30b86a78ce91c3634f47248f9a1f1e38fc7e50cec19c63f0046e07bc11c83f3836080fb163c37007df8e69116e23005dc06c3⟩,
⟨389,0x1bd7d916a6f3a20e8064824410206102b0104040019,40,0x30a1dc84dc8eac1d8434d07478d07030217e80ee01d5005416901c703ae0fa21e040db802b0f54014805b86c10d763ee47de0fc20a4413f008180fb1aba1cd05dc0fbb0d8623a07598ed6⟩,
⟨745,0xd9103c41920b004c02440c2041,34,0x21d8a7c14720d8c1b303741d30061418386ad0d5c23a0174814313741f205dc0e691f763ee023c0b760d821aec7d78fb91f783f08013052201f62c786e006c3⟩,
⟨775,0x7e01d00d70648264082029,7,0x34f0501851e0d762e605cf06c3⟩,
⟨745,0x6c881e20c905802440c2041,51,0x340072289cc1844297459b0d3c169c38345ac83071cc43e407c40d341ea23d487a78f4e14f80f8465683bf13fa2b9078b09ba1cd21f707dd87e51f702b9c5728fb2130a26345cf0b9805d2370058f06c30d763ebc7dc8fbc1f84009829100fb⟩,
⟨838,0x69bb3a223107f03f01b009904a02441100800390124082029,20,0xa04079c2ca0eb7139818cc14a0a5d16602b902790f160d821aec18084fc17301b0c02b0d5d⟩,
⟨1043,0x1ac7d37674446022c08083dc1e20e807003601ac0d505d82c01320910440124082029,46,0x9c8eaf0a103ae4218829408fc246c7870cbe1e28339c52e8b23139821286800b3c1c8a30986118b370b580f846568cc5077e0ee831986c10d763574180852209f82e607068b4e11d0398873086c31f003e187c50f6a⟩,
⟨1098,0xd63ea6f3a20f106882a012205802b8124010005,4,0x1d923f38025071f⟩,
⟨1103,0x1e40d806802e81600a004c8244110041,4,0x122224b436186bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨838,0xd916b1f5379d111604041ee0f1074035816009904881840ae041,41,0x1391d5e142075c843105280d6014b047e089e1128209834600ac1f403828fb20d8235747d78fb91f783f0818080260a4413f007d83c805d20eec73488c017562d385ac88e81cc4398436187c2⟩,
⟨1043,0x1b22d63e74045810107b83c41c00d60580264122041,42,0x54a8bd9153c0f146160c98133426a84e606141a3635f068205ff0ce23c647908f141e223db85940df91bf4246c4968929125c2b9015582aa15481aec1808026173039a45d58bcf1f2a398473106c3⟩,
⟨838,0x3645ac711604041ee0f1074035816009904881840ae041,5,0xfb8068c3ec820983c8⟩,
⟨1187,0x358fa9c11683f81f80d806402641280880400104052010,24,0x2721420382859408623ec84e60358052c0aa823f0a5d165e3c5436086bb1aba3ebc7dc852209f80eec5cc06c3⟩,
⟨838,0xd916b1c2020f707883a01ac0b004c82440c2041,59,0x1b640ec886b0a10347030581451a0817fc3a78b2816461e483b9044f123624a414583e800ac16901ef83ab071c0c5c3828fb80f3a3ec85e7834608263e542518e611cc423a035d8faf1f723ef07e10301004c148827e010301f635741e402e9173039a45d586c30f742d385ac88c8⟩,
⟨838,0x6c8b58e0f707883a01ac0b004c82440c2041,51,0x33a02250056186a34003ce87d00e0a3ee059a89cc0fca38d47c4018707c20efc52e8ae715ca0aa87c206c21f1a3e305720f1613d435085d28bb7068c1aec6ae8faf1f723ef07e10301004c148807d82e9173039a45d587ba1c1a1b0c5a70b59⟩,
⟨838,0x3645ac707883a01ac0b004c82440c2041,58,0x22988e8022c1fcc6720715089401586190c350f3a17e868207d00e0a3ee059a87e5139811f80c38aa407c80f841df83ba071e297471a8b3015c83c583610f8d1f183e4469e0346169c38343dd0b590d7635747d78fb91f783f08013052201f60f201748b981cd223005d586c3⟩,
⟨1043,0x6b1f4dd9d107e02841320800248104052010,15,0x4e475785081d7210c414a0358052c11f83608d5d1f5e148827e03bb⟩,
⟨1098,0x1b22d63e7442020f107403801ae0b004c8244092041,37,0xa101a0824202690a3d12e2260071c86c417482f3c7c80de61f263c5878a8f11123624b4494892e0826398473108e81f723ef07e10301004c2e607348bab0d86147835d80fb⟩,
⟨1187,0x1fc0f807702000fd07a03c41d00e006a02ec160091,4,0x17762f2058883ba⟩,
⟨550,0x3645ac7ce883c41d00b004c82440c2041,49,0x2260e28237028406b10d5a10ac20984a30fa01f945ac047e07740e3c52e892e1f323e107b40ae409e43c586a10bb708941c147dc0fb20d823ebc7dc8fbc1f840c0401304fc01f60f201748b98116e23005d586c31c1227341a306bb⟩,
⟨550,0x1b22d6383c41d00b004c82440c2041,40,0x145e2f2868206bf09a43cdc71c83de1cc437987888e4b1ce433fc5d80f961edc2c8c48d8929125c249457202ab05542a9011309cd0a3c38241a306bb0602009807d83c8173039a45d586c3⟩,
⟨550,0xd916b1c1e20b004c82440c2041,22,0x9c87051d66061c55206331f9c2b9072b8e54110608985d58e690d8635747dc8fbc1f84148807d82e9⟩,
⟨838,0x8c01f20f10748360170029,6,0x6938e0c0a46395072b0f91⟩,
⟨1085,0x6b181e20d805802641220880308124082029,37,0xec503d23ae40f7043d1b3423a05db8346028a1d443ba0b230f24246c4888f0e1e263c505330ae40d76148827e0b980d86061c23d86c100ac357431a82aa1f643ee07dd8301⟩,
⟨245,0x1ac611883c416009904882200f407202c0124082029,16,0x12402d3068203f0119203d448e0f160d7635747d582aa1f643ee07dd8301⟩,
⟨245,0x6c881e20b004c82440c2041,56,0x193633346580cee1ad6378c591875100803b1c47208dc1d623acc0888e67110635545d50bae1f383e1c07a86260d5a1ab847408461dea3ae46c00fc5117833f45d10ba30fae10f42d087dc0c6a1fa002b01871f641c1c7dc0fbb044c1b043618d5d004c148807d82e9⟩,
⟨550,0x1ac7d3703c41d20a804c0124082018,7,0x3acc7e703601cae220c36086c3⟩,
⟨812,0x1ac8d4de9033fb9a30a704a023c116048823c0c204902080a4040018,23,0xcd0139070d082a075c196040e03b01dc8202854e12ea25c44b902840d763ebc7dc8fbc09f8040c02b0d5d⟩,
⟨337,0xdebec881e20d905802440c2041,74,0x4650de60c882c8c5928f90069e063c19606261dec21407468852095813fc281850804cc1ab80ee01d5027200380a8845f1dac3acc75306c30d76009808183c81f6239a407e84fc08f00d5c0a1862a069a04903e980ba028c1e981130da516de0d8c1b30faf01d41ea807588b7118022c429100560e0a2dd836080fb1f723ef07e10fbb028003d46ae82e9⟩,
⟨337,0x6c881e20d905802440c2041,50,0x4ba8772069e07d41330ec700143ac475701dc0e3e14200f70fce02a2369435d84fc02060f203e98e6906ae050c1b180ba028c1e981b300ea0f5403ac45b88c0116201587d78fb91f76050029100fb1aba1c145bb00f50d823ef07e102e9⟩,
⟨820,0x1bd6dd4eb1f3a210007b03c41d00d805801840b00550248104060029,19,0x23703508ef71c92221c7570e3e19c8077043a871f03dc3f38361852209f8040c02b0d5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨245,0x36440f105802440c2041,69,0x9d1032034103728b2903e20cb067607141d1a214842484ac0a0614200ea81391dac3b247598ea606683e147c78f911c360544113051f028c18a81b187a606ae0d341b300fd024803a83d500eb116e230073480561f623eec382814308f005003e98b7601ea0ba436086c30d763ebc7dc8fbc1f84009829104fc020603ec6ae88b1⟩,
⟨253,0x33742240708340160098048822010e018,4,0x12220a281ba0301⟩,
⟨320,0x19ba11204601c20d0058026012208802c0104052008,11,0x24441f4047e037a072406680b701fa1aec6ae84fc⟩,
⟨323,0x22507c83c81e20e9,3,0x38d87270e47⟩,
⟨337,0xd9108941e20b004c0244092041,44,0x19d434047c3882d12201f841f4029907560e383ee01750a4a386c0a18d071a843e387c486bb1f5e3ee47de0fc20602009841b8e69164c05083d500560a4403ec718083d1f763ee05bb06c101ea1b0c6ae8734⟩,
⟨337,0x6c881e20b004c0244092041,31,0x24441f4029907560e381d4039e028003f40a887aa00ac1aec6ae8faf1f723ef07e10301004c148807d8e300d862c9841e8fbb1f702dd836080f5⟩,
⟨337,0x36440f10580260122041,31,0x3e407a90dbc136c147c51c87bd0fb81f941dd038f1012370038281510f9020f47dd8fb816ec1b0436186bb1f5e3ee47de0fc20a4403ec41b80f5⟩,
⟨457,0x3645ac707882c0122041,17,0x346180826184970aea164c38c041e8e690d76009807d883701ea2e600a886c3⟩,
⟨245,0x1b2207882c0122041,20,0x176e0d185720368030e3ee07dd81c917300eec0a8883701ea1b0c7d78fb91f783f0829100fb⟩,
⟨337,0x6c881e20e80708264122041,15,0x24b86020aea1c601aec0130e6917302eac3618fbb1f7018a458c80f5⟩,
⟨457,0xd7a6b1c39019807883a01b00c905c0264122087,2,0x4fe89b7⟩,
⟨550,0x1ba9d63e9bb3a210007d03c81e20e806c035c18e0be05e02841320610248104052010,15,0x1ac42098d6a1ae238dc6d30a3d1f3235085cc0f8f1c36147835d86c3⟩,
⟨550,0x6c882000f10740264122041,70,0x47209ca0d5c1dc822001f51d723b1c2810eaf1d623ab475981d509580640113014600ac1f4038281c91f18386c4e6851e0f7a2b1423f079d0fb824b81f203c4077e2f1414d0f16192c34d05db8d420d763ebc7dc8fbc1f840c0401304fc020603ec6ae85c20f982c3c5880e69116e23005cc0bab0d8620f40a88fbb1f7018a458c80f5⟩,
⟨745,0x6c883300f10740264122041,34,0x7c80f52060e07245ac87dc0f741c143f2829808262b9c57282aa125c1aec7d78fb91f783f08180802601f62e605d58fbb1f7018a458c80f511d0398411306c3⟩,
⟨337,0x36440f10740264122041,56,0x2409980f78a4410ea25d471c86c4174814783de87dc0826015814c07e50e0a2a901dd038f12963e407870c941e2c3c5478a0f1105d2398473108e8044c054435d8faf1f723ef07e10301004c040c07d8d5d0f982c3c5880b181cd22eac3618fbb1f7018a458c80f5⟩,
⟨550,0x6a734da0f10748104060029,11,0x3acc0888fce0e0a395c6e008830d8635747dd8fb8⟩,
⟨745,0x36441180788244092041,25,0x2c08e00dd01dd038f05301cbc0a10faf1f720c047dd8fb802a208983148b190b8403d47de0fc20e6801586ae80fb⟩,
⟨235,0x1b220788244092041,35,0x79841c0e3001d63ac02810fce0f543a547490e9805d2015839a06c31aba3ee429104fc11623efc73488b711803eec7dc0151044c18a458c85c201ea03ec7de0fc2⟩,
⟨235,0xd9103c4122041,54,0x92043007523984474083d1c3636f07c80f5214f828e428f84700f7a0dd01dd038f0f4c1f7064c829a1770254438280eb02a2089845b88c01cd23eec7dc062916302c405878b190f98170807a86c10d861aec6ae8faf1f723ef07e10301004c148827e00fb⟩,
⟨245,0x3645ac708c01840b40380148080032005,3,0xeb80158052⟩,
⟨337,0x1b2208c04041920980488154082030,54,0x2a30487045c213424d04830bf401603068493007015ac7780eaf0a30371c4528eba1d723ae075b8fce0810117c7d5834d06ec03d45ac87b20f743ebc01304fc020635740758e6911802ee07dd8fb816ec23a01e404781060148807d86c31f723ef07e106c1⟩,
⟨337,0xd9104602020c904c0244082030,25,0x8a71f9c001422f83660fd0058c0a88478106023a03618d5d1f5e3ee47de0fc20a4403ec0758fbf1f763ee05bb06c1⟩,
⟨389,0xd910324130091030816c082030,24,0x30a117c7e708a7070400141b307e80d863ebc0758fbf1cd21f207dd8fb816ec148807d84781f723ef07e106c1⟩,
⟨745,0xdbf6b202000f006c035c192098048822010206102080c0052018,60,0xa9809f421282720dc421c020807f909260d2c5b209d1093a03e468205ff0e9e2c8058d87920ee4217053e09b910d43d4476b0ebd1d663a904a30f8f1f183f3870d88dd11ca229c455089d0d5a1ab835586c31aba3ebc27e0fbf1f763ee05bb04781f723ef028f86c114721aec7d58376⟩,
⟨389,0xd9104601920980488184082030,46,0x7a88a7c1f1e15ac70d8ef00a30371c4528eba1f9c102022f82e91f5628e428f834d06ec1ef407a87dc030a11e035d8d5d1f5e3ee47de0fc2004c13f007587c80a4403ec45a8e6911802ee07dd8fb816ec1b043618151⟩,
⟨745,0x1b2208c032413009102080c0040018,36,0x163410b47b90dc9113a371018d8e0905140d8c1b303741f5e3ee47de0fc2060213f007d80eb1f7e2ee00a88f1b12a22c7441e81850d8600987348fbb1f702dd836086bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨812,0x10007403841b00d70648244082029,9,0xf511f1e26d870d8a390a3e1b0436186bb⟩,
⟨745,0xd9104601300910240104060020,45,0xfce005414480c080df1d223ac076f8edd071c1ba83ee07ba02ea2d645ba832c036e00ac1c10052016e0ba46ae8fb909f803ac7df8e6911801f2029100fb17701b0c0a8883d030a1c147de0fc21f763ee05bb06c1⟩,
⟨21,0x37afa6ed2067443200d0050024411007202a012008203a01b80c0052019,25,0x6c81d7c15103760851048600540070266148825c82a7052d0a98036c0ee00df1d661aec27e01031f6202dc0290d5d⟩,
⟨820,0x6f5b753ac711885f01e00e807083601aa0c905882a012c09104401980b6041,20,0x1f301ca47a788dc189226d8352090a1474217043586c10d861aec7df8f36114a3f287e00fce⟩,
⟨21,0x1b2208c03a01300910240104060019,73,0xca41958382c60c8b3d16843dec7a78a371b2c217c4310334069202f03750ede1dee3ac475700e11f943f007e700150c5417e83f081b91a0e2d5061707dc101a38343dd017516b20cb06ae80eb1f7e22dc46007c80a4403ec0a889510d76373858e883d030a00987348bb80e0a3eec7dc0b760d821b0c23f047107d00dec1bf02e91f5e3ee47de0fc2⟩,
⟨21,0xd9104601300910240104060019,17,0xeb31f9c03946e480151aba3ee47df8fbb1f701c147de0fc216ec1b0423882e9⟩,
⟨6,0x6c882300980488120082030,45,0x61c282c685b408161ee437246e2031b1472147c704862a06c60d341b30374002a11c423f02e91e36254458e883d030a054435d8d5d1f5e3ee401304fc01f63efc7348bb80e0a3ef07e10fbb1f702dd836086c3⟩,
⟨21,0x34dc0c00540260062018,3,0x3eac1ab8376⟩,
⟨337,0x1b22d63e7402300f906b832416009802a80e0020008,3,0x20f40f582b0⟩,
⟨6,0x364411804c0244090041,42,0x19603b9107a0e280668485045e15302d0015100a400543de8fce0f4c1f70453889d09d016902de05c2000c3ee418084fc020635740758fbf0f90148807d8bb80e0a3ef07e10fbb1f702dd836086c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<62 then (if page<31 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then 0x840104020003f007c00f001d0039007000dc01b0035006800cc0190031006000b83cf802d005800ac01500290050009c0128024004600880108020003e007800e801c0036006800c8018002e0058009801202f00044008000f001c0034006000b00140024004000702ee37f400200031aba06640cb0000 else (if page<2 then 0x1060208040808000fe01f858a005b00fa01f003d807a00f201e003b807602fa05f00bd807500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008c01140220043 else 0x30203040bf80bf017c02f405e00bb017402e405c00b7016c02d405a00b302fc02c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084)) else (if page<5 then (if page<4 then 0x20c041408201030204040007f82a101fc03f002f00fa01f203e007b80f601e803cc07900f101e003b802e830a03f003b007500e901d0039c07300e501c8038807080e000b8037c06f00dd01b8036c06d00d601aa035006980d101a0033c06700cd0198032c07a80ca0192032006380c4018c030c0610180 else 0x27c04f46db013b027404e409c0137026c04d40c4013402660a340990131026021a4097812e025a04b0095812a025204a00938126024a049009181220242048008f811d0238046c08d01190230045c08b01150228044c08901110220043c087005f021a043008581860308060c0bd0182021404240840107) else (if page<6 then 0xb8206440c8018f031c06340c6018b02e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c605900b1016102c0057c0af015d02b8056c0778dd002b405640ac015702ac05540aa015302a421480a8014f029c06280c4814d0298052c0a501490290051c0a30145028805080a0813f else 0x3ba07700ed81da03b207600eb81d603aa07500e9819b03a407440e801cf0d3807300e5819a03942c480e401c7038c07140e201c3038407040e001bf037606f80de81bc037406e00db81b6036a06d00d781b3036406c40d801ae035a06b00d581aa035206a00d381a6034806940d181a2034205d80ba8192))) else (if page<11 then (if page<9 then (if page<8 then 0x48208fc11f023d047808ec11d02390470084410802090410081c1070206041a0814106020b040808281018202040208000ff81a003fa07f00cf819e03f606740fd01f903ee07d80fa81f403e607c80f887aa03de07b80f681ec03d607a80f485b5028007a00f381e603ca078c0ce01e203c207800ef81de else 0x50009fc13f027c04f609f413d061204f209e013b827604ea09d0139827204e209c0137826e04da09b0135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c120025204a20940127824e049a0930125824a049209201238246048a09101218242) else (if page<10 then 0x58a0b1016182c205820b0015f82bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a0053e0a7814d829a05320a6014b8296052a0a50149029105200a3c147028c05160a281448288050e0a1814280d705080a0c1410281 else 0x6060854181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e805ce0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416882d405a6085016902d0059e0b3816682cc05960b28164821304240b2016382c6)) else (if page<13 then (if page<12 then 0x6960d281a48348068e0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd4199833206620cc0197832e065a0cac195032906500c9c193032506480c8c191032106400c7c18f031c06340c6418c0316062a0c50189830806240c44188030f061c0c34186030b06120c181820216 else 0x198c0e101c1821a0704086410c038107000dfc1bf021706fa0df01bd837906f037f01bb037506e80dcc1b9037106e00dbc1b7036d06d80dac07e836a06d20da01b3836606ca0d901b1836206c20d801af86d406bc0d741ae035b06b40d341ac8358002a0d581aa835406a60d481a8835006981eac204034e) else (if page<14 then 0x40c140628001000a0ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603aa07520ea00e7037a04d603641d3803d00280e981d283a407440e801cf839e043c1cb41ca821d073a0e701cd839a07320e601cb839607fc0e501c9839204380e441c80047071a0e2c1c50389070e086c1c30385 else 0x8320e3820c0417082c10541e48414082406602088410081e1038206840c08160f1c20503c60812101c20284040804100420003ff17e80ff41fe03ab07f40fe46dc03f807ee0fd81fa83f4032e0fcc1f903c307e20f081e083f007de0fb81f683eb07d40fa41e003e807ce0f9811883be07780eec01d8727)))) else (if page<23 then (if page<19 then (if page<17 then (if page<16 then 0x79c131c22c03cd08ae115822a845408a611482288450089c1134226044b089211202238446088a110c22103cc0882110021f843e079610f021d0439087010dc21b0435086810cc2190431085e10b8216842c085610a82148428084e109821284241b64108c21104210840107c6cd041e083a107020d841a else 0x932125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846007a0117c22f045c08b6116822c83cf) else (if page<18 then 0x9b6136826c84d809ae135826a84d409a6134426804ce099a133026504c90990131826284c401f600bc26184c20982130025f84be097a12f025d84ba097212e025b83a3096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a20942128024f849e093a127024d849a else 0xa1a1430285850a0454142428405070a0c141428205030a04140428004ff09fc13f4183832c1b0013f011484fb09f413e427c04f709ec13d427a04f309e213c027784ee045013b427604eb09d4089811381e409d20894112022304440884110021f09d0139c27304e509c8138c27104e009be137826e84dc)) else (if page<21 then (if page<20 then 0xa8e15182a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05320a6214c0297852e0a5a14b00c98230027808b811681950a5614a8294822b0a50149c29305240a460d1829105210a40147c31b051e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e else 0xb0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b582320ad405e46da856907a235702b405670acc15942a285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a48548) else (if page<22 then 0xb8417002df8db90b7c16f42de05bb053816e42dc05b70b6c16c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca8593046616481c604060b2216402c787f60b1a16302c5858a0b1216202c385860b0a16102c18582 else 0xc0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc27085f20be217c02f785ee0bda17b02f585ea0bd217a02f387de0bcc17942f205e00bc617882f085df0bbc17742ed85da0bb217602eb85d60baa17502e985d20ba017442e785ce0b9a17302e585ca0b9217202e385c6045e17142e205c3))) else (if page<27 then (if page<25 then (if page<24 then 0xc82190031f863e0c7a18f031d863a0c720f6431c06370c6a18d031985ba0c6418c40e683d70c600f540dc862f045818b8316862c0c5618a831406270c4a189031186220c42187c30f061d0c38186c30d06190c30185c30b06150c28184c30886100c0c183c307060c0c14182430386050c08180c3010601 else 0xd0e1a1834206830d041a0433f86800cfc19f433e067b0cea19dc33b03770ce819b033986720ce019bc337066d0cd619a833486680ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c19143218642) else (if page<26 then 0x996113c29986bb0d741ae435c01fe0d6e1ad842a86b40d661ac835886b00d5c1ab435606ab0d541aa4354031b10de23a844486a70d4c1a9035186a20d421a8034f869e0d3a0c7434d85b40d341a6400306980d2e1a5834a86940d261a4834886900cf41a3c34706790d1a1a3034586780d141a243440685 else 0xdec1bd437a06f30de41bc437806ef0b1c1bb837686ec0dd6030037506e90dd01b9c37306e50dc81b8c37086e00dbe1b7836e86dc0db61b6836c86d80dac1b5436986d20da21b4036786ce0d9a1b3036586ca0d921b1c36306c50d861b0836086c00d881afc07586bd004c183447801f00d78100c21d8498)) else (if page<29 then (if page<28 then 0xe700f6839b87360e6a1cd011b07330e641cc4398072e0e581cac3950728041e1c9839287240e461c8839087200e3e1c7838e871b0e341c6438c07170e2c1c5438987120e2208d4388070f04681c38386870c0e161dc438507090e101c1c38307050e061c0838086ff0dfc1bf437e06fb0df41be437c06f7 else 0xef21de03bb87760eea1dd03b987720ee01dbc3b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae36dc3ab07550ea80f483a907510ea01d3c3a7074d0e961d283a487480e8e1d183a287440e86133c3a103ca0e801cfc39f073d0e781cec39d0739) else (if page<30 then 0xf7c1ef43de07bb07b81ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f521ea03d387a60f4a1e903d187a20f421e803cf079d0f381e6c3cd07990f301e5c3cb00d80f281e4c3c907910f201e3c3c7078c0f141e243c407860f0a1e103c187820f021e003bf83db0efa1df03bd877a else 0xffc1ff03fd87fa0ff21fe03fb87f50fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f083df0fc01f7c1f0031707101f743ee07da0fb21f6c3ec07d70fac1f543ea07d20fa60f743e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf))))) else (if page<46 then (if page<38 then (if page<34 then (if page<32 then 0x107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826103c20741ea08251048208c41103d310342084410081f1032206040b8816102a2050409881210222040407880e101a2030405880a1012201c4040806100a20104018802100220003fe87ff else (if page<33 then 0x11062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010dc21b4436086b10d421a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885610a8214c428084f109c2134426084b079021244240847108c211442188421082210041f883e else 0x1184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c414e88b0115e22b831008ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d0899113031d444b8896112a2250449889211222240447888e111a222c4450888110e22184428884)) else (if page<36 then (if page<35 then 0xd5e2410481890211fe23f847e88fc11f623e847c8bd711ee23e047b08f511e823cc47908f101a423bc47708ed11d823ac47488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e11dc080811e1194232446408c7118c231446208c3 else 0x128425044a0093f127c24f02d9893b127424e449c0937126c24d449a0933126424c415f0930125e24b8496892c125624984928924125424a44918928124e24884908920123e24784890293123a247048d891a12320f8848c09111220243c487090d122e245848609701228244c48589091210241c4830905) else (if page<37 then 0x130426044c0097f1bc425ec4bd097912f025dc4bb097512e825cc4b909710fe825bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a683a1129c25304a5894a129225204a38946128a25104a183ec else 0x138627084e089bc138026fc4df09bd137426ec4dc89b8136e26d84da8afa136826cc4d889b0135e26b84d689ac135626a84d489a8134e26984d20993134626884d089921340267c4cf099d132226404c7899c133626684cc8998132e26584ca8994131c26304c5097e039226244c4097d130e26184c20983))) else (if page<42 then (if page<40 then (if page<39 then 0x141228205038a06140a28105018a02140228004ff89fe13a827f44fe09fb13f427e44fc09f713ec27d44fa09f213e227c04f789ee13da27b04f589ea13d2274c4f409e713cc27944f209e313c227884f009df13bc27744ed89da13b2275c4eb09d213a227404e789ce139a27304e589ca139227204e309c5 else 0x1498292c5250a49148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a2f145c28b451606a5145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450b8a16142a28505098a12142228405078a0e141a28305058a0a) else (if page<41 then 0x15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc6e70a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7014de29b85360a6914d629a83338a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852a8a59077a29505298a5214ae29585288a50149e29385268a48 else 0x15ac2b5456a0ad315a42b445660ad0159e2b381fd875315922b205638ac615882b0c5610ac1157e2af455e0abb15742ae455c0ab7156c2ad45598ab215622ac05578aad15582aac55509a514e22aa4552878d15502a885508aa0153e2a7454d8a9a15322a6054b8a9615282a4c5490a9115202a3c5470a8d)) else (if page<44 then (if page<43 then 0x16362c687e80b1916302c5c58b072f16262c445880b0f161c2c345860b0b16142c245840b07160a2c105818b0216022c0057f8aa615fa2bf05790af115f22bc05778af815ee2bd857a8af415e62bb85720aed15d62ba85748ae815ce2b985728ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad7 else 0x16ba2d705ad8b5a169e2d605ab8b5616aa2d505a98b52122a2d443c58b4e169a2d305a58b4a16902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16762ce859c8b38166e2cd859a8b3416582cac5998b3216622cc05978b2e165a2ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c) else (if page<45 then 0x173c2e745ce0b9b1734262c5cc8b8017302e5c5cb0b9517282e4c5c90b9117202e385c68b8c16fe2df85c58b8a17122e205be8b8716f82e185c28b8417062e085c08b7b16f42de45bc0b7716ec37fc5ba8b7416e62dc85b88b6f08ba206c5b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f else 0x7ca0f601eb074116a02fa45f40be717cc2f945f20be317c42f805ef8bde17ba2f706f78bdb14562f681dd0bd917b02efc5df081c0f0e0f8c42508cd177621105e98bd217a22ee81e28bb717622ec05db0bb517682ecc5d90de4175e2eb05d58baa17522ea05d70ba7174c2e945d20ba317442e845cf8ba0)))) else (if page<54 then (if page<50 then (if page<48 then (if page<47 then 0x185c30b46160c2b185430a461406d7184e30946120c231842308060f8c1e183a307060d8c1a1832306060b8c16182a304c6090c111820303c6070bbd18180b986058c0a18122db46038bea180a2fac5e48bec18022ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf508880e3c5f98bf217e22fc05f78795 else 0xefc31c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba380062e0c5b18b4374462b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c49189031186228c44188631086208c40187e30f861e8c3c187630e461c0c37186c30d461a0c33186430c46180c2f) else (if page<49 then 0x196632c86588cb0195e32b86568cac19561ca46550ca91950329c6530ca5194632846500c9f1788327864e8bc51936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e321863f8c7e190a32106418bed190432046400c7c18e431ec63d0c7918f031dc63b0c73 else 0x19e81ad458a8cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cda19b2336066b860819ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198a330c6610cc1198032fc65f0cbd197832ec65d0cb9196e32d865a8cb4)) else (if page<52 then (if page<51 then 0x1a7634e869c8d381a6e34b86968c041a5619106950d291a2c349c6930dcc178234946920d211a40347c68f0d1d1a38346c68d0d171a322f5068c0d151a28344c6890d11181a343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0bc019f80f8467d8cfa19f033dc67b0cf5 else 0x1ae223386b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f030e2a9069b0a5807c82f201e203bf07bc35646ab8d221aa8354c6a90d511aa0353c6a70d4d1a98352c6a50c061a2034b06a30d451a88350c6a10d411a8034fc6918d341a5034c469f0bd61a7a34f06980d2f) else (if page<53 then 0x1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436806cf8d9e1b3a2f306ce0d9b177236646cc0d971b2c36546ca0d931b2436446c80d8e1b1a36306c58d8a1b1235606ab0d881b0e36186c28d841b04356c6040d811bfc2f2c6bf8d7e1afa35f06bd8d7a1af035dc5e50d761aea35d06b98d72 else 0x1a6637b86f68dec1bd637a86f48de81bce37986f286711bc637846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba430082690dcf1196373438008cc1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0bd017702ef06a402371b7636e86da0db3180636c46d80daf))) else (if page<58 then (if page<56 then (if page<55 then 0x178c38bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7100e1f178e2f0870d8bce1c34386470c0e171c2c385470a0e131c2438446aa8e10179a38387068e0c1c1638287048bd51c1033f47030b6e16b238140768afe01c62b2c5650aa71bf637e86fc8df81bee37d864e0df41be637c86f88df0 else 0x1cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e540286394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e30) else (if page<57 then 0x1d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d443a8474f8e9e1d383a6874c8e981d2e3a5874a8e941d263a487488e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e821d023a0073f8e7e17862f3c73e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e70 else 0x1df03bdc77b0ef51de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a0ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107610ec11d803afc75e8ebc1d763ae875c8eb81d6e3ad875a8eb4)) else (if page<60 then (if page<59 then 0x1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987920f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d0ef9 else 0x1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c) else (if page<61 then 0x1f7c3ef47de0fbb1f743ee47dc0fb70c523ed47da0fb31f643ec46a38d351f603ebc7d70fad1f583eac7d50fa91f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f891f103e1c7c30f851f083e0c7c10f811efe3df87be8f7c else 0x1f9c3f347e60fcb1f943f247e40fc71f8c3f147e201941f843f047e00fbf)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 16, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3920) : wantedMask i=outRhs i := by
  by_cases hh31 : i<1984
  · by_cases hh15 : i<960
    · by_cases hh7 : i<448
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
        · by_cases hh5 : i<320
          · by_cases hh4 : i<256
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := outPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases hh11 : i<704
        · by_cases hh9 : i<576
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
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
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
            · have h := outPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
    · by_cases hh23 : i<1472
      · by_cases hh19 : i<1216
        · by_cases hh17 : i<1088
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
        · by_cases hh21 : i<1344
          · by_cases hh20 : i<1280
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
      · by_cases hh27 : i<1728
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
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases hh46 : i<2944
    · by_cases hh38 : i<2432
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
        · by_cases hh36 : i<2304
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
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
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
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh44 : i<2816
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
    · by_cases hh54 : i<3456
      · by_cases hh50 : i<3200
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
      · by_cases hh58 : i<3712
        · by_cases hh56 : i<3584
          · by_cases hh55 : i<3520
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
        · by_cases hh60 : i<3840
          · by_cases hh59 : i<3776
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4047, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772) j)) : ∀ i<3920, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
